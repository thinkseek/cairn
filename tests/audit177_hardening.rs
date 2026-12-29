//! Regression suite for Audit 177 (Deep-17):
//! - P1-1: PascalCase names never start with an ASCII digit (`unit _1`, variant `_1`)
//! - P1-2: C `<math.h>`/`<float.h>`/`<locale.h>`/`<signal.h>` macro families and
//!   C++ keywords are escaped so C and C++ consumers compile `cairn.h`
//! - P1-3: `extern "c"` symbols reject `_cairn`, `main`, fixed-include stdlib
//!   functions, and `c_ident`-escaped names; duplicate symbols with conflicting
//!   ABI signatures are rejected while identical signatures remain allowed
//! - P1-3: C99 extern wrappers use protected `cairn_pN`/`cairn_out` names so
//!   params named `abort`/`out`/the extern symbol cannot shadow anything
//! - P1-4: C99 unsigned->signed wrapping casts route through portable helpers
//! - P2-2: trace `when` literals feed the shared literal collector and oracle pool
//! - P2-3: Go variant components are injective for `a_b`/`AB` and `a_1`/`A1`
//! - P2-4: tautological protocol invariants are rejected like tautological rules

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program, validate_extern_c_symbol};
use cairn::diff_oracle::{EmittedSources, verify_emitted_parity_with_sources};
use cairn::go_emit::{emit_go_module, go_variant_name, go_variant_name_for};
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::ts_emit::emit_ts_module;
use cairn::verify::{
    BuildOptions, CCodeMode, Domain, EmitTargets, ExternPolicy, emit_native_c, op_param_domains,
    verify_and_build_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_audit177_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse_check(src: &str) -> ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

fn find_tool(name: &str) -> Option<PathBuf> {
    if let Some(path) = env::var_os("PATH") {
        for dir in env::split_paths(&path) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    for dir in ["/usr/bin", "/usr/local/bin", "/opt/homebrew/bin"] {
        let candidate = PathBuf::from(dir).join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    if let Some(home) = env::var_os("HOME") {
        for dir in [".cargo/bin", ".local/bin"] {
            let candidate = PathBuf::from(&home).join(dir).join(name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn run_ok(cmd: &mut Command, label: &str) -> String {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
    assert!(
        out.status.success(),
        "{label} failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn c_compiler() -> PathBuf {
    find_tool("cc")
        .or_else(|| find_tool("gcc"))
        .or_else(|| find_tool("clang"))
        .expect("C compiler required")
}

fn cxx_compiler() -> Option<PathBuf> {
    find_tool("c++")
        .or_else(|| find_tool("g++"))
        .or_else(|| find_tool("clang++"))
}

fn compile_rust_lib_strict(dir: &Path, src: &str, stem: &str) {
    let rustc = find_tool("rustc").expect("rustc required for Rust regression");
    let rs = dir.join(format!("{stem}.rs"));
    let rlib = dir.join(format!("lib{stem}.rlib"));
    fs::write(&rs, src).expect("write rust source");
    run_ok(
        Command::new(rustc)
            .args(["--edition=2024", "--crate-type=lib", "-D", "warnings", "-o"])
            .arg(&rlib)
            .arg(&rs),
        &format!("rustc -D warnings on {stem}.rs"),
    );
}

#[test]
fn p1_1_pascal_digit_leading_names_compile_across_backends() {
    let prog = parse_check(
        r#"unit _1 v1
type E = _1 | _2 | A
type _9 = { x: i32 }

op pick(e: E) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  match e {
    _1 => { return 1; }
    _2 => { return 2; }
    A => { return 0; }
  }
}

op wrap(x: i32) -> _9
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return _9 { x: x };
}
"#,
    );

    let rs = emit_rust_module(&prog).expect("emit rust");
    assert!(rs.contains("pub enum Cairn1E"), "Rust type:\n{rs}");
    assert!(rs.contains("    Cairn1 = 0,"), "Rust variant `_1`:\n{rs}");
    assert!(rs.contains("    Cairn2 = 1,"), "Rust variant `_2`:\n{rs}");
    assert!(
        !rs.contains("enum 1E") && !rs.contains("    _1,"),
        "Rust names must not start with a digit:\n{rs}"
    );
    let tmp = TempDir::new("pascal_digit");
    compile_rust_lib_strict(tmp.path(), &rs, "pascal_digit");

    let py = emit_py_module(&prog).expect("emit py");
    assert!(py.contains("class Cairn1E("), "Python type:\n{py}");
    assert!(py.contains("    _1 = 0"), "Python variant:\n{py}");
    fs::write(tmp.path().join("cairn_verified.py"), &py).expect("write py");
    if let Some(python) = find_tool("python3") {
        fs::write(
            tmp.path().join("main.py"),
            "import os, sys\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nimport cairn_verified as m\nassert int(m._1_pick(m.Cairn1E._1)) == 1\nassert int(m._1_pick(m.Cairn1E.A)) == 0\nassert m._1_wrap(5).x == 5\n",
        )
        .expect("write py main");
        run_ok(
            Command::new(python).args(["-I", tmp.path().join("main.py").to_str().unwrap()]),
            "python3 pascal-digit module",
        );
    }

    let go = emit_go_module(&prog, "cairn177").expect("emit go");
    assert!(go.contains("type Cairn1E int32"), "Go type:\n{go}");
    assert!(go.contains("func Cairn1Pick("), "Go op:\n{go}");
    if let Some(go_bin) = find_tool("go") {
        let dir = tmp.path().join("go");
        fs::create_dir_all(&dir).expect("mkdir go");
        fs::write(dir.join("go.mod"), "module cairn177\n\ngo 1.22\n").expect("write go.mod");
        fs::write(dir.join("cairn_verified.go"), &go).expect("write go");
        run_ok(
            Command::new(go_bin)
                .current_dir(&dir)
                .env("CGO_ENABLED", "0")
                .env("GOCACHE", dir.join("gocache"))
                .env("GOMODCACHE", dir.join("gomodcache"))
                .args(["build", "./..."]),
            "go build pascal-digit module",
        );
    }

    let ts = emit_ts_module(&prog).expect("emit ts");
    assert!(ts.contains("export const Cairn1E = {"), "TS type:\n{ts}");
    assert!(ts.contains("    _1: 0,"), "TS variant:\n{ts}");
    assert!(
        ts.contains("export function _1_pick(") && ts.contains("export function _1_wrap("),
        "TS ops:\n{ts}"
    );
    if let Some(node) = find_tool("node") {
        let dir = tmp.path().join("ts");
        fs::create_dir_all(&dir).expect("mkdir ts");
        fs::write(dir.join("cairn_verified.ts"), &ts).expect("write ts");
        fs::write(
            dir.join("main.ts"),
            "import * as k from \"./cairn_verified.ts\";\nprocess.stdout.write(String(k._1_pick(k.Cairn1E._1)) + \",\" + String(k._1_wrap(5).x));\n",
        )
        .expect("write ts main");
        let out = run_ok(
            Command::new(node)
                .current_dir(&dir)
                .arg(dir.join("main.ts")),
            "node pascal-digit module",
        );
        assert_eq!(out.trim(), "1,5");
    }
}

#[test]
fn p1_2_c_macro_families_and_cpp_keywords_compile_in_c_and_cxx() {
    let macro_fields = [
        "HUGE_VAL",
        "HUGE_VALF",
        "HUGE_VALL",
        "MATH_ERRNO",
        "MATH_ERREXCEPT",
        "math_errhandling",
        "FP_INFINITE",
        "FP_NAN",
        "FLT_MAX",
        "DBL_MIN",
        "LDBL_MAX",
        "LC_ALL",
        "SIG_DFL",
        "CLOCKS_PER_SEC",
        "TIME_UTC",
        "WEOF",
        "DECIMAL_DIG",
    ];
    let cpp_keywords = [
        "class",
        "template",
        "new",
        "delete",
        "operator",
        "namespace",
        "virtual",
        "public",
        "private",
        "protected",
        "typename",
        "friend",
        "mutable",
        "explicit",
        "using",
        "try",
        "catch",
        "throw",
        "this",
        "nullptr",
        "noexcept",
        "constexpr",
        "decltype",
        "alignas",
        "alignof",
        "thread_local",
        "char16_t",
        "char32_t",
        "wchar_t",
    ];
    let fields: Vec<String> = macro_fields
        .iter()
        .chain(cpp_keywords.iter())
        .map(|f| format!("{f}: i32"))
        .collect();
    let inits: Vec<String> = macro_fields
        .iter()
        .chain(cpp_keywords.iter())
        .map(|f| format!("{f}: x"))
        .collect();
    let src = format!(
        "unit cmac177 v1\ntype S = {{ {} }}\n\nop mk(x: i32) -> S\n  budget mem <= 4096B, steps <= 256\n{{\n  return S {{ {} }};\n}}\n\nop echo(class: i32, new: i32) -> i32\n  budget mem <= 0B, steps <= 8\n{{\n  return class + new;\n}}\n",
        fields.join(", "),
        inits.join(", ")
    );
    let prog = parse_check(&src);
    let header = emit_c_header(&prog);
    for field in macro_fields {
        let escaped = format!("cairn_m_{field}");
        assert!(
            header.contains(&escaped),
            "expected escaped C macro field `{escaped}`:\n{header}"
        );
    }
    for kw in cpp_keywords {
        let escaped = format!("cairn_k_{kw}");
        assert!(
            header.contains(&format!("int32_t {escaped};")),
            "expected escaped C++ keyword field `{escaped}`:\n{header}"
        );
    }
    assert!(
        header.contains("cairn_k_class") && header.contains("cairn_k_new"),
        "prototype param names must be C++-keyword escaped:\n{header}"
    );

    let tmp = TempDir::new("c_macros_cpp");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write cairn.h");
    let ty = prog.c_symbol_table().type_name("cmac177", "S");
    let main_c = format!(
        "#include <math.h>\n#include <float.h>\n#include <locale.h>\n#include <signal.h>\n#include <time.h>\n#include <wchar.h>\n#include <stdio.h>\n#include \"cairn.h\"\nint main(void) {{\n  {ty} s = {{0}};\n  s.cairn_m_FLT_MAX = 1;\n  s.cairn_m_MATH_ERRNO = 2;\n  s.cairn_m_HUGE_VALF = 3;\n  s.cairn_k_class = 4;\n  s.cairn_k_operator = 5;\n  return (s.cairn_m_FLT_MAX + s.cairn_m_MATH_ERRNO + s.cairn_m_HUGE_VALF + s.cairn_k_class + s.cairn_k_operator) == 15 ? 0 : 1;\n}}\n"
    );
    let c_path = tmp.path().join("main.c");
    fs::write(&c_path, main_c).expect("write main.c");
    let c_bin = tmp.path().join("main_c");
    run_ok(
        Command::new(c_compiler())
            .args(["-std=c99", "-pedantic-errors", "-Wall", "-Werror", "-I"])
            .arg(tmp.path())
            .arg(&c_path)
            .arg("-o")
            .arg(&c_bin),
        "cc compile C macro/C++ keyword header",
    );
    run_ok(
        &mut Command::new(&c_bin),
        "run C macro/C++ keyword consumer",
    );

    if let Some(cxx) = cxx_compiler() {
        let main_cpp = format!(
            "#include <cmath>\n#include <cfloat>\n#include <clocale>\n#include <csignal>\n#include <ctime>\n#include <cwchar>\n#include <cstdint>\n#include \"cairn.h\"\nint main() {{\n  {ty} s{{}};\n  s.cairn_m_FLT_MAX = 1;\n  s.cairn_k_class = 2;\n  s.cairn_k_wchar_t = 3;\n  return (s.cairn_m_FLT_MAX + s.cairn_k_class + s.cairn_k_wchar_t) == 6 ? 0 : 1;\n}}\n"
        );
        let cpp_path = tmp.path().join("main.cpp");
        fs::write(&cpp_path, main_cpp).expect("write main.cpp");
        let cpp_bin = tmp.path().join("main_cpp");
        run_ok(
            Command::new(cxx)
                .args(["-std=c++17", "-pedantic-errors", "-Wall", "-Werror", "-I"])
                .arg(tmp.path())
                .arg(&cpp_path)
                .arg("-o")
                .arg(&cpp_bin),
            "c++ compile header consumer",
        );
        run_ok(&mut Command::new(&cpp_bin), "run C++ header consumer");
    }
}

#[test]
fn p1_3_extern_c_symbol_and_duplicate_signature_hardening() {
    for bad in [
        "_cairn",
        "_cairn_l0",
        "main",
        "abort",
        "printf",
        "fprintf",
        "sprintf",
        "snprintf",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "exit",
        "_Exit",
        "puts",
        "getchar",
        "putchar",
        "memcpy",
        "memmove",
        "memset",
        "strlen",
        "strcmp",
        "class",
        "new",
        "HUGE_VALF",
        "MATH_ERRNO",
        "errno",
        "int32_t",
    ] {
        assert!(
            validate_extern_c_symbol(bad).is_err(),
            "`{bad}` must be rejected as an extern C symbol"
        );
    }
    assert!(validate_extern_c_symbol("ext_ok_177").is_ok());

    let src_bad_sym = r#"unit extbad177 v1
op extern "c" f as "printf"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
"#;
    let err = check_program(vec![parse_unit(src_bad_sym).unwrap()])
        .expect_err("fixed-include stdio symbol must fail check");
    assert!(err.contains("printf"), "unexpected diagnostic: {err}");

    let conflicting = r#"unit extdup177 v1
op extern "c" a as "dup_sym177"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
op extern "c" b as "dup_sym177"(x: i32, y: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
"#;
    let err = check_program(vec![parse_unit(conflicting).unwrap()])
        .expect_err("conflicting duplicate extern C signatures must fail");
    assert!(
        err.contains("conflicts") && err.contains("dup_sym177"),
        "unexpected duplicate diagnostic: {err}"
    );

    let conflicting_ret = r#"unit extdup177 v1
op extern "c" a as "dup_ret177"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
op extern "c" b as "dup_ret177"(x: i32) -> i64
  budget mem <= 0B, steps <= 8
  rule when true => i32(out) == x
"#;
    let err = check_program(vec![parse_unit(conflicting_ret).unwrap()])
        .expect_err("conflicting duplicate extern C return types must fail");
    assert!(err.contains("conflicts"), "unexpected diagnostic: {err}");

    let identical = r#"unit extdupok177 v1
op extern "c" a as "same_sym177"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
op extern "c" b as "same_sym177"(y: i32, z: bool) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == y
"#;
    // Different signatures for the same symbol are rejected...
    assert!(check_program(vec![parse_unit(identical).unwrap()]).is_err());
    let identical_ok = r#"unit extdupok177 v1
op extern "c" a as "same_sym177"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
op extern "c" b as "same_sym177"(y: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == y
"#;
    check_program(vec![parse_unit(identical_ok).unwrap()])
        .expect("identical duplicate extern C signatures must stay allowed");
}

#[test]
fn p1_3_extern_wrapper_protected_names_compile() {
    let prog = parse_check(
        r#"unit extwrap177 v1
op extern "c" shadow as "ext_shadow_sym"(
  abort: i32,
  printf: i32,
  out: i32,
  ext_shadow_sym: i32
) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == abort + printf + ext_shadow_sym
"#,
    );
    let header = emit_c_header(&prog);
    let native = emit_native_c(&prog, CCodeMode::Release);
    assert!(
        native.contains(
            "int32_t cairn_out = ext_shadow_sym(cairn_p0, cairn_p1, cairn_p2, cairn_p3);"
        ),
        "wrapper must use protected cairn_ names:\n{native}"
    );
    assert!(
        native.contains("int32_t cairn_extwrap_extwrap177__shadow(int32_t cairn_p0, int32_t cairn_p1, int32_t cairn_p2, int32_t cairn_p3)"),
        "wrapper definition:\n{native}"
    );
    assert!(
        header.contains("int32_t ext_shadow_sym(int32_t abort, int32_t printf, int32_t out, int32_t ext_shadow_sym);"),
        "public prototype keeps c_ident(param) names:\n{header}"
    );
    assert!(
        native.contains("abort();") && native.contains("cairn_p0"),
        "rule checks must still call abort() safely:\n{native}"
    );

    let tmp = TempDir::new("wrapper_names");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write header");
    fs::write(tmp.path().join("native.c"), &native).expect("write native.c");
    fs::write(
        tmp.path().join("stub.c"),
        "#include <stdint.h>\nint32_t ext_shadow_sym(int32_t p0, int32_t p1, int32_t p2, int32_t p3) { (void)p2; return p0 + p1 + p3; }\n",
    )
    .expect("write stub.c");
    let wrap = prog.c_symbol_table().extern_wrapper("extwrap177", "shadow");
    let main_c = format!(
        "#include <stdio.h>\n#include \"cairn.h\"\nint32_t {wrap}(int32_t, int32_t, int32_t, int32_t);\nint main(void) {{\n  printf(\"%d\\n\", (int){wrap}(1, 2, 99, 4));\n  return 0;\n}}\n"
    );
    let main_path = tmp.path().join("main.c");
    fs::write(&main_path, main_c).expect("write main.c");
    let bin = tmp.path().join("wrapper");
    run_ok(
        Command::new(c_compiler())
            .args(["-std=c99", "-pedantic-errors", "-Wall", "-Werror", "-I"])
            .arg(tmp.path())
            .arg(tmp.path().join("native.c"))
            .arg(tmp.path().join("stub.c"))
            .arg(&main_path)
            .arg("-o")
            .arg(&bin),
        "cc compile protected wrapper names",
    );
    let out = run_ok(&mut Command::new(&bin), "run protected wrapper");
    assert_eq!(out.trim(), "7");
}

#[test]
fn p1_3_protocol_tautological_invariant_rejected() {
    for inv_expr in ["true", "state.x == state.x", "state.x <= state.x"] {
        let src = format!(
            r#"unit prototaut177 v1
type S = {{ x: i32 }}
op init() -> S
  budget mem <= 0B, steps <= 8
{{
  return S {{ x: 0 }};
}}
op step(s: S) -> S
  budget mem <= 0B, steps <= 8
{{
  return s;
}}
protocol P {{
  state: S
  init: init
  bound: 4
  step: step
  invariant taut: {inv_expr}
}}
"#
        );
        let err = check_program(vec![parse_unit(&src).unwrap()])
            .expect_err("tautological protocol invariant must fail");
        assert!(
            err.contains("tautological") && err.contains("invariant") && err.contains("taut"),
            "unexpected invariant diagnostic for `{inv_expr}`: {err}"
        );
    }
    let ok_src = r#"unit protook177 v1
type S = { x: i32 }
op init() -> S
  budget mem <= 0B, steps <= 8
{
  return S { x: 0 };
}
op step(s: S) -> S
  budget mem <= 0B, steps <= 8
{
  return s;
}
protocol P {
  state: S
  init: init
  bound: 4
  step: step
  invariant nonneg: state.x >= 0
}
"#;
    check_program(vec![parse_unit(ok_src).unwrap()])
        .expect("non-tautological protocol invariant must stay allowed");
}

#[test]
fn p1_4_c99_portable_unsigned_to_signed_helpers_compile() {
    let prog = parse_check(
        r#"unit c99port v1
op add32(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return a + b;
}
op sub32(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return a - b;
}
op mul32(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return a * b;
}
op neg32(a: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return -a;
}
op add64(a: i64, b: i64) -> i64
  budget mem <= 0B, steps <= 8
{
  return a + b;
}
op sub64(a: i64, b: i64) -> i64
  budget mem <= 0B, steps <= 8
{
  return a - b;
}
op neg64(a: i64) -> i64
  budget mem <= 0B, steps <= 8
{
  return -a;
}
op narrow(x: i64) -> i32
  budget mem <= 0B, steps <= 8
{
  return i32(x);
}
"#,
    );
    let header = emit_c_header(&prog);
    let native = emit_native_c(&prog, CCodeMode::Release);
    for needle in [
        "static inline int32_t cairn_u32_to_i32(uint32_t u)",
        "static inline int64_t cairn_u64_to_i64(uint64_t u)",
        "cairn_u32_to_i32((uint32_t)(a) + (uint32_t)(b))",
        "cairn_u64_to_i64((uint64_t)(a) + (uint64_t)(b))",
        "cairn_u32_to_i32(0U - (uint32_t)(a))",
        "cairn_u64_to_i64(0ULL - (uint64_t)(a))",
        "cairn_u32_to_i32((uint32_t)(uint64_t)(x))",
    ] {
        assert!(native.contains(needle), "missing `{needle}`:\n{native}");
    }
    assert!(
        !native.contains("((int32_t)((uint32_t)")
            && !native.contains("(int32_t)(uint32_t)")
            && !native.contains("((int64_t)((uint64_t)"),
        "out-of-range unsigned->signed casts must be routed through helpers:\n{native}"
    );

    let tmp = TempDir::new("c99_helpers");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write header");
    fs::write(tmp.path().join("native.c"), &native).expect("write native.c");
    let add32 = &prog.c_symbols["c99port.add32"];
    let sub32 = &prog.c_symbols["c99port.sub32"];
    let mul32 = &prog.c_symbols["c99port.mul32"];
    let neg32 = &prog.c_symbols["c99port.neg32"];
    let add64 = &prog.c_symbols["c99port.add64"];
    let sub64 = &prog.c_symbols["c99port.sub64"];
    let neg64 = &prog.c_symbols["c99port.neg64"];
    let narrow = &prog.c_symbols["c99port.narrow"];
    let main_c = format!(
        "#include <stdint.h>\n#include <stdio.h>\n#include \"cairn.h\"\nint main(void) {{\n  printf(\"%d,%d,%d,%d,%lld,%lld,%lld,%d,%d,%d\\n\",\n    (int){add32}(INT32_MAX, 1),\n    (int){sub32}(INT32_MIN, 1),\n    (int){mul32}(1073741824, 4),\n    (int){neg32}(INT32_MIN),\n    (long long){add64}(INT64_MAX, 1),\n    (long long){sub64}(INT64_MIN, 1),\n    (long long){neg64}(INT64_MIN),\n    (int){narrow}(-1LL),\n    (int){narrow}(2147483648LL),\n    (int){narrow}(4294967295LL));\n  return 0;\n}}\n"
    );
    let main_path = tmp.path().join("main.c");
    fs::write(&main_path, main_c).expect("write main.c");
    let bin = tmp.path().join("c99port");
    run_ok(
        Command::new(c_compiler())
            .args(["-std=c99", "-pedantic-errors", "-Wall", "-Werror", "-I"])
            .arg(tmp.path())
            .arg(tmp.path().join("native.c"))
            .arg(&main_path)
            .arg("-o")
            .arg(&bin),
        "cc compile portable C99 helpers",
    );
    let out = run_ok(&mut Command::new(&bin), "run portable C99 helpers");
    assert_eq!(
        out.trim(),
        "-2147483648,2147483647,0,-2147483648,-9223372036854775808,9223372036854775807,-9223372036854775808,-1,-2147483648,-1"
    );
}

#[test]
fn p2_2_trace_when_literals_enter_shared_collector_and_oracle_pool() {
    let prog = parse_check(
        r#"unit trace177 v1
op probe(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace when x >= 777 => forbid io
{
  return x;
}
"#,
    );
    let unit = &prog.units[0];
    let op = &unit.ops[0];
    let domains = op_param_domains(&prog, unit, op);
    let Domain::Representatives { values } = &domains[0].domain else {
        panic!("expected i32 representative domain");
    };
    for boundary in [776, 777, 778] {
        assert!(
            values.contains(&boundary),
            "trace `when` literal boundary {boundary} missing from domain: {values:?}"
        );
    }

    let tmp = TempDir::new("trace_literal_oracle");
    let out_dir = tmp.path().join("out");
    let build = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![],
            source_digests: vec![],
        },
        ExternPolicy::RequireReal,
        &EmitTargets::default(),
    )
    .expect("build pure op with trace when");
    let rust_src = emit_rust_module(&prog).expect("emit rust");
    let sources = EmittedSources {
        rust: Some(&rust_src),
        go: None,
        ts: None,
        py: None,
    };
    let report = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &sources,
    )
    .expect("diff oracle must see trace `when` literal boundaries");
    assert_eq!(report.ops_checked, 1);
    // 7 baseline pool values + {776, 777, 778} + 128 deterministic PRNG vectors.
    assert_eq!(report.vectors_per_backend, 10 + 128);
}

#[test]
fn p2_3_go_variant_component_injective() {
    assert_eq!(go_variant_name("foo.bar", "Tier", "L0"), "FooBarTierL0");
    assert_eq!(go_variant_name("gv", "E", "Ok"), "GvEOk");
    assert_eq!(go_variant_name("gv", "E", "Err"), "GvEErr");
    for (a, b) in [
        ("a_b", "AB"),
        ("a_b", "aB"),
        ("a_1", "A1"),
        ("_1", "A1"),
        ("low", "Low"),
    ] {
        assert_ne!(
            go_variant_name("gv", "E", a),
            go_variant_name("gv", "E", b),
            "Go variant components `{a}` and `{b}` must not collide"
        );
    }

    let prog = parse_check(
        r#"unit gv177 v1
type E = a_b | AB | a_1 | A1 | Ok

op pick(e: E) -> i32
  budget mem <= 0B, steps <= 32
{
  if e == E.a_b {
    return 1;
  }
  if e == E.AB {
    return 2;
  }
  if e == E.a_1 {
    return 3;
  }
  if e == E.A1 {
    return 4;
  }
  return 0;
}
"#,
    );
    let go = emit_go_module(&prog, "cairn177").expect("emit go");
    let names: Vec<String> = ["a_b", "AB", "a_1", "A1", "Ok"]
        .iter()
        .map(|v| go_variant_name_for(&prog, "gv177", "E", v))
        .collect();
    assert_eq!(
        names.iter().collect::<BTreeSet<_>>().len(),
        5,
        "Go enum constants must be unique: {names:?}"
    );
    for name in &names {
        assert!(go.contains(name), "missing `{name}` in Go module:\n{go}");
    }
}
