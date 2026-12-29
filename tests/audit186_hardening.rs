//! Regression suite for Audit 186:
//! - P1-1: C99 wrapping helpers `cairn_u32_to_i32` / `cairn_u64_to_i64` are
//!   reserved against nominal type names
//! - P1-2: `c_ident` escapes complete C++ keyword/alternative-token, C macro,
//!   and standard/POSIX typedef tables so C and C++ consumers compile `cairn.h`
//! - P1-3: `extern "c"` symbols reject fixed-include libc functions, verifier
//!   driver statics/helpers, and CRT `_start` while keeping `_ext_ok` valid
//! - P1-4: Python and TypeScript emitters normalize `Bool` and recursive
//!   product/struct params (including `__proto__` own-property handling)
//! - P1-5: C99 fallback lowers exhaustive wildcard-free matches with a total
//!   `default:` on the final arm (no out-of-range UB)
//! - P2-1: SMT protocol verification rejects semantically tautological
//!   invariants via a fresh unconstrained-state probe

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program, validate_extern_c_symbol};
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::py_emit::{emit_py_module, py_op_name_in_program, py_type_name_map};
use cairn::smt::{find_smt_solver, verify_program_smt};
use cairn::ts_emit::{emit_ts_module, ts_op_name_in_program};
use cairn::verify::{CCodeMode, emit_native_c};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_audit186_{label}_{}_{id}",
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

#[test]
fn p1_1_c99_unsigned_helpers_are_reserved_against_type_names() {
    let prog = check_program(vec![
        parse_unit(
            r#"unit u32 v1
type to_i32 = { x: i32 }
op mk32(x: i32) -> to_i32
  budget mem <= 0B, steps <= 8
{
  return to_i32 { x: x };
}
"#,
        )
        .expect("parse u32"),
        parse_unit(
            r#"unit u64 v1
type to_i64 = { x: i32 }
op mk64(x: i32) -> to_i64
  budget mem <= 0B, steps <= 8
{
  return to_i64 { x: x };
}
"#,
        )
        .expect("parse u64"),
    ])
    .expect("check");
    let table = prog.c_symbol_table();
    let t32 = table.type_name("u32", "to_i32");
    let t64 = table.type_name("u64", "to_i64");
    assert_ne!(t32, "cairn_u32_to_i32");
    assert_ne!(t64, "cairn_u64_to_i64");
    let header = emit_c_header(&prog);
    let native = emit_native_c(&prog, CCodeMode::Release);
    assert!(
        header.contains(&format!("typedef struct {t32} {{")),
        "{header}"
    );
    assert!(
        header.contains(&format!("typedef struct {t64} {{")),
        "{header}"
    );
    assert!(native.contains("static inline int32_t cairn_u32_to_i32(uint32_t u)"));
    assert!(native.contains("static inline int64_t cairn_u64_to_i64(uint64_t u)"));

    let tmp = TempDir::new("helpers_reserved");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write header");
    fs::write(tmp.path().join("native.c"), &native).expect("write native.c");
    run_ok(
        Command::new(c_compiler())
            .args(["-std=c99", "-pedantic-errors", "-Wall", "-Werror", "-I"])
            .arg(tmp.path())
            .arg("-c")
            .arg(tmp.path().join("native.c"))
            .arg("-o")
            .arg(tmp.path().join("native.o")),
        "cc compile C99 helpers with colliding nominal type bases",
    );
}

#[test]
fn p1_2_c_cpp_keywords_macros_and_typedefs_escape_and_compile() {
    let cpp_keywords = [
        "and",
        "or",
        "not",
        "xor",
        "bitand",
        "bitor",
        "compl",
        "and_eq",
        "or_eq",
        "xor_eq",
        "not_eq",
        "static_cast",
        "dynamic_cast",
        "const_cast",
        "reinterpret_cast",
        "typeid",
        "export",
        "char8_t",
        "co_await",
        "co_return",
        "co_yield",
        "concept",
        "consteval",
        "constinit",
        "requires",
    ];
    let macros = [
        "SIGABRT",
        "SIGALRM",
        "SIGRTMIN",
        "M_PI",
        "M_E",
        "FE_DIVBYZERO",
        "FE_OVERFLOW",
        "assert",
        "offsetof",
        "va_start",
        "va_arg",
        "va_end",
        "va_copy",
        "isnan",
        "isfinite",
        "isinf",
        "isnormal",
        "signbit",
        "fpclassify",
        "isgreater",
        "isless",
        "isunordered",
        "isgreaterequal",
        "islessequal",
        "islessgreater",
    ];
    let typedefs = [
        "FILE",
        "fpos_t",
        "div_t",
        "ldiv_t",
        "lldiv_t",
        "va_list",
        "int8_t",
        "int16_t",
        "uint8_t",
        "uint16_t",
        "int_least8_t",
        "int_least32_t",
        "uint_least64_t",
        "int_fast8_t",
        "int_fast32_t",
        "uint_fast64_t",
        "intmax_t",
        "uintmax_t",
        "time_t",
        "clock_t",
        "wint_t",
        "mbstate_t",
        "sig_atomic_t",
        "max_align_t",
        "pid_t",
        "off_t",
        "mode_t",
        "uid_t",
        "gid_t",
        "sigset_t",
        "pthread_mutex_t",
    ];
    let all: Vec<&str> = cpp_keywords
        .iter()
        .chain(macros.iter())
        .chain(typedefs.iter())
        .copied()
        .collect();
    let fields: Vec<String> = all.iter().map(|f| format!("{f}: i32")).collect();
    let inits: Vec<String> = all.iter().map(|f| format!("{f}: x")).collect();
    let src = format!(
        "unit cmac186 v1\ntype S = {{ {} }}\n\nop mk(x: i32) -> S\n  budget mem <= 16384B, steps <= 1024\n{{\n  return S {{ {} }};\n}}\n",
        fields.join(", "),
        inits.join(", ")
    );
    let prog = parse_check(&src);
    let header = emit_c_header(&prog);
    for kw in cpp_keywords {
        let escaped = format!("cairn_k_{kw}");
        assert!(
            header.contains(&format!("int32_t {escaped};")),
            "expected C++ keyword escape `{escaped}`:\n{header}"
        );
    }
    for m in macros {
        let escaped = format!("cairn_m_{m}");
        assert!(
            header.contains(&format!("int32_t {escaped};")),
            "expected C macro escape `{escaped}`:\n{header}"
        );
    }
    for t in typedefs {
        let escaped = format!("cairn_t_{t}");
        assert!(
            header.contains(&format!("int32_t {escaped};")),
            "expected C typedef escape `{escaped}`:\n{header}"
        );
    }

    let tmp = TempDir::new("c_cpp_escapes");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write cairn.h");
    let ty = prog.c_symbol_table().type_name("cmac186", "S");
    let main_c = format!(
        "#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\n#include <stddef.h>\n#include <stdarg.h>\n#include <math.h>\n#include <signal.h>\n#include <fenv.h>\n#include <time.h>\n#include <wchar.h>\n#include \"cairn.h\"\nint main(void) {{\n  {ty} s = {{0}};\n  s.cairn_k_and = 1;\n  s.cairn_k_requires = 2;\n  s.cairn_m_M_PI = 3;\n  s.cairn_m_isnan = 4;\n  s.cairn_t_FILE = 5;\n  s.cairn_t_pthread_mutex_t = 6;\n  return (s.cairn_k_and + s.cairn_k_requires + s.cairn_m_M_PI + s.cairn_m_isnan + s.cairn_t_FILE + s.cairn_t_pthread_mutex_t) == 21 ? 0 : 1;\n}}\n"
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
        "cc compile C99 macro/C++ keyword header",
    );
    run_ok(&mut Command::new(&c_bin), "run C99 escaped header consumer");

    if let Some(cxx) = cxx_compiler() {
        let main_cpp = format!(
            "#include <cstdint>\n#include \"cairn.h\"\nint main() {{\n  {ty} s{{}};\n  s.cairn_k_and = 1;\n  s.cairn_k_static_cast = 2;\n  s.cairn_m_SIGABRT = 3;\n  s.cairn_m_assert = 4;\n  s.cairn_t_FILE = 5;\n  s.cairn_t_va_list = 6;\n  return (s.cairn_k_and + s.cairn_k_static_cast + s.cairn_m_SIGABRT + s.cairn_m_assert + s.cairn_t_FILE + s.cairn_t_va_list) == 21 ? 0 : 1;\n}}\n"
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
            "c++ compile escaped header",
        );
        run_ok(
            &mut Command::new(&cpp_bin),
            "run C++ escaped header consumer",
        );
    }
}

#[test]
fn p1_3_extern_c_rejects_libc_driver_statics_and_start() {
    let bad = [
        "rand",
        "srand",
        "qsort",
        "bsearch",
        "fopen",
        "fclose",
        "fread",
        "fwrite",
        "fseek",
        "ftell",
        "fflush",
        "fgets",
        "fputs",
        "fprintf",
        "sprintf",
        "snprintf",
        "vprintf",
        "vfprintf",
        "vsprintf",
        "vsnprintf",
        "sscanf",
        "fscanf",
        "scanf",
        "puts",
        "putchar",
        "getchar",
        "remove",
        "rename",
        "tmpfile",
        "perror",
        "atoi",
        "atol",
        "atoll",
        "atof",
        "strtol",
        "strtoll",
        "strtoul",
        "strtoull",
        "strtod",
        "strtof",
        "labs",
        "llabs",
        "div",
        "ldiv",
        "lldiv",
        "system",
        "getenv",
        "atexit",
        "quick_exit",
        "_Exit",
        "TRACE_NAMES",
        "TRACE_IS_IO",
        "g_steps",
        "g_mem",
        "g_trace",
        "g_trace_len",
        "g_trace_overflow",
        "g_extern_failed",
        "g_extern_fail_sym",
        "g_extern_fail_rule",
        "g_rule_saved_steps",
        "g_rule_saved_trace_len",
        "g_rule_saved_trace_overflow",
        "trace_first_idx",
        "trace_first_io_idx",
        "trace_count",
        "print_trace",
        "_start",
    ];
    for sym in bad {
        assert!(
            validate_extern_c_symbol(sym).is_err(),
            "`{sym}` must be rejected as an extern C symbol"
        );
    }
    for ok in ["_ext_ok", "ext_ok_186", "custom_ext_sym", "_ext_ok2"] {
        assert!(
            validate_extern_c_symbol(ok).is_ok(),
            "`{ok}` must remain a valid extern C symbol"
        );
    }
    for bad_sym in ["rand", "g_steps", "_start"] {
        let src = format!(
            "unit ext186 v1\nop extern \"c\" f as \"{bad_sym}\"(x: i32) -> i32\n  budget mem <= 0B, steps <= 8\n  rule when true => out == x\n"
        );
        let err = check_program(vec![parse_unit(&src).unwrap()])
            .expect_err("reserved extern C symbol must fail check");
        assert!(
            err.contains(bad_sym),
            "unexpected diagnostic for `{bad_sym}`: {err}"
        );
    }
}

#[test]
fn p1_4_python_and_ts_normalize_bool_and_product_struct_params() {
    let prog = parse_check(
        r#"unit norm186 v1
type Outer = { a: i32, y: i64, flag: bool, b: bool }
type Proto = { __proto__: i32, ok: bool }

op echo_bool(b: bool) -> bool
  budget mem <= 0B, steps <= 8
{
  return b;
}

op echo_struct(o: Outer) -> Outer
  budget mem <= 0B, steps <= 8
{
  return o;
}

op echo_proto(p: Proto) -> Proto
  budget mem <= 0B, steps <= 8
{
  return p;
}
"#,
    );

    let py = emit_py_module(&prog).expect("emit py");
    assert!(py.contains("= bool("), "python bool norm missing:\n{py}");
    let pymap = py_type_name_map(&prog);
    let py_outer = &pymap[&("norm186".to_string(), "Outer".to_string())];
    let py_proto = &pymap[&("norm186".to_string(), "Proto".to_string())];
    let py_echo_bool = py_op_name_in_program(&prog, "norm186", "echo_bool");
    let py_echo_struct = py_op_name_in_program(&prog, "norm186", "echo_struct");
    let py_echo_proto = py_op_name_in_program(&prog, "norm186", "echo_proto");
    let tmp = TempDir::new("py_norm");
    fs::write(tmp.path().join("cairn_verified.py"), &py).expect("write py");
    let py_dir = format!("{:?}", tmp.path().to_string_lossy());
    fs::write(
        tmp.path().join("main.py"),
        format!(
            "import os, sys\nsys.path.insert(0, {py_dir})\nimport cairn_verified as m\nassert m.{}(5) is True\nassert m.{}(0) is False\no = m.{}(a=4294967297, y=18446744073709551616, flag=7, b=0)\nr = m.{}(o)\nassert r.a == 1, r.a\nassert r.y == 0, r.y\nassert r.flag is True, r.flag\nassert r.b is False, r.b\np = m.{}(**{{\"cairn___proto__\": 4294967297, \"ok\": 5}})\nrp = m.{}(p)\nassert getattr(rp, \"cairn___proto__\") == 1\nassert rp.ok is True\n",
            py_echo_bool,
            py_echo_bool,
            py_outer,
            py_echo_struct,
            py_proto,
            py_echo_proto,
        ),
    )
    .expect("write py main");
    if let Some(python) = find_tool("python3") {
        run_ok(
            Command::new(python).args(["-I", tmp.path().join("main.py").to_str().unwrap()]),
            "python3 entry normalization module",
        );
    }

    let ts = emit_ts_module(&prog).expect("emit ts");
    assert!(ts.contains("Boolean("), "ts bool norm missing:\n{ts}");
    assert!(
        ts.contains("[\"__proto__\"]"),
        "ts __proto__ computed key missing:\n{ts}"
    );
    let ts_echo_bool = ts_op_name_in_program(&prog, "norm186", "echo_bool");
    let ts_echo_struct = ts_op_name_in_program(&prog, "norm186", "echo_struct");
    let ts_echo_proto = ts_op_name_in_program(&prog, "norm186", "echo_proto");
    let ts_tmp = TempDir::new("ts_norm");
    fs::write(ts_tmp.path().join("cairn_verified.ts"), &ts).expect("write ts");
    fs::write(
        ts_tmp.path().join("main.ts"),
        format!(
            "import * as m from \"./cairn_verified.ts\";\nconst b1 = m.{}(5);\nif (b1 !== true) throw new Error(\"bool true \" + b1);\nconst b0 = m.{}(0);\nif (b0 !== false) throw new Error(\"bool false \" + b0);\nconst o: any = {{ a: 4294967297, y: (1n << 64n), flag: 7, b: 0 }};\nconst r = m.{}(o);\nif (r.a !== 1 || r.y !== 0n || r.flag !== true || r.b !== false) {{\n  throw new Error(\"norm mismatch \" + JSON.stringify(r, (_, v) => typeof v === \"bigint\" ? v.toString() : v));\n}}\nconst p: any = {{ [\"__proto__\"]: 4294967297, ok: 9 }};\nconst rp = m.{}(p);\nif (Object.getOwnPropertyDescriptor(rp, \"__proto__\")?.value !== 1 || rp.ok !== true) {{\n  throw new Error(\"proto norm mismatch\");\n}}\nconsole.log(\"ok\");\n",
            ts_echo_bool, ts_echo_bool, ts_echo_struct, ts_echo_proto,
        ),
    )
    .expect("write ts main");
    if let Some(node) = find_tool("node") {
        let out = run_ok(
            Command::new(node).current_dir(ts_tmp.path()).arg("main.ts"),
            "node entry normalization module",
        );
        assert_eq!(out.trim(), "ok");
    }
}

#[test]
fn p1_5_c99_exhaustive_match_emits_total_default() {
    let prog = parse_check(
        r#"unit match186 v1
type E = A | B | C

op pick(e: E) -> i32
  budget mem <= 0B, steps <= 8
{
  match e {
    A => { return 1; }
    B => { return 2; }
    C => { return 3; }
  }
}
"#,
    );
    let header = emit_c_header(&prog);
    let native = emit_native_c(&prog, CCodeMode::Release);
    assert!(
        native.contains("default: {"),
        "C99 match must emit a total default arm:\n{native}"
    );
    let tmp = TempDir::new("c99_match_total");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write header");
    fs::write(tmp.path().join("native.c"), &native).expect("write native.c");
    let sym = prog.c_symbol_table().op_symbol("match186", "pick");
    let ty = prog.c_symbol_table().type_name("match186", "E");
    let main_c = format!(
        "#include <stdint.h>\n#include \"cairn.h\"\nint main(void) {{\n  if ({sym}(({ty})0) != 1) return 1;\n  if ({sym}(({ty})1) != 2) return 2;\n  if ({sym}(({ty})2) != 3) return 3;\n  if ({sym}(({ty})99) != 3) return 4;\n  return 0;\n}}\n"
    );
    let main_path = tmp.path().join("main.c");
    fs::write(&main_path, main_c).expect("write main.c");
    let bin = tmp.path().join("match_total");
    run_ok(
        Command::new(c_compiler())
            .args([
                "-std=c99",
                "-pedantic-errors",
                "-Wall",
                "-Werror",
                "-O2",
                "-I",
            ])
            .arg(tmp.path())
            .arg(tmp.path().join("native.c"))
            .arg(&main_path)
            .arg("-o")
            .arg(&bin),
        "cc compile exhaustive C99 match warning-free",
    );
    run_ok(
        &mut Command::new(&bin),
        "run out-of-range enum discriminant",
    );
}

#[test]
fn p2_1_smt_protocol_rejects_semantic_tautological_invariants() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    for inv_expr in [
        "state.x - state.x == 0",
        "state.x == state.x + 0",
        "state.x % 1 == 0",
    ] {
        let src = format!(
            r#"unit prototaut186 v1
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
        let prog = check_program(vec![parse_unit(&src).unwrap()])
            .expect("semantic tautology must pass the syntactic checker");
        let err = verify_program_smt(&prog, &solver)
            .expect_err("semantically tautological protocol invariant must fail SMT");
        assert!(
            err.contains("TAUTOLOGICAL INVARIANT:"),
            "missing tautology diagnostic for `{inv_expr}`: {err}"
        );
        assert!(
            err.contains("tautological") && err.contains("invariant"),
            "unexpected diagnostic for `{inv_expr}`: {err}"
        );
    }
    let ok_src = r#"unit protook186 v1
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
    let ok_prog = check_program(vec![parse_unit(ok_src).unwrap()]).expect("check ok protocol");
    verify_program_smt(&ok_prog, &solver)
        .expect("non-tautological protocol invariant must stay allowed");
}
