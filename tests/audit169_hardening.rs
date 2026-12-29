//! Regression suite for Audit 169 (Deep-16):
//! - P1-1: Rust prelude/keyword identifiers and non-snake-case names are lint-clean
//! - P1-2: C standard macro families and Solaris `sun` are escaped
//! - P1-3: Python module dunders are sanitized; py_ident shares reserved list
//! - P1-4: Go exports `unit _` types, reserves `init`, rejects package `main`
//! - P2-1: Go differential oracle aliases imports and prefixes harness locals
//! - P2-2: C99 fallback wraps i32 add/sub/neg via unsigned casts (no `-fwrapv`)
//! - P2-3: Negative integer literals enter the differential-oracle boundary pool
//! - P2-4: Protocol proof records bind `solver`/`logic` metadata
//! - P2-5: Built-in primitive/cast keywords are rejected as type/op names

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::diff_oracle::{EmittedSources, verify_emitted_parity_with_sources};
use cairn::go_emit::{
    emit_go_module, go_type_name, go_type_name_in_program, go_type_name_map,
    validate_go_package_name,
};
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::py_emit::{emit_py_module, py_op_name_map, py_type_name_map};
use cairn::rust_emit::{emit_rust_module, rust_type_name_map};
use cairn::smt::find_smt_solver;
use cairn::verify::{
    BuildOptions, CCodeMode, EmitTargets, ExternPolicy, emit_native_c,
    verify_and_build_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_audit169_{label}_{}_{id}",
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
fn p1_1_rust_prelude_reserved_and_casing_lint_clean() {
    let prog = parse_check(
        r#"unit _ v1
type my_type = {
  Some: i32,
  Ok: i32,
  Err: i32,
  None: i32,
  Option: i32,
  Result: i32,
  bool: i32
}
type _ = Low | High
type Raw = { _bad: i32, FooBar: i32, True: i32 }

op MyOp(Some: i32, None: i32, Ok: i32, Err: i32, bool: i32, _: i32, BlackBox: i32) -> i32
  budget mem <= 0B, steps <= 32
{
  let FooBar: i32 = Some + None + Ok + Err + bool;
  return FooBar;
}

op foo_bar(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return x + 1;
}

op build(Some: i32, None: i32, Ok: i32, Err: i32, bool: i32) -> my_type
  budget mem <= 0B, steps <= 8
{
  return my_type {
    Some: Some,
    Ok: Ok,
    Err: Err,
    None: None,
    Option: 1,
    Result: 2,
    bool: bool
  };
}

op raw(v: Raw) -> i32
  budget mem <= 0B, steps <= 8
{
  return v._bad + v.FooBar + v.True;
}
"#,
    );
    let map = rust_type_name_map(&prog);
    for name in ["my_type", "_"] {
        let got = &map[&("_".to_string(), name.to_string())];
        assert_ne!(got, name, "type name `{name}` must be normalized: {got}");
        assert!(
            got.starts_with(|c: char| c.is_ascii_uppercase())
                && got.chars().all(|c| c.is_ascii_alphanumeric()),
            "type name `{name}` must normalize to UpperCamel: {got}"
        );
    }
    let rs = emit_rust_module(&prog).expect("emit rust");
    assert!(
        rs.contains("cairn_v_") && rs.contains("cairn_r_bool"),
        "prelude/case identifiers must be escaped:\n{rs}"
    );
    assert!(
        !rs.contains("Some: i32"),
        "prelude `Some` must be escaped:\n{rs}"
    );
    assert!(
        !rs.contains("pub struct my_type") && !rs.contains("pub enum _"),
        "type names must be normalized:\n{rs}"
    );
    let tmp = TempDir::new("rust_prelude_case");
    compile_rust_lib_strict(tmp.path(), &rs, "rust_prelude_case");
}

#[test]
fn p1_2_c_std_macro_families_escape_and_compile() {
    let fields = [
        "INT_LEAST32_MAX",
        "INT_FAST16_MIN",
        "UINT_LEAST8_MAX",
        "UINT_FAST64_MAX",
        "WCHAR_MAX",
        "WINT_MIN",
        "SIG_ATOMIC_MIN",
        "CHAR_MIN",
        "CHAR_MAX",
        "EDOM",
        "ERANGE",
        "EILSEQ",
        "sun",
    ];
    let field_list = fields
        .iter()
        .map(|f| format!("{f}: i32"))
        .collect::<Vec<_>>()
        .join(", ");
    let inits = fields
        .iter()
        .map(|f| format!("{f}: x"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "unit cmac169 v1\ntype S = {{ {field_list} }}\n\nop mk(x: i32) -> S\n  budget mem <= 0B, steps <= 8\n{{\n  return S {{ {inits} }};\n}}\n"
    );
    let prog = parse_check(&src);
    let header = emit_c_header(&prog);
    for field in fields {
        let escaped = format!("cairn_m_{field}");
        assert!(
            header.contains(&escaped),
            "expected escaped C macro field `{escaped}`:\n{header}"
        );
    }
    let tmp = TempDir::new("c_macro_families");
    fs::write(tmp.path().join("cairn.h"), &header).expect("write cairn.h");
    let ty = prog.c_symbol_table().type_name("cmac169", "S");
    let main_c = format!(
        "#include <stdint.h>\n#include \"cairn.h\"\nint main(void) {{\n  {ty} s = {{0}};\n  (void)s;\n  return 0;\n}}\n"
    );
    fs::write(tmp.path().join("main.c"), main_c).expect("write main.c");
    let cc = find_tool("cc")
        .or_else(|| find_tool("gcc"))
        .or_else(|| find_tool("clang"))
        .expect("C compiler required");
    run_ok(
        Command::new(cc)
            .args(["-std=c99", "-Wall", "-Werror", "-I"])
            .arg(tmp.path())
            .arg("-c")
            .arg(tmp.path().join("main.c"))
            .arg("-o")
            .arg(tmp.path().join("main.o")),
        "cc compile C macro family header",
    );
}

#[test]
fn p1_3_python_module_dunders_and_reserved_builtins() {
    let prog = parse_check(
        r#"unit _ v1
type __debug__ = Low | High
type __name__ = {
  object: i32,
  print: i32,
  super: i32,
  Exception: i32,
  tuple: i32,
  float: i32
}

op __all__() -> __debug__
  budget mem <= 0B, steps <= 8
{
  return __debug__.Low;
}

op make(x: i32) -> __name__
  budget mem <= 0B, steps <= 8
{
  return __name__ {
    object: x,
    print: x + 1,
    super: x + 2,
    Exception: x + 3,
    tuple: x + 4,
    float: x + 5
  };
}

op get(s: __name__) -> i32
  budget mem <= 0B, steps <= 16
{
  return s.object + s.print + s.super + s.Exception + s.tuple + s.float;
}
"#,
    );
    let tmap = py_type_name_map(&prog);
    for name in ["__debug__", "__name__"] {
        let got = &tmap[&("_".to_string(), name.to_string())];
        assert!(
            got.starts_with("cairn_d_") && got != name,
            "dunder type `{name}` must be sanitized: {got}"
        );
    }
    let omap = py_op_name_map(&prog);
    let all_name = &omap[&("_".to_string(), "__all__".to_string())];
    assert!(
        all_name.starts_with("cairn_d_"),
        "dunder op must be sanitized: {all_name}"
    );
    let make_name = omap[&("_".to_string(), "make".to_string())].clone();
    let get_name = omap[&("_".to_string(), "get".to_string())].clone();
    let py = emit_py_module(&prog).expect("emit py");
    for escaped in [
        "cairn_object",
        "cairn_print",
        "cairn_super",
        "cairn_Exception",
        "cairn_tuple",
        "cairn_float",
    ] {
        assert!(
            py.contains(escaped),
            "expected escaped Python builtin `{escaped}`:\n{py}"
        );
    }
    assert!(
        !py.contains("\nclass __debug__") && !py.contains("\nclass __name__"),
        "module dunder class leaked:\n{py}"
    );
    let python = find_tool("python3").expect("python3 required");
    let dir = TempDir::new("py_dunder_module");
    fs::write(dir.path().join("cairn_verified.py"), &py).expect("write py");
    let script = format!(
        "import sys\nsys.path.insert(0, {dir:?})\nimport cairn_verified as m\nassert int(getattr(m, {all_name:?})()) == 0\ns = getattr(m, {make_name:?})(1)\nassert getattr(m, {get_name:?})(s) == 21\n",
        dir = dir.path().to_str().expect("utf8"),
    );
    run_ok(
        Command::new(python).arg("-I").arg("-c").arg(script),
        "python3 module dunder import/run",
    );
}

#[test]
fn p1_4_go_exports_underscore_unit_types_and_guards_package_names() {
    assert!(
        validate_go_package_name("main").is_err(),
        "Go package `main` must be rejected"
    );
    let prog = parse_check(
        r#"unit _ v1
type init = A | B
type _cairnOracle_buf = { x: i32 }
type b2i = Low | High
type choice = { v: i32 }

op mk_choice(v: i32) -> choice
  budget mem <= 0B, steps <= 8
{
  return choice { v: v };
}

op pick() -> b2i
  budget mem <= 0B, steps <= 8
{
  return b2i.Low;
}
"#,
    );
    assert_eq!(go_type_name("_", "b2i"), "B2i");
    assert_eq!(go_type_name("_", "choice"), "Choice");
    let map = go_type_name_map(&prog);
    for (key, got) in &map {
        assert!(
            !got.starts_with("_cairnOracle_")
                && got != "init"
                && got != "main"
                && got.starts_with(|c: char| c.is_ascii_uppercase()),
            "Go type name for {key:?} must be exported and sanitized: {got}"
        );
    }
    assert_eq!(map[&("_".to_string(), "b2i".to_string())], "B2i");
    assert_eq!(map[&("_".to_string(), "choice".to_string())], "Choice");
    assert_eq!(
        go_type_name_in_program(&prog, "_", "_cairnOracle_buf"),
        "CairnOracleBuf"
    );
    let go = emit_go_module(&prog, "cairn169").expect("emit go");
    for needle in [
        "type B2i int32",
        "B2iLow",
        "func B2iFromI32(",
        "type Choice struct",
        "func MkChoice(",
        "type CairnOracleBuf struct",
    ] {
        assert!(go.contains(needle), "missing `{needle}` in Go:\n{go}");
    }
    if let Some(go_bin) = find_tool("go") {
        let dir = TempDir::new("go_underscore_unit");
        fs::write(dir.path().join("go.mod"), "module cairn169\n\ngo 1.22\n").expect("write go.mod");
        fs::write(dir.path().join("cairn_verified.go"), &go).expect("write go");
        run_ok(
            Command::new(go_bin)
                .current_dir(dir.path())
                .env("CGO_ENABLED", "0")
                .env("GOCACHE", dir.path().join("gocache"))
                .env("GOMODCACHE", dir.path().join("gomodcache"))
                .args(["build", "./..."]),
            "go build exported unit _ module",
        );
    }
}

#[test]
fn p2_1_go_oracle_aliases_imports_and_prefixes_harness_locals() {
    if find_tool("go").is_none() {
        return;
    }
    let prog = parse_check(
        r#"unit _ v1
type fmt = { buf: i32 }
type os = { v: i32 }
type bytes = afmt | aos

op mk_fmt(buf: i32) -> fmt
  budget mem <= 0B, steps <= 8
{
  return fmt { buf: buf };
}

op read_fmt(f: fmt) -> i32
  budget mem <= 0B, steps <= 8
{
  return f.buf;
}

op mk_os(v: i32) -> os
  budget mem <= 0B, steps <= 8
{
  return os { v: v };
}

op classify(b: bytes) -> i32
  budget mem <= 0B, steps <= 8
{
  match b {
    afmt => { return 1; }
    aos => { return 2; }
  }
}

op bump(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return x + 1;
}
"#,
    );
    let tmp = TempDir::new("go_oracle_alias");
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
    .expect("base build");
    let go_src = emit_go_module(&prog, "cairn").expect("emit go");
    let sources = EmittedSources {
        rust: None,
        go: Some(("cairn", &go_src)),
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
    .expect("Go oracle must tolerate user types named fmt/bytes/os and field buf");
    assert_eq!(report.ops_checked, 5);
    assert!(report.checked_go);
}

#[test]
fn p2_2_c99_i32_wrapping_without_fwrapv() {
    let prog = parse_check(
        r#"unit cwrap169 v1
op add(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return a + b;
}

op sub(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return a - b;
}

op neg(a: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return -a;
}
"#,
    );
    let header = emit_c_header(&prog);
    let native = emit_native_c(&prog, CCodeMode::Release);
    assert!(
        native.contains("cairn_u32_to_i32((uint32_t)(a) + (uint32_t)(b))")
            && native.contains("cairn_u32_to_i32(0U - (uint32_t)(a))")
            && native.contains("static inline int32_t cairn_u32_to_i32(uint32_t u)"),
        "C99 fallback must wrap i32 add/sub/neg via range-safe helpers:\n{native}"
    );
    let add_sym = &prog.c_symbols["cwrap169.add"];
    let sub_sym = &prog.c_symbols["cwrap169.sub"];
    let neg_sym = &prog.c_symbols["cwrap169.neg"];
    let dir = TempDir::new("c99_wrap");
    fs::write(dir.path().join("cairn.h"), &header).expect("write header");
    fs::write(dir.path().join("native.c"), &native).expect("write native.c");
    let main_c = format!(
        "#include <stdint.h>\n#include <stdio.h>\n#include \"cairn.h\"\nint main(void) {{\n  printf(\"%d,%d,%d\\n\", (int){add_sym}(INT32_MAX, 1), (int){sub_sym}(INT32_MIN, 1), (int){neg_sym}(INT32_MIN));\n  return 0;\n}}\n"
    );
    let main_path = dir.path().join("main.c");
    fs::write(&main_path, main_c).expect("write main.c");
    let cc = find_tool("cc")
        .or_else(|| find_tool("gcc"))
        .or_else(|| find_tool("clang"))
        .expect("C compiler required");
    let bin = dir.path().join("cwrap");
    run_ok(
        Command::new(cc)
            .args(["-std=c99", "-O2", "-Wall", "-Werror", "-I"])
            .arg(dir.path())
            .arg(dir.path().join("native.c"))
            .arg(&main_path)
            .arg("-o")
            .arg(&bin),
        "cc compile C99 wrapping without -fwrapv",
    );
    let out = run_ok(&mut Command::new(&bin), "run C99 wrapping");
    assert_eq!(out.trim(), "-2147483648,2147483647,-2147483648");
}

#[test]
fn p2_3_negative_literals_enter_differential_oracle_pool() {
    let prog = parse_check(
        r#"unit _ v1
op neg_pool(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  let y: i32 = -2147483647;
  return x + y;
}
"#,
    );
    let tmp = TempDir::new("neg_pool");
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
    .expect("base build");
    let py_src = emit_py_module(&prog).expect("emit py");
    let sources = EmittedSources {
        rust: None,
        go: None,
        ts: None,
        py: Some(&py_src),
    };
    let report = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &sources,
    )
    .expect("Python parity with negative literal pool");
    assert!(report.checked_py);
    // Base pool (7) + `-2147483647 + 1` neighbour (-2147483646) = 8 boundary
    // values, plus 128 deterministic PRNG vectors.
    assert_eq!(
        report.vectors_per_backend, 136,
        "negative literal neighbour must enter the oracle boundary pool"
    );
}

#[test]
fn p2_4_proof_rejects_tampered_protocol_solver_and_logic() {
    if find_smt_solver().is_none() {
        return;
    }
    let src = r#"unit demo.audit169 v1
type Flags = { armed: bool, error: bool, ready: bool }
op start() -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { armed: false, error: false, ready: true };
}
op advance(s: Flags) -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { error: s.armed, ..s };
}
protocol Partial {
  state: Flags
  init: start
  bound: 4
  step: advance
  invariant stable: state.ready
  invariant safe: !state.error
}
"#;
    let dir = TempDir::new("proof_proto_meta");
    fs::write(dir.path().join("proto.ca"), src).expect("write proto.ca");
    run_ok(
        Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .current_dir(dir.path())
            .args(["build", "proto.ca", "--out", ".", "--json"]),
        "cairnc build protocol proof",
    );
    let proof_path = dir.path().join("cairn.proof.json");
    let proof = fs::read_to_string(&proof_path).expect("read proof");
    let verify_text = |text: &str| -> (i32, String) {
        fs::write(&proof_path, text).expect("write tampered proof");
        let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .current_dir(dir.path())
            .env_remove("CAIRN_DISABLE_SMT")
            .args([
                "proof",
                "verify",
                "cairn.proof.json",
                "--out",
                ".",
                "--json",
            ])
            .output()
            .expect("spawn proof verify");
        (
            out.status.code().unwrap_or(-1),
            format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        )
    };
    let (ok_code, ok_out) = verify_text(&proof);
    assert_eq!(ok_code, 0, "valid proof must verify: {ok_out}");

    let (solver_from, solver_to) = if proof.contains("\"solver\":\"z3\"") {
        ("\"solver\":\"z3\"", "\"solver\":\"bitwuzla\"")
    } else {
        ("\"solver\":\"bitwuzla\"", "\"solver\":\"z3\"")
    };
    let tampered_solver = proof.replacen(solver_from, solver_to, 1);
    assert_ne!(tampered_solver, proof, "proof must record solver metadata");
    let (code, out) = verify_text(&tampered_solver);
    assert_eq!(code, 5, "tampered solver must fail proof verify: {out}");
    assert!(
        out.contains("protocol proof records do not match"),
        "expected protocol semantics mismatch for solver, got: {out}"
    );

    let logic_pair = ["QF_LIA", "QF_NIA", "QF_BV"]
        .into_iter()
        .find_map(|from| {
            let needle = format!("\"logic\":\"{from}\"");
            proof.contains(&needle).then(|| {
                let to = if from == "QF_LIA" { "QF_BV" } else { "QF_LIA" };
                (needle, format!("\"logic\":\"{to}\""))
            })
        })
        .expect("proof must record an SMT logic");
    let tampered_logic = proof.replacen(&logic_pair.0, &logic_pair.1, 1);
    assert_ne!(tampered_logic, proof);
    let (code, out) = verify_text(&tampered_logic);
    assert_eq!(code, 5, "tampered logic must fail proof verify: {out}");
    assert!(
        out.contains("protocol proof records do not match"),
        "expected protocol semantics mismatch for logic, got: {out}"
    );
}

#[test]
fn p2_5_check_rejects_builtin_primitive_and_cast_decl_names() {
    for name in ["i32", "i64", "bool", "true", "false"] {
        let type_src = format!(
            "unit badtype169 v1\ntype {name} = A | B\nop f() -> i32\n  budget mem <= 0B, steps <= 8\n{{\n  return 0;\n}}\n"
        );
        let unit = parse_unit(&type_src).unwrap_or_else(|e| panic!("parse type {name}: {e}"));
        let err = check_program(vec![unit]).expect_err("builtin type name must be rejected");
        assert!(
            err.contains(name) && err.contains("type") && err.contains("built-in"),
            "unexpected type-name diagnostic for `{name}`: {err}"
        );

        let op_src = format!(
            "unit badop169 v1\nop {name}() -> i32\n  budget mem <= 0B, steps <= 8\n{{\n  return 0;\n}}\n"
        );
        let unit = parse_unit(&op_src).unwrap_or_else(|e| panic!("parse op {name}: {e}"));
        let err = check_program(vec![unit]).expect_err("builtin op name must be rejected");
        assert!(
            err.contains(name) && err.contains("op") && err.contains("built-in"),
            "unexpected op-name diagnostic for `{name}`: {err}"
        );
    }
}
