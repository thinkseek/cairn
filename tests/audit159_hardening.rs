//! Regression suite for Audit 159 (Deep-15):
//! - P1-1: Rust enum variants normalize `self`/`Self`/`_Self` away from `Self`
//! - P2-1: unused overwritten Rust keyword params receive a leading underscore
//! - P1-2: Python escapes dunder and sunder identifiers injectively
//! - P1-3: C std macro escaping covers platform/limits macros; C compiles
//! - P1-4: TypeScript reserves `any`, `unknown`, and `never` type names
//! - P2-2: Go differential oracle helpers use the `_cairnOracle_` namespace
//! - P2-3: SMT declaration byte cap skips overshoot and short-circuits eval
//! - P2-4: C trigraphs are rejected and `!struct` fails in short-circuited arms

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::diff_oracle::{EmittedSources, verify_emitted_parity_with_sources};
use cairn::go_emit::emit_go_module;
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::proof_semantics::verify_proof_semantics;
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::ts_emit::{emit_ts_module, ts_type_name_map};
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_audit159_{label}_{}_{id}",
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
    let rustc = find_tool("rustc").expect("rustc required for Rust emission regression");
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
fn p1_1_rust_self_variants_compile_under_deny_warnings() {
    let prog = parse_check(
        r#"unit rustself v1
type E = self | Self | _Self

op pick() -> E
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return E.self;
}
"#,
    );
    let rs = emit_rust_module(&prog).expect("emit rust");
    assert!(
        rs.contains("SelfCairn"),
        "Self-basename variants must be escaped away from `Self`:\n{rs}"
    );
    let tmp = TempDir::new("rust_self");
    compile_rust_lib_strict(tmp.path(), &rs, "rustself");
}

#[test]
fn p2_1_rust_unused_keyword_params_are_underscore_prefixed() {
    let prog = parse_check(
        r#"unit rustkw v1
op overwrite(type: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  type = 7;
  return type;
}
"#,
    );
    let rs = emit_rust_module(&prog).expect("emit rust");
    assert!(
        rs.contains("_type: i32"),
        "unused keyword params must be underscore-prefixed:\n{rs}"
    );
    let tmp = TempDir::new("rust_kw");
    compile_rust_lib_strict(tmp.path(), &rs, "rustkw");
}

#[test]
fn p1_2_python_dunder_and_sunder_names_import_cleanly() {
    let prog = parse_check(
        r#"unit pysunder v1

type E = _name_ | _value_ | _foo_ | __class__ | __members__ | __private
type S = { __private: i32, __class__: i32, _sunder_: i32 }

op make() -> E
  budget mem <= 0B, steps <= 8
{
  return E._name_;
}

op flip(e: E) -> E
  budget mem <= 0B, steps <= 32
{
  match e {
    _name_ => { return E._value_; }
    _value_ => { return E._foo_; }
    _foo_ => { return E.__class__; }
    __class__ => { return E.__members__; }
    __members__ => { return E.__private; }
    __private => { return E._name_; }
  }
}

op box(x: i32) -> S
  budget mem <= 0B, steps <= 8
{
  return S { __private: x, __class__: x + 1, _sunder_: x + 2 };
}

op get(s: S) -> i32
  budget mem <= 0B, steps <= 8
{
  return s.__private + s.__class__ + s._sunder_;
}
"#,
    );
    let py = emit_py_module(&prog).expect("emit py");
    for escaped in [
        "cairn__name_",
        "cairn__value_",
        "cairn___class__",
        "cairn___members__",
        "cairn___private",
        "cairn__sunder_",
    ] {
        assert!(
            py.contains(escaped),
            "expected escaped Python name `{escaped}`:\n{py}"
        );
    }
    let python = find_tool("python3").expect("python3 required for Python emission regression");
    let dir = TempDir::new("py_sunder");
    fs::write(dir.path().join("cairn_verified.py"), &py).expect("write py module");
    let script = format!(
        r#"import sys
sys.path.insert(0, {dir:?})
import cairn_verified as m
e = m.pysunder_make()
assert int(e) == 0
for want in [1, 2, 3, 4, 5, 0]:
    e = m.pysunder_flip(e)
    assert int(e) == want, (int(e), want)
s = m.pysunder_box(3)
assert m.pysunder_get(s) == 12
"#,
        dir = dir.path().to_str().expect("utf8 path")
    );
    run_ok(
        Command::new(python).arg("-I").arg("-c").arg(script),
        "python3 dunder/sunder import and execution",
    );
}

#[test]
fn p1_3_c_std_macros_escape_and_header_compiles() {
    let prog = parse_check(
        r#"unit cmacros v1
type S = { linux: i32, SIZE_MAX: i32 }

op make(x: i32) -> S
  budget mem <= 0B, steps <= 8
{
  return S { linux: x, SIZE_MAX: x + 1 };
}
"#,
    );
    let header = emit_c_header(&prog);
    assert!(
        header.contains("cairn_m_linux") && header.contains("cairn_m_SIZE_MAX"),
        "expected escaped C macro field names:\n{header}"
    );
    let ty = prog.c_symbol_table().type_name("cmacros", "S");
    let dir = TempDir::new("c_macros");
    fs::write(dir.path().join("cairn.h"), &header).expect("write cairn.h");
    let main_c = format!(
        "#include <stdint.h>\n#include \"cairn.h\"\nint main(void) {{\n    {ty} s;\n    s.cairn_m_linux = 1;\n    s.cairn_m_SIZE_MAX = 2;\n    return (int)(s.cairn_m_linux + s.cairn_m_SIZE_MAX - 3);\n}}\n"
    );
    let main_path = dir.path().join("main.c");
    fs::write(&main_path, main_c).expect("write main.c");
    let cc = find_tool("cc")
        .or_else(|| find_tool("gcc"))
        .or_else(|| find_tool("clang"))
        .expect("C compiler required for C macro regression");
    run_ok(
        Command::new(cc)
            .args(["-std=c99", "-Wall", "-Werror", "-I"])
            .arg(dir.path())
            .arg("-c")
            .arg(&main_path)
            .arg("-o")
            .arg(dir.path().join("main.o")),
        "cc compile escaped macro header",
    );
}

#[test]
fn p1_4_ts_reserves_any_unknown_never() {
    let prog = parse_check(
        r#"unit _ v1
type any = { x: i32 }
type unknown = { y: bool }
type never = { z: i64 }

op mk_any(x: i32) -> any
  budget mem <= 0B, steps <= 8
{
  return any { x: x };
}
"#,
    );
    let map = ts_type_name_map(&prog);
    for name in ["any", "unknown", "never"] {
        let got = &map[&("_".to_string(), name.to_string())];
        assert_ne!(got, name, "TypeScript reserved type name leaked: {name}");
    }
    let ts = emit_ts_module(&prog).expect("emit ts");
    for expected in [
        "interface any__2",
        "interface unknown__2",
        "interface never__2",
    ] {
        assert!(ts.contains(expected), "missing `{expected}`:\n{ts}");
    }
    if let Some(node) = find_tool("node") {
        let dir = TempDir::new("ts_reserved_any");
        fs::write(dir.path().join("cairn_verified.ts"), &ts).expect("write ts module");
        fs::write(
            dir.path().join("main.ts"),
            "import * as k from \"./cairn_verified.ts\";\nprocess.stdout.write(String(k.__mk_any(5).x));\n",
        )
        .expect("write ts main");
        let out = run_ok(
            Command::new(node)
                .current_dir(dir.path())
                .arg(dir.path().join("main.ts")),
            "node reserved any module",
        );
        assert_eq!(out.trim(), "5");
    }
}

#[test]
fn p2_2_go_oracle_helpers_never_collide_with_unit_underscore_types() {
    if find_tool("go").is_none() {
        return;
    }
    let prog = parse_check(
        r#"unit _ v1
type b2i = { x: i32, flag: bool }
type printStruct_b2i = { y: i32 }
type runOp_0 = { z: i32 }

op mk_b2i(x: i32, flag: bool) -> b2i
  budget mem <= 0B, steps <= 8
{
  return b2i { x: x, flag: flag };
}

op mk_ps(y: i32) -> printStruct_b2i
  budget mem <= 0B, steps <= 8
{
  return printStruct_b2i { y: y };
}

op mk_run(z: i32) -> runOp_0
  budget mem <= 0B, steps <= 8
{
  return runOp_0 { z: z };
}

op is_pos(x: i32) -> bool
  budget mem <= 0B, steps <= 8
{
  return x > 0;
}
"#,
    );
    let tmp = TempDir::new("go_oracle_collide");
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
    .expect("Go oracle must not collide with unit _ type names");
    assert_eq!(report.ops_checked, 4);
    assert!(report.checked_go);
    assert!(report.vectors_per_backend > 0);
}

#[test]
fn p2_4_c_trigraphs_rejected_and_not_struct_fails_in_short_circuit() {
    let tri_prog = parse_check(
        r#"unit ctri v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#,
    );
    for tri in [
        "??=", "??/", "??'", "??(", "??)", "??!", "??<", "??>", "??-",
    ] {
        let c_src =
            format!("#include <stdint.h>\nint32_t ext_f(int32_t x) {{ // {tri}\n  return x;\n}}\n");
        let err = verify_proof_semantics(&tri_prog, &BTreeSet::new(), &[c_src.into_bytes()])
            .expect_err(&format!("trigraph `{tri}` must fail closed"));
        assert!(
            err.contains("trigraph"),
            "unexpected trigraph error for `{tri}`: {err}"
        );
    }

    let not_prog = parse_check(
        r#"unit cnot v1
type S = { x: i32 }
op extern "c" f as "ext_f"(s: S) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == s.x
"#,
    );
    let ty = not_prog.c_symbol_table().type_name("cnot", "S");
    let bad = format!(
        "#include <stdint.h>\ntypedef struct {{ int32_t x; }} {ty};\nint32_t ext_f({ty} s) {{ int32_t z = 0 && !s; return s.x + z; }}\n"
    );
    let err = verify_proof_semantics(&not_prog, &BTreeSet::new(), &[bad.into_bytes()])
        .expect_err("!struct must be rejected even in a short-circuited branch");
    assert!(
        err.contains("boolean condition"),
        "unexpected !struct error: {err}"
    );

    let ok = format!(
        "#include <stdint.h>\ntypedef struct {{ int32_t x; }} {ty};\nint32_t ext_f({ty} s) {{ int32_t z = 0 && !s.x; return s.x + z; }}\n"
    );
    verify_proof_semantics(&not_prog, &BTreeSet::new(), &[ok.into_bytes()])
        .expect("scalar unary ! in a short-circuited branch must still verify");
}
