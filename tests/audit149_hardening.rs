//! Regression suite for Audit 149 (Deep-14):
//! - P0-1: C local `static`/`extern` declarations fail closed in proof semantics
//! - P2-4: nominal struct-to-struct C casts only match identical types; no `==`/`!=`
//! - P1-1: TypeScript escaped locals never shadow module-level type/op/helper names
//! - P1-2: Go tight subtraction never emits lexically invalid `--`
//! - P1-3: differential oracle uses injective C typedef and helper names
//! - P1-4: `c_ident` escapes C reserved identifiers, std typedefs, and macros
//! - P2-1: Rust overwritten params avoid `unused_assignments`; enum variants normalize
//! - P2-2: Python magic enum/dataclass attribute names are escaped injectively
//! - P2-3: SMT protocol unrolling is pre-checked against hard caps

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use cairn::check::{ResolvedProgram, check_program};
use cairn::diff_oracle::{EmittedSources, verify_emitted_parity_with_sources};
use cairn::go_emit::emit_go_module;
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::proof_semantics::verify_proof_semantics;
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::smt::{SmtSolver, verify_program_smt};
use cairn::ts_emit::emit_ts_module;
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_audit149_{label}_{}_{id}",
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

fn parse_units(srcs: &[&str]) -> ResolvedProgram {
    let units = srcs
        .iter()
        .map(|s| parse_unit(s).expect("parse unit"))
        .collect();
    check_program(units).expect("check program")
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

#[test]
fn p0_1_c_local_static_and_extern_fail_closed() {
    let ca = r#"unit cstat v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    let prog = parse_check(ca);
    for (label, body) in [
        ("static", "static int32_t c = 0; c = c + x; return c;"),
        ("extern", "extern int32_t c; return x;"),
    ] {
        let c_src = format!("#include <stdint.h>\nint32_t ext_f(int32_t x) {{ {body} }}\n");
        let err = verify_proof_semantics(&prog, &BTreeSet::new(), &[c_src.as_bytes().to_vec()])
            .expect_err(&format!("C local `{label}` must fail closed"));
        assert!(
            err.contains("cannot cover C construct"),
            "unexpected `{label}` error: {err}"
        );
    }
}

#[test]
fn p2_4_c_struct_casts_are_nominal_and_struct_equality_is_rejected() {
    let ca = r#"unit snom v1
type A = { x: i32 }
type B = { x: i32 }
op extern "c" f as "ext_f"(a: A) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == a.x
"#;
    let prog = parse_check(ca);
    let names = prog.c_symbol_table();
    let a = names.type_name("snom", "A");
    let b = names.type_name("snom", "B");
    let header = format!(
        "#include <stdint.h>\ntypedef struct {{ int32_t x; }} {a};\ntypedef struct {{ int32_t x; }} {b};\n"
    );
    let run = |tail: &str| {
        let src = format!("{header}{tail}\n");
        verify_proof_semantics(&prog, &BTreeSet::new(), &[src.into_bytes()])
    };

    run(&format!(
        "int32_t ext_f({a} a) {{ {a} b = ({a})a; return b.x; }}"
    ))
    .expect("cast between identical nominal struct types must verify");

    let err = run(&format!(
        "int32_t ext_f({a} a) {{ {b} b = ({b})a; return b.x; }}"
    ))
    .expect_err("cross-nominal struct cast must fail closed");
    assert!(
        err.contains("cannot convert struct"),
        "unexpected cast error: {err}"
    );

    for op in ["==", "!="] {
        let err = run(&format!(
            "int32_t ext_f({a} a) {{ if (a {op} a) {{ return 1; }} return 0; }}"
        ))
        .expect_err("struct equality must fail closed");
        assert!(
            err.contains("structs") && err.contains(op),
            "unexpected struct equality error for `{op}`: {err}"
        );
    }
}

#[test]
fn p1_1_ts_escaped_local_never_shadows_module_op() {
    let prog = parse_units(&[
        r#"unit cairn v1
op class(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x + 1
{
  return x + 1;
}
"#,
        r#"unit app v1
uses cairn
op victim(class: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when class == 7 => out == 8
{
  return cairn.class(class);
}
"#,
    ]);
    let ts = emit_ts_module(&prog).expect("emit ts");
    assert!(
        ts.contains("export function cairn_class("),
        "expected module op `cairn_class`:\n{ts}"
    );
    assert!(
        ts.contains("cairn_class_1: number"),
        "escaped local must be renamed away from module op:\n{ts}"
    );
    assert!(
        ts.contains("return cairn_class(cairn_class_1);"),
        "call must resolve to module op, not escaped local:\n{ts}"
    );
    if let Some(node) = find_tool("node") {
        let dir = TempDir::new("ts_shadow");
        fs::write(dir.path().join("cairn_verified.ts"), &ts).expect("write ts module");
        fs::write(
            dir.path().join("main.ts"),
            "import * as k from \"./cairn_verified.ts\";\nprocess.stdout.write(String(k.app_victim(7)));\n",
        )
        .expect("write ts main");
        let out = run_ok(
            Command::new(node)
                .current_dir(dir.path())
                .arg(dir.path().join("main.ts")),
            "node escaped-local module",
        );
        assert_eq!(out.trim(), "8");
    }
}

#[test]
fn p1_2_go_tight_subtraction_never_emits_double_minus() {
    let prog = parse_check(
        r#"unit gosub v1
op cmp(a: i32, b: i32) -> bool
  budget mem <= 0B, steps <= 8
  trace forbid io
  rule when b == 0 => out == true
{
  return a == a - -b;
}
"#,
    );
    let go = emit_go_module(&prog, "gosub").expect("emit go");
    assert!(
        go.contains("a == a - -b"),
        "tight subtraction must keep a space before unary minus:\n{go}"
    );
    assert!(!go.contains("a--b"), "Go must never emit `--`:\n{go}");
    if let Some(go_bin) = find_tool("go") {
        let dir = TempDir::new("go_subneg");
        fs::write(dir.path().join("go.mod"), "module gosub\n\ngo 1.22\n").expect("write go.mod");
        fs::write(dir.path().join("cairn_verified.go"), &go).expect("write go module");
        run_ok(
            Command::new(go_bin)
                .current_dir(dir.path())
                .env("CGO_ENABLED", "0")
                .env("GOCACHE", dir.path().join("gocache"))
                .env("GOMODCACHE", dir.path().join("gomodcache"))
                .args(["build", "./..."]),
            "go build subneg module",
        );
    }
}

#[test]
fn p1_3_diff_oracle_handles_cross_unit_type_name_collisions() {
    let prog = parse_units(&[
        r#"unit a.b v1
type T = { x: i32 }
op mk(x: i32) -> T
  budget mem <= 0B, steps <= 8
{
  return T { x: x };
}
"#,
        r#"unit a_b v1
type T = { x: i32, y: bool }
op mk2(x: i32, y: bool) -> T
  budget mem <= 0B, steps <= 8
{
  return T { x: x, y: y };
}
"#,
    ]);
    let names = prog.c_symbol_table();
    assert_ne!(
        names.type_name("a.b", "T"),
        names.type_name("a_b", "T"),
        "c_symbol_table must disambiguate colliding typedef bases"
    );
    let tmp = TempDir::new("diff_collision");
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
    let rust_src = emit_rust_module(&prog).expect("emit rust");
    let go_src = find_tool("go").map(|_| emit_go_module(&prog, "cairn").expect("emit go"));
    let ts_src = find_tool("node").map(|_| emit_ts_module(&prog).expect("emit ts"));
    let py_src = find_tool("python3").map(|_| emit_py_module(&prog).expect("emit py"));
    let sources = EmittedSources {
        rust: Some(&rust_src),
        go: go_src.as_ref().map(|s| ("cairn", s.as_str())),
        ts: ts_src.as_deref(),
        py: py_src.as_deref(),
    };
    let report = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &sources,
    )
    .expect("differential oracle must handle colliding unit/type names");
    assert_eq!(report.ops_checked, 2);
    assert!(report.vectors_per_backend > 0);
}

#[test]
fn p1_4_c_ident_escapes_reserved_std_typedefs_and_macros() {
    let prog = parse_check(
        r#"unit cinj v1
type S = { __int128: i32, INT32_MAX: i32 }
op f(int32_t: i32) -> S
  budget mem <= 0B, steps <= 8
{
  return S { __int128: int32_t, INT32_MAX: int32_t + 1 };
}
"#,
    );
    let header = emit_c_header(&prog);
    for escaped in ["cairn_r___int128", "cairn_m_INT32_MAX", "cairn_t_int32_t"] {
        assert!(
            header.contains(escaped),
            "expected `{escaped}` in generated header:\n{header}"
        );
    }
    let tmp = TempDir::new("c_ident");
    let out_dir = tmp.path().join("out");
    verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir,
            extern_inputs: vec![],
            source_digests: vec![],
        },
        ExternPolicy::RequireReal,
        &EmitTargets::default(),
    )
    .expect("generated C header and harness must compile with escaped identifiers");
}

#[test]
fn p2_1_rust_overwritten_params_and_enum_variant_normalization() {
    let prog = parse_check(
        r#"unit rustov v1

op one(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  x = 5;
  return x;
}

op two(x: i32, c: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  x = 1;
  if c {
    x = x + 1;
  }
  return x;
}

type E = from_i32 | as_i32 | lower_case | LowerCase
type F = FromI32 | AsI32

op make() -> E
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return E.from_i32;
}

op flip(e: E) -> E
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  match e {
    from_i32 => { return E.as_i32; }
    as_i32 => { return E.lower_case; }
    lower_case => { return E.LowerCase; }
    LowerCase => { return E.from_i32; }
  }
}
"#,
    );
    let rs = emit_rust_module(&prog).expect("emit rust");
    assert!(
        rs.contains("pub fn rustov_one(_x: i32) -> i32 {"),
        "overwritten param must be emitted unused:\n{rs}"
    );
    assert!(
        rs.contains("let x: i32;"),
        "single-write overwritten param needs immutable local:\n{rs}"
    );
    assert!(
        rs.contains("let mut x: i32;"),
        "multi-write overwritten param needs mutable local:\n{rs}"
    );
    let rustc = find_tool("rustc").expect("rustc required for Rust emission regression");
    let dir = TempDir::new("rust_overwritten");
    fs::write(dir.path().join("rustov.rs"), &rs).expect("write rust module");
    fs::write(
        dir.path().join("main.rs"),
        "mod rustov;\n\
         fn main() {\n\
           assert_eq!(rustov::rustov_one(99), 5);\n\
           assert_eq!(rustov::rustov_two(99, true), 2);\n\
           assert_eq!(rustov::rustov_two(99, false), 1);\n\
           let e = rustov::rustov_make();\n\
           assert_eq!(e.as_i32(), 0);\n\
           let f = rustov::RustovF::from_i32(0).unwrap();\n\
           assert_eq!(f.as_i32(), 0);\n\
           assert_eq!(rustov::RustovE::from_i32(1).unwrap().as_i32(), 1);\n\
           let e = rustov::rustov_flip(e);\n\
           assert_eq!(e.as_i32(), 1);\n\
           let e = rustov::rustov_flip(e);\n\
           assert_eq!(e.as_i32(), 2);\n\
           let e = rustov::rustov_flip(e);\n\
           assert_eq!(e.as_i32(), 3);\n\
           let e = rustov::rustov_flip(e);\n\
           assert_eq!(e.as_i32(), 0);\n\
         }\n",
    )
    .expect("write rust main");
    let bin = dir.path().join("runner");
    run_ok(
        Command::new(rustc)
            .args(["--edition=2024", "-D", "warnings", "-o"])
            .arg(&bin)
            .arg(dir.path().join("main.rs")),
        "rustc overwritten-param enum regression",
    );
    run_ok(
        &mut Command::new(&bin),
        "run rust overwritten-param regression",
    );
}

#[test]
fn p2_2_python_magic_names_import_cleanly() {
    let prog = parse_check(
        r#"unit pymagic v1

type E = _ignore_ | _missing_ | _order_ | _generate_next_value_ | mro | __new__ | __init__ | __eq__ | __hash__ | __repr__
type S = { __post_init__: i32, __match_args__: i32, __dataclass_fields__: bool }

op make() -> E
  budget mem <= 0B, steps <= 8
{
  return E._ignore_;
}

op flip(e: E) -> E
  budget mem <= 0B, steps <= 32
{
  match e {
    _ignore_ => { return E._missing_; }
    _missing_ => { return E._order_; }
    _order_ => { return E._generate_next_value_; }
    _generate_next_value_ => { return E.mro; }
    mro => { return E.__new__; }
    __new__ => { return E.__init__; }
    __init__ => { return E.__eq__; }
    __eq__ => { return E.__hash__; }
    __hash__ => { return E.__repr__; }
    __repr__ => { return E._ignore_; }
  }
}

op box(a: i32, b: bool) -> S
  budget mem <= 0B, steps <= 8
{
  return S { __post_init__: a, __match_args__: a + 1, __dataclass_fields__: b };
}

op get(s: S) -> i32
  budget mem <= 0B, steps <= 8
{
  return s.__post_init__ + s.__match_args__;
}
"#,
    );
    let py = emit_py_module(&prog).expect("emit py");
    for escaped in [
        "cairn__ignore_",
        "cairn__generate_next_value_",
        "cairn_mro",
        "cairn___post_init__",
        "cairn___dataclass_fields__",
    ] {
        assert!(
            py.contains(escaped),
            "expected escaped Python name `{escaped}`:\n{py}"
        );
    }
    let python = find_tool("python3").expect("python3 required for Python emission regression");
    let dir = TempDir::new("py_magic");
    fs::write(dir.path().join("cairn_verified.py"), &py).expect("write py module");
    let script = format!(
        r#"import sys
sys.path.insert(0, {dir:?})
import cairn_verified as m
e = m.pymagic_make()
for want in [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]:
    e = m.pymagic_flip(e)
    assert int(e) == want, (int(e), want)
s = m.pymagic_box(3, True)
assert m.pymagic_get(s) == 7
"#,
        dir = dir.path().to_str().expect("utf8 path")
    );
    run_ok(
        Command::new(python).arg("-I").arg("-c").arg(script),
        "python3 magic-name import and execution",
    );
}

#[test]
fn p2_3_smt_protocol_unroll_is_prechecked_against_hard_caps() {
    let mut src = String::from("unit bigproto v1\ntype S = { x: i32 }\ntype Big = { f0: i32");
    for i in 1..4000 {
        src.push_str(&format!(", f{i}: i32"));
    }
    src.push_str(
        " }\n\
         op start() -> S\n  budget mem <= 64B, steps <= 4\n{\n  return S { x: 0 };\n}\n\
         op tick(s: S, big: Big) -> S\n  budget mem <= 64B, steps <= 4\n{\n  return s;\n}\n\
         protocol P {\n  state: S;\n  init: start;\n  bound: 32;\n  step: tick;\n  invariant keep: state.x >= 0;\n}\n",
    );
    let prog = parse_check(&src);
    let solver = SmtSolver {
        name: "captest",
        path: PathBuf::from("/bin/true"),
    };
    let start = Instant::now();
    let err = verify_program_smt(&prog, &solver).expect_err("oversized protocol must fail closed");
    assert!(
        err.contains("SMT ENCODING ERROR") && err.contains("protocol unroll"),
        "expected SMT hard-cap diagnostic, got: {err}"
    );
    assert!(
        start.elapsed().as_secs() < 3,
        "protocol pre-check must fail fast, took {:?}",
        start.elapsed()
    );
}
