//! Regression suite for Audit 82 emitter/oracle/dead-code findings.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::diff_oracle::{EmittedSources, verify_emitted_parity_with_sources};
use cairn::go_emit::{
    emit_go_module, go_type_name_in_program, go_type_name_map, go_variant_name_for,
};
use cairn::parser::parse_unit;
use cairn::py_emit::{emit_py_module, py_type_name_map};
use cairn::rust_emit::{emit_rust_module, rust_type_name_map};
use cairn::ts_emit::{emit_ts_module, ts_type_name_map};
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_audit82_emit_{label}_{}_{id}",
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
    let units = srcs.iter().map(|s| parse_unit(s).expect("parse")).collect();
    check_program(units).expect("check")
}

fn find_tool(name: &str) -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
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
    if let Some(home) = std::env::var_os("HOME") {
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
fn p1_1_rust_reserves_prelude_keywords_and_qualifies_option() {
    let prog = parse_check(
        r#"unit _ v1
type Option = Some | None
type Self = Low | High
type Result = Ok | Err
type Box = { value: i32 }
type Some = X | Y

op pick() -> Option
  budget mem <= 64B, steps <= 8
{
  return Option.Some;
}

op flip(s: Self) -> Self
  budget mem <= 64B, steps <= 8
{
  if s == Self.Low {
    return Self.High;
  }
  return Self.Low;
}

op wrap(x: i32) -> Box
  budget mem <= 64B, steps <= 8
{
  return Box { value: x };
}
"#,
    );
    let reserved = ["Option", "Self", "Result", "Box", "Some"];
    let map = rust_type_name_map(&prog);
    for name in reserved {
        let got = &map[&("_".to_string(), name.to_string())];
        assert!(
            !reserved.contains(&got.as_str()) && got != "type" && got != "fn",
            "reserved Rust type name leaked for {name}: {got}"
        );
    }
    let rust = emit_rust_module(&prog).unwrap();
    for needle in [
        "::core::option::Option<Self>",
        "::core::option::Option::Some(",
        "::core::option::Option::None",
    ] {
        assert!(rust.contains(needle), "missing `{needle}`:\n{rust}");
    }
    if let Some(rustc) = find_tool("rustc") {
        let dir = TempDir::new("rust_reserved");
        let src = dir.path().join("lib.rs");
        let rlib = dir.path().join("libcairn.rlib");
        fs::write(&src, &rust).unwrap();
        run_ok(
            Command::new(rustc)
                .args(["--edition", "2024", "--crate-type", "lib", "-D", "warnings"])
                .arg(&src)
                .arg("-o")
                .arg(&rlib),
            "rustc reserved-name module",
        );
    }
}

#[test]
fn p1_2_python_aliases_imports_and_reserves_builtin_types() {
    let prog = parse_check(
        r#"unit _ v1
type IntEnum = Low | High
type range = A | B
type abs = { x: i32 }
type _cairn_i32 = P | Q
type dataclass = { y: bool }

op mk_int() -> IntEnum
  budget mem <= 64B, steps <= 8
{
  return IntEnum.Low;
}

op mk_range() -> range
  budget mem <= 64B, steps <= 8
{
  return range.A;
}

op mk_abs(x: i32) -> abs
  budget mem <= 64B, steps <= 16
{
  let a: i32 = x;
  repeat 2 {
    a = a + 1;
  }
  return abs { x: a };
}

op mk_cairn() -> _cairn_i32
  budget mem <= 64B, steps <= 8
{
  return _cairn_i32.P;
}

op mk_dc(y: bool) -> dataclass
  budget mem <= 64B, steps <= 8
{
  return dataclass { y: y };
}
"#,
    );
    let map = py_type_name_map(&prog);
    for name in ["IntEnum", "range", "abs", "_cairn_i32", "dataclass"] {
        let got = &map[&("_".to_string(), name.to_string())];
        assert_ne!(got, name, "Python reserved type name leaked: {name}");
    }
    let py = emit_py_module(&prog).unwrap();
    assert!(py.contains("import enum as _cairn_enum"), "{py}");
    assert!(
        py.contains("import dataclasses as _cairn_dataclasses"),
        "{py}"
    );
    assert!(py.contains("import builtins as _cairn_builtins"), "{py}");
    assert_eq!(py.matches("def _cairn_i32(").count(), 1, "{py}");
    assert!(py.contains("class range__2(_cairn_enum.IntEnum):"), "{py}");
    if let Some(python) = find_tool("python3") {
        let dir = TempDir::new("py_reserved");
        fs::write(dir.path().join("cairn_verified.py"), &py).unwrap();
        fs::write(
            dir.path().join("runner.py"),
            "import os, sys\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nimport cairn_verified as m\nassert int(getattr(m, '__mk_int')()) == 0\nassert int(getattr(m, '__mk_range')()) == 0\nassert getattr(getattr(m, '__mk_abs')(5), 'x') == 7\nassert int(getattr(m, '__mk_cairn')()) == 0\nassert getattr(getattr(m, '__mk_dc')(True), 'y') is True\nprint('OK')\n",
        )
        .unwrap();
        let out = run_ok(
            Command::new(python)
                .arg("-I")
                .arg(dir.path().join("runner.py")),
            "python3 reserved-name module",
        );
        assert_eq!(out.trim(), "OK");
    }
}

#[test]
fn p1_3_p2_1_ts_qualifies_globals_reserves_types_and_brackets_proto() {
    let prog = parse_check(
        r#"unit _ v1
type Math = __proto__ | Normal
type Number = { __proto__: i32, value: i32 }
type BigInt = A | B
type class = C | D

op mul32(a: i32, b: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return a * b;
}

op widen(x: i32) -> i64
  budget mem <= 64B, steps <= 16
{
  return i64(x);
}

op mul64(x: i64, y: i64) -> i64
  budget mem <= 64B, steps <= 16
{
  let p: i64 = x * y;
  return p;
}

op narrow(x: i64) -> i32
  budget mem <= 64B, steps <= 16
{
  return i32(x);
}

op eq_proto(m: Math) -> i32
  budget mem <= 64B, steps <= 8
{
  if m == Math.__proto__ {
    return 1;
  }
  return 0;
}

op match_proto(m: Math) -> i32
  budget mem <= 64B, steps <= 8
{
  match m {
    __proto__ => { return 11; }
    Normal => { return 22; }
  }
}

op make_box(p: i32, v: i32) -> Number
  budget mem <= 64B, steps <= 8
{
  return Number { __proto__: p, value: v };
}

op sum_box(b: Number) -> i32
  budget mem <= 64B, steps <= 8
{
  return b.__proto__ + b.value;
}
"#,
    );
    let map = ts_type_name_map(&prog);
    for name in ["Math", "Number", "BigInt", "class"] {
        let got = &map[&("_".to_string(), name.to_string())];
        assert_ne!(got, name, "TypeScript reserved type name leaked: {name}");
    }
    let ts = emit_ts_module(&prog).unwrap();
    assert!(ts.contains("globalThis.Math.imul("), "{ts}");
    assert!(ts.contains("globalThis.BigInt.asIntN("), "{ts}");
    assert!(ts.contains("globalThis.BigInt("), "{ts}");
    assert!(ts.contains("globalThis.Number("), "{ts}");
    assert!(ts.contains("Math__2[\"__proto__\"]"), "{ts}");
    assert!(ts.contains("case Math__2[\"__proto__\"]:"), "{ts}");
    assert!(ts.contains("[\"__proto__\"]: p"), "{ts}");
    if let Some(node) = find_tool("node") {
        let dir = TempDir::new("ts_reserved");
        fs::write(dir.path().join("cairn_verified.ts"), &ts).unwrap();
        fs::write(
            dir.path().join("main.ts"),
            r#"import * as k from "./cairn_verified.ts";
const out: string[] = [];
out.push(String(k.__mul32(6, 7)));
out.push(String(k.__widen(7)));
out.push(String(k.__mul64(3n, 4n)));
out.push(String(k.__narrow(4294967297n)));
out.push(String(k.__eq_proto(k.Math__2["__proto__"])));
out.push(String(k.__match_proto(k.Math__2["__proto__"])));
out.push(String(k.__match_proto(k.Math__2.Normal)));
const box = k.__make_box(5, 2);
out.push(String(Object.prototype.hasOwnProperty.call(box, "__proto__")));
out.push(String(k.__sum_box(box)));
process.stdout.write(out.join(",") + "\n");
"#,
        )
        .unwrap();
        let out = run_ok(
            Command::new(node).arg(dir.path().join("main.ts")),
            "node reserved-name module",
        );
        assert_eq!(out.trim(), "42,7,12,1,1,11,22,true,7");
    }
}

#[test]
fn p1_4_go_single_allocator_resolves_all_package_collisions() {
    let prog = parse_units(&[
        r#"unit x v1
type E = Foo | Bar
type EFromI32 = A | B
type EFoo = C | D
type EFooBar = P | Q

op divpick(a: i32, b: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  let q: i32 = a / b;
  if q > 0 {
    return q;
  }
  return 0;
}

op pick() -> E
  budget mem <= 64B, steps <= 8
{
  return E.Foo;
}
"#,
        r#"unit xE v1
type FooBar = { v: i32 }
"#,
        r#"unit _ v1
type int32 = Low | High
type cairnI32Div = One | Two
"#,
    ]);
    let map = go_type_name_map(&prog);
    assert_ne!(
        map[&("x".into(), "EFooBar".into())],
        map[&("xE".into(), "FooBar".into())]
    );
    assert_ne!(
        go_variant_name_for(&prog, "x", "E", "Foo"),
        go_type_name_in_program(&prog, "x", "EFoo")
    );
    assert_ne!(go_type_name_in_program(&prog, "_", "int32"), "int32");
    assert_ne!(
        go_type_name_in_program(&prog, "_", "cairnI32Div"),
        "cairnI32Div"
    );
    let go = emit_go_module(&prog, "cairncollide").unwrap();
    assert!(go.contains("func cairnI32Div("), "{go}");
    assert!(go.contains("type XEFromI32 int32"), "{go}");
    assert!(go.contains("func XEFromI32__2("), "{go}");
    assert!(go.contains("type XEFoo int32"), "{go}");
    if let Some(go_bin) = find_tool("go") {
        let dir = TempDir::new("go_reserved");
        fs::write(
            dir.path().join("go.mod"),
            "module cairncollide\n\ngo 1.22\n",
        )
        .unwrap();
        fs::write(dir.path().join("cairn_verified.go"), &go).unwrap();
        run_ok(
            Command::new(go_bin)
                .current_dir(dir.path())
                .env("CGO_ENABLED", "0")
                .env("GOCACHE", dir.path().join("gocache"))
                .env("GOMODCACHE", dir.path().join("gomodcache"))
                .args(["build", "./..."]),
            "go build collision module",
        );
    }
}

#[test]
fn p2_2_dotted_local_let_and_assign_names_rejected() {
    for (label, src, needle) in [
        (
            "let",
            "unit dotloc v1\nop f() -> i32\n  budget mem <= 64B, steps <= 8\n{\n  let a.b: i32 = 1;\n  return a.b;\n}\n",
            "a.b",
        ),
        (
            "assign",
            "unit dotloc v1\nop g(x: i32) -> i32\n  budget mem <= 64B, steps <= 8\n{\n  x.y = 1;\n  return x;\n}\n",
            "x.y",
        ),
    ] {
        let unit = parse_unit(src).unwrap_or_else(|e| panic!("parse {label}: {e}"));
        let err = check_program(vec![unit]).expect_err("dotted local must fail closed");
        assert!(
            err.contains("invalid local name") && err.contains("dotted") && err.contains(needle),
            "unexpected {label} error: {err}"
        );
    }
}

const ORACLE_SRC: &str = r#"unit oracle v1

type Mode = Low | High
type Box = { mode: Mode, n: i32, flag: bool }

op add(a: i32, b: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return a + b;
}

op mix(m: Mode, x: i64) -> Box
  budget mem <= 64B, steps <= 16
{
  let flag: bool = x > 0i64;
  return Box { mode: m, n: i32(x), flag: flag };
}
"#;

#[test]
fn p1_9_verify_emitted_runs_ts_and_py_parity_and_fails_closed() {
    let prog = parse_check(ORACLE_SRC);
    let dir = TempDir::new("oracle_ts_py");
    let out_dir = dir.path().join("out");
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
    let ts_src = emit_ts_module(&prog).unwrap();
    let py_src = emit_py_module(&prog).unwrap();
    let report = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &EmittedSources {
            rust: None,
            go: None,
            ts: Some(&ts_src),
            py: Some(&py_src),
        },
    )
    .expect("TS/Python oracle parity must pass");
    assert!(report.checked_ts && report.checked_py);
    assert_eq!(report.ops_checked, 2);
    assert!(report.vectors_per_backend > 0);

    let tampered_ts = ts_src.replacen("((a + b) | 0)", "((a - b) | 0)", 1);
    assert_ne!(tampered_ts, ts_src, "must mutate TS artifact");
    let err_ts = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &EmittedSources {
            rust: None,
            go: None,
            ts: Some(&tampered_ts),
            py: None,
        },
    )
    .expect_err("tampered TS must fail differential oracle");
    assert!(
        err_ts.contains("DIFFERENTIAL ORACLE FAILED") && err_ts.contains("backend: ts"),
        "unexpected TS error:\n{err_ts}"
    );

    let tampered_py = py_src.replacen("_cairn_i32(a + b)", "_cairn_i32(a - b)", 1);
    assert_ne!(tampered_py, py_src, "must mutate Python artifact");
    let err_py = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &EmittedSources {
            rust: None,
            go: None,
            ts: None,
            py: Some(&tampered_py),
        },
    )
    .expect_err("tampered Python must fail differential oracle");
    assert!(
        err_py.contains("DIFFERENTIAL ORACLE FAILED") && err_py.contains("backend: py"),
        "unexpected Python error:\n{err_py}"
    );

    let err_empty = verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &build.archive_path,
        &build.header_path,
        &EmittedSources {
            rust: None,
            go: None,
            ts: None,
            py: None,
        },
    )
    .expect_err("no emitted targets must fail closed");
    assert!(
        err_empty.contains("requires at least one emitted target"),
        "unexpected empty-target error:\n{err_empty}"
    );

    let ca = dir.path().join("oracle.ca");
    fs::write(&ca, ORACLE_SRC).unwrap();
    let cli_out = dir.path().join("cli_out");
    run_ok(
        Command::new(PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))).args([
            "build",
            ca.to_str().unwrap(),
            "--out",
            cli_out.to_str().unwrap(),
            "--emit-ts",
            "--emit-py",
            "--verify-emitted",
        ]),
        "cairnc build --emit-ts --emit-py --verify-emitted",
    );
    assert!(cli_out.join("cairn_verified.ts").is_file());
    assert!(cli_out.join("cairn_verified.py").is_file());
}
