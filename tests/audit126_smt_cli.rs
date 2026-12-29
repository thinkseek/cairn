//! Regression suite for Audit 126: iterative SMT call-graph eligibility,
//! memoized helper expansion, proof diff stub-list coverage, non-UTF-8 argv,
//! and enum diagnostics in witnesses/protocol traces.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::parse_proof;
use cairn::smt::{SmtSolver, find_smt_solver, op_is_smt_eligible, verify_program_smt};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_audit126_{label}_{}_{id}",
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

#[cfg(unix)]
fn fake_z3(dir: &Path, output: &str) -> SmtSolver {
    use std::os::unix::fs::PermissionsExt;
    let path = dir.join("z3");
    let script = format!("#!/bin/sh\ncat >/dev/null\nprintf '{output}'\n");
    fs::write(&path, script).expect("write fake z3");
    let mut perms = fs::metadata(&path).expect("stat fake z3").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&path, perms).expect("chmod fake z3");
    SmtSolver { name: "z3", path }
}

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

#[cfg(unix)]
#[test]
fn p1_1_deep_call_chain_is_iterative_and_memoized() {
    const DEPTH: usize = 2200;
    let mut src = String::from("unit deep v1\n");
    for i in 0..DEPTH {
        let steps = DEPTH - i;
        let body = if i == DEPTH - 1 {
            "  return x;\n".to_string()
        } else {
            format!("  return h{}(x);\n", i + 1)
        };
        let rule = if i == 0 {
            "  rule when x == 0 => out == 0\n"
        } else {
            ""
        };
        src.push_str(&format!(
            "op h{i}(x: i32) -> i32\n  budget mem <= 0B, steps <= {steps}\n{rule}{{\n{body}}}\n"
        ));
    }
    let prog = parse_check(&src);
    let start = Instant::now();
    let unit = &prog.units[0];
    assert!(op_is_smt_eligible(&prog, unit, &unit.ops[0]));
    assert!(op_is_smt_eligible(
        &prog,
        unit,
        unit.ops.last().expect("ops")
    ));
    let tmp = TempDir::new("deep");
    let solver = fake_z3(tmp.path(), "unsat\\nsat\\nsat\\n");
    let report = verify_program_smt(&prog, &solver).expect("deep chain SMT pass must not overflow");
    assert_eq!(report.proved_protocols, 0);
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "deep chain took {:?}",
        start.elapsed()
    );
}

#[cfg(unix)]
#[test]
fn p1_2_diamond_call_dag_memoizes_and_completes_fast() {
    const DEPTH: usize = 20;
    let mut src = String::from("unit diamond v1\n");
    for i in 0..=DEPTH {
        let steps = (1u64 << (DEPTH - i + 1)) - 1;
        let body = if i == DEPTH {
            "  return x;\n".to_string()
        } else {
            format!("  return h{}(x) + h{}(x);\n", i + 1, i + 1)
        };
        let rule = if i == 0 {
            "  rule when x == 0 => out == 0\n"
        } else {
            ""
        };
        src.push_str(&format!(
            "op h{i}(x: i32) -> i32\n  budget mem <= 0B, steps <= {steps}\n{rule}{{\n{body}}}\n"
        ));
    }
    let start = Instant::now();
    let prog = parse_check(&src);
    let tmp = TempDir::new("diamond");
    let solver = fake_z3(tmp.path(), "unsat\\nsat\\nsat\\n");
    verify_program_smt(&prog, &solver)
        .expect("diamond call DAG must encode without exponential blowup");
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(1),
        "diamond call DAG encoding took too long: {elapsed:?}"
    );
}

#[test]
fn p2_2_proof_diff_detects_missing_extern_stubbed_field() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let proof = fs::read_to_string(root.join("spec/intent/cairn.proof.json")).expect("read proof");
    let without = proof
        .lines()
        .filter(|line| !line.trim_start().starts_with("\"extern_stubbed\""))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(without, proof);
    assert!(parse_proof(&proof).expect("parse old").has_stub_list());
    assert!(!parse_proof(&without).expect("parse new").has_stub_list());

    let tmp = TempDir::new("stublist");
    fs::write(tmp.path().join("old.json"), &proof).unwrap();
    fs::write(tmp.path().join("new.json"), &without).unwrap();
    let run = |a: &str, b: &str| {
        Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .current_dir(tmp.path())
            .args(["proof", "diff", a, b, "--json"])
            .output()
            .expect("run proof diff")
    };
    let same = run("old.json", "old.json");
    assert_eq!(same.status.code(), Some(0), "{same:?}");
    let drift = run("old.json", "new.json");
    assert_eq!(drift.status.code(), Some(5), "{drift:?}");
    let json = parse_json(std::str::from_utf8(&drift.stdout).unwrap()).expect("diff json");
    assert_eq!(json.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(json.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(json.get("externs_changed"), Some(&Json::Bool(true)));
    let reverse = run("new.json", "old.json");
    assert_eq!(reverse.status.code(), Some(5), "{reverse:?}");
    let reverse_json =
        parse_json(std::str::from_utf8(&reverse.stdout).unwrap()).expect("reverse json");
    assert_eq!(reverse_json.get("externs_changed"), Some(&Json::Bool(true)));
}

#[cfg(unix)]
#[test]
fn p2_3_non_utf8_cli_argument_reports_structured_error() {
    use std::os::unix::ffi::OsStringExt;
    let bad = OsString::from_vec(vec![b'f', 0xff, b'.', b'c', b'a']);
    let plain = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .arg(&bad)
        .output()
        .expect("run cairnc");
    assert_eq!(plain.status.code(), Some(2), "{plain:?}");
    let stderr = String::from_utf8_lossy(&plain.stderr);
    assert!(stderr.contains("not valid UTF-8"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(plain.stdout.is_empty());

    let json_out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .arg("--json")
        .arg("lint")
        .arg(&bad)
        .output()
        .expect("run cairnc --json");
    assert_eq!(json_out.status.code(), Some(2), "{json_out:?}");
    assert!(json_out.stderr.is_empty());
    let json = parse_json(std::str::from_utf8(&json_out.stdout).unwrap()).expect("cli json");
    assert_eq!(
        json.get("schema").and_then(Json::as_str),
        Some("cairn.cli.v1")
    );
    assert_eq!(json.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(json.get("kind").and_then(Json::as_str), Some("usage"));
    assert_eq!(json.get("command").and_then(Json::as_str), Some("lint"));
    assert!(
        json.get("message")
            .and_then(Json::as_str)
            .unwrap_or("")
            .contains("not valid UTF-8")
    );
}

#[test]
fn p2_4_protocol_trace_and_witness_enum_diagnostics() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let proto_src = r#"unit proto_enum v1
type Mode = Idle | Busy
op start() -> Mode
  budget mem <= 0B, steps <= 8
{
  return Idle;
}
op step(s: Mode) -> Mode
  budget mem <= 0B, steps <= 8
{
  return s;
}
protocol P {
  state: Mode
  init: start
  bound: 1
  step: step
  invariant always_busy: state != Idle
}
"#;
    let proto = parse_check(proto_src);
    let err = verify_program_smt(&proto, &solver).expect_err("protocol must violate invariant");
    assert!(err.contains("PROTOCOL COUNTEREXAMPLE"), "{err}");
    assert!(err.contains("state=Mode.Idle"), "{err}");
    assert!(!err.contains(": =Mode.Idle"), "{err}");

    let witness_src = r#"unit witness_enum v1
type Mode = Idle | Busy
op f(mode: Mode, a__b: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when a__b == 0 => out == 1
{
  return 0;
}
"#;
    let witness_prog = parse_check(witness_src);
    let err =
        verify_program_smt(&witness_prog, &solver).expect_err("rule must have counterexample");
    assert!(err.contains("COUNTEREXAMPLE:"), "{err}");
    assert!(err.contains("param mode = Mode."), "{err}");
    assert!(err.contains("param a__b = 0"), "{err}");
    assert!(err.contains("out = 0"), "{err}");
    assert!(!err.contains("param a.b"), "{err}");
}
