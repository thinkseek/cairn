//! Regression suite for parallel/batched SMT verification and deeper zero-ambiguity
//! semantic checks: SMT DEAD BRANCH detection, vacuous-protocol base probe,
//! rule-totality lint, duplicate rules, shadowed else-if, and static dead branches.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::smt::{SmtSolver, check_op_rule_totality, find_smt_solver, verify_program_smt};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_audit195_{label}_{}_{id}",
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

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

fn check_err(src: &str) -> String {
    match parse_unit(src) {
        Ok(unit) => check_program(vec![unit]).expect_err("must fail check"),
        Err(e) => e,
    }
}

#[cfg(unix)]
fn fake_solver(dir: &TempDir, script_body: &str) -> SmtSolver {
    use std::os::unix::fs::PermissionsExt;
    let path = dir.path().join("z3");
    fs::write(&path, format!("#!/bin/sh\ncat >/dev/null\n{script_body}\n")).expect("write fake");
    let mut perms = fs::metadata(&path).expect("stat").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&path, perms).expect("chmod");
    SmtSolver { name: "z3", path }
}

#[test]
fn smt_dead_branch_after_early_return_and_contradictory_guard_fail_closed() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let dead_after_return = r#"unit deadbranch v1
op clamp2(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when x >= 0 => out >= 0
{
  if x > 10 {
    return 1;
  }
  if x > 20 {
    return 2;
  }
  return 0;
}
"#;
    let prog = parse_check(dead_after_return);
    let err = verify_program_smt(&prog, &solver).expect_err("unreachable branch must fail SMT");
    assert!(
        err.contains("DEAD BRANCH:")
            && err.contains("unreachable `then` branch")
            && err.contains("clamp2"),
        "expected DEAD BRANCH diagnostic, got:\n{err}"
    );

    let contradictory = r#"unit deadguard v1
op guard(a: bool, b: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when b >= 0 => out >= 0
{
  if a && !a {
    return 1;
  }
  return b;
}
"#;
    let prog2 = parse_check(contradictory);
    let err2 = verify_program_smt(&prog2, &solver).expect_err("contradictory guard must fail SMT");
    assert!(
        err2.contains("DEAD BRANCH:"),
        "expected DEAD BRANCH diagnostic, got:\n{err2}"
    );

    let live = r#"unit livebranch v1
op pick(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when true => out >= 0
{
  if x > 10 {
    return 1;
  } else {
    return 0;
  }
}
"#;
    let prog3 = parse_check(live);
    verify_program_smt(&prog3, &solver).expect("reachable then/else branches must pass");
}

#[test]
fn static_dead_branch_duplicate_rules_and_shadowed_else_if_are_rejected() {
    let err = check_err(
        r#"unit static_v1 v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  if false {
    return 1;
  }
  return 0;
}
"#,
    );
    assert!(err.contains("DEAD BRANCH:"), "got: {err}");

    let err = check_err(
        r#"unit static_v2 v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  if x == x {
    return 0;
  } else {
    return 1;
  }
}
"#,
    );
    assert!(err.contains("DEAD BRANCH:"), "got: {err}");

    let err = check_err(
        r#"unit static_dup v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x > 0 => out > 0
  rule when x > 0 => out > 0
{
  return x;
}
"#,
    );
    assert!(err.contains("duplicate rule clause"), "got: {err}");

    let err = check_err(
        r#"unit static_shadow v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  if x > 0 {
    return 1;
  } else if x > 0 {
    return 2;
  }
  return 0;
}
"#,
    );
    assert!(
        err.contains("shadowed `else if` condition") && err.contains("can never be taken"),
        "got: {err}"
    );

    let err = check_err(
        r#"unit static_proto v1
type S = { x: i32 }
op init() -> S
  budget mem <= 0B, steps <= 8
{
  return S { x: 0 };
}
protocol P {
  state: S
  init: init
  bound: 1
  invariant keep: state.x >= 0
}
"#,
    );
    assert!(
        err.contains("protocol") && err.contains("step"),
        "got: {err}"
    );

    let err = check_err(
        r#"unit static_proto_inv v1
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
  bound: 1
  step: step
}
"#,
    );
    assert!(
        err.contains("protocol") && err.contains("invariant"),
        "got: {err}"
    );
}

#[cfg(unix)]
#[test]
fn protocol_base_constraint_vacuity_probe_rejects_unsat_init_guards() {
    let tmp = TempDir::new("vacproto");
    let src = r#"unit vacproto v1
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
  bound: 1
  step: step
  invariant nonneg: state.x >= 0
}
"#;
    let prog = parse_check(src);
    // bound=1, one invariant: 2 BMC checks + joint induction + taut probe + base probe.
    let vacuous = fake_solver(&tmp, "printf 'unsat\\nunsat\\nunsat\\nsat\\nunsat\\n'");
    let err = verify_program_smt(&prog, &vacuous)
        .expect_err("unsat base constraints must reject the protocol");
    assert!(
        err.contains("VACUOUS PROTOCOL:")
            && err.contains("initial state and guard constraints are unsatisfiable"),
        "expected VACUOUS PROTOCOL diagnostic, got:\n{err}"
    );
    let tmp_healthy = TempDir::new("vacproto_healthy");
    let healthy = fake_solver(
        &tmp_healthy,
        "printf 'unsat\\nunsat\\nunsat\\nsat\\nsat\\n'",
    );
    let report = verify_program_smt(&prog, &healthy).expect("satisfiable base constraints pass");
    assert_eq!(report.proved_protocols, 1);
    assert_eq!(report.proved_protocol_invariants, 1);
}

#[test]
fn totality_check_reports_exact_uncovered_witness_and_accepts_total_rules() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let partial = parse_check(
        r#"unit partial v1
op sign(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x > 0 => out == 1
  rule when x < 0 => out == -1
{
  if x > 0 {
    return 1;
  }
  if x < 0 {
    return -1;
  }
  return 0;
}
"#,
    );
    let unit = &partial.units[0];
    let op = &unit.ops[0];
    let witness = check_op_rule_totality(&partial, unit, op, &solver)
        .expect("totality query must run")
        .expect("partial rules leave x == 0 uncovered");
    assert!(
        witness.contains("param x = 0"),
        "expected exact uncovered witness x = 0, got:\n{witness}"
    );

    let total = parse_check(
        r#"unit total v1
op absish(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out >= 0
  rule when x < 0 => out > 0
{
  if x >= 0 {
    return x;
  }
  return 0 - x;
}
"#,
    );
    let unit = &total.units[0];
    let op = &unit.ops[0];
    assert_eq!(
        check_op_rule_totality(&total, unit, op, &solver).expect("totality query"),
        None,
        "total rules must report no uncovered witness"
    );
}

#[test]
fn lint_check_total_rules_is_opt_in_and_emits_witness() {
    if find_smt_solver().is_none() {
        return;
    }
    let dir = TempDir::new("linttotal");
    let src = r#"unit linttotal v1
op sign(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x > 0 => out == 1
  rule when x < 0 => out == -1
{
  if x > 0 {
    return 1;
  }
  if x < 0 {
    return -1;
  }
  return 0;
}
"#;
    let ca = dir.path().join("sign.ca");
    fs::write(&ca, src).expect("write ca");

    let default = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .args(["lint", ca.to_str().unwrap(), "--json"])
        .output()
        .expect("run default lint");
    assert!(
        default.status.success(),
        "default lint must stay clean: {}",
        String::from_utf8_lossy(&default.stdout)
    );
    let default_json = parse_json(std::str::from_utf8(&default.stdout).unwrap()).expect("json");
    assert_eq!(default_json.get("warnings"), Some(&Json::Array(Vec::new())));

    let strict = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .args([
            "lint",
            ca.to_str().unwrap(),
            "--check-total-rules",
            "--json",
        ])
        .output()
        .expect("run totality lint");
    assert_eq!(strict.status.code(), Some(3));
    let report = parse_json(std::str::from_utf8(&strict.stdout).unwrap()).expect("json");
    assert_eq!(report.get("ok"), Some(&Json::Bool(false)));
    let warnings = report
        .get("warnings")
        .and_then(Json::as_array)
        .expect("warnings array");
    assert!(
        warnings.iter().any(|w| {
            w.get("code").and_then(Json::as_str) == Some("uncovered_rule")
                && w.get("message")
                    .and_then(Json::as_str)
                    .is_some_and(|m| m.contains("param x = 0"))
        }),
        "expected uncovered_rule warning with witness, got: {report:?}"
    );
}

#[test]
fn parallel_smt_reports_deterministic_first_error_by_unit_op_order() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let src = r#"unit multi_fail v1
op first(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x == 0 => out == 1
{
  return 0;
}
op second(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x == 0 => out == 2
{
  return 0;
}
"#;
    let prog = parse_check(src);
    for _ in 0..3 {
        let err = verify_program_smt(&prog, &solver).expect_err("both ops violate their rule");
        assert!(
            err.contains("op: multi_fail.first"),
            "first error must deterministically come from multi_fail.first, got:\n{err}"
        );
    }
}
