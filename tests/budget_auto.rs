//! Integration tests for `budget auto` static tight-bound inference, explicit
//! tight-bound hints, and the SMT `TAUTOLOGICAL RULE` fix hint.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::ast::OpDecl;
use cairn::check::{
    MAX_AUTO_BUDGET_MEM_BYTES, MAX_AUTO_BUDGET_STEPS, ResolvedProgram, check_program,
};
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_budget_auto_{label}_{}_{id}",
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

fn check(src: &str) -> Result<ResolvedProgram, String> {
    let unit = parse_unit(src).expect("parse fixture");
    check_program(vec![unit])
}

fn op_in<'a>(prog: &'a ResolvedProgram, unit_name: &str, op_name: &str) -> &'a OpDecl {
    let unit = prog
        .units
        .iter()
        .find(|u| u.name == unit_name)
        .expect("unit exists");
    unit.ops
        .iter()
        .find(|o| o.name == op_name)
        .expect("op exists")
}

fn run_cairnc(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn cairnc")
}

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed (code={:?}):\nSTDOUT:\n{}\nSTDERR:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn budget_auto_leaf_materializes_tight_bound_and_matches_explicit_ir() {
    let auto_src = r#"
unit auto_leaf v1
op leaf(x: i32) -> i32
  budget auto
{
  return x;
}
"#;
    let explicit_src = r#"
unit auto_leaf v1
op leaf(x: i32) -> i32
  budget mem <= 0B, steps <= 1
{
  return x;
}
"#;
    let auto_prog = check(auto_src).expect("auto leaf checks");
    let op = op_in(&auto_prog, "auto_leaf", "leaf");
    assert!(op.budget_auto);
    assert_eq!(op.budget.mem_bytes, 0);
    assert_eq!(op.budget.steps, 1);

    let explicit_prog = check(explicit_src).expect("explicit leaf checks");
    let explicit_op = op_in(&explicit_prog, "auto_leaf", "leaf");
    assert!(!explicit_op.budget_auto);
    assert_eq!(op.budget, explicit_op.budget);

    let (auto_ir, auto_hash) = emit_canonical_ir(&auto_prog);
    let (explicit_ir, explicit_hash) = emit_canonical_ir(&explicit_prog);
    assert_eq!(auto_ir, explicit_ir);
    assert_eq!(auto_hash, explicit_hash);
}

#[test]
fn budget_auto_resolves_multi_hop_call_chain_regardless_of_declaration_order() {
    let src = r#"
unit chain v1
op a(x: i32) -> i32
  budget auto
{
  return b(x);
}
op b(x: i32) -> i32
  budget auto
{
  return c(x);
}
op c(x: i32) -> i32
  budget auto
{
  return x;
}
"#;
    let prog = check(src).expect("chain checks");
    let a = op_in(&prog, "chain", "a");
    let b = op_in(&prog, "chain", "b");
    let c = op_in(&prog, "chain", "c");
    assert_eq!((a.budget.mem_bytes, a.budget.steps), (0, 3));
    assert_eq!((b.budget.mem_bytes, b.budget.steps), (0, 2));
    assert_eq!((c.budget.mem_bytes, c.budget.steps), (0, 1));
    assert!(a.budget_auto && b.budget_auto && c.budget_auto);
}

#[test]
fn budget_auto_composes_with_explicit_callee_budgets_in_both_directions() {
    let src = r#"
unit compose v1
op alloc(x: i32) -> i32
  budget mem <= 32B, steps <= 1
{
  return x;
}
op caller_auto(x: i32) -> i32
  budget auto
{
  let y: i32 = alloc(x);
  return y;
}
op caller_explicit(x: i32) -> i32
  budget mem <= 32B, steps <= 5
{
  let y: i32 = caller_auto(x);
  return y;
}
"#;
    let prog = check(src).expect("compose checks");
    let auto_op = op_in(&prog, "compose", "caller_auto");
    assert_eq!((auto_op.budget.mem_bytes, auto_op.budget.steps), (32, 3));
    let explicit_op = op_in(&prog, "compose", "caller_explicit");
    assert_eq!(
        (explicit_op.budget.mem_bytes, explicit_op.budget.steps),
        (32, 5)
    );
}

#[test]
fn budget_auto_handles_structs_and_bounded_repeat_loops() {
    let src = r#"
unit shapes v1
type Pair = { x: i32, flag: bool }
op make(x: i32) -> Pair
  budget auto
{
  return Pair { x: x, flag: x > 0 };
}
op use_pair(x: i32) -> i32
  budget auto
{
  let p: Pair = make(x);
  return p.x;
}
op loop_sum(x: i32) -> i32
  budget auto
{
  repeat 10 {
    x = x + 1;
  }
  return x;
}
"#;
    let prog = check(src).expect("struct/loop checks");
    let make = op_in(&prog, "shapes", "make");
    assert_eq!((make.budget.mem_bytes, make.budget.steps), (0, 1));
    let use_pair = op_in(&prog, "shapes", "use_pair");
    assert_eq!((use_pair.budget.mem_bytes, use_pair.budget.steps), (0, 3));
    let loop_sum = op_in(&prog, "shapes", "loop_sum");
    assert_eq!((loop_sum.budget.mem_bytes, loop_sum.budget.steps), (0, 12));
}

#[test]
fn budget_auto_works_on_protocol_init_and_step_ops() {
    let src = r#"
unit autoproto v1
type Counter = { n: i32, ok: bool }
op init_counter() -> Counter
  budget auto
{
  return Counter { n: 0, ok: true };
}
op inc_counter(s: Counter) -> Counter
  budget auto
{
  let n2: i32 = s.n + 1;
  return Counter { n: n2, ok: true };
}
protocol CounterProto {
  state: Counter
  init: init_counter
  bound: 4
  step: inc_counter
  invariant non_negative: state.n >= 0
  invariant always_ok: state.ok
}
"#;
    let prog = check(src).expect("protocol auto checks");
    let init = op_in(&prog, "autoproto", "init_counter");
    assert_eq!((init.budget.mem_bytes, init.budget.steps), (0, 1));
    let inc = op_in(&prog, "autoproto", "inc_counter");
    assert_eq!((inc.budget.mem_bytes, inc.budget.steps), (0, 2));
    assert_eq!(prog.units[0].protocols.len(), 1);
}

#[test]
fn budget_auto_rejects_ops_exceeding_hard_safety_caps() {
    let steps_src = r#"
unit cap v1
op too_big(x: i32) -> i32
  budget auto
{
  repeat 5000 {
    x = x + 1;
  }
  return x;
}
"#;
    let err = check(steps_src).expect_err("step cap must fail closed");
    assert!(
        err.contains("hard safety cap"),
        "expected safety cap diagnostic, got: {err}"
    );
    assert!(
        err.contains(&format!("steps <= {MAX_AUTO_BUDGET_STEPS}")),
        "expected step cap bound in: {err}"
    );

    let mem_src = r#"
unit cap v1
op big(x: i32) -> i32
  budget mem <= 65537B, steps <= 1
{
  return x;
}
op caller(x: i32) -> i32
  budget auto
{
  return big(x);
}
"#;
    let err = check(mem_src).expect_err("memory cap must fail closed");
    assert!(
        err.contains("hard safety cap")
            && err.contains(&format!("mem <= {MAX_AUTO_BUDGET_MEM_BYTES}B")),
        "expected memory cap diagnostic, got: {err}"
    );

    let extern_src = r#"
unit cap v1
op extern "c" ext as "ext_sym"(x: i32) -> i32
  budget auto
"#;
    let err = check(extern_src).expect_err("auto on extern must fail closed");
    assert!(
        err.contains("`budget auto` cannot be statically inferred for extern op"),
        "expected extern auto diagnostic, got: {err}"
    );
}

#[test]
fn explicit_budget_violation_includes_exact_tight_bound_hint() {
    let mem_src = r#"
unit hints v1
op helper(x: i32) -> i32
  budget mem <= 16B, steps <= 2
{
  return x;
}
op caller(x: i32) -> i32
  budget mem <= 10B, steps <= 1
{
  let r: i32 = helper(x);
  return r;
}
"#;
    let err = check(mem_src).expect_err("under-declared mem budget must fail");
    assert!(
        err.contains("budget violation in hints.caller: declared mem <= 10 < required 16"),
        "got: {err}"
    );
    assert!(
        err.contains(
            "hint: minimum tight budget is `budget mem <= 16B, steps <= 4` (or use `budget auto`)"
        ),
        "expected tight-bound hint, got: {err}"
    );

    let steps_src = mem_src.replace(
        "budget mem <= 10B, steps <= 1",
        "budget mem <= 16B, steps <= 3",
    );
    let err = check(&steps_src).expect_err("under-declared steps budget must fail");
    assert!(
        err.contains("budget violation in hints.caller: declared steps <= 3 < required 4"),
        "got: {err}"
    );
    assert!(
        err.contains(
            "hint: minimum tight budget is `budget mem <= 16B, steps <= 4` (or use `budget auto`)"
        ),
        "expected tight-bound hint, got: {err}"
    );
}

#[cfg(unix)]
#[test]
fn smt_tautological_rule_includes_out_constraint_hint() {
    use std::os::unix::fs::PermissionsExt;

    use cairn::smt::{SmtSolver, verify_program_smt};

    let tmp = TempDir::new("taut_hint");
    let solver_path = tmp.path().join("z3");
    let script = "#!/bin/sh\ncat >/dev/null\nprintf 'unsat\\nsat\\nunsat\\n'\n";
    fs::write(&solver_path, script).expect("write fake z3");
    let mut perms = fs::metadata(&solver_path).expect("stat").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&solver_path, perms).expect("chmod");

    let solver = SmtSolver {
        name: "z3",
        path: solver_path,
    };
    let prog = check(
        r#"
unit taut_hint v1
op drift(a: i32, b: i32) -> i32
  budget auto
  rule when a > 0 => (out + 1) - 1 == out
{
  return a * b;
}
"#,
    )
    .expect("tautology fixture checks");

    let err = verify_program_smt(&prog, &solver).expect_err("tautological rule must fail");
    assert!(
        err.contains("TAUTOLOGICAL RULE:"),
        "expected TAUTOLOGICAL RULE prefix, got: {err}"
    );
    assert!(
        err.contains("hint: the assertion must constrain the returned `out`"),
        "expected out-constraint hint, got: {err}"
    );
}

#[test]
fn budget_auto_builds_emits_verifies_and_lints_cleanly() {
    let dir = TempDir::new("cli");
    let src = r#"
unit autodemo v1
type Mode = Idle | Busy
type State = { mode: Mode, count: i32, ok: bool }

op helper(x: i32) -> i32
  budget auto
{
  return x + 1;
}

op init_state() -> State
  budget auto
{
  return State { mode: Mode.Idle, count: 0, ok: true };
}

op advance(s: State) -> State
  budget auto
{
  let c: i32 = helper(s.count);
  return State { count: c, ..s };
}

op sum_loop(x: i32) -> i32
  budget auto
{
  repeat 4 {
    x = helper(x);
  }
  return x;
}

protocol DemoProto {
  state: State
  init: init_state
  bound: 3
  step: advance
  invariant count_non_negative: state.count >= 0
  invariant ok_always: state.ok
}
"#;
    let ca = dir.path().join("autodemo.ca");
    fs::write(&ca, src).expect("write .ca");

    let lint = run_cairnc(dir.path(), &["lint", ca.to_str().unwrap(), "--json"]);
    assert_ok(&lint, "cairnc lint auto program");
    assert!(
        lint.stderr.is_empty(),
        "lint wrote stderr: {}",
        String::from_utf8_lossy(&lint.stderr)
    );
    let lint_json: Json =
        parse_json(std::str::from_utf8(&lint.stdout).expect("utf8")).expect("parse lint json");
    assert_eq!(lint_json.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(lint_json.get("warnings"), Some(&Json::Array(Vec::new())));

    let out_dir = dir.path().join("out");
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            ca.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--emit-go",
            "--go-package",
            "autodemo",
            "--json",
        ],
    );
    assert_ok(&build, "cairnc build auto program");
    assert!(out_dir.join("cairn_verified.rs").is_file());
    assert!(out_dir.join("cairn_verified.go").is_file());
    assert!(out_dir.join("cairn.ir.json").is_file());
    assert!(out_dir.join("cairn.proof.json").is_file());

    let ir_text = fs::read_to_string(out_dir.join("cairn.ir.json")).expect("read ir");
    let ir: Json = parse_json(&ir_text).expect("parse ir");
    let ops = ir
        .get("units")
        .and_then(Json::as_array)
        .and_then(|units| units.first())
        .and_then(|unit| unit.get("ops"))
        .and_then(Json::as_array)
        .expect("ir ops");
    let budget_of = |name: &str| -> (u64, u64) {
        let op = ops
            .iter()
            .find(|o| o.get("name").and_then(Json::as_str) == Some(name))
            .expect("op in ir");
        let budget = op.get("budget").expect("budget");
        let mem = match budget.get("mem_bytes") {
            Some(Json::Number(v)) => *v as u64,
            other => panic!("unexpected mem_bytes: {other:?}"),
        };
        let steps = match budget.get("steps") {
            Some(Json::Number(v)) => *v as u64,
            other => panic!("unexpected steps: {other:?}"),
        };
        (mem, steps)
    };
    assert_eq!(budget_of("helper"), (0, 1));
    assert_eq!(budget_of("init_state"), (0, 1));
    assert_eq!(budget_of("advance"), (0, 3));
    assert_eq!(budget_of("sum_loop"), (0, 10));

    let proof_verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            out_dir.join("cairn.proof.json").to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            dir.path().to_str().unwrap(),
            "--json",
        ],
    );
    assert_ok(&proof_verify, "cairnc proof verify auto program");
    let pv: Json = parse_json(std::str::from_utf8(&proof_verify.stdout).expect("utf8"))
        .expect("parse proof verify json");
    assert_eq!(pv.get("ok"), Some(&Json::Bool(true)));
}
