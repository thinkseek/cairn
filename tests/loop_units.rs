//! Focused regression tests for Objective 2: statically bounded `repeat N`
//! loops and local reassignment (`name = expr;`).
//!
//! These live under `tests/` (the gate's non-prod test bucket) so the
//! compiler change in `src/` stays within the production-LOC budget. They
//! exercise the public crate API exactly as a downstream consumer would.

use cairn::ast::{BinOp, Expr, Stmt};
use cairn::check::{ResolvedProgram, check_program};
use cairn::llvm::{EmitMode, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::verify::{CCodeMode, emit_native_c};

fn check(src: &str) -> Result<ResolvedProgram, String> {
    let unit = parse_unit(src).expect("parse fixture");
    check_program(vec![unit])
}

fn native_body(src: &str) -> Vec<Stmt> {
    let unit = parse_unit(src).expect("parse fixture");
    match &unit.ops[0].body {
        cairn::ast::OpBody::Native(stmts) => stmts.clone(),
        _ => panic!("native body"),
    }
}

// ============================== Parser ======================================

#[test]
fn parser_repeats_constant_u32_count_and_block_body() {
    let body = native_body(
        r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  repeat 7 {
    return 1;
  }
}
"#,
    );
    match &body[0] {
        Stmt::Repeat { count, body, .. } => {
            assert_eq!(*count, 7);
            assert_eq!(body.len(), 1);
            assert!(matches!(&body[0], Stmt::Return { .. }));
        }
        other => panic!("expected Repeat, got {other:?}"),
    }
}

#[test]
fn parser_zero_and_u32_max_repeat_bounds() {
    let zero = native_body(
        r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  repeat 0 { return 1; }
  return 0;
}
"#,
    );
    assert!(matches!(&zero[0], Stmt::Repeat { count: 0, .. }));

    let max_src = format!(
        r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{{
  repeat {} {{ return 0; }}
  return 0;
}}
"#,
        u32::MAX
    );
    let max_body = native_body(&max_src);
    assert!(matches!(
        &max_body[0],
        Stmt::Repeat {
            count: u32::MAX,
            ..
        }
    ));
}

#[test]
fn parser_assignment_is_distinct_from_equality() {
    let body = native_body(
        r#"
unit u v1
op f(x: i32) -> i32
  budget mem <= 64B, steps <= 64
{
  x = x + 1;
  return x;
}
"#,
    );
    match &body[0] {
        Stmt::Assign { name, expr, .. } => {
            assert_eq!(name, "x");
            assert!(matches!(expr, Expr::Binary { op: BinOp::Add, .. }));
        }
        other => panic!("expected Assign, got {other:?}"),
    }

    // A bare `==` expression statement is rejected, never misparsed as assign.
    assert!(
        parse_unit(
            r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  let x: i32 = 0;
  x == 1;
  return x;
}
"#
        )
        .is_err()
    );
}

#[test]
fn parser_rejects_overflowing_or_non_literal_repeat_bound() {
    let overflow = parse_unit(
        r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  repeat 4294967296 { return 0; }
  return 0;
}
"#,
    )
    .unwrap_err();
    assert!(overflow.contains("u32"), "got: {overflow}");

    let ident = parse_unit(
        r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  let n: i32 = 3;
  repeat n { return 0; }
  return 0;
}
"#,
    )
    .unwrap_err();
    assert!(ident.contains("repeat bound"), "got: {ident}");

    // A compound expression is not a literal u32 bound.
    assert!(
        parse_unit(
            r#"
unit u v1
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  repeat 3 + 1 { return 0; }
  return 0;
}
"#
        )
        .is_err()
    );
}

// ============================== Checker =====================================

/// sum5: let(1) + repeat header(1) + 5*assign(1) + return(1) = 8.
const ACC5_SRC: &str = r#"
unit loops v1
op sum5() -> i32
  budget mem <= 64B, steps <= 8
  trace forbid io
{
  let acc: i32 = 0;
  repeat 5 {
    acc = acc + 1;
  }
  return acc;
}
"#;

#[test]
fn checker_exact_boundary_budget_accepted_one_step_short_rejected() {
    check(ACC5_SRC).expect("budget exactly equals worst-case path steps");
    let under = ACC5_SRC.replace("steps <= 8", "steps <= 7");
    let err = check(&under).expect_err("one step under must be rejected");
    assert!(
        err.contains("budget violation") && err.contains("worst-case path steps 8"),
        "got: {err}"
    );
}

#[test]
fn checker_nested_repeat_multiplies_body_cost() {
    // outer 2 * (inner header 1 + 3*assign 1) + outer header 1 + let 1 + ret 1 = 11.
    let src = r#"
unit loops v1
op nested() -> i32
  budget mem <= 64B, steps <= 11
{
  let acc: i32 = 0;
  repeat 2 {
    repeat 3 { acc = acc + 1; }
  }
  return acc;
}
"#;
    check(src).expect("nested budget 11 accepted");
    let err = check(&src.replace("steps <= 11", "steps <= 10"))
        .expect_err("nested multiplication enforced");
    assert!(err.contains("worst-case path steps 11"), "got: {err}");
}

#[test]
fn checker_zero_repeat_charges_only_header() {
    // let 1 + header 1 + return 1 = 3.
    let src = r#"
unit loops v1
op zero() -> i32
  budget mem <= 64B, steps <= 3
{
  let acc: i32 = 0;
  repeat 0 { acc = acc + 1; }
  return acc;
}
"#;
    check(src).expect("repeat 0 costs only its header");
    let err = check(&src.replace("steps <= 3", "steps <= 2")).expect_err("header costs");
    assert!(err.contains("worst-case path steps 3"), "got: {err}");
}

#[test]
fn checker_u32_max_bound_multiplies_without_overflow() {
    // u32::MAX * assign(1) + let/header/return 3 = 4_294_967_298.
    let src = format!(
        r#"
unit loops v1
op huge() -> i32
  budget mem <= 64B, steps <= 1
{{
  let acc: i32 = 0;
  repeat {} {{ acc = acc + 1; }}
  return acc;
}}
"#,
        u32::MAX
    );
    let err = check(&src).expect_err("huge bound exceeds tiny budget");
    assert!(
        err.contains("worst-case path steps 4294967298"),
        "got: {err}"
    );
}

#[test]
fn checker_repeat_body_if_uses_max_branch_then_multiplies() {
    // Body worst case 2 (if stmt 1 + max assign 1); repeat 4 -> 1 + 8 = 9;
    // plus let 1 + return 1 = 11.
    let src = r#"
unit loops v1
op condloop() -> i32
  budget mem <= 64B, steps <= 11
{
  let acc: i32 = 0;
  repeat 4 {
    if acc == 0 { acc = acc + 1; } else { acc = acc + 2; }
  }
  return acc;
}
"#;
    check(src).expect("max-branch body cost multiplied");
    let err = check(&src.replace("steps <= 11", "steps <= 10")).expect_err("reject");
    assert!(err.contains("worst-case path steps 11"), "got: {err}");
}

#[test]
fn checker_assignment_target_rules() {
    let undeclared = check(
        r#"
unit loops v1
op f() -> i32
  budget mem <= 64B, steps <= 16
{
  mystery = 1;
  return 0;
}
"#,
    )
    .unwrap_err();
    assert!(
        undeclared.contains("assignment to undeclared variable `mystery`"),
        "got: {undeclared}"
    );

    let mismatch = check(
        r#"
unit loops v1
op f() -> i32
  budget mem <= 64B, steps <= 16
{
  let x: i32 = 0;
  x = true;
  return x;
}
"#,
    )
    .unwrap_err();
    assert!(
        mismatch.contains("assignment to `x` expects `I32`"),
        "got: {mismatch}"
    );

    // Parameter reassignment is allowed.
    check(
        r#"
unit loops v1
op bump(x: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  x = x + 1;
  return x;
}
"#,
    )
    .expect("parameter reassignment valid");

    // Type errors inside the loop body still surface.
    let in_loop = check(
        r#"
unit loops v1
op f() -> i32
  budget mem <= 64B, steps <= 16
{
  let acc: i32 = 0;
  repeat 2 { acc = true; }
  return acc;
}
"#,
    )
    .unwrap_err();
    assert!(in_loop.contains("assignment to `acc`"), "got: {in_loop}");

    // A `let` inside the loop must not leak to the outer scope.
    let leak = check(
        r#"
unit loops v1
op f() -> i32
  budget mem <= 64B, steps <= 32
{
  repeat 2 { let inner: i32 = 1; }
  return inner;
}
"#,
    )
    .unwrap_err();
    assert!(
        leak.contains("unknown identifier") && leak.contains("`inner`"),
        "got: {leak}"
    );
}

// ============================== LLVM IR =====================================

const LL_SRC: &str = r#"
unit loopll v1
op sum5() -> i32
  budget mem <= 64B, steps <= 8
  trace forbid io
{
  let acc: i32 = 0;
  repeat 5 { acc = acc + 1; }
  return acc;
}
"#;

fn llvm_prog() -> ResolvedProgram {
    check_program(vec![parse_unit(LL_SRC).unwrap()]).unwrap()
}

#[test]
fn llvm_verify_ir_has_counted_loop_and_body_steps() {
    let ll = emit_llvm_ir(&llvm_prog(), EmitMode::Verify);
    assert!(ll.contains("rep_cond_"), "cond:\n{ll}");
    assert!(ll.contains("rep_body_"), "body:\n{ll}");
    assert!(ll.contains("rep_exit_"), "exit:\n{ll}");
    assert!(ll.contains("icmp sge i64"), "compare:\n{ll}");
    assert!(ll.contains(", 5"), "bound:\n{ll}");
    assert!(ll.contains("add i64"), "counter inc:\n{ll}");
    // Four textual step calls (let, repeat header, assign, return); the assign
    // one is inside the body block and executes five times at runtime.
    assert_eq!(ll.matches("call void @cairn_rt_step(i64 1)").count(), 4);

    let body_start = ll.find("\nrep_body_").expect("body label def");
    let exit_start = ll.find("\nrep_exit_").expect("exit label def");
    let region = &ll[body_start..exit_start];
    assert_eq!(region.matches("call void @cairn_rt_step(i64 1)").count(), 1);
    assert!(region.contains("store i32"), "acc store:\n{region}");
}

#[test]
fn llvm_release_ir_has_clean_step_free_loop() {
    let ll = emit_llvm_ir(&llvm_prog(), EmitMode::Release);
    assert!(ll.contains("rep_cond_") && ll.contains("rep_body_") && ll.contains("rep_exit_"));
    assert!(ll.contains("icmp sge i64") && ll.contains("store i32"));
    assert!(!ll.contains("cairn_rt_step"));
    assert!(!ll.contains("cairn_rt_trace"));
}

#[test]
fn llvm_param_reassignment_stores_back_into_slot() {
    let src = r#"
unit loopassign v1
op bump(x: i32) -> i32
  budget mem <= 64B, steps <= 8
{
  x = x + 1;
  return x;
}
"#;
    let p = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    let ll = emit_llvm_ir(&p, EmitMode::Release);
    assert!(ll.contains("store i32 %p_x, ptr %slot_x"), "spill:\n{ll}");
    assert!(ll.contains("store i32 %t1, ptr %slot_x"), "reassign:\n{ll}");
}

// ===================== Portable C99 fallback ===============================

#[test]
fn c_fallback_repeat_is_counted_for_and_assigns_same_binding() {
    let prog = check(
        r#"
unit cfloop v1
op sum5() -> i32
  budget mem <= 64B, steps <= 8
{
  let acc: i32 = 0;
  repeat 5 { acc = acc + 1; }
  return acc;
}
"#,
    )
    .unwrap();
    let verify_c = emit_native_c(&prog, CCodeMode::Verify);
    // `let acc` -> _cairn_l0; loop counter -> _cairn_l1.
    assert!(
        verify_c.contains("for (int64_t _cairn_l1 = 0; _cairn_l1 < 5; _cairn_l1++) {"),
        "for:\n{verify_c}"
    );
    assert!(
        verify_c.contains(
            "_cairn_l0 = cairn_u32_to_i32((uint32_t)(_cairn_l0) + (uint32_t)(((int32_t)1)));",
        ),
        "assign:\n{verify_c}"
    );
    assert_eq!(verify_c.matches("cairn_rt_step(1);").count(), 4);

    let release_c = emit_native_c(&prog, CCodeMode::Release);
    assert!(release_c.contains("for (int64_t _cairn_l1 = 0; _cairn_l1 < 5; _cairn_l1++) {"));
    assert!(!release_c.contains("cairn_rt_step"));
}

#[test]
fn c_fallback_assigns_parameter_in_place() {
    let prog = check(
        r#"
unit cfassign v1
op bump(x: i32) -> i32
  budget mem <= 64B, steps <= 8
{
  x = x + 1;
  return x;
}
"#,
    )
    .unwrap();
    let c = emit_native_c(&prog, CCodeMode::Release);
    assert!(c.contains("cairn_cfassign__bump(int32_t x)"), "sig:\n{c}");
    assert!(
        c.contains("x = cairn_u32_to_i32((uint32_t)(x) + (uint32_t)(((int32_t)1)));"),
        "assign:\n{c}"
    );
}
