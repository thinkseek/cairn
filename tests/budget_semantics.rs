//! Integration tests for Objective 9: overflow-safe additive budget algebra
//! with exact worst-case accounting and typed diagnostics.

use cairn::ast::{Budget, Expr, OpBody, OpDecl, Span, Stmt, TypeRef};
use cairn::check::{
    BudgetCost, BudgetDimension, BudgetError, ResolvedProgram, check_op_budget, check_program,
    expr_budget, worst_case_path_budget,
};
use cairn::parser::parse_unit;

fn check(src: &str) -> Result<ResolvedProgram, String> {
    let unit = parse_unit(src).expect("parse fixture");
    check_program(vec![unit])
}

fn check_units(srcs: &[&str]) -> Result<ResolvedProgram, String> {
    let units = srcs
        .iter()
        .map(|s| parse_unit(s).expect("parse fixture"))
        .collect();
    check_program(units)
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

fn unit_in<'a>(prog: &'a ResolvedProgram, unit_name: &str) -> &'a cairn::ast::Unit {
    prog.units
        .iter()
        .find(|u| u.name == unit_name)
        .expect("unit exists")
}

fn sp() -> Span {
    Span { line: 1, col: 1 }
}

#[test]
fn budget_error_messages_match_contract() {
    let under_mem = BudgetError::UnderDeclared {
        dimension: BudgetDimension::Memory,
        unit: "alpha".into(),
        op: "run".into(),
        declared: 15,
        required: 16,
    };
    assert_eq!(
        under_mem.message(),
        "budget violation in alpha.run: declared mem <= 15 < required 16"
    );

    let under_steps = BudgetError::UnderDeclared {
        dimension: BudgetDimension::Steps,
        unit: "alpha".into(),
        op: "run".into(),
        declared: 7,
        required: 8,
    };
    assert_eq!(
        under_steps.message(),
        "budget violation in alpha.run: declared steps <= 7 < required 8"
    );

    let overflow_mem = BudgetError::Overflow {
        dimension: BudgetDimension::Memory,
        unit: "alpha".into(),
        op: "boom".into(),
    };
    assert_eq!(overflow_mem.message(), "budget overflow in alpha.boom: mem");

    let overflow_steps = BudgetError::Overflow {
        dimension: BudgetDimension::Steps,
        unit: "alpha".into(),
        op: "boom".into(),
    };
    assert_eq!(
        overflow_steps.message(),
        "budget overflow in alpha.boom: steps"
    );
}

#[test]
fn exact_equality_passes_and_one_below_fails_for_mem_and_steps() {
    // callee: mem 10, steps 5
    // caller: let (1 + 5 = 6) + return (1) => mem 10, steps 7.
    let src = r#"
unit exact v1
op helper(x: i32) -> i32
  budget mem <= 10B, steps <= 5
{
  return x;
}
op caller(x: i32) -> i32
  budget mem <= 10B, steps <= 7
{
  let r: i32 = helper(x);
  return r;
}
"#;
    let prog = check(src).expect("exact budget equality must pass");
    let u = unit_in(&prog, "exact");
    let op = op_in(&prog, "exact", "caller");
    assert_eq!(
        check_op_budget(&prog, u, op),
        Ok(BudgetCost {
            mem_bytes: 10,
            steps: 7
        })
    );

    let under_mem = src.replace(
        "budget mem <= 10B, steps <= 7",
        "budget mem <= 9B, steps <= 7",
    );
    let err_mem = check(&under_mem).expect_err("mem one unit below must fail");
    assert!(
        err_mem.contains("budget violation in exact.caller: declared mem <= 9 < required 10"),
        "got: {err_mem}"
    );
    let mut mem_op = op.clone();
    mem_op.budget.mem_bytes = 9;
    assert_eq!(
        check_op_budget(&prog, u, &mem_op),
        Err(BudgetError::UnderDeclared {
            dimension: BudgetDimension::Memory,
            unit: "exact".into(),
            op: "caller".into(),
            declared: 9,
            required: 10,
        })
    );

    let under_steps = src.replace(
        "budget mem <= 10B, steps <= 7",
        "budget mem <= 10B, steps <= 6",
    );
    let err_steps = check(&under_steps).expect_err("steps one unit below must fail");
    assert!(
        err_steps.contains("budget violation in exact.caller: declared steps <= 6 < required 7"),
        "got: {err_steps}"
    );
    let mut step_op = op.clone();
    step_op.budget.steps = 6;
    assert_eq!(
        check_op_budget(&prog, u, &step_op),
        Err(BudgetError::UnderDeclared {
            dimension: BudgetDimension::Steps,
            unit: "exact".into(),
            op: "caller".into(),
            declared: 6,
            required: 7,
        })
    );
}

#[test]
fn repeat_million_over_large_callee_overflows_instead_of_clamping() {
    // 1_000_000 * 100_000_000_000_000 = 1e20 > u64::MAX (~1.84e19).
    let mem_src = r#"
unit ovf v1
op big_mem(x: i32) -> i32
  budget mem <= 100000000000000B, steps <= 1
{
  return x;
}
op blow_mem(x: i32) -> i32
  budget mem <= 100000000000000B, steps <= 10000000
{
  repeat 1000000 {
    x = big_mem(x);
  }
  return x;
}
"#;
    let err = check(mem_src).expect_err("repeat mem overflow must fail statically");
    assert!(
        err.contains("budget overflow in ovf.blow_mem: mem"),
        "got: {err}"
    );

    // Even when the caller declares u64::MAX, overflow is an error (never clamped).
    let base_mem_prog = check(
        r#"
unit ovf v1
op big_mem(x: i32) -> i32
  budget mem <= 100000000000000B, steps <= 1
{
  return x;
}
"#,
    )
    .unwrap();
    let u = unit_in(&base_mem_prog, "ovf");
    let mem_stmts = vec![
        Stmt::Repeat {
            count: 1_000_000,
            body: vec![Stmt::Assign {
                name: "x".into(),
                expr: Expr::Call {
                    callee: "big_mem".into(),
                    args: vec![Expr::Ident("x".into())],
                },
                span: sp(),
            }],
            span: sp(),
        },
        Stmt::Return {
            expr: Expr::Ident("x".into()),
            span: sp(),
        },
    ];
    assert_eq!(
        worst_case_path_budget(&base_mem_prog, u, "blow_mem", &mem_stmts),
        Err(BudgetError::Overflow {
            dimension: BudgetDimension::Memory,
            unit: "ovf".into(),
            op: "blow_mem".into(),
        })
    );
    let max_mem_op = OpDecl {
        name: "blow_mem".into(),
        params: Vec::new(),
        ret: TypeRef::I32,
        budget: Budget {
            mem_bytes: u64::MAX,
            steps: u64::MAX,
        },
        budget_auto: false,
        budget_ceiling: None,
        traces: Vec::new(),
        rules: Vec::new(),
        body: OpBody::Native(mem_stmts),
        is_contract_stub: false,
        span: sp(),
    };
    assert_eq!(
        check_op_budget(&base_mem_prog, u, &max_mem_op),
        Err(BudgetError::Overflow {
            dimension: BudgetDimension::Memory,
            unit: "ovf".into(),
            op: "blow_mem".into(),
        })
    );

    // Same for steps dimension.
    let step_src = r#"
unit ovf v1
op big_steps(x: i32) -> i32
  budget mem <= 0B, steps <= 100000000000000
{
  return x;
}
op blow_steps(x: i32) -> i32
  budget mem <= 0B, steps <= 100000000000000
{
  repeat 1000000 {
    x = big_steps(x);
  }
  return x;
}
"#;
    let err = check(step_src).expect_err("repeat steps overflow must fail statically");
    assert!(
        err.contains("budget overflow in ovf.blow_steps: steps"),
        "got: {err}"
    );

    let base_step_prog = check(
        r#"
unit ovf v1
op big_steps(x: i32) -> i32
  budget mem <= 0B, steps <= 100000000000000
{
  return x;
}
"#,
    )
    .unwrap();
    let u = unit_in(&base_step_prog, "ovf");
    let step_stmts = vec![
        Stmt::Repeat {
            count: 1_000_000,
            body: vec![Stmt::Assign {
                name: "x".into(),
                expr: Expr::Call {
                    callee: "big_steps".into(),
                    args: vec![Expr::Ident("x".into())],
                },
                span: sp(),
            }],
            span: sp(),
        },
        Stmt::Return {
            expr: Expr::Ident("x".into()),
            span: sp(),
        },
    ];
    let max_step_op = OpDecl {
        name: "blow_steps".into(),
        params: Vec::new(),
        ret: TypeRef::I32,
        budget: Budget {
            mem_bytes: u64::MAX,
            steps: u64::MAX,
        },
        budget_auto: false,
        budget_ceiling: None,
        traces: Vec::new(),
        rules: Vec::new(),
        body: OpBody::Native(step_stmts),
        is_contract_stub: false,
        span: sp(),
    };
    assert_eq!(
        check_op_budget(&base_step_prog, u, &max_step_op),
        Err(BudgetError::Overflow {
            dimension: BudgetDimension::Steps,
            unit: "ovf".into(),
            op: "blow_steps".into(),
        })
    );

    // Additive overflow in expr_budget (two calls whose declared budgets exceed u64::MAX).
    let mut huge_prog = check(
        r#"
unit ovf v1
op half(x: i32) -> i32
  budget mem <= 0B, steps <= 1
{
  return x;
}
"#,
    )
    .unwrap();
    huge_prog.units[0].ops[0].budget = Budget {
        mem_bytes: u64::MAX / 2 + 1,
        steps: 1,
    };
    let add_expr = Expr::Binary {
        op: cairn::ast::BinOp::Add,
        lhs: Box::new(Expr::Call {
            callee: "half".into(),
            args: vec![Expr::Int(1)],
        }),
        rhs: Box::new(Expr::Call {
            callee: "half".into(),
            args: vec![Expr::Int(2)],
        }),
    };
    assert_eq!(
        expr_budget(&huge_prog, unit_in(&huge_prog, "ovf"), "sum", &add_expr),
        Err(BudgetError::Overflow {
            dimension: BudgetDimension::Memory,
            unit: "ovf".into(),
            op: "sum".into(),
        })
    );

    // Nested pure-statement repeat overflow: 1_000_000_000^3 > u64::MAX steps.
    let nested_pure_src = r#"
unit ovf v1
op triple_loop(x: i32) -> i32
  budget mem <= 0B, steps <= 100
{
  repeat 1000000000 {
    repeat 1000000000 {
      repeat 1000000000 {
        x = x + 1;
      }
    }
  }
  return x;
}
"#;
    let err = check(nested_pure_src).expect_err("nested repeat step overflow must fail");
    assert!(
        err.contains("budget overflow in ovf.triple_loop: steps"),
        "got: {err}"
    );
}

#[test]
fn nested_if_takes_max_branch_not_sum() {
    // cond_fn: mem 3, steps 2
    // a: mem 50, steps 4
    // b: mem 10, steps 30
    // c: mem 40, steps 12
    //
    // inner if (in then):
    //   cond 0 + 1
    //   then: return a(x) => mem 50, steps 5
    //   else: return b(x) => mem 10, steps 31
    //   inner max => mem 50, steps 32 (sum would be mem 60, steps 37)
    //
    // outer if:
    //   cond: cond_fn(x) => mem 3, steps 2
    //   stmt: +1 step
    //   then: inner => mem 50, steps 32
    //   else: return c(x) => mem 40, steps 13
    //   max(then, else) => mem 50, steps 32 (sum would be mem 90, steps 45)
    //
    // total => mem 3 + 50 = 53, steps 2 + 1 + 32 = 35.
    let src = r#"
unit branching v1
op cond_fn(x: i32) -> bool
  budget mem <= 3B, steps <= 2
{
  return x > 0;
}
op a(x: i32) -> i32
  budget mem <= 50B, steps <= 4
{
  return x;
}
op b(x: i32) -> i32
  budget mem <= 10B, steps <= 30
{
  return x;
}
op c(x: i32) -> i32
  budget mem <= 40B, steps <= 12
{
  return x;
}
op pick(x: i32, flag: bool) -> i32
  budget mem <= 53B, steps <= 35
{
  if cond_fn(x) {
    if flag {
      return a(x);
    } else {
      return b(x);
    }
  } else {
    return c(x);
  }
}
"#;
    let prog = check(src).expect("max-branch budget must pass");
    assert_eq!(
        check_op_budget(
            &prog,
            unit_in(&prog, "branching"),
            op_in(&prog, "branching", "pick")
        ),
        Ok(BudgetCost {
            mem_bytes: 53,
            steps: 35
        })
    );

    let under_mem = src.replace(
        "budget mem <= 53B, steps <= 35",
        "budget mem <= 52B, steps <= 35",
    );
    let err_mem = check(&under_mem).expect_err("mem 52 < 53 must fail");
    assert!(
        err_mem.contains("budget violation in branching.pick: declared mem <= 52 < required 53"),
        "got: {err_mem}"
    );

    let under_steps = src.replace(
        "budget mem <= 53B, steps <= 35",
        "budget mem <= 53B, steps <= 34",
    );
    let err_steps = check(&under_steps).expect_err("steps 34 < 35 must fail");
    assert!(
        err_steps
            .contains("budget violation in branching.pick: declared steps <= 34 < required 35"),
        "got: {err_steps}"
    );
}

#[test]
fn sequential_and_nested_calls_add_both_callee_budgets() {
    // f: mem 12, steps 7
    // g: mem 30, steps 11
    //
    // seq: let a = f(x) (12, 8) + let b = g(a) (30, 12) + return b (0, 1) => (42, 21)
    // expr_sum: return f(x) + g(x) => (42, 19)
    // nested: return g(f(x)) => (42, 19)
    let src = r#"
unit calls v1
op f(x: i32) -> i32
  budget mem <= 12B, steps <= 7
{
  return x + 1;
}
op g(x: i32) -> i32
  budget mem <= 30B, steps <= 11
{
  return x + 2;
}
op seq(x: i32) -> i32
  budget mem <= 42B, steps <= 21
{
  let a: i32 = f(x);
  let b: i32 = g(a);
  return b;
}
op expr_sum(x: i32) -> i32
  budget mem <= 42B, steps <= 19
{
  return f(x) + g(x);
}
op nested(x: i32) -> i32
  budget mem <= 42B, steps <= 19
{
  return g(f(x));
}
"#;
    let prog = check(src).expect("sequential, binary, and nested calls must pass at exact sum");
    let u = unit_in(&prog, "calls");
    assert_eq!(
        check_op_budget(&prog, u, op_in(&prog, "calls", "seq")),
        Ok(BudgetCost {
            mem_bytes: 42,
            steps: 21
        })
    );
    assert_eq!(
        check_op_budget(&prog, u, op_in(&prog, "calls", "expr_sum")),
        Ok(BudgetCost {
            mem_bytes: 42,
            steps: 19
        })
    );
    assert_eq!(
        check_op_budget(&prog, u, op_in(&prog, "calls", "nested")),
        Ok(BudgetCost {
            mem_bytes: 42,
            steps: 19
        })
    );

    let err_mem = check(&src.replace(
        "budget mem <= 42B, steps <= 21",
        "budget mem <= 41B, steps <= 21",
    ))
    .expect_err("seq mem 41 < 42 must fail");
    assert!(
        err_mem.contains("budget violation in calls.seq: declared mem <= 41 < required 42"),
        "got: {err_mem}"
    );
    let err_steps = check(&src.replace(
        "budget mem <= 42B, steps <= 21",
        "budget mem <= 42B, steps <= 20",
    ))
    .expect_err("seq steps 20 < 21 must fail");
    assert!(
        err_steps.contains("budget violation in calls.seq: declared steps <= 20 < required 21"),
        "got: {err_steps}"
    );
}

#[test]
fn assign_counts_exactly_one_step_plus_expr_cost() {
    // bump: mem 8, steps 4
    // one_assign: x = x + 1 (0, 1) + return x (0, 1) => (0, 2)
    // two_assigns_with_call: x = x + 1 (0, 1) + x = bump(x) (8, 5) + return x (0, 1) => (8, 7)
    let src = r#"
unit assigns v1
op bump(x: i32) -> i32
  budget mem <= 8B, steps <= 4
{
  return x + 1;
}
op one_assign(x: i32) -> i32
  budget mem <= 0B, steps <= 2
{
  x = x + 1;
  return x;
}
op two_assigns_with_call(x: i32) -> i32
  budget mem <= 8B, steps <= 7
{
  x = x + 1;
  x = bump(x);
  return x;
}
"#;
    check(src).expect("assign exact budgets must pass");

    let err_one = check(&src.replace(
        "budget mem <= 0B, steps <= 2",
        "budget mem <= 0B, steps <= 1",
    ))
    .expect_err("single assign must cost 1 step");
    assert!(
        err_one
            .contains("budget violation in assigns.one_assign: declared steps <= 1 < required 2"),
        "got: {err_one}"
    );

    let err_two = check(&src.replace(
        "budget mem <= 8B, steps <= 7",
        "budget mem <= 8B, steps <= 6",
    ))
    .expect_err("two assigns with call must cost 7 steps");
    assert!(
        err_two.contains(
            "budget violation in assigns.two_assigns_with_call: declared steps <= 6 < required 7"
        ),
        "got: {err_two}"
    );

    let three_assigns = src.replace(
        "x = x + 1;\n  x = bump(x);",
        "x = x + 1;\n  x = x + 2;\n  x = bump(x);",
    );
    let err_three = check(&three_assigns).expect_err("extra assign must add exactly 1 step");
    assert!(
        err_three.contains(
            "budget violation in assigns.two_assigns_with_call: declared steps <= 7 < required 8"
        ),
        "got: {err_three}"
    );
}

#[test]
fn extern_c_and_extern_exec_declared_budgets_added_at_call_sites() {
    let ext_unit = r#"
unit extlib v1
op extern "c" ext_fn as "c_ext_fn"(x: i32) -> i32
  budget mem <= 128B, steps <= 10
op extern "exec" ext_cmd as "/usr/bin/true"() -> i32
  budget mem <= 64B, steps <= 20
"#;
    // Two calls to extern "c" + one call to extern "exec":
    //   let a = extlib.ext_fn(x) => mem 128, steps 11
    //   let b = extlib.ext_fn(a) => mem 128, steps 11
    //   let c = extlib.ext_cmd() => mem 64, steps 21
    //   return b + c             => mem 0, steps 1
    //   total                    => mem 320, steps 44
    let app_unit = r#"
unit app v1
uses extlib
op run(x: i32) -> i32
  budget mem <= 320B, steps <= 44
{
  let a: i32 = extlib.ext_fn(x);
  let b: i32 = extlib.ext_fn(a);
  let c: i32 = extlib.ext_cmd();
  return b + c;
}
"#;
    check_units(&[ext_unit, app_unit]).expect("extern c + exec exact sum must pass");

    let app_under_mem = app_unit.replace(
        "budget mem <= 320B, steps <= 44",
        "budget mem <= 319B, steps <= 44",
    );
    let err_mem = check_units(&[ext_unit, &app_under_mem]).expect_err("mem 319 < 320 must fail");
    assert!(
        err_mem.contains("budget violation in app.run: declared mem <= 319 < required 320"),
        "got: {err_mem}"
    );

    let app_under_steps = app_unit.replace(
        "budget mem <= 320B, steps <= 44",
        "budget mem <= 320B, steps <= 43",
    );
    let err_steps =
        check_units(&[ext_unit, &app_under_steps]).expect_err("steps 43 < 44 must fail");
    assert!(
        err_steps.contains("budget violation in app.run: declared steps <= 43 < required 44"),
        "got: {err_steps}"
    );
}

#[test]
fn return_terminates_block_and_ignores_unreachable_trailing_statements() {
    let src = r#"
unit early v1
op huge(x: i32) -> i32
  budget mem <= 100000000000000B, steps <= 100000000000000
{
  return x;
}
op stop(x: i32) -> i32
  budget mem <= 0B, steps <= 2
{
  let y: i32 = x + 1;
  return y;
  repeat 1000000 {
    y = huge(y);
  }
  return huge(y);
}
"#;
    check(src).expect("trailing statements after return must be ignored");

    let under = src.replace(
        "budget mem <= 0B, steps <= 2",
        "budget mem <= 0B, steps <= 1",
    );
    let err = check(&under).expect_err("steps 1 < 2 must fail");
    assert!(
        err.contains("budget violation in early.stop: declared steps <= 1 < required 2"),
        "got: {err}"
    );
}

#[test]
fn struct_lit_and_field_projection_propagate_expr_budget() {
    // make_x: mem 16, steps 5
    // make_pair: mem 24, steps 9
    // build: return Pair { x: make_x(n), flag: true } => mem 16, steps 6
    // project: let p = make_pair(n) (24, 10) + return p.x (0, 1) => mem 24, steps 11
    let src = r#"
unit agg v1
type Pair = { x: i32, flag: bool }
op make_x(n: i32) -> i32
  budget mem <= 16B, steps <= 5
{
  return n;
}
op make_pair(n: i32) -> Pair
  budget mem <= 24B, steps <= 9
{
  return Pair { x: n, flag: true };
}
op build(n: i32) -> Pair
  budget mem <= 16B, steps <= 6
{
  return Pair { x: make_x(n), flag: true };
}
op project(n: i32) -> i32
  budget mem <= 24B, steps <= 11
{
  let p: Pair = make_pair(n);
  return p.x;
}
"#;
    let prog = check(src).expect("struct literal and projection budgets must pass");
    let u = unit_in(&prog, "agg");
    assert_eq!(
        check_op_budget(&prog, u, op_in(&prog, "agg", "build")),
        Ok(BudgetCost {
            mem_bytes: 16,
            steps: 6
        })
    );
    assert_eq!(
        check_op_budget(&prog, u, op_in(&prog, "agg", "project")),
        Ok(BudgetCost {
            mem_bytes: 24,
            steps: 11
        })
    );

    let field_expr = Expr::Field {
        base: Box::new(Expr::Call {
            callee: "make_pair".into(),
            args: vec![Expr::Call {
                callee: "make_x".into(),
                args: vec![Expr::Int(1)],
            }],
        }),
        field: "x".into(),
    };
    assert_eq!(
        expr_budget(&prog, u, "project", &field_expr),
        Ok(BudgetCost {
            mem_bytes: 40,
            steps: 14
        })
    );

    // Overflow propagates through StructLit and Field expressions.
    let mut ovf_prog = prog.clone();
    ovf_prog.units[0].ops[0].budget = Budget {
        mem_bytes: u64::MAX / 2 + 1,
        steps: 1,
    };
    let ovf_struct_expr = Expr::StructLit {
        name: "Pair".into(),
        fields: vec![
            (
                "x".into(),
                Expr::Call {
                    callee: "make_x".into(),
                    args: vec![Expr::Int(1)],
                },
            ),
            (
                "flag".into(),
                Expr::Field {
                    base: Box::new(Expr::Call {
                        callee: "make_x".into(),
                        args: vec![Expr::Int(2)],
                    }),
                    field: "flag".into(),
                },
            ),
        ],
        spread: None,
    };
    assert_eq!(
        expr_budget(
            &ovf_prog,
            unit_in(&ovf_prog, "agg"),
            "build",
            &ovf_struct_expr
        ),
        Err(BudgetError::Overflow {
            dimension: BudgetDimension::Memory,
            unit: "agg".into(),
            op: "build".into(),
        })
    );

    let err = check(&src.replace(
        "budget mem <= 24B, steps <= 11",
        "budget mem <= 23B, steps <= 11",
    ))
    .expect_err("projection mem 23 < 24 must fail");
    assert!(
        err.contains("budget violation in agg.project: declared mem <= 23 < required 24"),
        "got: {err}"
    );
}
