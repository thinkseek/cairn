//! Integration tests for Objective 13:
//! - Sound multi-unit nominal type identity & ambiguity rejection
//! - Intra-unit / cross-unit op call-graph DAG acyclicity (including `repeat 0`)
//! - Duplicate/self `uses`, static trace consistency, and absolute `extern "exec"` paths

use std::collections::BTreeMap;

use cairn::ast::{OpBody, TypeRef, Unit};
use cairn::check::{
    CallCycle, ResolvedProgram, ResolvedType, TraceConsistencyError, TypeResolveError,
    check_program, check_trace_consistency,
};
use cairn::parser::parse_unit;

fn parse(src: &str) -> Unit {
    parse_unit(src).expect("parse fixture")
}

/// Build a raw `ResolvedProgram` bypassing `check_program` so individual
/// public checker APIs (`resolve_type`, `check_call_graph_dag`,
/// `check_trace_consistency`) can be asserted directly.
fn raw_program(units: Vec<Unit>) -> ResolvedProgram {
    let mut enums = BTreeMap::new();
    let mut structs = BTreeMap::new();
    let mut trace_ids = BTreeMap::new();
    let mut c_symbols = BTreeMap::new();
    let mut op_index = BTreeMap::new();
    let mut next_id = 1i32;

    for u in &units {
        for td in &u.types {
            let key = (u.name.clone(), td.name.clone());
            match &td.kind {
                cairn::ast::TypeKind::Enum { variants } => {
                    enums.insert(key, variants.clone());
                }
                cairn::ast::TypeKind::Struct { fields } => {
                    structs.insert(key, fields.clone());
                }
            }
        }
        for (idx, op) in u.ops.iter().enumerate() {
            let q = format!("{}.{}", u.name, op.name);
            op_index.insert(q.clone(), (u.name.clone(), idx));
            trace_ids.insert(q.clone(), next_id);
            next_id += 1;
            c_symbols.insert(q, cairn::check::c_symbol_for(&u.name, op));
        }
    }

    ResolvedProgram {
        units,
        enums,
        structs,
        trace_ids,
        c_symbols,
        op_index,
    }
}

#[test]
fn ambiguous_enum_and_struct_across_uses_are_rejected_and_sorted() {
    let unit_a = parse(
        r#"
unit unit_a v1
type Status = Ok | Fail
type Box = { code: i32 }
op make_status() -> Status
  budget mem <= 0B, steps <= 4
{
  return Status.Ok;
}
op make_box() -> Box
  budget mem <= 0B, steps <= 4
{
  return Box { code: 1 };
}
"#,
    );
    let unit_b = parse(
        r#"
unit unit_b v1
type Status = Ok | Fail
type Box = { code: i32 }
op make_status() -> Status
  budget mem <= 0B, steps <= 4
{
  return Status.Ok;
}
op make_box() -> Box
  budget mem <= 0B, steps <= 4
{
  return Box { code: 2 };
}
"#,
    );

    // Reverse `uses` order verifies candidates are deterministically sorted.
    let app_enum = parse(
        r#"
unit app v1
uses unit_b, unit_a
op f(s: Status) -> i32
  budget mem <= 0B, steps <= 4
{
  return 0;
}
"#,
    );
    let prog = raw_program(vec![unit_b.clone(), unit_a.clone(), app_enum.clone()]);
    assert_eq!(
        prog.resolve_type(&app_enum, &TypeRef::Named("Status".into())),
        Err(TypeResolveError::Ambiguous {
            unit: "app".into(),
            name: "Status".into(),
            candidates: vec!["unit_a".into(), "unit_b".into()],
        })
    );
    assert_eq!(
        prog.resolve_type(&app_enum, &TypeRef::Named("Box".into())),
        Err(TypeResolveError::Ambiguous {
            unit: "app".into(),
            name: "Box".into(),
            candidates: vec!["unit_a".into(), "unit_b".into()],
        })
    );
    assert!(prog.enum_variants(&app_enum, "Status").is_none());
    assert!(prog.struct_fields(&app_enum, "Box").is_none());
    assert!(prog.struct_owner(&app_enum, "Box").is_none());
    assert!(!prog.is_struct_type(&app_enum, &TypeRef::Named("Box".into())));

    let err = check_program(vec![unit_b.clone(), unit_a.clone(), app_enum])
        .expect_err("ambiguous enum parameter must fail");
    assert!(
        err.contains("ambiguous type `Status`") && err.contains("unit_a, unit_b"),
        "got: {err}"
    );

    let app_struct = parse(
        r#"
unit app v1
uses unit_b, unit_a
op f() -> i32
  budget mem <= 0B, steps <= 8
{
  let b: Box = unit_a.make_box();
  return b.code;
}
"#,
    );
    let err = check_program(vec![unit_b.clone(), unit_a.clone(), app_struct])
        .expect_err("ambiguous struct let must fail");
    assert!(
        err.contains("ambiguous type `Box`") && err.contains("unit_a, unit_b"),
        "got: {err}"
    );

    let app_qualified_variant = parse(
        r#"
unit app v1
uses unit_b, unit_a
op f() -> bool
  budget mem <= 0B, steps <= 8
{
  return Status.Ok == Status.Ok;
}
"#,
    );
    let err = check_program(vec![unit_b.clone(), unit_a.clone(), app_qualified_variant])
        .expect_err("ambiguous qualified enum variant must fail");
    assert!(
        err.contains("ambiguous type `Status`") && err.contains("unit_a, unit_b"),
        "got: {err}"
    );

    let app_struct_lit = parse(
        r#"
unit app v1
uses unit_b, unit_a
op f() -> bool
  budget mem <= 0B, steps <= 8
{
  return Box { code: 1 } == Box { code: 1 };
}
"#,
    );
    let err = check_program(vec![unit_b, unit_a, app_struct_lit])
        .expect_err("ambiguous struct literal must fail");
    assert!(
        err.contains("ambiguous type `Box`") && err.contains("unit_a, unit_b"),
        "got: {err}"
    );

    // Cross-kind enum vs struct name collision is also ambiguous.
    let e_unit = parse("unit e_unit v1\ntype Item = One | Two\n");
    let s_unit = parse("unit s_unit v1\ntype Item = { v: i32 }\n");
    let consumer = parse(
        r#"
unit c v1
uses s_unit, e_unit
op f(x: Item) -> i32
  budget mem <= 0B, steps <= 4
{
  return 0;
}
"#,
    );
    let err = check_program(vec![s_unit, e_unit, consumer])
        .expect_err("cross-kind enum/struct collision must be ambiguous");
    assert!(
        err.contains("ambiguous type `Item`") && err.contains("e_unit, s_unit"),
        "got: {err}"
    );
}

#[test]
fn local_declaration_shadows_uses_and_keeps_nominal_identity() {
    let unit_a = parse(
        r#"
unit unit_a v1
type Status = Ok | Fail
type Box = { code: i32 }
op take_status(s: Status) -> i32
  budget mem <= 0B, steps <= 4
{
  return 1;
}
op make_status() -> Status
  budget mem <= 0B, steps <= 4
{
  return Status.Ok;
}
op take_box(b: Box) -> i32
  budget mem <= 0B, steps <= 4
{
  return b.code;
}
"#,
    );
    let unit_b = parse(
        r#"
unit unit_b v1
type Status = Ok | Fail
type Box = { code: i32 }
"#,
    );

    // Local declarations shadow both `unit_a` and `unit_b` cleanly.
    let app_ok = parse(
        r#"
unit app v1
uses unit_a, unit_b
type Status = Ok | Fail
type Box = { code: i32 }
op local_roundtrip(s: Status, b: Box) -> Status
  budget mem <= 0B, steps <= 16
{
  if s == Ok && b.code == 0 {
    return Status.Fail;
  }
  return Ok;
}
"#,
    );
    let prog = check_program(vec![unit_a.clone(), unit_b.clone(), app_ok])
        .expect("local shadowing should succeed");
    let app_unit = prog.units.iter().find(|u| u.name == "app").unwrap();
    assert_eq!(
        prog.resolve_type(app_unit, &TypeRef::Named("Status".into())),
        Ok(ResolvedType::Enum {
            unit: "app".into(),
            name: "Status".into(),
        })
    );
    assert_eq!(
        prog.resolve_type(app_unit, &TypeRef::Named("Box".into())),
        Ok(ResolvedType::Struct {
            unit: "app".into(),
            name: "Box".into(),
        })
    );
    assert_eq!(prog.struct_owner(app_unit, "Box"), Some("app"));

    // Passing locally shadowed enum to `unit_a.take_status` is rejected.
    let app_bad_enum_arg = parse(
        r#"
unit app v1
uses unit_a
type Status = Ok | Fail
op f() -> i32
  budget mem <= 0B, steps <= 16
{
  return unit_a.take_status(Status.Ok);
}
"#,
    );
    let err = check_program(vec![unit_a.clone(), app_bad_enum_arg])
        .expect_err("local Status must not satisfy unit_a.Status");
    assert!(
        err.contains("unit_a.Status") && err.contains("app.Status"),
        "got: {err}"
    );

    // Returning `unit_a.make_status()` as local `Status` is rejected.
    let app_bad_enum_ret = parse(
        r#"
unit app v1
uses unit_a
type Status = Ok | Fail
op f() -> Status
  budget mem <= 0B, steps <= 16
{
  return unit_a.make_status();
}
"#,
    );
    let err = check_program(vec![unit_a.clone(), app_bad_enum_ret])
        .expect_err("unit_a.Status must not satisfy local Status return");
    assert!(
        err.contains("app.Status") && err.contains("unit_a.Status"),
        "got: {err}"
    );

    // Passing locally shadowed struct to `unit_a.take_box` is rejected.
    let app_bad_struct_arg = parse(
        r#"
unit app v1
uses unit_a
type Box = { code: i32 }
op f() -> i32
  budget mem <= 0B, steps <= 16
{
  return unit_a.take_box(Box { code: 7 });
}
"#,
    );
    let err = check_program(vec![unit_a, app_bad_struct_arg])
        .expect_err("local Box must not satisfy unit_a.Box");
    assert!(
        err.contains("unit_a.Box") && err.contains("app.Box"),
        "got: {err}"
    );
}

#[test]
fn cross_unit_same_named_enums_and_structs_cannot_mix() {
    let unit_a = parse(
        r#"
unit unit_a v1
type Status = Ok | Fail
type Box = { code: i32 }
type Holder = { status: Status }
op make_status() -> Status
  budget mem <= 0B, steps <= 4
{
  return Status.Ok;
}
op take_status(s: Status) -> i32
  budget mem <= 0B, steps <= 4
{
  return 0;
}
op make_box() -> Box
  budget mem <= 0B, steps <= 4
{
  return Box { code: 1 };
}
op take_box(b: Box) -> i32
  budget mem <= 0B, steps <= 4
{
  return b.code;
}
op make_holder() -> Holder
  budget mem <= 0B, steps <= 4
{
  return Holder { status: Status.Ok };
}
"#,
    );
    let unit_b = parse(
        r#"
unit unit_b v1
type Status = Ok | Fail
type Box = { code: i32 }
op make_status() -> Status
  budget mem <= 0B, steps <= 4
{
  return Status.Ok;
}
op take_status(s: Status) -> i32
  budget mem <= 0B, steps <= 4
{
  return 0;
}
op make_box() -> Box
  budget mem <= 0B, steps <= 4
{
  return Box { code: 2 };
}
op take_box(b: Box) -> i32
  budget mem <= 0B, steps <= 4
{
  return b.code;
}
"#,
    );

    // Matching owning-unit calls succeed.
    let ok_app = parse(
        r#"
unit app v1
uses unit_a, unit_b
op ok() -> i32
  budget mem <= 0B, steps <= 64
{
  let x: i32 = unit_a.take_status(unit_a.make_status());
  let y: i32 = unit_b.take_box(unit_b.make_box());
  return x + y;
}
"#,
    );
    check_program(vec![unit_a.clone(), unit_b.clone(), ok_app])
        .expect("matching unit types must pass");

    let cases = [
        (
            "enum_arg",
            "return unit_b.take_status(unit_a.make_status());",
            "unit_b.Status",
            "unit_a.Status",
        ),
        (
            "struct_arg",
            "return unit_b.take_box(unit_a.make_box());",
            "unit_b.Box",
            "unit_a.Box",
        ),
        (
            "holder_field_arg",
            "let h: Holder = unit_a.make_holder(); return unit_b.take_status(h.status);",
            "unit_b.Status",
            "unit_a.Status",
        ),
        (
            "enum_eq",
            "if unit_a.make_status() == unit_b.make_status() { return 1; } return 0;",
            "unit_a.Status",
            "unit_b.Status",
        ),
        (
            "struct_eq",
            "if unit_a.make_box() == unit_b.make_box() { return 1; } return 0;",
            "unit_a.Box",
            "unit_b.Box",
        ),
        (
            "struct_lit_field",
            "let h: Holder = Holder { status: unit_b.make_status() }; return 0;",
            "unit_a.Status",
            "unit_b.Status",
        ),
    ];

    for (label, body, want_a, want_b) in cases {
        let app = parse(&format!(
            r#"
unit app v1
uses unit_a, unit_b
op bad() -> i32
  budget mem <= 0B, steps <= 64
{{
  {body}
}}
"#
        ));
        let err = match check_program(vec![unit_a.clone(), unit_b.clone(), app]) {
            Ok(_) => panic!("{label} must be rejected"),
            Err(e) => e,
        };
        assert!(
            err.contains(want_a) && err.contains(want_b),
            "[{label}] expected `{want_a}` and `{want_b}`, got: {err}"
        );
    }
}

#[test]
fn call_graph_dag_rejects_direct_mutual_and_repeat_zero_recursion() {
    let cases = [
        (
            "direct_self",
            r#"
unit cyc v1
op self_op() -> i32
  budget mem <= 0B, steps <= 64
{
  return self_op();
}
"#,
            vec!["cyc.self_op", "cyc.self_op"],
        ),
        (
            "mutual",
            r#"
unit cyc v1
op a() -> i32
  budget mem <= 0B, steps <= 64
{
  return b();
}
op b() -> i32
  budget mem <= 0B, steps <= 64
{
  return a();
}
"#,
            vec!["cyc.a", "cyc.b", "cyc.a"],
        ),
        (
            "three_node_with_stem",
            r#"
unit cyc v1
op entry() -> i32
  budget mem <= 0B, steps <= 64
{
  return a();
}
op a() -> i32
  budget mem <= 0B, steps <= 64
{
  return b();
}
op b() -> i32
  budget mem <= 0B, steps <= 64
{
  return c();
}
op c() -> i32
  budget mem <= 0B, steps <= 64
{
  return a();
}
"#,
            vec!["cyc.a", "cyc.b", "cyc.c", "cyc.a"],
        ),
        (
            "repeat_zero",
            r#"
unit cyc v1
op self_op() -> i32
  budget mem <= 0B, steps <= 64
{
  repeat 0 {
    let unused: i32 = self_op();
  }
  return 0;
}
"#,
            vec!["cyc.self_op", "cyc.self_op"],
        ),
        (
            "if_branch",
            r#"
unit cyc v1
op a(flag: bool) -> i32
  budget mem <= 0B, steps <= 64
{
  if flag {
    return 0;
  } else {
    return b(flag);
  }
}
op b(flag: bool) -> i32
  budget mem <= 0B, steps <= 64
{
  return a(flag);
}
"#,
            vec!["cyc.a", "cyc.b", "cyc.a"],
        ),
        (
            "after_return",
            r#"
unit cyc v1
op self_op() -> i32
  budget mem <= 0B, steps <= 64
{
  return 0;
  let dead: i32 = self_op();
}
"#,
            vec!["cyc.self_op", "cyc.self_op"],
        ),
    ];

    for (label, src, expected_cycle) in cases {
        let unit = parse(src);
        let raw = raw_program(vec![unit.clone()]);
        let cycle = match raw.check_call_graph_dag() {
            Ok(()) => panic!("[{label}] check_call_graph_dag must reject cycle"),
            Err(c) => c,
        };
        let expected: Vec<String> = expected_cycle.into_iter().map(String::from).collect();
        assert_eq!(cycle.cycle, expected, "[{label}] unexpected cycle");

        let err = match check_program(vec![unit]) {
            Ok(_) => panic!("[{label}] check_program must reject cycle"),
            Err(e) => e,
        };
        assert!(
            err.contains("cyclic op call graph") && err.contains(&cycle.cycle.join(" -> ")),
            "[{label}] got: {err}"
        );
    }

    // Acyclic diamond call graph passes both APIs.
    let diamond = parse(
        r#"
unit dag v1
op leaf(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x + 1;
}
op left(x: i32) -> i32
  budget mem <= 0B, steps <= 16
{
  return leaf(x);
}
op right(x: i32) -> i32
  budget mem <= 0B, steps <= 16
{
  return leaf(x);
}
op top(x: i32) -> i32
  budget mem <= 0B, steps <= 64
{
  return left(x) + right(x);
}
"#,
    );
    let prog = check_program(vec![diamond]).expect("acyclic diamond must pass");
    prog.check_call_graph_dag()
        .expect("acyclic diamond must satisfy DAG check");
}

#[test]
fn duplicate_uses_and_self_uses_are_rejected() {
    let base = parse("unit base v1\n");

    let dup_same_line = parse("unit app v1\nuses base, base\n");
    let err = check_program(vec![base.clone(), dup_same_line])
        .expect_err("duplicate uses on one line must fail");
    assert!(err.contains("duplicate `uses` entry `base`"), "got: {err}");

    let dup_multi_line = parse("unit app v1\nuses base\nuses base\n");
    let err = check_program(vec![base, dup_multi_line])
        .expect_err("duplicate uses across lines must fail");
    assert!(err.contains("duplicate `uses` entry `base`"), "got: {err}");

    let self_use = parse("unit self_u v1\nuses self_u\n");
    let err = check_program(vec![self_use]).expect_err("self-uses must fail");
    assert!(err.contains("cannot `uses` itself"), "got: {err}");
}

#[test]
fn trace_consistency_checks_contradictions_self_order_and_extern_clauses() {
    let unit = parse(
        r#"
unit tr v1
op h() -> i32
  budget mem <= 0B, steps <= 4
{
  return 1;
}
op g() -> i32
  budget mem <= 0B, steps <= 4
{
  return 2;
}
op contra_same_line() -> i32
  budget mem <= 0B, steps <= 16
  trace forbid h, require h
{
  return h();
}
op contra_mixed_qual() -> i32
  budget mem <= 0B, steps <= 16
  trace forbid h
  trace require tr.h
{
  return h();
}
op self_ord() -> i32
  budget mem <= 0B, steps <= 16
  trace h -> h
{
  return h();
}
op self_ord_mixed() -> i32
  budget mem <= 0B, steps <= 16
  trace h -> tr.h
{
  return h();
}
op self_ord_when(flag: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace when flag == true => h -> h
{
  return h();
}
op extern "c" ext_pure_ok() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
op extern "c" ext_req() -> i32
  budget mem <= 0B, steps <= 4
  trace require h
op extern "c" ext_ord() -> i32
  budget mem <= 0B, steps <= 4
  trace h -> g
op extern "c" ext_when_req(flag: bool) -> i32
  budget mem <= 0B, steps <= 4
  trace when flag == true => require h
op extern "exec" exec_req as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 4
  trace require h
op extern "exec" exec_ord as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 4
  trace h -> g
op extern "exec" exec_forbid_io as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
op cond_non_contra(flag: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace when flag == true => forbid h, when flag == false => require h
{
  if flag {
    return 0;
  }
  return h();
}
"#,
    );
    let raw = raw_program(vec![unit.clone()]);
    let raw_unit = &raw.units[0];
    let op_named = |name: &str| raw_unit.ops.iter().find(|o| o.name == name).unwrap();

    // Direct `check_trace_consistency` assertions.
    assert_eq!(
        check_trace_consistency(&raw, raw_unit, op_named("contra_same_line")),
        Err(TraceConsistencyError::Contradictory {
            unit: "tr".into(),
            op: "contra_same_line".into(),
            target: "tr.h".into(),
        })
    );
    assert_eq!(
        check_trace_consistency(&raw, raw_unit, op_named("contra_mixed_qual")),
        Err(TraceConsistencyError::Contradictory {
            unit: "tr".into(),
            op: "contra_mixed_qual".into(),
            target: "tr.h".into(),
        })
    );
    assert_eq!(
        check_trace_consistency(&raw, raw_unit, op_named("self_ord")),
        Err(TraceConsistencyError::SelfOrder {
            unit: "tr".into(),
            op: "self_ord".into(),
            target: "tr.h".into(),
        })
    );
    assert_eq!(
        check_trace_consistency(&raw, raw_unit, op_named("self_ord_mixed")),
        Err(TraceConsistencyError::SelfOrder {
            unit: "tr".into(),
            op: "self_ord_mixed".into(),
            target: "tr.h".into(),
        })
    );
    assert_eq!(
        check_trace_consistency(&raw, raw_unit, op_named("self_ord_when")),
        Err(TraceConsistencyError::SelfOrder {
            unit: "tr".into(),
            op: "self_ord_when".into(),
            target: "tr.h".into(),
        })
    );
    for (op_name, clause) in [
        ("ext_req", "require h"),
        ("ext_ord", "h -> g"),
        ("ext_when_req", "require h"),
        ("exec_req", "require h"),
        ("exec_ord", "h -> g"),
    ] {
        assert_eq!(
            check_trace_consistency(&raw, raw_unit, op_named(op_name)),
            Err(TraceConsistencyError::UnsupportedOnExtern {
                unit: "tr".into(),
                op: op_name.into(),
                clause: clause.into(),
            }),
            "op `{op_name}`"
        );
    }

    // `trace forbid io` on `extern "c"` passes, and non-contradictory `when` passes.
    check_trace_consistency(&raw, raw_unit, op_named("ext_pure_ok"))
        .expect("forbid io on extern c must pass");
    check_trace_consistency(&raw, raw_unit, op_named("cond_non_contra"))
        .expect("non-contradictory conditional trace must pass");

    // Verify `check_program` rejects every invalid op individually.
    for (bad_name, needle) in [
        ("contra_same_line", "contradictory trace"),
        ("contra_mixed_qual", "contradictory trace"),
        ("self_ord", "self-order"),
        ("self_ord_mixed", "self-order"),
        ("self_ord_when", "self-order"),
        ("ext_req", "unsupported trace `require h`"),
        ("ext_ord", "unsupported trace `h -> g`"),
        ("ext_when_req", "unsupported trace `require h`"),
        ("exec_req", "unsupported trace `require h`"),
        ("exec_ord", "unsupported trace `h -> g`"),
        ("exec_forbid_io", "cannot declare `trace forbid io`"),
    ] {
        let mut isolated = unit.clone();
        isolated
            .ops
            .retain(|o| o.name == "h" || o.name == "g" || o.name == bad_name);
        let err = match check_program(vec![isolated]) {
            Ok(_) => panic!("`{bad_name}` must be rejected by check_program"),
            Err(e) => e,
        };
        assert!(err.contains(needle), "[{bad_name}] got: {err}");
    }

    // Isolated valid subset passes `check_program`.
    let mut valid_only = unit;
    valid_only.ops.retain(|o| {
        o.name == "h" || o.name == "g" || o.name == "ext_pure_ok" || o.name == "cond_non_contra"
    });
    assert!(matches!(
        valid_only
            .ops
            .iter()
            .find(|o| o.name == "ext_pure_ok")
            .unwrap()
            .body,
        OpBody::ExternC { .. }
    ));
    check_program(vec![valid_only]).expect("valid trace subset must pass");
}

#[test]
fn extern_exec_requires_absolute_program_path() {
    for rel in ["true", "./tool", "../tool", "  true  "] {
        let u = parse(&format!(
            r#"
unit exec_rel v1
op extern "exec" run as "{rel}"() -> i32
  budget mem <= 0B, steps <= 8
"#
        ));
        let err = match check_program(vec![u]) {
            Ok(_) => panic!("relative command `{rel}` must fail"),
            Err(e) => e,
        };
        assert!(
            err.contains("extern \"exec\"") && err.contains("absolute path"),
            "[{rel}] got: {err}"
        );
    }

    for abs in ["/usr/bin/true", "/usr/bin/test -f /usr/bin/true"] {
        let u = parse(&format!(
            r#"
unit exec_abs v1
op extern "exec" run as "{abs}"() -> i32
  budget mem <= 0B, steps <= 8
"#
        ));
        check_program(vec![u]).unwrap_or_else(|e| panic!("absolute command `{abs}` failed: {e}"));
    }
}

#[test]
fn diagnostic_types_implement_clean_display_and_message() {
    assert_eq!(ResolvedType::Bool.to_string(), "bool");
    assert_eq!(ResolvedType::I32.to_string(), "i32");
    assert_eq!(
        ResolvedType::Enum {
            unit: "a".into(),
            name: "Status".into(),
        }
        .to_string(),
        "a.Status"
    );
    assert_eq!(
        ResolvedType::Struct {
            unit: "b".into(),
            name: "Box".into(),
        }
        .to_string(),
        "b.Box"
    );

    let unk = TypeResolveError::Unknown {
        unit: "u".into(),
        name: "Missing".into(),
    };
    assert_eq!(unk.to_string(), unk.message());
    assert!(unk.message().contains("unknown type `Missing`"));

    let amb = TypeResolveError::Ambiguous {
        unit: "u".into(),
        name: "Status".into(),
        candidates: vec!["a".into(), "b".into()],
    };
    assert_eq!(amb.to_string(), amb.message());
    assert!(amb.message().contains("a, b"));

    let cyc = CallCycle {
        cycle: vec!["u.a".into(), "u.b".into(), "u.a".into()],
    };
    assert_eq!(cyc.to_string(), cyc.message());
    assert!(cyc.message().contains("u.a -> u.b -> u.a"));

    let te = TraceConsistencyError::UnsupportedOnExtern {
        unit: "u".into(),
        op: "ext".into(),
        clause: "require h".into(),
    };
    assert_eq!(te.to_string(), te.message());
    assert!(te.message().contains("require h"));
}
