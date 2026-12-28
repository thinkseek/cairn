//! Integration tests for semantically complete canonical IR (`cairn.ir.v2`).

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use cairn::ast::{
    BinOp, Expr, FieldDecl, Span, Stmt, TraceClause, TypeDecl, TypeKind, TypeRef, UnOp,
};
use cairn::check::check_program;
use cairn::ir::{
    IR_SCHEMA, IrExpr, IrStmt, IrTrace, IrType, IrTypeRef, emit_canonical_ir, ir_expr, ir_stmt,
    ir_trace, ir_ty, ir_type,
};
use cairn::parser::parse_unit;
use cairn::sha256::sha256_hex;
use cairn::verify::{LockStatus, evaluate_lock, write_lock_file};

fn emit_src(src: &str) -> (String, String) {
    let unit = parse_unit(src).expect("parse unit");
    let prog = check_program(vec![unit]).expect("check program");
    emit_canonical_ir(&prog)
}

fn fresh_tmp(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir =
        std::env::temp_dir().join(format!("cairn_ir_v2_{tag}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn parse(text: &str) -> Result<Self, String> {
        let mut p = JsonParser { text, pos: 0 };
        p.skip_ws();
        let val = p.parse_value()?;
        p.skip_ws();
        if p.pos != text.len() {
            return Err(format!("trailing JSON at byte {}", p.pos));
        }
        Ok(val)
    }

    fn field(&self, key: &str) -> Option<&Self> {
        match self {
            Self::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[Self]> {
        match self {
            Self::Arr(items) => Some(items.as_slice()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek().ok_or("unexpected end of JSON")? {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Ok(Json::Str(self.parse_str()?)),
            b't' => self.expect_lit("true", Json::Bool(true)),
            b'f' => self.expect_lit("false", Json::Bool(false)),
            b'n' => self.expect_lit("null", Json::Null),
            b'-' | b'0'..=b'9' => self.parse_int(),
            other => Err(format!(
                "unexpected byte `{}` at {}",
                other as char, self.pos
            )),
        }
    }

    fn expect_lit(&mut self, lit: &str, value: Json) -> Result<Json, String> {
        if self.text[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(value)
        } else {
            Err(format!("expected `{lit}` at byte {}", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let raw = &self.text[start..self.pos];
        let val = raw
            .parse::<i64>()
            .map_err(|e| format!("invalid int `{raw}`: {e}"))?;
        Ok(Json::Int(val))
    }

    fn parse_obj(&mut self) -> Result<Json, String> {
        self.pos += 1;
        let mut entries = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected `:` at byte {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Obj(entries));
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.pos)),
            }
        }
    }

    fn parse_arr(&mut self) -> Result<Json, String> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.pos)),
            }
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected `\"` at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        loop {
            let ch = self.text[self.pos..]
                .chars()
                .next()
                .ok_or("unterminated JSON string")?;
            match ch {
                '"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                '\\' => {
                    self.pos += 1;
                    let esc = self.text[self.pos..]
                        .chars()
                        .next()
                        .ok_or("unterminated escape")?;
                    self.pos += esc.len_utf8();
                    match esc {
                        '"' | '\\' | '/' => out.push(esc),
                        'b' => out.push('\u{0008}'),
                        'f' => out.push('\u{000C}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let hex = self
                                .text
                                .get(self.pos..self.pos + 4)
                                .ok_or("truncated \\u escape")?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| format!("invalid \\u escape `{hex}`"))?;
                            let decoded = char::from_u32(code)
                                .ok_or_else(|| format!("invalid scalar \\u{hex}"))?;
                            out.push(decoded);
                            self.pos += 4;
                        }
                        other => return Err(format!("invalid escape `\\{other}`")),
                    }
                }
                _ => {
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
    }
}

#[test]
fn rule_predicate_edit_changes_canonical_ir_digest() {
    let base = r#"
unit rule_mod v1
op clamp(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when x >= 0 => out >= 0
{
  return x;
}
"#;
    let changed_when = r#"
unit rule_mod v1
op clamp(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when x > 0 => out >= 0
{
  return x;
}
"#;
    let changed_assert = r#"
unit rule_mod v1
op clamp(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when x >= 0 => out > 0
{
  return x;
}
"#;

    let (j_base, d_base) = emit_src(base);
    let (j_when, d_when) = emit_src(changed_when);
    let (j_assert, d_assert) = emit_src(changed_assert);

    assert_eq!(d_base, sha256_hex(j_base.as_bytes()));
    assert_eq!(d_when, sha256_hex(j_when.as_bytes()));
    assert_eq!(d_assert, sha256_hex(j_assert.as_bytes()));
    assert_ne!(j_base, j_when);
    assert_ne!(d_base, d_when);
    assert_ne!(j_base, j_assert);
    assert_ne!(d_base, d_assert);
    assert_ne!(d_when, d_assert);
}

#[test]
fn trace_clause_edit_changes_canonical_ir_digest() {
    let mk = |trace_line: &str| {
        format!(
            r#"
unit trace_mod v1
op extern "c" step_a as "c_step_a"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
op extern "c" step_b as "c_step_b"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
op extern "exec" run_check as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
op run(flag: bool, x: i32) -> i32
  budget mem <= 0B, steps <= 32
  {trace_line}
{{
  let a: i32 = step_a(x);
  return step_b(a);
}}
"#
        )
    };

    let (_, d_forbid_exec) = emit_src(&mk("trace forbid run_check"));
    let (_, d_require_a) = emit_src(&mk("trace require step_a"));
    let (_, d_order) = emit_src(&mk("trace step_a -> step_b"));
    let (_, d_when_true) = emit_src(&mk(
        "trace when flag == true => (forbid run_check, require step_a)",
    ));
    let (_, d_when_false) = emit_src(&mk(
        "trace when flag == false => (forbid run_check, require step_a)",
    ));
    let (_, d_when_inner) = emit_src(&mk(
        "trace when flag == true => (forbid run_check, require step_b)",
    ));

    let digests = [
        d_forbid_exec,
        d_require_a,
        d_order,
        d_when_true,
        d_when_false,
        d_when_inner,
    ];
    for i in 0..digests.len() {
        for j in (i + 1)..digests.len() {
            assert_ne!(digests[i], digests[j], "digests {i} and {j} must differ");
        }
    }
}

#[test]
fn body_literal_and_statement_edits_change_canonical_ir_digest() {
    let base = r#"
unit body_mod v1
type Pair = { a: i32, b: bool }
op compute(x: i32, flag: bool) -> Pair
  budget mem <= 32B, steps <= 64
{
  let acc: i32 = x + 1;
  repeat 2 {
    acc = acc + 1;
  }
  if flag {
    return Pair { a: acc, b: true };
  } else {
    return Pair { a: 0, b: false };
  }
}
"#;
    let lit_change = base.replace("x + 1", "x + 2");
    let repeat_change = base.replace("repeat 2", "repeat 3");
    let assign_change = base.replace("acc = acc + 1", "acc = acc + 4");
    let else_change = base.replace("a: 0, b: false", "a: 9, b: false");

    let (_, d_base) = emit_src(base);
    let (_, d_lit) = emit_src(&lit_change);
    let (_, d_repeat) = emit_src(&repeat_change);
    let (_, d_assign) = emit_src(&assign_change);
    let (_, d_else) = emit_src(&else_change);

    let digests = [d_base, d_lit, d_repeat, d_assign, d_else];
    for i in 0..digests.len() {
        for j in (i + 1)..digests.len() {
            assert_ne!(digests[i], digests[j], "digests {i} and {j} must differ");
        }
    }
}

#[test]
fn unit_argument_order_uses_order_and_repeated_calls_are_byte_identical() {
    let z_base = r#"
unit z_base v1
op id_z(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
"#;
    let m_mid = r#"
unit m_mid v1
op id_m(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
"#;
    let a_top_1 = r#"
unit a_top v1
uses z_base, m_mid
op top(x: i32) -> i32
  budget mem <= 0B, steps <= 32
{
  return id_m(id_z(x));
}
"#;
    let a_top_2 = r#"
unit a_top v1
uses m_mid, z_base
op top(x: i32) -> i32
  budget mem <= 0B, steps <= 32
{
  return id_m(id_z(x));
}
"#;

    let prog1 = check_program(vec![
        parse_unit(a_top_1).unwrap(),
        parse_unit(m_mid).unwrap(),
        parse_unit(z_base).unwrap(),
    ])
    .unwrap();
    let prog2 = check_program(vec![
        parse_unit(z_base).unwrap(),
        parse_unit(m_mid).unwrap(),
        parse_unit(a_top_2).unwrap(),
    ])
    .unwrap();

    let (j1, d1) = emit_canonical_ir(&prog1);
    let (j1_repeat, d1_repeat) = emit_canonical_ir(&prog1);
    let (j2, d2) = emit_canonical_ir(&prog2);

    assert_eq!(j1, j1_repeat);
    assert_eq!(d1, d1_repeat);
    assert_eq!(j1, j2);
    assert_eq!(d1, d2);

    let root = Json::parse(&j1).expect("valid JSON");
    let unit_names: Vec<&str> = root
        .field("units")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|u| u.field("name").unwrap().as_str().unwrap())
        .collect();
    assert_eq!(unit_names, vec!["a_top", "m_mid", "z_base"]);

    let top_uses: Vec<&str> = root.field("units").unwrap().as_arr().unwrap()[0]
        .field("uses")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|u| u.as_str().unwrap())
        .collect();
    assert_eq!(top_uses, vec!["m_mid", "z_base"]);
}

#[test]
fn schema_v2_json_contains_full_types_ops_rules_traces_and_bodies() {
    let src = r#"
unit full_v2 v1
type RiskLevel = Low | Medium | High
type Input = { risk: RiskLevel, denied: bool, count: i32 }
op extern "c" step_a as "c_step_a"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when x >= 0 => out >= 0
op extern "exec" run_check as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
op evaluate(inp: Input, limit: i32) -> i32
  budget mem <= 64B, steps <= 256
  trace forbid run_check
  trace require step_a
  trace when inp.denied == false => (require step_a, forbid run_check)
  rule when inp.denied == true => out == 0
{
  let acc: i32 = -limit;
  if !inp.denied && inp.risk == Low {
    acc = step_a(inp.count + 1);
    repeat 2 {
      acc = acc + 1;
    }
    return acc;
  } else {
    return 0;
  }
}
"#;
    assert_eq!(IR_SCHEMA, "cairn.ir.v2");
    let (json, digest) = emit_src(src);
    assert_eq!(digest, sha256_hex(json.as_bytes()));

    let root = Json::parse(&json).expect("valid IR JSON");
    assert_eq!(root.field("schema").unwrap().as_str(), Some("cairn.ir.v2"));

    let unit = &root.field("units").unwrap().as_arr().unwrap()[0];
    let types = unit.field("types").unwrap().as_arr().unwrap();
    assert_eq!(types.len(), 2);
    assert!(json.contains(r#"{"name": "RiskLevel", "variants": ["Low", "Medium", "High"]}"#));
    assert!(json.contains(
        r#"{"name": "Input", "variants": [], "kind": "struct", "fields": [{"name": "risk", "type": "RiskLevel"}, {"name": "denied", "type": "bool"}, {"name": "count", "type": "i32"}]}"#
    ));

    let ops = unit.field("ops").unwrap().as_arr().unwrap();
    assert_eq!(ops.len(), 3);

    // extern_c op
    let ext_c = &ops[0];
    assert_eq!(ext_c.field("kind").unwrap().as_str(), Some("extern_c"));
    assert_eq!(ext_c.field("c_symbol").unwrap().as_str(), Some("c_step_a"));
    assert!(ext_c.field("command").is_none());
    assert!(ext_c.field("body").is_none());
    assert_eq!(ext_c.field("params").unwrap().as_arr().unwrap().len(), 1);
    assert_eq!(ext_c.field("ret").unwrap().as_str(), Some("i32"));
    assert_eq!(ext_c.field("rules").unwrap().as_arr().unwrap().len(), 1);
    assert!(ext_c.field("traces").unwrap().as_arr().unwrap().is_empty());

    // extern_exec op
    let ext_exec = &ops[1];
    assert_eq!(
        ext_exec.field("kind").unwrap().as_str(),
        Some("extern_exec")
    );
    assert_eq!(
        ext_exec.field("command").unwrap().as_str(),
        Some("/usr/bin/true")
    );
    assert_eq!(
        ext_exec.field("c_symbol").unwrap().as_str(),
        Some("cairn_full_v2__run_check")
    );
    assert!(ext_exec.field("body").is_none());

    // native op with full rules/traces/body
    let native = &ops[2];
    assert_eq!(native.field("kind").unwrap().as_str(), Some("native"));
    assert_eq!(
        native.field("budget").unwrap().field("mem_bytes"),
        Some(&Json::Int(64))
    );
    assert_eq!(
        native.field("budget").unwrap().field("steps"),
        Some(&Json::Int(256))
    );

    let rules = native.field("rules").unwrap().as_arr().unwrap();
    assert_eq!(rules.len(), 1);
    assert_eq!(
        rules[0]
            .field("when")
            .unwrap()
            .field("kind")
            .unwrap()
            .as_str(),
        Some("binary")
    );
    assert_eq!(
        rules[0]
            .field("assert")
            .unwrap()
            .field("kind")
            .unwrap()
            .as_str(),
        Some("binary")
    );

    let traces = native.field("traces").unwrap().as_arr().unwrap();
    assert_eq!(traces.len(), 3);
    assert_eq!(traces[0].field("kind").unwrap().as_str(), Some("forbid"));
    assert_eq!(traces[1].field("kind").unwrap().as_str(), Some("require"));
    assert_eq!(traces[2].field("kind").unwrap().as_str(), Some("when"));
    assert_eq!(
        traces[2].field("clauses").unwrap().as_arr().unwrap().len(),
        2
    );

    let body = native.field("body").unwrap().as_arr().unwrap();
    assert_eq!(body.len(), 2);
    assert_eq!(body[0].field("kind").unwrap().as_str(), Some("let"));
    assert_eq!(
        body[0]
            .field("expr")
            .unwrap()
            .field("kind")
            .unwrap()
            .as_str(),
        Some("unary")
    );
    assert_eq!(body[1].field("kind").unwrap().as_str(), Some("if"));
    let then_stmts = body[1].field("then").unwrap().as_arr().unwrap();
    assert_eq!(
        then_stmts[0].field("kind").unwrap().as_str(),
        Some("assign")
    );
    assert_eq!(
        then_stmts[0]
            .field("expr")
            .unwrap()
            .field("kind")
            .unwrap()
            .as_str(),
        Some("call")
    );
    assert_eq!(
        then_stmts[1].field("kind").unwrap().as_str(),
        Some("repeat")
    );
    assert_eq!(then_stmts[1].field("count"), Some(&Json::Int(2)));
    assert_eq!(
        then_stmts[2].field("kind").unwrap().as_str(),
        Some("return")
    );
    let else_stmts = body[1].field("else").unwrap().as_arr().unwrap();
    assert_eq!(
        else_stmts[0].field("kind").unwrap().as_str(),
        Some("return")
    );
    assert_eq!(
        else_stmts[0]
            .field("expr")
            .unwrap()
            .field("kind")
            .unwrap()
            .as_str(),
        Some("int")
    );
}

#[test]
fn unit_name_with_quotes_backslashes_and_newlines_escapes_and_round_trips() {
    let src = r#"
unit placeholder v1
op ok() -> i32
  budget mem <= 0B, steps <= 4
{
  return 1;
}
"#;
    let mut unit = parse_unit(src).expect("parse");
    let tricky = "u\"quote\\slash\nline\t\r".to_string();
    unit.name = tricky.clone();
    let prog = check_program(vec![unit]).expect("check");
    let (json, digest) = emit_canonical_ir(&prog);
    assert_eq!(digest, sha256_hex(json.as_bytes()));

    let root = Json::parse(&json).expect("escaped JSON must parse strictly");
    let u0 = &root.field("units").unwrap().as_arr().unwrap()[0];
    assert_eq!(u0.field("name").unwrap().as_str(), Some(tricky.as_str()));
    let c_sym = u0.field("ops").unwrap().as_arr().unwrap()[0]
        .field("c_symbol")
        .unwrap()
        .as_str()
        .unwrap();
    assert_eq!(c_sym, format!("cairn_{tricky}__ok"));
}

#[test]
fn canonicalizers_produce_expected_closed_adt_mirrors() {
    let sp = Span { line: 1, col: 1 };
    assert_eq!(ir_ty(&TypeRef::Bool), IrTypeRef::Bool);
    assert_eq!(ir_ty(&TypeRef::I32), IrTypeRef::I32);
    assert_eq!(
        ir_ty(&TypeRef::Named("State".into())),
        IrTypeRef::Named("State".into())
    );

    let sum_decl = TypeDecl {
        name: "S".into(),
        kind: TypeKind::Enum {
            variants: vec!["A".into(), "B".into()],
        },
        variants: vec!["A".into(), "B".into()],
        span: sp,
    };
    assert_eq!(
        ir_type(&sum_decl),
        IrType::Sum {
            variants: vec!["A".into(), "B".into()]
        }
    );

    let struct_decl = TypeDecl {
        name: "P".into(),
        kind: TypeKind::Struct {
            fields: vec![FieldDecl {
                name: "x".into(),
                ty: TypeRef::I32,
            }],
        },
        variants: Vec::new(),
        span: sp,
    };
    assert_eq!(
        ir_type(&struct_decl),
        IrType::Struct {
            fields: vec![("x".into(), IrTypeRef::I32)]
        }
    );

    let expr = Expr::Binary {
        op: BinOp::Add,
        lhs: Box::new(Expr::Unary {
            op: UnOp::Neg,
            expr: Box::new(Expr::Int(3)),
        }),
        rhs: Box::new(Expr::Call {
            callee: "f".into(),
            args: vec![Expr::Bool(true), Expr::Ident("v".into())],
        }),
    };
    assert_eq!(
        ir_expr(&expr),
        IrExpr::Binary {
            op: "+".into(),
            lhs: Box::new(IrExpr::Unary {
                op: "-".into(),
                expr: Box::new(IrExpr::Int(3)),
            }),
            rhs: Box::new(IrExpr::Call {
                callee: "f".into(),
                args: vec![IrExpr::Bool(true), IrExpr::Var("v".into())],
            }),
        }
    );

    let struct_expr = Expr::StructLit {
        name: "P".into(),
        fields: vec![(
            "x".into(),
            Expr::Field {
                base: Box::new(Expr::Ident("inp".into())),
                field: "x".into(),
            },
        )],
        spread: None,
    };
    assert_eq!(
        ir_expr(&struct_expr),
        IrExpr::StructLit {
            name: "P".into(),
            fields: vec![(
                "x".into(),
                IrExpr::Field {
                    base: Box::new(IrExpr::Var("inp".into())),
                    field: "x".into(),
                },
            )],
        }
    );

    let stmt = Stmt::Repeat {
        count: 4,
        body: vec![
            Stmt::Let {
                name: "a".into(),
                ty: TypeRef::I32,
                expr: Expr::Int(0),
                span: sp,
            },
            Stmt::Assign {
                name: "a".into(),
                expr: Expr::Int(1),
                span: sp,
            },
            Stmt::If {
                cond: Expr::Bool(true),
                then_body: vec![Stmt::Return {
                    expr: Expr::Ident("a".into()),
                    span: sp,
                }],
                else_body: Vec::new(),
                span: sp,
            },
        ],
        span: sp,
    };
    assert_eq!(
        ir_stmt(&stmt),
        IrStmt::Repeat {
            count: 4,
            body: vec![
                IrStmt::Let {
                    name: "a".into(),
                    ty: IrTypeRef::I32,
                    expr: IrExpr::Int(0),
                },
                IrStmt::Assign {
                    name: "a".into(),
                    expr: IrExpr::Int(1),
                },
                IrStmt::If {
                    cond: IrExpr::Bool(true),
                    then_body: vec![IrStmt::Return {
                        expr: IrExpr::Var("a".into()),
                    }],
                    else_body: Vec::new(),
                },
            ],
        }
    );

    let trace = TraceClause::When {
        cond: Expr::Bool(true),
        clauses: vec![
            TraceClause::Forbid {
                target: "io".into(),
                span: sp,
            },
            TraceClause::Require {
                target: "a".into(),
                span: sp,
            },
            TraceClause::Order {
                first: "a".into(),
                second: "b".into(),
                span: sp,
            },
        ],
        span: sp,
    };
    assert_eq!(
        ir_trace(&trace),
        IrTrace::When {
            cond: IrExpr::Bool(true),
            clauses: vec![
                IrTrace::Forbid {
                    target: "io".into()
                },
                IrTrace::Require { target: "a".into() },
                IrTrace::Order {
                    first: "a".into(),
                    second: "b".into(),
                },
            ],
        }
    );
}

#[test]
fn v1_lock_digest_does_not_cache_hit_after_v2_upgrade() {
    let src = r#"
unit lock_v2 v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
"#;
    let (_, v2_digest) = emit_src(src);
    let synthetic_v1_digest = sha256_hex(b"cairn.ir.v1 summary");
    assert_ne!(v2_digest, synthetic_v1_digest);

    let dir = fresh_tmp("lock_upgrade");
    let lock = dir.join("cairn.lock.json");
    let archive = dir.join("libcairn.a");
    let archive_bytes = b"fake-archive";
    fs::write(&archive, archive_bytes).unwrap();
    let archive_sha = sha256_hex(archive_bytes);
    let sources = vec![("lock_v2.ca".to_string(), sha256_hex(src.as_bytes()))];

    write_lock_file(&lock, &sources, &synthetic_v1_digest, &archive_sha).unwrap();
    assert_ne!(
        evaluate_lock(&lock, &sources, &v2_digest, &archive),
        LockStatus::CacheHit {}
    );
    assert_eq!(
        evaluate_lock(&lock, &sources, &v2_digest, &archive),
        LockStatus::Tampered {
            path: "canonical_ir_sha256".to_string()
        }
    );

    write_lock_file(&lock, &sources, &v2_digest, &archive_sha).unwrap();
    assert_eq!(
        evaluate_lock(&lock, &sources, &v2_digest, &archive),
        LockStatus::CacheHit {}
    );

    let _ = fs::remove_dir_all(&dir);
}
