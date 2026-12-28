//! Deterministic Canonical IR (`cairn.ir.v2`) serializer + SHA-256 digest.

use std::fmt::Write as _;

use crate::ast::{
    BinOp, CastTarget, Expr, MatchPat, OpBody, Stmt, TraceClause, TypeDecl, TypeKind, TypeRef, UnOp,
};
use crate::check::{ResolvedProgram, c_symbol_for};
use crate::sha256::sha256_hex;

pub const IR_SCHEMA: &str = "cairn.ir.v2";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrTypeRef {
    Bool,
    I32,
    I64,
    Named(String),
}

impl IrTypeRef {
    pub fn as_str(&self) -> &str {
        match self {
            Self::Bool => "bool",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Named(name) => name.as_str(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrExpr {
    Bool(bool),
    Int(i32),
    Int64(i64),
    Var(String),
    Unary {
        op: String,
        expr: Box<IrExpr>,
    },
    Cast {
        target: String,
        expr: Box<IrExpr>,
    },
    Binary {
        op: String,
        lhs: Box<IrExpr>,
        rhs: Box<IrExpr>,
    },
    Call {
        callee: String,
        args: Vec<IrExpr>,
    },
    StructLit {
        name: String,
        fields: Vec<(String, IrExpr)>,
    },
    Field {
        base: Box<IrExpr>,
        field: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrStmt {
    Let {
        name: String,
        ty: IrTypeRef,
        expr: IrExpr,
    },
    Assign {
        name: String,
        expr: IrExpr,
    },
    If {
        cond: IrExpr,
        then_body: Vec<IrStmt>,
        else_body: Vec<IrStmt>,
    },
    Match {
        scrutinee: IrExpr,
        arms: Vec<(Vec<String>, Vec<IrStmt>)>,
    },
    Return {
        expr: IrExpr,
    },
    Repeat {
        count: u32,
        body: Vec<IrStmt>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrTrace {
    Forbid { target: String },
    Require { target: String },
    Order { first: String, second: String },
    When { cond: IrExpr, clauses: Vec<IrTrace> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrType {
    Sum { variants: Vec<String> },
    Struct { fields: Vec<(String, IrTypeRef)> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrTypeDecl {
    pub name: String,
    pub ty: IrType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrParam {
    pub name: String,
    pub ty: IrTypeRef,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IrBudget {
    pub mem_bytes: u64,
    pub steps: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrRule {
    pub when: IrExpr,
    pub assert: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrOpKind {
    Native { body: Vec<IrStmt> },
    ExternC,
    ExternExec { command: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrOp {
    pub name: String,
    pub kind: IrOpKind,
    pub c_symbol: String,
    pub params: Vec<IrParam>,
    pub ret: IrTypeRef,
    pub budget: IrBudget,
    pub rules: Vec<IrRule>,
    pub traces: Vec<IrTrace>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrProtocolInvariant {
    pub name: String,
    pub expr: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrProtocol {
    pub name: String,
    pub state_ty: IrTypeRef,
    pub init_op: String,
    pub step_ops: Vec<String>,
    pub bound: u32,
    pub invariants: Vec<IrProtocolInvariant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrUnit {
    pub name: String,
    pub version: u32,
    pub uses: Vec<String>,
    pub types: Vec<IrTypeDecl>,
    pub ops: Vec<IrOp>,
    pub protocols: Vec<IrProtocol>,
}

pub fn ir_ty(ty: &TypeRef) -> IrTypeRef {
    match ty {
        TypeRef::Bool => IrTypeRef::Bool,
        TypeRef::I32 => IrTypeRef::I32,
        TypeRef::I64 => IrTypeRef::I64,
        TypeRef::Named(name) => IrTypeRef::Named(name.clone()),
    }
}

pub fn ir_expr(expr: &Expr) -> IrExpr {
    match expr {
        Expr::Bool(v) => IrExpr::Bool(*v),
        Expr::Int(v) => IrExpr::Int(*v),
        Expr::Int64(v) => IrExpr::Int64(*v),
        Expr::Ident(name) => IrExpr::Var(name.clone()),
        Expr::Unary { op, expr } => IrExpr::Unary {
            op: match op {
                UnOp::Not => "!",
                UnOp::Neg => "-",
            }
            .to_string(),
            expr: Box::new(ir_expr(expr)),
        },
        Expr::Cast { target, expr } => IrExpr::Cast {
            target: match target {
                CastTarget::I32 => "i32",
                CastTarget::I64 => "i64",
            }
            .to_string(),
            expr: Box::new(ir_expr(expr)),
        },
        Expr::Binary { op, lhs, rhs } => IrExpr::Binary {
            op: match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
            }
            .to_string(),
            lhs: Box::new(ir_expr(lhs)),
            rhs: Box::new(ir_expr(rhs)),
        },
        Expr::Call { callee, args } => IrExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(ir_expr).collect(),
        },
        Expr::StructLit { name, fields, .. } => IrExpr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), ir_expr(v)))
                .collect(),
        },
        Expr::Field { base, field } => IrExpr::Field {
            base: Box::new(ir_expr(base)),
            field: field.clone(),
        },
    }
}

pub fn ir_stmt(stmt: &Stmt) -> IrStmt {
    match stmt {
        Stmt::Let { name, ty, expr, .. } => IrStmt::Let {
            name: name.clone(),
            ty: ir_ty(ty),
            expr: ir_expr(expr),
        },
        Stmt::Assign { name, expr, .. } => IrStmt::Assign {
            name: name.clone(),
            expr: ir_expr(expr),
        },
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => IrStmt::If {
            cond: ir_expr(cond),
            then_body: then_body.iter().map(ir_stmt).collect(),
            else_body: else_body.iter().map(ir_stmt).collect(),
        },
        Stmt::Match {
            scrutinee, arms, ..
        } => IrStmt::Match {
            scrutinee: ir_expr(scrutinee),
            arms: arms
                .iter()
                .map(|arm| {
                    let pats = arm
                        .patterns
                        .iter()
                        .map(|p| match p {
                            MatchPat::Wildcard { .. } => "_".to_string(),
                            MatchPat::Variant {
                                type_name: Some(t),
                                variant,
                                ..
                            } => format!("{t}.{variant}"),
                            MatchPat::Variant {
                                type_name: None,
                                variant,
                                ..
                            } => variant.clone(),
                        })
                        .collect();
                    (pats, arm.body.iter().map(ir_stmt).collect())
                })
                .collect(),
        },
        Stmt::Return { expr, .. } => IrStmt::Return {
            expr: ir_expr(expr),
        },
        Stmt::Repeat { count, body, .. } => IrStmt::Repeat {
            count: *count,
            body: body.iter().map(ir_stmt).collect(),
        },
    }
}

pub fn ir_trace(clause: &TraceClause) -> IrTrace {
    match clause {
        TraceClause::Forbid { target, .. } => IrTrace::Forbid {
            target: target.clone(),
        },
        TraceClause::Require { target, .. } => IrTrace::Require {
            target: target.clone(),
        },
        TraceClause::Order { first, second, .. } => IrTrace::Order {
            first: first.clone(),
            second: second.clone(),
        },
        TraceClause::When { cond, clauses, .. } => IrTrace::When {
            cond: ir_expr(cond),
            clauses: clauses.iter().map(ir_trace).collect(),
        },
    }
}

pub fn ir_type(td: &TypeDecl) -> IrType {
    match &td.kind {
        TypeKind::Enum { variants } => IrType::Sum {
            variants: variants.clone(),
        },
        TypeKind::Struct { fields } => IrType::Struct {
            fields: fields
                .iter()
                .map(|f| (f.name.clone(), ir_ty(&f.ty)))
                .collect(),
        },
    }
}

pub fn canonicalize_program(prog: &ResolvedProgram) -> Vec<IrUnit> {
    let mut units: Vec<IrUnit> = prog
        .units
        .iter()
        .map(|u| {
            let mut uses = u.uses.clone();
            uses.sort();
            let types = u
                .types
                .iter()
                .map(|td| IrTypeDecl {
                    name: td.name.clone(),
                    ty: ir_type(td),
                })
                .collect();
            let ops = u
                .ops
                .iter()
                .map(|op| {
                    let q = format!("{}.{}", u.name, op.name);
                    let c_symbol = prog
                        .c_symbols
                        .get(&q)
                        .cloned()
                        .unwrap_or_else(|| c_symbol_for(&u.name, op));
                    let kind = match &op.body {
                        OpBody::Native(body) => IrOpKind::Native {
                            body: body.iter().map(ir_stmt).collect(),
                        },
                        OpBody::ExternC { .. } => IrOpKind::ExternC,
                        OpBody::ExternExec { command } => IrOpKind::ExternExec {
                            command: command.clone(),
                        },
                    };
                    IrOp {
                        name: op.name.clone(),
                        kind,
                        c_symbol,
                        params: op
                            .params
                            .iter()
                            .map(|p| IrParam {
                                name: p.name.clone(),
                                ty: ir_ty(&p.ty),
                            })
                            .collect(),
                        ret: ir_ty(&op.ret),
                        budget: IrBudget {
                            mem_bytes: op.budget.mem_bytes,
                            steps: op.budget.steps,
                        },
                        rules: op
                            .rules
                            .iter()
                            .map(|r| IrRule {
                                when: ir_expr(&r.when),
                                assert: ir_expr(&r.assert),
                            })
                            .collect(),
                        traces: op.traces.iter().map(ir_trace).collect(),
                    }
                })
                .collect();
            let protocols = u
                .protocols
                .iter()
                .map(|p| IrProtocol {
                    name: p.name.clone(),
                    state_ty: ir_ty(&p.state_ty),
                    init_op: p.init_op.clone(),
                    step_ops: p.step_ops.clone(),
                    bound: p.bound,
                    invariants: p
                        .invariants
                        .iter()
                        .map(|inv| IrProtocolInvariant {
                            name: inv.name.clone(),
                            expr: ir_expr(&inv.expr),
                        })
                        .collect(),
                })
                .collect();
            IrUnit {
                name: u.name.clone(),
                version: u.version,
                uses,
                types,
                ops,
                protocols,
            }
        })
        .collect();
    units.sort_by(|a, b| a.name.cmp(&b.name));
    units
}

pub fn emit_canonical_ir(prog: &ResolvedProgram) -> (String, String) {
    let units = canonicalize_program(prog);
    let mut w = JsonWriter { out: String::new() };
    w.write_program(&units);
    let digest = sha256_hex(w.out.as_bytes());
    (w.out, digest)
}

pub fn esc(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => r.push_str("\\\""),
            '\\' => r.push_str("\\\\"),
            '\n' => r.push_str("\\n"),
            '\r' => r.push_str("\\r"),
            '\t' => r.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(r, "\\u{:04x}", c as u32);
            }
            _ => r.push(ch),
        }
    }
    r
}

struct JsonWriter {
    out: String,
}

impl JsonWriter {
    fn str(&mut self, s: &str) {
        self.out.push('"');
        self.out.push_str(&esc(s));
        self.out.push('"');
    }

    fn list<T>(&mut self, items: &[T], sep: &str, mut f: impl FnMut(&mut Self, &T)) {
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(sep);
            }
            f(self, item);
        }
    }

    fn block_array<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.out.push('[');
        if !items.is_empty() {
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    self.out.push(',');
                }
                self.out.push_str("\n            ");
                f(self, item);
            }
            self.out.push_str("\n          ");
        }
        self.out.push(']');
    }

    fn write_program(&mut self, units: &[IrUnit]) {
        self.out.push_str("{\n  \"schema\": ");
        self.str(IR_SCHEMA);
        self.out.push_str(",\n  \"units\": [\n");
        self.list(units, ",\n", |w, u| w.write_unit(u));
        if !units.is_empty() {
            self.out.push('\n');
        }
        self.out.push_str("  ]\n}\n");
    }

    fn write_unit(&mut self, unit: &IrUnit) {
        self.out.push_str("    {\n      \"name\": ");
        self.str(&unit.name);
        let _ = write!(
            self.out,
            ",\n      \"version\": {},\n      \"uses\": [",
            unit.version
        );
        self.list(&unit.uses, ", ", |w, u| w.str(u));
        self.out.push_str("],\n      \"types\": [");
        self.list(&unit.types, ", ", |w, td| w.write_type_decl(td));
        self.out.push_str("],\n      \"ops\": [\n");
        self.list(&unit.ops, ",\n", |w, op| w.write_op(op));
        if !unit.ops.is_empty() {
            self.out.push('\n');
        }
        if unit.protocols.is_empty() {
            self.out.push_str("      ]\n    }");
        } else {
            self.out.push_str("      ],\n      \"protocols\": [\n");
            self.list(&unit.protocols, ",\n", |w, p| w.write_protocol(p));
            self.out.push_str("\n      ]\n    }");
        }
    }

    fn write_protocol(&mut self, p: &IrProtocol) {
        self.out.push_str("        {\"name\": ");
        self.str(&p.name);
        self.out.push_str(", \"state\": ");
        self.str(p.state_ty.as_str());
        self.out.push_str(", \"init\": ");
        self.str(&p.init_op);
        let _ = write!(self.out, ", \"bound\": {}, \"steps\": [", p.bound);
        self.list(&p.step_ops, ", ", |w, s| w.str(s));
        self.out.push_str("], \"invariants\": [");
        self.list(&p.invariants, ", ", |w, inv| {
            w.out.push_str("{\"name\": ");
            w.str(&inv.name);
            w.out.push_str(", \"expr\": ");
            w.write_expr(&inv.expr);
            w.out.push('}');
        });
        self.out.push_str("]}");
    }

    fn write_type_decl(&mut self, td: &IrTypeDecl) {
        self.out.push_str("{\"name\": ");
        self.str(&td.name);
        match &td.ty {
            IrType::Sum { variants } => {
                self.out.push_str(", \"variants\": [");
                self.list(variants, ", ", |w, v| w.str(v));
                self.out.push(']');
            }
            IrType::Struct { fields } => {
                self.out
                    .push_str(", \"variants\": [], \"kind\": \"struct\", \"fields\": [");
                self.list(fields, ", ", |w, (name, ty)| {
                    w.out.push_str("{\"name\": ");
                    w.str(name);
                    w.out.push_str(", \"type\": ");
                    w.str(ty.as_str());
                    w.out.push('}');
                });
                self.out.push(']');
            }
        }
        self.out.push('}');
    }

    fn write_op(&mut self, op: &IrOp) {
        let kind = match &op.kind {
            IrOpKind::Native { .. } => "native",
            IrOpKind::ExternC => "extern_c",
            IrOpKind::ExternExec { .. } => "extern_exec",
        };
        self.out.push_str("        {\n          \"name\": ");
        self.str(&op.name);
        let _ = write!(
            self.out,
            ",\n          \"kind\": \"{kind}\",\n          \"c_symbol\": "
        );
        self.str(&op.c_symbol);
        if let IrOpKind::ExternExec { command } = &op.kind {
            self.out.push_str(",\n          \"command\": ");
            self.str(command);
        }
        self.out.push_str(",\n          \"params\": [");
        self.list(&op.params, ", ", |w, p| {
            w.out.push_str("{\"name\": ");
            w.str(&p.name);
            w.out.push_str(", \"ty\": ");
            w.str(p.ty.as_str());
            w.out.push('}');
        });
        self.out.push_str("],\n          \"ret\": ");
        self.str(op.ret.as_str());
        let _ = write!(
            self.out,
            ",\n          \"budget\": {{\"mem_bytes\": {}, \"steps\": {}}},\n          \"rules\": ",
            op.budget.mem_bytes, op.budget.steps
        );
        self.block_array(&op.rules, |w, r| {
            w.out.push_str("{\"when\": ");
            w.write_expr(&r.when);
            w.out.push_str(", \"assert\": ");
            w.write_expr(&r.assert);
            w.out.push('}');
        });
        self.out.push_str(",\n          \"traces\": ");
        self.block_array(&op.traces, |w, t| w.write_trace(t));
        if let IrOpKind::Native { body } = &op.kind {
            self.out.push_str(",\n          \"body\": ");
            self.block_array(body, |w, s| w.write_stmt(s));
        }
        self.out.push_str("\n        }");
    }

    fn write_expr(&mut self, expr: &IrExpr) {
        match expr {
            IrExpr::Bool(v) => {
                let _ = write!(self.out, "{{\"kind\": \"bool\", \"value\": {v}}}");
            }
            IrExpr::Int(v) => {
                let _ = write!(self.out, "{{\"kind\": \"int\", \"value\": {v}}}");
            }
            IrExpr::Int64(v) => {
                let _ = write!(self.out, "{{\"kind\": \"int64\", \"value\": {v}}}");
            }
            IrExpr::Var(name) => {
                self.out.push_str("{\"kind\": \"var\", \"name\": ");
                self.str(name);
                self.out.push('}');
            }
            IrExpr::Unary { op, expr } => {
                self.out.push_str("{\"kind\": \"unary\", \"op\": ");
                self.str(op);
                self.out.push_str(", \"expr\": ");
                self.write_expr(expr);
                self.out.push('}');
            }
            IrExpr::Cast { target, expr } => {
                self.out.push_str("{\"kind\": \"cast\", \"target\": ");
                self.str(target);
                self.out.push_str(", \"expr\": ");
                self.write_expr(expr);
                self.out.push('}');
            }
            IrExpr::Binary { op, lhs, rhs } => {
                self.out.push_str("{\"kind\": \"binary\", \"op\": ");
                self.str(op);
                self.out.push_str(", \"lhs\": ");
                self.write_expr(lhs);
                self.out.push_str(", \"rhs\": ");
                self.write_expr(rhs);
                self.out.push('}');
            }
            IrExpr::Call { callee, args } => {
                self.out.push_str("{\"kind\": \"call\", \"callee\": ");
                self.str(callee);
                self.out.push_str(", \"args\": [");
                self.list(args, ", ", |w, a| w.write_expr(a));
                self.out.push_str("]}");
            }
            IrExpr::StructLit { name, fields } => {
                self.out.push_str("{\"kind\": \"struct_lit\", \"name\": ");
                self.str(name);
                self.out.push_str(", \"fields\": [");
                self.list(fields, ", ", |w, (k, v)| {
                    w.out.push_str("{\"name\": ");
                    w.str(k);
                    w.out.push_str(", \"expr\": ");
                    w.write_expr(v);
                    w.out.push('}');
                });
                self.out.push_str("]}");
            }
            IrExpr::Field { base, field } => {
                self.out.push_str("{\"kind\": \"field\", \"base\": ");
                self.write_expr(base);
                self.out.push_str(", \"field\": ");
                self.str(field);
                self.out.push('}');
            }
        }
    }

    fn write_stmt(&mut self, stmt: &IrStmt) {
        match stmt {
            IrStmt::Let { name, ty, expr } => {
                self.out.push_str("{\"kind\": \"let\", \"name\": ");
                self.str(name);
                self.out.push_str(", \"ty\": ");
                self.str(ty.as_str());
                self.out.push_str(", \"expr\": ");
                self.write_expr(expr);
                self.out.push('}');
            }
            IrStmt::Assign { name, expr } => {
                self.out.push_str("{\"kind\": \"assign\", \"name\": ");
                self.str(name);
                self.out.push_str(", \"expr\": ");
                self.write_expr(expr);
                self.out.push('}');
            }
            IrStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.out.push_str("{\"kind\": \"if\", \"cond\": ");
                self.write_expr(cond);
                self.out.push_str(", \"then\": [");
                self.list(then_body, ", ", |w, s| w.write_stmt(s));
                self.out.push_str("], \"else\": [");
                self.list(else_body, ", ", |w, s| w.write_stmt(s));
                self.out.push_str("]}");
            }
            IrStmt::Match { scrutinee, arms } => {
                self.out.push_str("{\"kind\": \"match\", \"scrutinee\": ");
                self.write_expr(scrutinee);
                self.out.push_str(", \"arms\": [");
                self.list(arms, ", ", |w, (pats, body)| {
                    w.out.push_str("{\"patterns\": [");
                    w.list(pats, ", ", |w2, p| w2.str(p));
                    w.out.push_str("], \"body\": [");
                    w.list(body, ", ", |w2, s| w2.write_stmt(s));
                    w.out.push_str("]}");
                });
                self.out.push_str("]}");
            }
            IrStmt::Return { expr } => {
                self.out.push_str("{\"kind\": \"return\", \"expr\": ");
                self.write_expr(expr);
                self.out.push('}');
            }
            IrStmt::Repeat { count, body } => {
                let _ = write!(
                    self.out,
                    "{{\"kind\": \"repeat\", \"count\": {count}, \"body\": ["
                );
                self.list(body, ", ", |w, s| w.write_stmt(s));
                self.out.push_str("]}");
            }
        }
    }

    fn write_trace(&mut self, trace: &IrTrace) {
        match trace {
            IrTrace::Forbid { target } => {
                self.out.push_str("{\"kind\": \"forbid\", \"target\": ");
                self.str(target);
                self.out.push('}');
            }
            IrTrace::Require { target } => {
                self.out.push_str("{\"kind\": \"require\", \"target\": ");
                self.str(target);
                self.out.push('}');
            }
            IrTrace::Order { first, second } => {
                self.out.push_str("{\"kind\": \"order\", \"first\": ");
                self.str(first);
                self.out.push_str(", \"second\": ");
                self.str(second);
                self.out.push('}');
            }
            IrTrace::When { cond, clauses } => {
                self.out.push_str("{\"kind\": \"when\", \"cond\": ");
                self.write_expr(cond);
                self.out.push_str(", \"clauses\": [");
                self.list(clauses, ", ", |w, c| w.write_trace(c));
                self.out.push_str("]}");
            }
        }
    }
}
