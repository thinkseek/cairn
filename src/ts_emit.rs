//! Deterministic zero-dependency erasable TypeScript emitter (`--emit-ts`).
//!
//! Lowers a checked pure/native [`ResolvedProgram`] into a standalone module
//! that runs under Node native type-stripping, passes
//! `tsc --strict --erasableSyntaxOnly`, and matches LLVM `i32` wrapping
//! semantics bit-for-bit.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::rust_emit::{
    BlockLiveness, StmtLiveness, alloc_op_name_map, alloc_type_name_map, analyze_stmts_liveness,
    ensure_native_only, rust_unit_prefix,
};

const PREC_TOP: u8 = 0;
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_CMP: u8 = 3;
const PREC_UNARY: u8 = 4;

/// JS/TS reserved words, ambient globals, and emitter helpers.
const TS_RESERVED: &str = "break case catch class const continue debugger default delete do else enum export extends false finally for function if import in instanceof new null return super switch this throw true try typeof var void while with yield let static implements interface package private protected public arguments eval await async number boolean string symbol object undefined NaN Infinity Math Number BigInt bigint globalThis Error Object String Array Boolean Function Symbol JSON console Promise Date RegExp Map Set WeakMap WeakSet Uint8Array Int32Array cairnI32Div cairnI32Rem cairnI64Div cairnI64Rem cairnI64MulDivFloor cairnI64MulDivCeil any unknown never";

fn ts_reserved(name: &str) -> bool {
    TS_RESERVED.split_ascii_whitespace().any(|r| r == name)
}

/// Deterministic TypeScript enum/struct name for a nominal Cairn type.
pub fn ts_type_name(unit_name: &str, type_name: &str) -> String {
    format!("{}{}", rust_unit_prefix(unit_name), type_name)
}

const TS_HELPERS: &[&str] = &[
    "cairnI32Div",
    "cairnI32Rem",
    "cairnI64Div",
    "cairnI64Rem",
    "cairnI64MulDivFloor",
    "cairnI64MulDivCeil",
];

/// Program-wide injective, collision-free TypeScript type names for all
/// nominal types, preserving legacy spellings when collision-free.
pub fn ts_type_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    alloc_type_name_map(
        prog,
        TS_RESERVED,
        &[],
        |u, t| {
            let base = ts_type_name(u, t);
            if base.starts_with("_cairn") || base.starts_with("cairnEq") {
                format!("cairnT_{base}")
            } else {
                base
            }
        },
        |base, n| format!("{base}__{n}"),
    )
}

/// Deterministic TypeScript function name for a native Cairn op.
pub fn ts_op_name(unit_name: &str, op_name: &str) -> String {
    format!("{}_{}", unit_name.replace('.', "_"), op_name)
}

/// Program-wide injective, collision-free TypeScript function names for all
/// native ops, preserving legacy spellings when collision-free.
pub fn ts_op_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    alloc_op_name_map(prog, &ts_type_name_map(prog), TS_HELPERS, Some("cairnEq"))
}

/// Injective, collision-free TypeScript function name for a native op across
/// the whole program, preserving legacy spellings when collision-free.
pub fn ts_op_name_in_program(prog: &ResolvedProgram, unit_name: &str, op_name: &str) -> String {
    ts_op_name_map(prog)
        .get(&(unit_name.to_string(), op_name.to_string()))
        .cloned()
        .unwrap_or_else(|| ts_op_name(unit_name, op_name))
}

fn ts_type(ty: &ResolvedType, type_names: &BTreeMap<(String, String), String>) -> String {
    match ty {
        ResolvedType::Bool => "boolean".to_string(),
        ResolvedType::I32 => "number".to_string(),
        ResolvedType::I64 => "bigint".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => type_names
            .get(&(unit.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| ts_type_name(unit, name)),
    }
}

/// Member access for a generated TypeScript enum value; `__proto__` must use
/// bracket access so it reads the own data property instead of the prototype.
pub(crate) fn ts_member(owner: &str, member: &str) -> String {
    if member == "__proto__" {
        format!("{owner}[\"__proto__\"]")
    } else {
        format!("{owner}.{member}")
    }
}

fn ts_norm_expr(
    prog: &ResolvedProgram,
    rty: &ResolvedType,
    expr: &str,
    visiting: &mut BTreeSet<(String, String)>,
) -> String {
    match rty {
        ResolvedType::Bool => format!("Boolean({expr})"),
        ResolvedType::I32 => format!("{expr} | 0"),
        ResolvedType::I64 => format!("globalThis.BigInt.asIntN(64, {expr})"),
        ResolvedType::Enum { .. } => expr.to_string(),
        ResolvedType::Struct { unit, name } => {
            let key = (unit.clone(), name.clone());
            if !visiting.insert(key.clone()) {
                return expr.to_string();
            }
            let owner = prog
                .units
                .iter()
                .find(|u| &u.name == unit)
                .expect("checked struct owner");
            let fields = prog.structs.get(&key).expect("checked struct fields");
            let inits: Vec<String> = fields
                .iter()
                .map(|fd| {
                    let fty = prog
                        .resolve_type(owner, &fd.ty)
                        .expect("checked field type");
                    let (field_key, access) = if fd.name == "__proto__" {
                        (
                            "[\"__proto__\"]".to_string(),
                            format!("{expr}[\"__proto__\"]"),
                        )
                    } else {
                        (fd.name.clone(), format!("{expr}.{}", fd.name))
                    };
                    let val = ts_norm_expr(prog, &fty, &access, visiting);
                    format!("{field_key}: {val}")
                })
                .collect();
            visiting.remove(&key);
            if inits.is_empty() {
                "{}".to_string()
            } else {
                format!("{{ {} }}", inits.join(", "))
            }
        }
    }
}

fn ts_eq_fn_name(ty: &ResolvedType, type_names: &BTreeMap<(String, String), String>) -> String {
    match ty {
        ResolvedType::Struct { unit, name } => format!(
            "cairnEq{}",
            type_names
                .get(&(unit.clone(), name.clone()))
                .cloned()
                .unwrap_or_else(|| ts_type_name(unit, name))
        ),
        _ => unreachable!("structural equality needs a struct"),
    }
}

/// Lexical bindings of one block: Cairn name -> (type, unique TS name).
/// Every `let` gets a fresh TS name because JS rejects redeclaring a
/// block-scoped name, while Cairn allows shadowing a param or an outer local.
#[derive(Clone)]
struct Scope {
    bindings: BTreeMap<String, (ResolvedType, String)>,
    /// TS names already taken in the enclosing function (params + locals).
    taken: BTreeSet<String>,
}

struct TsFnGen<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    /// Program-wide injective op name allocation.
    op_names: &'a BTreeMap<(String, String), String>,
    /// Program-wide injective type name allocation.
    type_names: &'a BTreeMap<(String, String), String>,
    /// Struct types compared with `==`/`!=` in the current function.
    eq_structs: BTreeSet<ResolvedType>,
}

impl<'a> TsFnGen<'a> {
    fn type_name(&self, unit: &str, name: &str) -> String {
        self.type_names
            .get(&(unit.to_string(), name.to_string()))
            .cloned()
            .unwrap_or_else(|| ts_type_name(unit, name))
    }

    /// Local/param identifier: escapes reserved words, helper names
    /// (`cairn*` / `_cairn*`) and emitted globals a local would shadow.
    fn ts_local(&self, name: &str) -> String {
        let shadows_type = self.type_names.values().any(|t| t == name);
        let shadows_op = self.op_names.values().any(|n| n == name);
        let escape = name.trim_start_matches('_').starts_with("cairn")
            || shadows_type
            || shadows_op
            || ts_reserved(name);
        if escape {
            format!("cairn_{name}")
        } else {
            name.to_string()
        }
    }

    fn resolve(&self, ty: &TypeRef) -> ResolvedType {
        self.prog
            .resolve_type(self.unit, ty)
            .expect("checked type reference")
    }

    /// Static type of an expression; `None` for anything that is never a
    /// struct (literals, unary/binary ops, unqualified enum variants).
    fn infer_expr_type(&self, expr: &Expr, scope: &Scope) -> Option<ResolvedType> {
        crate::check::resolve_nonscalar_expr_type(self.prog, self.unit, expr, &|name| {
            scope.bindings.get(name).map(|(ty, _)| ty)
        })
    }

    fn emit_stmts(
        &mut self,
        out: &mut String,
        stmts: &[Stmt],
        scope: &mut Scope,
        indent: usize,
        liveness: &BlockLiveness,
    ) {
        let pad = "    ".repeat(indent);
        for (stmt, info) in stmts.iter().zip(&liveness.stmts) {
            match (stmt, info) {
                (
                    Stmt::Let { name, ty, expr, .. },
                    &StmtLiveness::Let {
                        init_live,
                        writes_in_rest,
                    },
                ) => {
                    let rty = self.resolve(ty);
                    // The initializer still sees the outer binding of a shadowing `let`.
                    let val = init_live.then(|| self.emit_expr(expr, scope, PREC_TOP));
                    let base = self.ts_local(name);
                    let (mut ts_name, mut n) = (base.clone(), 0);
                    while !scope.taken.insert(ts_name.clone()) {
                        n += 1;
                        ts_name = format!("{base}_{n}");
                    }
                    scope
                        .bindings
                        .insert(name.clone(), (rty.clone(), ts_name.clone()));
                    if let Some(val) = val {
                        let _ = writeln!(
                            out,
                            "{pad}let {ts_name}: {} = {val};",
                            ts_type(&rty, self.type_names)
                        );
                    } else if writes_in_rest > 0 {
                        let _ = writeln!(
                            out,
                            "{pad}let {ts_name}!: {};",
                            ts_type(&rty, self.type_names)
                        );
                    }
                }
                (Stmt::Assign { name, expr, .. }, &StmtLiveness::Assign { live }) => {
                    if !live {
                        continue;
                    }
                    let val = self.emit_expr(expr, scope, PREC_TOP);
                    let _ = writeln!(out, "{pad}{} = {val};", scope.bindings[name].1);
                }
                (Stmt::Repeat { count, body, .. }, StmtLiveness::Repeat { body: body_live }) => {
                    // Sibling loops in one block each own a fresh per-`for` binding.
                    let counter = format!("_cairnI{indent}");
                    let _ = writeln!(
                        out,
                        "{pad}for (let {counter} = 0; {counter} < {count}; {counter}++) {{"
                    );
                    self.emit_stmts(out, body, &mut scope.clone(), indent + 1, body_live);
                    let _ = writeln!(out, "{pad}}}");
                }
                (
                    Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        ..
                    },
                    StmtLiveness::If {
                        then_block,
                        else_block,
                    },
                ) => {
                    let (mut cond, mut then_body, mut else_body) =
                        (cond, then_body.as_slice(), else_body.as_slice());
                    let (mut cur_then_live, mut cur_else_live) = (then_block, else_block);
                    let mut joint = String::new();
                    loop {
                        let c = self.emit_expr(cond, scope, PREC_TOP);
                        let _ = writeln!(out, "{pad}{joint}if ({c}) {{");
                        joint = "} else ".to_string();
                        self.emit_stmts(
                            out,
                            then_body,
                            &mut scope.clone(),
                            indent + 1,
                            cur_then_live,
                        );
                        match (else_body, cur_else_live.stmts.as_slice()) {
                            ([], _) => break,
                            (
                                [
                                    Stmt::If {
                                        cond: nc,
                                        then_body: nt,
                                        else_body: ne,
                                        ..
                                    },
                                ],
                                [
                                    StmtLiveness::If {
                                        then_block: ntl,
                                        else_block: nel,
                                    },
                                ],
                            ) => {
                                (cond, then_body, else_body) = (nc, nt.as_slice(), ne.as_slice());
                                (cur_then_live, cur_else_live) = (ntl, nel);
                            }
                            _ => {
                                let _ = writeln!(out, "{pad}}} else {{");
                                self.emit_stmts(
                                    out,
                                    else_body,
                                    &mut scope.clone(),
                                    indent + 1,
                                    cur_else_live,
                                );
                                break;
                            }
                        }
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
                (
                    Stmt::Match {
                        scrutinee, arms, ..
                    },
                    StmtLiveness::Match { arms: arm_lives },
                ) => {
                    let env: BTreeMap<String, ResolvedType> = scope
                        .bindings
                        .iter()
                        .map(|(k, (ty, _))| (k.clone(), ty.clone()))
                        .collect();
                    let (enum_unit, enum_name) =
                        crate::check::expr_enum_type(self.prog, self.unit, scrutinee, &env)
                            .expect("checked match scrutinee is enum");
                    let ts_enum = self.type_name(&enum_unit, &enum_name);
                    let sc = self.emit_expr(scrutinee, scope, PREC_TOP);
                    let _ = writeln!(out, "{pad}switch ({sc}) {{");
                    let last_idx = arms.len().saturating_sub(1);
                    for (idx, (arm, arm_live)) in arms.iter().zip(arm_lives).enumerate() {
                        let is_default = idx == last_idx
                            || arm
                                .patterns
                                .iter()
                                .any(|p| matches!(p, MatchPat::Wildcard { .. }));
                        if is_default {
                            let _ = writeln!(out, "{pad}    default: {{");
                        } else {
                            for pat in &arm.patterns {
                                if let Ok(Some((_, vname))) = self
                                    .prog
                                    .resolve_match_pattern(self.unit, &enum_unit, &enum_name, pat)
                                {
                                    let member = ts_member(&ts_enum, &vname);
                                    let _ = writeln!(out, "{pad}    case {member}:");
                                }
                            }
                            let _ = writeln!(out, "{pad}    {{");
                        }
                        self.emit_stmts(out, &arm.body, &mut scope.clone(), indent + 2, arm_live);
                        if !arm_live.always_returns {
                            let _ = writeln!(out, "{pad}        break;");
                        }
                        let _ = writeln!(out, "{pad}    }}");
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
                (Stmt::Return { expr, .. }, StmtLiveness::Return) => {
                    let val = self.emit_expr(expr, scope, PREC_TOP);
                    let _ = writeln!(out, "{pad}return {val};");
                    break;
                }
                _ => unreachable!("liveness info aligns with statements"),
            }
        }
    }

    fn is_i64(&self, expr: &Expr, scope: &Scope) -> bool {
        crate::check::expr_is_i64_with(self.prog, self.unit, expr, &|name| {
            scope.bindings.get(name).map(|(ty, _)| ty)
        })
    }

    fn emit_expr(&mut self, expr: &Expr, scope: &Scope, parent_prec: u8) -> String {
        match expr {
            Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Expr::Int(n) => n.to_string(),
            Expr::Int64(n) => format!("{n}n"),
            Expr::Ident(name) => match scope.bindings.get(name) {
                Some((_, ts_name)) => ts_name.clone(),
                None => {
                    let (rty, _) = self
                        .prog
                        .resolve_variant_resolved(self.unit, name)
                        .expect("checked variant");
                    match rty {
                        ResolvedType::Enum { unit, name: tname } => {
                            ts_member(&self.type_name(&unit, &tname), name)
                        }
                        _ => panic!("checked enum variant `{name}`"),
                    }
                }
            },
            Expr::Unary {
                op: UnOp::Not,
                expr,
            } => format!("!{}", self.emit_expr(expr, scope, PREC_UNARY)),
            // Every integer result is forced back into two's complement range.
            // Always parenthesize the operand so `-(-5)` never emits `--5` (JS prefix decrement).
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                let inner = self.emit_expr(expr, scope, PREC_TOP);
                if self.is_i64(expr, scope) {
                    format!("globalThis.BigInt.asIntN(64, -({inner}))")
                } else {
                    format!("((-({inner})) | 0)")
                }
            }
            Expr::Cast { target, expr } => {
                let src_i64 = self.is_i64(expr, scope);
                let inner = self.emit_expr(expr, scope, PREC_TOP);
                match (target, src_i64) {
                    (CastTarget::I64, false) => format!("globalThis.BigInt({inner})"),
                    (CastTarget::I32, true) => {
                        format!("globalThis.Number(globalThis.BigInt.asIntN(32, {inner}))")
                    }
                    _ => inner,
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
            } => {
                let sym = if *op == BinOp::Add { "+" } else { "-" };
                let l = self.emit_expr(lhs, scope, PREC_TOP);
                let r = self.emit_expr(rhs, scope, PREC_TOP);
                if self.is_i64(lhs, scope) {
                    format!("globalThis.BigInt.asIntN(64, ({l}) {sym} ({r}))")
                } else {
                    format!("(({l} {sym} {r}) | 0)")
                }
            }
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => {
                let l = self.emit_expr(lhs, scope, PREC_TOP);
                let r = self.emit_expr(rhs, scope, PREC_TOP);
                if self.is_i64(lhs, scope) {
                    format!("globalThis.BigInt.asIntN(64, ({l}) * ({r}))")
                } else {
                    format!("globalThis.Math.imul({l}, {r})")
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Div | BinOp::Rem),
                lhs,
                rhs,
            } => {
                let is64 = self.is_i64(lhs, scope);
                let f = match (*op, is64) {
                    (BinOp::Div, true) => "cairnI64Div",
                    (BinOp::Rem, true) => "cairnI64Rem",
                    (BinOp::Div, false) => "cairnI32Div",
                    (BinOp::Rem, false) => "cairnI32Rem",
                    _ => unreachable!(),
                };
                let l = self.emit_expr(lhs, scope, PREC_TOP);
                let r = self.emit_expr(rhs, scope, PREC_TOP);
                format!("{f}({l}, {r})")
            }
            // `===` on objects compares identity, so struct operands go through
            // a generated field-wise equality function instead.
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } => {
                let l = self.emit_expr(lhs, scope, PREC_UNARY);
                let r = self.emit_expr(rhs, scope, PREC_UNARY);
                let s = match self.infer_expr_type(lhs, scope) {
                    Some(ty @ ResolvedType::Struct { .. }) => {
                        self.eq_structs.insert(ty.clone());
                        let call = format!("{}({l}, {r})", ts_eq_fn_name(&ty, self.type_names));
                        if *op == BinOp::Eq {
                            call
                        } else {
                            format!("!{call}")
                        }
                    }
                    _ => format!("{l} {} {r}", if *op == BinOp::Eq { "===" } else { "!==" }),
                };
                if PREC_CMP < parent_prec {
                    format!("({s})")
                } else {
                    s
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let (own, arg, sym) = match op {
                    BinOp::Or => (PREC_OR, PREC_OR, "||"),
                    BinOp::And => (PREC_AND, PREC_AND, "&&"),
                    BinOp::Lt => (PREC_CMP, PREC_UNARY, "<"),
                    BinOp::Le => (PREC_CMP, PREC_UNARY, "<="),
                    BinOp::Gt => (PREC_CMP, PREC_UNARY, ">"),
                    BinOp::Ge => (PREC_CMP, PREC_UNARY, ">="),
                    _ => unreachable!("arithmetic and equality are handled above"),
                };
                let l = self.emit_expr(lhs, scope, arg);
                let r = self.emit_expr(rhs, scope, arg);
                let s = format!("{l} {sym} {r}");
                if own < parent_prec {
                    format!("({s})")
                } else {
                    s
                }
            }
            Expr::Call { callee, args } => {
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| self.emit_expr(a, scope, PREC_TOP))
                    .collect();
                if self.prog.resolve_callee(self.unit, callee).is_none() {
                    let f = match callee.as_str() {
                        "i64_mul_div_floor" => "cairnI64MulDivFloor",
                        "i64_mul_div_ceil" => "cairnI64MulDivCeil",
                        _ => panic!("checked callee"),
                    };
                    return format!("{f}({})", rendered.join(", "));
                }
                let q = self
                    .prog
                    .resolve_callee(self.unit, callee)
                    .expect("checked callee");
                let target = self.prog.find_op(&q).expect("checked op");
                let owner = &self.prog.op_index[&q].0;
                let fname = self
                    .op_names
                    .get(&(owner.clone(), target.name.clone()))
                    .cloned()
                    .unwrap_or_else(|| ts_op_name(owner, &target.name));
                format!("{fname}({})", rendered.join(", "))
            }
            Expr::StructLit { name, fields, .. } => {
                let decls = self
                    .prog
                    .struct_fields(self.unit, name)
                    .expect("checked struct fields");
                let inits: Vec<String> = decls
                    .iter()
                    .map(|fd| {
                        let fe = fields
                            .iter()
                            .find(|(n, _)| n == &fd.name)
                            .map(|(_, e)| e)
                            .expect("checked field");
                        // `__proto__: x` in an object literal mutates the
                        // prototype instead of defining an own property; a
                        // computed key always creates an own data property.
                        let key = if fd.name == "__proto__" {
                            "[\"__proto__\"]".to_string()
                        } else {
                            fd.name.clone()
                        };
                        format!("{key}: {}", self.emit_expr(fe, scope, PREC_TOP))
                    })
                    .collect();
                format!("{{ {} }}", inits.join(", "))
            }
            Expr::Field { base, field } => {
                // Qualified closed-enum variant `TypeName.VariantName`.
                if let Expr::Ident(tname) = base.as_ref()
                    && !scope.bindings.contains_key(tname)
                    && let Ok(ResolvedType::Enum { unit, name }) = self
                        .prog
                        .resolve_type(self.unit, &TypeRef::Named(tname.clone()))
                {
                    return ts_member(&self.type_name(&unit, &name), field);
                }
                let base_s = self.emit_expr(base, scope, PREC_TOP);
                if field == "__proto__" {
                    // Never read the inherited `Object.prototype.__proto__`
                    // accessor for a generated `__proto__` field.
                    if matches!(base.as_ref(), Expr::StructLit { .. }) {
                        format!("({base_s})[\"__proto__\"]")
                    } else {
                        format!("{base_s}[\"__proto__\"]")
                    }
                } else if matches!(base.as_ref(), Expr::StructLit { .. }) {
                    format!("({base_s}).{field}")
                } else {
                    format!("{base_s}.{field}")
                }
            }
        }
    }
}

/// Emit a field-wise structural equality function for every struct in `needed`
/// plus, recursively, every struct nested in one of its fields.
fn emit_eq_fns(
    prog: &ResolvedProgram,
    needed: &BTreeSet<ResolvedType>,
    type_names: &BTreeMap<(String, String), String>,
) -> String {
    let mut done = BTreeSet::new();
    let mut queue: Vec<ResolvedType> = needed.iter().cloned().collect();
    let mut out = String::new();
    while let Some(ResolvedType::Struct { unit, name }) = queue.pop() {
        let ty = ResolvedType::Struct {
            unit: unit.clone(),
            name: name.clone(),
        };
        if !done.insert(ty.clone()) {
            continue;
        }
        let owner = prog
            .units
            .iter()
            .find(|u| u.name == unit)
            .expect("checked struct owner");
        let mut conds = Vec::new();
        for fd in &prog.structs[&(unit, name)] {
            let fty = prog
                .resolve_type(owner, &fd.ty)
                .expect("checked field type");
            let (a, b) = if fd.name == "__proto__" {
                (
                    "a[\"__proto__\"]".to_string(),
                    "b[\"__proto__\"]".to_string(),
                )
            } else {
                (format!("a.{}", fd.name), format!("b.{}", fd.name))
            };
            conds.push(match fty {
                nested @ ResolvedType::Struct { .. } => {
                    queue.push(nested.clone());
                    format!("{}({a}, {b})", ts_eq_fn_name(&nested, type_names))
                }
                _ => format!("{a} === {b}"),
            });
        }
        let body = if conds.is_empty() {
            "true".to_string()
        } else {
            conds.join(" && ")
        };
        let (name, ty) = (ts_eq_fn_name(&ty, type_names), ts_type(&ty, type_names));
        let _ = writeln!(
            out,
            "function {name}(a: {ty}, b: {ty}): boolean {{\n    return {body};\n}}\n"
        );
    }
    out
}

/// Emit a standalone erasable TypeScript module for `prog`.
///
/// Fails closed if any unit contains an `extern "c"` or `extern "exec"` op.
pub fn emit_ts_module(prog: &ResolvedProgram) -> Result<String, String> {
    ensure_native_only(prog, "TypeScript")?;

    let uses_i64 = crate::check::program_uses_i64(prog);
    let lib_ref = if uses_i64 {
        "/// <reference lib=\"es2020\" />\n"
    } else {
        "/// <reference lib=\"es2015\" />\n"
    };
    let mut out = format!(
        "{lib_ref}// Generated by cairnc --emit-ts — verified zero-dependency TypeScript module; do not edit.\n"
    );
    let units: Vec<String> = prog
        .units
        .iter()
        .map(|u| format!("{} (v{})", u.name, u.version))
        .collect();
    let _ = writeln!(out, "// Canonical units: {}\n", units.join(", "));
    let (div32, rem32, div64, rem64) = crate::check::program_bodies_use_div_rem_by_width(prog);
    let (muldiv_floor, muldiv_ceil) = crate::rust_emit::program_mul_div_intrinsics(prog);
    for (used, helper) in [
        (
            div32,
            "function cairnI32Div(a: number, b: number): number {\n    return b === 0 ? 0 : (globalThis.Math.trunc(a / b) | 0);\n}\n\n",
        ),
        (
            rem32,
            "function cairnI32Rem(a: number, b: number): number {\n    return b === 0 ? 0 : ((a % b) | 0);\n}\n\n",
        ),
        (
            div64,
            "function cairnI64Div(a: bigint, b: bigint): bigint {\n    if (b === 0n) return 0n;\n    if (a === -9223372036854775808n && b === -1n) return -9223372036854775808n;\n    return globalThis.BigInt.asIntN(64, a / b);\n}\n\n",
        ),
        (
            rem64,
            "function cairnI64Rem(a: bigint, b: bigint): bigint {\n    if (b === 0n || (a === -9223372036854775808n && b === -1n)) return 0n;\n    return globalThis.BigInt.asIntN(64, a % b);\n}\n\n",
        ),
        (
            muldiv_floor,
            "function cairnI64MulDivFloor(a: bigint, b: bigint, c: bigint): bigint {\n    if (c === 0n) return 0n;\n    let num = a * b;\n    let den = c;\n    if (den < 0n) {\n        num = -num;\n        den = -den;\n    }\n    let q = num / den;\n    if (num < 0n && num % den !== 0n) q -= 1n;\n    if (q < -9223372036854775808n) return -9223372036854775808n;\n    if (q > 9223372036854775807n) return 9223372036854775807n;\n    return q;\n}\n\n",
        ),
        (
            muldiv_ceil,
            "function cairnI64MulDivCeil(a: bigint, b: bigint, c: bigint): bigint {\n    if (c === 0n) return 0n;\n    let num = a * b;\n    let den = c;\n    if (den < 0n) {\n        num = -num;\n        den = -den;\n    }\n    let q = num / den;\n    if (num > 0n && num % den !== 0n) q += 1n;\n    if (q < -9223372036854775808n) return -9223372036854775808n;\n    if (q > 9223372036854775807n) return 9223372036854775807n;\n    return q;\n}\n\n",
        ),
    ] {
        if used {
            out.push_str(helper);
        }
    }

    let type_names = ts_type_name_map(prog);
    for u in &prog.units {
        for td in &u.types {
            let tname = type_names
                .get(&(u.name.clone(), td.name.clone()))
                .cloned()
                .unwrap_or_else(|| ts_type_name(&u.name, &td.name));
            match &td.kind {
                TypeKind::Enum { variants } => {
                    let body: Vec<String> = variants
                        .iter()
                        .enumerate()
                        .map(|(idx, v)| {
                            let key = if v == "__proto__" {
                                "[\"__proto__\"]".to_string()
                            } else {
                                v.clone()
                            };
                            format!("    {key}: {idx},")
                        })
                        .collect();
                    let _ = writeln!(
                        out,
                        "export const {tname} = {{\n{}\n}} as const;\nexport type {tname} = (typeof {tname})[keyof typeof {tname}];",
                        body.join("\n")
                    );
                }
                TypeKind::Struct { fields } => {
                    let _ = writeln!(out, "export interface {tname} {{");
                    for f in fields {
                        let fty = ts_type(
                            &prog.resolve_type(u, &f.ty).expect("checked field type"),
                            &type_names,
                        );
                        let _ = writeln!(out, "    readonly {}: {fty};", f.name);
                    }
                    out.push('}');
                }
            }
            out.push_str("\n\n");
        }
    }

    let mut body = String::new();
    let mut eq_structs = BTreeSet::new();
    let op_names = alloc_op_name_map(prog, &type_names, TS_HELPERS, Some("cairnEq"));
    let mut module_taken: BTreeSet<String> = TS_HELPERS.iter().map(|s| (*s).to_string()).collect();
    for t in type_names.values() {
        module_taken.insert(t.clone());
        module_taken.insert(format!("cairnEq{t}"));
    }
    module_taken.extend(op_names.values().cloned());
    for u in &prog.units {
        for op in &u.ops {
            let OpBody::Native(stmts) = &op.body else {
                continue;
            };
            let liveness = analyze_stmts_liveness(stmts);
            let mut fn_gen = TsFnGen {
                prog,
                unit: u,
                op_names: &op_names,
                type_names: &type_names,
                eq_structs: BTreeSet::new(),
            };
            let mut scope = Scope {
                bindings: BTreeMap::new(),
                taken: module_taken.clone(),
            };
            let (mut params, mut norms) = (Vec::new(), String::new());
            for p in &op.params {
                let rty = fn_gen.resolve(&p.ty);
                let referenced = liveness.live_in.contains(&p.name)
                    || liveness.live_writes.get(&p.name).copied().unwrap_or(0) > 0;
                let ts_name = fn_gen.ts_local(&p.name);
                let base = if referenced {
                    ts_name
                } else {
                    format!("_{ts_name}")
                };
                let (mut pname, mut n) = (base.clone(), 0usize);
                while !scope.taken.insert(pname.clone()) {
                    n += 1;
                    pname = format!("{base}_{n}");
                }
                if referenced {
                    match &rty {
                        ResolvedType::Bool => {
                            let _ = writeln!(norms, "    {pname} = Boolean({pname});");
                        }
                        ResolvedType::I32 => {
                            // Untyped JS callers and `-0` cannot break the 32-bit invariant.
                            let _ = writeln!(norms, "    {pname} = {pname} | 0;");
                        }
                        ResolvedType::I64 => {
                            let _ = writeln!(
                                norms,
                                "    {pname} = globalThis.BigInt.asIntN(64, {pname});"
                            );
                        }
                        ResolvedType::Struct { .. } => {
                            let norm = ts_norm_expr(prog, &rty, &pname, &mut BTreeSet::new());
                            let _ = writeln!(norms, "    {pname} = {norm};");
                        }
                        ResolvedType::Enum { .. } => {}
                    }
                }
                params.push(format!("{pname}: {}", ts_type(&rty, &type_names)));
                scope.bindings.insert(p.name.clone(), (rty, pname));
            }
            let fname = op_names
                .get(&(u.name.clone(), op.name.clone()))
                .cloned()
                .unwrap_or_else(|| ts_op_name(&u.name, &op.name));
            let _ = write!(
                body,
                "export function {fname}({}): {} {{\n{norms}",
                params.join(", "),
                ts_type(&fn_gen.resolve(&op.ret), &type_names)
            );
            fn_gen.emit_stmts(&mut body, stmts, &mut scope, 1, &liveness);
            if !liveness.always_returns {
                body.push_str("    throw new Error(\"unreachable\");\n");
            }
            body.push_str("}\n\n");
            eq_structs.append(&mut fn_gen.eq_structs);
        }
    }

    out.push_str(&emit_eq_fns(prog, &eq_structs, &type_names));
    out.push_str(&body);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check_program;
    use crate::parser::parse_unit;

    fn check_units(sources: &[&str]) -> ResolvedProgram {
        let units = sources
            .iter()
            .map(|src| parse_unit(src).expect("parse fixture"))
            .collect();
        check_program(units).expect("check fixture")
    }

    #[test]
    fn ts_reserved_covers_keywords_globals_and_helpers() {
        for word in [
            "class",
            "default",
            "Error",
            "Promise",
            "bigint",
            "never",
            "cairnI32Div",
            "cairnI32Rem",
            "cairnI64Div",
            "cairnI64Rem",
            "cairnI64MulDivFloor",
            "cairnI64MulDivCeil",
            "any",
            "unknown",
            "globalThis",
            "Math",
            "Number",
            "BigInt",
            "Boolean",
        ] {
            assert!(ts_reserved(word), "expected `{word}` in TS_RESERVED");
        }
        for safe in ["Point", "cairnEqPoint", "_cairnTmp", "user_value"] {
            assert!(!ts_reserved(safe), "unexpected reserved word `{safe}`");
        }

        let prog = check_units(&[r#"unit _ v1
type class = { v: i32 }
type default = { v: i32 }
type Error = { v: i32 }
type Promise = { v: i32 }
type bigint = { v: i32 }
type never = { v: i32 }
type cairnI32Div = { v: i32 }

op check_reserved(
  class: class,
  default: default,
  Error: Error,
  Promise: Promise,
  bigint: bigint,
  never: never,
  cairnI32Div: cairnI32Div
) -> i32
  budget mem <= 64B, steps <= 32
{
  let x: i32 = class.v + default.v + Error.v + Promise.v + bigint.v + never.v;
  return x / cairnI32Div.v;
}
"#]);

        let type_names = ts_type_name_map(&prog);
        let mapped: BTreeSet<&str> = type_names.values().map(String::as_str).collect();
        assert_eq!(
            mapped.len(),
            7,
            "all reserved type names must stay distinct"
        );
        for raw in [
            "class",
            "default",
            "Error",
            "Promise",
            "bigint",
            "never",
            "cairnI32Div",
        ] {
            let escaped = &type_names[&("_".to_string(), raw.to_string())];
            assert_ne!(escaped, raw, "reserved type `{raw}` must be escaped");
            assert!(
                !ts_reserved(escaped),
                "escaped type `{escaped}` must not be reserved"
            );
        }

        let ts = emit_ts_module(&prog).expect("emit ts");
        assert_eq!(ts.matches("function cairnI32Div(").count(), 1, "{ts}");
        assert!(ts.contains("export interface class__2 {"), "{ts}");
        assert!(ts.contains("export interface cairnI32Div__2 {"), "{ts}");
        for p in [
            "cairn_class: class__2",
            "cairn_default: default__2",
            "cairn_Error: Error__2",
            "cairn_Promise: Promise__2",
            "cairn_bigint: bigint__2",
            "cairn_never: never__2",
            "cairn_cairnI32Div: cairnI32Div__2",
        ] {
            assert!(ts.contains(p), "missing escaped param `{p}`:\n{ts}");
        }
    }

    #[test]
    fn helper_prefix_types_and_locals_do_not_collide() {
        let prog = check_units(&[r#"unit _ v1
type _cairn = { a: i32 }
type _cairnTmp = { b: i32 }
type Box = { v: i32 }
type cairnEqBox = { w: i32 }
type cairnT_cairnEqBox = { z: i32 }

op check_prefixes(x: Box, y: Box, _cairnI1: i32, cairnEqBox: i32) -> bool
  budget mem <= 64B, steps <= 32
{
  let mut acc: i32 = _cairnI1 + cairnEqBox;
  repeat 2 {
    let _cairnI0: i32 = acc;
    acc = _cairnI0 + 1;
  }
  if acc == 0 {
    return x == y;
  }
  return x == y;
}
"#]);

        let type_names = ts_type_name_map(&prog);
        let op_names = ts_op_name_map(&prog);
        let unique_types: BTreeSet<&str> = type_names.values().map(String::as_str).collect();
        assert_eq!(unique_types.len(), 5, "all 5 types must map distinctly");
        for raw in ["_cairn", "_cairnTmp", "cairnEqBox", "cairnT_cairnEqBox"] {
            let escaped = &type_names[&("_".to_string(), raw.to_string())];
            assert!(
                !escaped.starts_with("_cairn") && !escaped.starts_with("cairnEq"),
                "type `{raw}` kept forbidden helper prefix: `{escaped}`"
            );
        }
        assert!(
            op_names
                .values()
                .all(|o| !unique_types.contains(o.as_str())),
            "op names must stay disjoint from types"
        );

        let ts = emit_ts_module(&prog).expect("emit ts");
        assert_eq!(ts.matches("function cairnEqBox(").count(), 1, "{ts}");
        assert!(ts.contains("export interface cairnT__cairn {"), "{ts}");
        assert!(ts.contains("export interface cairnT__cairnTmp {"), "{ts}");
        assert!(ts.contains("export interface cairnT_cairnEqBox {"), "{ts}");
        assert!(
            ts.contains("export interface cairnT_cairnEqBox__2 {"),
            "{ts}"
        );
        assert!(ts.contains("cairn__cairnI1: number"), "{ts}");
        assert!(ts.contains("cairn_cairnEqBox: number"), "{ts}");
        assert!(ts.contains("for (let _cairnI1 = 0;"), "{ts}");
        assert!(ts.contains("let cairn__cairnI0: number ="), "{ts}");
    }

    #[test]
    fn cross_unit_type_and_op_collisions_are_injective_and_disjoint() {
        let prog = check_units(&[
            r#"unit a.b v1
type Item = { x: i32 }
op run() -> i32
  budget mem <= 16B, steps <= 8
{
  return 1;
}
"#,
            r#"unit a_b v1
type Item = { x: i32 }
op run() -> i32
  budget mem <= 16B, steps <= 8
{
  return 2;
}
"#,
            r#"unit a v1
type BItem = { x: i32 }
op b_run() -> i32
  budget mem <= 16B, steps <= 8
{
  return 3;
}
op b() -> i32
  budget mem <= 16B, steps <= 8
{
  return 4;
}
"#,
            r#"unit _ v1
type a_b = { x: i32 }
type _helper = { y: i32 }
type Item = { z: i32 }
op eq_helper(p: _helper, q: _helper) -> bool
  budget mem <= 16B, steps <= 8
{
  return p == q;
}
"#,
            r#"unit __ v1
type Item = { z: i32 }
"#,
            r#"unit cairnEq v1
op helper() -> i32
  budget mem <= 16B, steps <= 8
{
  return 5;
}
"#,
        ]);

        // Confirm naive names actually collide before allocation.
        assert_eq!(ts_type_name("a.b", "Item"), ts_type_name("a_b", "Item"));
        assert_eq!(ts_type_name("a.b", "Item"), ts_type_name("a", "BItem"));
        assert_eq!(ts_type_name("_", "Item"), ts_type_name("__", "Item"));
        assert_eq!(ts_op_name("a.b", "run"), ts_op_name("a_b", "run"));
        assert_eq!(ts_op_name("a.b", "run"), ts_op_name("a", "b_run"));
        assert_eq!(ts_op_name("a", "b"), ts_type_name("_", "a_b"));

        let type_names = ts_type_name_map(&prog);
        let op_names = ts_op_name_map(&prog);
        let type_set: BTreeSet<&str> = type_names.values().map(String::as_str).collect();
        let op_set: BTreeSet<&str> = op_names.values().map(String::as_str).collect();
        assert_eq!(
            type_set.len(),
            7,
            "type names must be injective: {type_names:?}"
        );
        assert_eq!(op_set.len(), 6, "op names must be injective: {op_names:?}");
        assert!(
            type_set.is_disjoint(&op_set),
            "op and type names must be disjoint: types={type_names:?}, ops={op_names:?}"
        );
        for t in &type_set {
            let eq_helper = format!("cairnEq{t}");
            assert!(
                !op_set.contains(eq_helper.as_str()),
                "op collided with eq helper `{eq_helper}`: {op_names:?}"
            );
        }
        for h in TS_HELPERS {
            assert!(!type_set.contains(h) && !op_set.contains(h));
        }
        for ((u, o), expected) in &op_names {
            assert_eq!(&ts_op_name_in_program(&prog, u, o), expected);
        }

        let ts = emit_ts_module(&prog).expect("emit ts");
        for t in &type_set {
            assert!(ts.contains(&format!("export interface {t} {{")), "{ts}");
        }
        for o in &op_set {
            assert!(ts.contains(&format!("export function {o}(")), "{ts}");
        }
        assert!(ts.contains("function cairnEq_helper("), "{ts}");
    }

    #[test]
    fn deterministic_ts_emission_is_byte_identical() {
        let prog = check_units(&[
            r#"unit alpha.beta v1
type Mode = Idle | Active
type State = { mode: Mode, count: i32, big: i64 }

op step(s: State, delta: i32) -> State
  budget mem <= 64B, steps <= 32
{
  match s.mode {
    Idle => {
      return State { mode: Active, count: s.count + delta, big: s.big };
    }
    Active => {
      return State { mode: Idle, count: s.count / delta, big: i64_mul_div_floor(s.big, 3i64, 2i64) };
    }
  }
}

op same(a: State, b: State) -> bool
  budget mem <= 32B, steps <= 8
{
  return a == b;
}
"#,
            r#"unit alpha_beta v1
type Mode = Off | On
op step(x: i32) -> Mode
  budget mem <= 16B, steps <= 8
{
  if x > 0 {
    return Mode.On;
  }
  return Mode.Off;
}
"#,
        ]);

        let first_types = ts_type_name_map(&prog);
        let first_ops = ts_op_name_map(&prog);
        let first_ts = emit_ts_module(&prog).expect("first emit");
        for _ in 0..4 {
            assert_eq!(ts_type_name_map(&prog), first_types);
            assert_eq!(ts_op_name_map(&prog), first_ops);
            let again = emit_ts_module(&prog).expect("repeat emit");
            assert_eq!(again, first_ts, "emitted TypeScript must be byte-identical");
        }
    }
}
