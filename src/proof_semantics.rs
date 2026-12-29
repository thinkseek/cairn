//! In-process semantic re-verification for `cairnc proof verify`.
//!
//! `cairn.proof.json` hashes alone cannot detect forged rule bodies, forged
//! runtime `trace` clauses, forged extern boundary rules, or forged rules on
//! native ops that call `extern "c"` black boxes — an attacker can recompute
//! every text digest. This module re-runs the same deterministic representative
//! domain checks as the native verifier, without spawning a compiler:
//!
//! * Native op bodies, rules, structs, enums and traces are interpreted in
//!   pure Rust with exact wrapping/division semantics.
//! * `extern "c"` boundary rules are checked against the bound C source text
//!   (a small, fail-closed C subset interpreter) or against the documented
//!   zero-returning stubs when `extern_stubbed` declares the symbol.
//! * Anything that cannot be covered semantically (unsupported C constructs,
//!   `extern "exec"` rule predicates, compacted trace/rule domains) fails
//!   closed with an error instead of being skipped.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::llvm::c_ident;
use crate::smt::op_is_smt_eligible;
use crate::verify::{
    Domain, TRACE_CAPACITY, all_traces_statically_proven, op_exceeds_concrete_cap, op_is_io_source,
    op_param_domains,
};

#[derive(Debug, Clone, PartialEq)]
enum Value {
    Bool(bool),
    I32(i32),
    I64(i64),
    Enum {
        unit: String,
        name: String,
        disc: i32,
    },
    Struct {
        unit: String,
        name: String,
        fields: BTreeMap<String, Value>,
    },
}

impl Value {
    fn as_bool(&self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(*b),
            _ => Err(format!("expected bool value, got {self:?}")),
        }
    }
}

fn default_value(prog: &ResolvedProgram, unit: &Unit, ty: &TypeRef) -> Result<Value, String> {
    match prog
        .resolve_type(unit, ty)
        .map_err(|e| format!("resolve type: {}", e.message()))?
    {
        ResolvedType::Bool => Ok(Value::Bool(false)),
        ResolvedType::I32 => Ok(Value::I32(0)),
        ResolvedType::I64 => Ok(Value::I64(0)),
        ResolvedType::Enum { unit, name } => Ok(Value::Enum {
            unit,
            name,
            disc: 0,
        }),
        ResolvedType::Struct { unit: su, name } => {
            let owner = prog.units.iter().find(|u| u.name == su).unwrap_or(unit);
            let decls = prog
                .struct_fields(owner, &name)
                .ok_or_else(|| format!("unknown struct `{su}.{name}`"))?;
            let mut fields = BTreeMap::new();
            for fd in decls {
                fields.insert(fd.name.clone(), default_value(prog, owner, &fd.ty)?);
            }
            Ok(Value::Struct {
                unit: su,
                name,
                fields,
            })
        }
    }
}

fn values_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::I32(x), Value::I32(y)) => x == y,
        (Value::I64(x), Value::I64(y)) => x == y,
        (
            Value::Enum {
                unit: ua,
                name: na,
                disc: da,
            },
            Value::Enum {
                unit: ub,
                name: nb,
                disc: db,
            },
        ) => ua == ub && na == nb && da == db,
        (Value::Struct { fields: fa, .. }, Value::Struct { fields: fb, .. }) => {
            fa.len() == fb.len()
                && fa
                    .iter()
                    .all(|(k, va)| fb.get(k).is_some_and(|vb| values_equal(va, vb)))
        }
        _ => false,
    }
}

fn div_i32(a: i32, b: i32) -> i32 {
    if b == 0 {
        0
    } else if a == i32::MIN && b == -1 {
        i32::MIN
    } else {
        a / b
    }
}

fn rem_i32(a: i32, b: i32) -> i32 {
    if b == 0 || (a == i32::MIN && b == -1) {
        0
    } else {
        a % b
    }
}

fn div_i64(a: i64, b: i64) -> i64 {
    if b == 0 {
        0
    } else if a == i64::MIN && b == -1 {
        i64::MIN
    } else {
        a / b
    }
}

fn rem_i64(a: i64, b: i64) -> i64 {
    if b == 0 || (a == i64::MIN && b == -1) {
        0
    } else {
        a % b
    }
}

enum Flow<T> {
    Normal,
    Return(T),
}

type CFlow = Flow<CVal>;

fn enumerate_values(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
    domain: &Domain,
) -> Result<Vec<Value>, String> {
    match (ty, domain) {
        (TypeRef::Bool, Domain::Exhaustive { .. }) => {
            Ok(vec![Value::Bool(false), Value::Bool(true)])
        }
        (TypeRef::I32, Domain::Representatives { values }) => {
            Ok(values.iter().map(|v| Value::I32(*v)).collect())
        }
        (TypeRef::I64, Domain::Representatives64 { values }) => {
            Ok(values.iter().map(|v| Value::I64(*v)).collect())
        }
        (TypeRef::Named(tname), Domain::Exhaustive { variants }) => {
            let rty = prog
                .resolve_type(unit, &TypeRef::Named(tname.clone()))
                .map_err(|e| format!("resolve `{tname}`: {}", e.message()))?;
            match rty {
                ResolvedType::Enum { unit, name } => Ok((0..*variants)
                    .map(|disc| Value::Enum {
                        unit: unit.clone(),
                        name: name.clone(),
                        disc: disc as i32,
                    })
                    .collect()),
                other => Err(format!(
                    "domain/type mismatch for `{tname}`: {other:?} vs exhaustive"
                )),
            }
        }
        (
            TypeRef::Named(tname),
            Domain::Product {
                fields: field_domains,
            },
        ) => {
            let owner = prog
                .struct_owner(unit, tname)
                .ok_or_else(|| format!("unknown struct `{tname}`"))?
                .to_string();
            let owner_unit = prog.units.iter().find(|u| u.name == owner).unwrap_or(unit);
            let decls = prog
                .struct_fields(owner_unit, tname)
                .ok_or_else(|| format!("unknown struct `{owner}.{tname}`"))?
                .clone();
            let mut per_field: Vec<Vec<Value>> = Vec::with_capacity(decls.len());
            for (fd, (_, fdom)) in decls.iter().zip(field_domains) {
                per_field.push(enumerate_values(prog, owner_unit, &fd.ty, fdom)?);
            }
            let mut structs: Vec<BTreeMap<String, Value>> = vec![BTreeMap::new()];
            for (fd, vals) in decls.iter().zip(per_field) {
                let mut next = Vec::with_capacity(structs.len() * vals.len());
                for base in &structs {
                    for v in &vals {
                        let mut m = base.clone();
                        m.insert(fd.name.clone(), v.clone());
                        next.push(m);
                    }
                }
                structs = next;
            }
            Ok(structs
                .into_iter()
                .map(|fields| Value::Struct {
                    unit: owner.clone(),
                    name: tname.clone(),
                    fields,
                })
                .collect())
        }
        _ => Err(format!("domain/type mismatch for `{}`", type_ref_name(ty))),
    }
}

/// Hard caps shared across the fail-closed C subset interpreter so crafted or
/// enormous extern C inputs fail closed cleanly instead of exhausting the host
/// stack or CPU.
const C_MAX_RECURSION: usize = 128;
const C_MAX_TOKENS: usize = 100_000;
const MAX_PARAM_COUNT: usize = 64;
/// Per-case fuel budget: each individual semantic case (native op execution
/// plus its bound C callee) gets a fresh budget so large-arity valid ops
/// cannot exhaust a shared counter.
const SEMANTIC_FUEL_PER_CASE: usize = 5_000_000;
/// Generous program-wide safety cap bounding total semantic work.
const SEMANTIC_FUEL_OVERALL: usize = 500_000_000;

/// Split fuel tracker: `case` resets for every representative argument tuple,
/// `overall` is shared across the whole semantic verification pass.
struct Fuel {
    case: usize,
    overall: usize,
}

impl Fuel {
    fn new(overall: usize) -> Self {
        Self { case: 0, overall }
    }

    fn reset_case(&mut self) {
        self.case = SEMANTIC_FUEL_PER_CASE;
    }

    fn burn(&mut self, n: usize) -> Result<(), String> {
        let case = self
            .case
            .checked_sub(n)
            .ok_or_else(|| "semantic evaluation fuel exhausted".to_string())?;
        let overall = self
            .overall
            .checked_sub(n)
            .ok_or_else(|| "semantic re-verification overall fuel budget exhausted".to_string())?;
        self.case = case;
        self.overall = overall;
        Ok(())
    }
}

fn walk_param_cases(
    per_param: &[Vec<Value>],
    cb: &mut dyn FnMut(&[Value]) -> Result<(), String>,
) -> Result<(), String> {
    if per_param.len() > MAX_PARAM_COUNT {
        return Err(format!(
            "semantic re-verification: op has {} parameters exceeding the cap of {MAX_PARAM_COUNT}",
            per_param.len()
        ));
    }
    if per_param.iter().any(|vals| vals.is_empty()) {
        return Ok(());
    }
    if per_param.is_empty() {
        return cb(&[]);
    }
    let mut idx = vec![0usize; per_param.len()];
    let mut current: Vec<Value> = per_param.iter().map(|vals| vals[0].clone()).collect();
    loop {
        cb(&current)?;
        let mut k = per_param.len();
        loop {
            if k == 0 {
                return Ok(());
            }
            k -= 1;
            idx[k] += 1;
            if idx[k] < per_param[k].len() {
                current[k] = per_param[k][idx[k]].clone();
                break;
            }
            idx[k] = 0;
            current[k] = per_param[k][0].clone();
        }
    }
}

/// Re-verify every rule and runtime trace contract that is not already fully
/// covered by SMT rule proving or by conservative static trace proof.
pub fn verify_proof_semantics(
    prog: &ResolvedProgram,
    stubbed_symbols: &BTreeSet<String>,
    extern_inputs: &[Vec<u8>],
) -> Result<(), String> {
    let sem = Semantics::new(prog, extern_inputs);
    let mut fuel = Fuel::new(SEMANTIC_FUEL_OVERALL);

    for unit in &prog.units {
        for op in &unit.ops {
            let static_traces = all_traces_statically_proven(prog, unit, op);
            let smt_covers_rules = !op.rules.is_empty() && op_is_smt_eligible(prog, unit, op);
            let needs_trace_check = !op.traces.is_empty() && !static_traces;
            let needs_rule_check = !op.rules.is_empty() && !smt_covers_rules;
            if !needs_trace_check && !needs_rule_check {
                continue;
            }
            if op_exceeds_concrete_cap(prog, unit, op) {
                return Err(format!(
                    "semantic re-verification cannot cover compacted domain contracts of op `{}.{}` (trace clauses={}, unsupported rules={})",
                    unit.name, op.name, needs_trace_check, needs_rule_check
                ));
            }
            let domains = op_param_domains(prog, unit, op);
            let mut per_param = Vec::with_capacity(op.params.len());
            for (p, pd) in op.params.iter().zip(&domains) {
                per_param.push(enumerate_values(prog, unit, &p.ty, &pd.domain)?);
            }
            walk_param_cases(&per_param, &mut |args| {
                fuel.reset_case();
                let mut interp = Interp::new(&sem, stubbed_symbols, &mut fuel);
                interp.record_traces = needs_trace_check;
                let out = interp.exec_op(unit, op, args.to_vec())?;
                if needs_trace_check {
                    if interp.trace_overflow {
                        return Err(format!(
                            "semantic re-verification failed: trace buffer overflow on op `{}.{}`",
                            unit.name, op.name
                        ));
                    }
                    interp.check_traces(unit, op, args, &out)?;
                }
                if needs_rule_check {
                    interp.check_rules(unit, op, args, &out)?;
                }
                Ok(())
            })?;
        }
    }
    Ok(())
}

// ===================== Cairn AST interpreter =====================

struct Interp<'s, 'p> {
    sem: &'s Semantics<'p>,
    stubbed_symbols: &'s BTreeSet<String>,
    trace: Vec<i32>,
    trace_overflow: bool,
    record_traces: bool,
    fuel: &'s mut Fuel,
    depth: usize,
}

impl<'s, 'p> Interp<'s, 'p> {
    fn new(
        sem: &'s Semantics<'p>,
        stubbed_symbols: &'s BTreeSet<String>,
        fuel: &'s mut Fuel,
    ) -> Self {
        Self {
            sem,
            stubbed_symbols,
            trace: Vec::new(),
            trace_overflow: false,
            record_traces: false,
            fuel,
            depth: 0,
        }
    }

    fn burn(&mut self, n: usize) -> Result<(), String> {
        self.fuel.burn(n)
    }

    fn record_trace(&mut self, id: i32) {
        if !self.record_traces {
            return;
        }
        if self.trace.len() < TRACE_CAPACITY {
            self.trace.push(id);
        } else {
            self.trace_overflow = true;
        }
    }

    fn lookup<'a>(scopes: &'a [BTreeMap<String, Value>], name: &str) -> Option<&'a Value> {
        scopes.iter().rev().find_map(|f| f.get(name))
    }

    fn assign_local(
        scopes: &mut [BTreeMap<String, Value>],
        name: &str,
        value: Value,
    ) -> Result<(), String> {
        for frame in scopes.iter_mut().rev() {
            if let Some(slot) = frame.get_mut(name) {
                *slot = value;
                return Ok(());
            }
        }
        Err(format!("assignment to unknown binding `{name}`"))
    }

    fn exec_op(&mut self, unit: &Unit, op: &OpDecl, args: Vec<Value>) -> Result<Value, String> {
        if self.depth >= 128 {
            return Err("semantic evaluation recursion depth exceeded".into());
        }
        self.burn(1)?;
        let q = format!("{}.{}", unit.name, op.name);
        let trace_id = *self
            .sem
            .prog
            .trace_ids
            .get(&q)
            .ok_or_else(|| format!("internal: missing trace id for `{q}`"))?;
        self.record_trace(trace_id);
        self.depth += 1;
        let result = (|| -> Result<Value, String> {
            match &op.body {
                OpBody::Native(stmts) => {
                    if args.len() != op.params.len() {
                        return Err(format!(
                            "wrong argument count calling `{q}`: expected {}, got {}",
                            op.params.len(),
                            args.len()
                        ));
                    }
                    let params: BTreeMap<String, Value> = op
                        .params
                        .iter()
                        .zip(args)
                        .map(|(p, v)| (p.name.clone(), v))
                        .collect();
                    let mut scopes: Vec<BTreeMap<String, Value>> = vec![params, BTreeMap::new()];
                    match self.exec_stmts(unit, stmts, &mut scopes)? {
                        Flow::Return(v) => Ok(v),
                        Flow::Normal => Err(format!(
                            "semantic re-verification: native op `{q}` completed without a return"
                        )),
                    }
                }
                OpBody::ExternC { symbol } => {
                    let ret_rty = self
                        .sem
                        .prog
                        .resolve_type(unit, &op.ret)
                        .map_err(|e| format!("resolve return type: {}", e.message()))?;
                    let out = if self.stubbed_symbols.contains(symbol) {
                        default_value(self.sem.prog, unit, &op.ret)?
                    } else {
                        let expected_params: Vec<CType> = op
                            .params
                            .iter()
                            .map(|p| {
                                self.sem
                                    .prog
                                    .resolve_type(unit, &p.ty)
                                    .map_err(|e| format!("resolve param type: {}", e.message()))
                                    .and_then(|r| ctype_from_resolved(&r))
                            })
                            .collect::<Result<_, String>>()?;
                        let expected_ret = ctype_from_resolved(&ret_rty)?;
                        let cargs: Vec<CVal> = args
                            .iter()
                            .map(|v| value_to_loose_cval(self.sem.prog, v))
                            .collect::<Result<_, String>>()?;
                        let ret_cval = self.sem.call_c_function(
                            symbol,
                            &cargs,
                            self.fuel,
                            self.depth,
                            None,
                            Some((&expected_params, &expected_ret)),
                        )?;
                        cval_to_value(self.sem.prog, &ret_cval, &ret_rty)?
                    };
                    // The generated extern wrapper enforces boundary rules at
                    // the call site, with trace/step effects suspended.
                    if !op.rules.is_empty() {
                        self.check_rules(unit, op, &args, &out)?;
                    }
                    Ok(out)
                }
                OpBody::ExternExec { .. } => Err(format!(
                    "semantic re-verification cannot cover `extern \"exec\"` op `{q}`"
                )),
            }
        })();
        self.depth -= 1;
        result
    }

    fn exec_scoped(
        &mut self,
        unit: &Unit,
        stmts: &[Stmt],
        scopes: &mut Vec<BTreeMap<String, Value>>,
    ) -> Result<Flow<Value>, String> {
        scopes.push(BTreeMap::new());
        let flow = self.exec_stmts(unit, stmts, scopes);
        scopes.pop();
        flow
    }

    fn exec_stmts(
        &mut self,
        unit: &Unit,
        stmts: &[Stmt],
        scopes: &mut Vec<BTreeMap<String, Value>>,
    ) -> Result<Flow<Value>, String> {
        for stmt in stmts {
            self.burn(1)?;
            match stmt {
                Stmt::Let { name, expr, .. } => {
                    let v = self.eval_expr(unit, scopes, expr)?;
                    scopes
                        .last_mut()
                        .expect("interpreter scope frame")
                        .insert(name.clone(), v);
                }
                Stmt::Assign { name, expr, .. } => {
                    let v = self.eval_expr(unit, scopes, expr)?;
                    Self::assign_local(scopes, name, v)?;
                }
                Stmt::Repeat { count, body, .. } => {
                    for _ in 0..*count {
                        if let Flow::Return(v) = self.exec_scoped(unit, body, scopes)? {
                            return Ok(Flow::Return(v));
                        }
                    }
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let c = self.eval_expr(unit, scopes, cond)?.as_bool()?;
                    let branch = if c { then_body } else { else_body };
                    if let Flow::Return(v) = self.exec_scoped(unit, branch, scopes)? {
                        return Ok(Flow::Return(v));
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let sv = self.eval_expr(unit, scopes, scrutinee)?;
                    let Value::Enum {
                        unit: enum_unit,
                        name: enum_name,
                        disc,
                    } = sv
                    else {
                        return Err("checked match scrutinee is not an enum".into());
                    };
                    let mut chosen: Option<&MatchArm> = None;
                    for arm in arms {
                        let mut matched = false;
                        for pat in &arm.patterns {
                            match self
                                .sem
                                .prog
                                .resolve_match_pattern(unit, &enum_unit, &enum_name, pat)?
                            {
                                Some((d, _)) if d as i32 == disc => {
                                    matched = true;
                                    break;
                                }
                                Some(_) => {}
                                None => {
                                    matched = true;
                                    break;
                                }
                            }
                        }
                        if matched {
                            chosen = Some(arm);
                            break;
                        }
                    }
                    let arm = chosen.ok_or_else(|| {
                        format!(
                            "semantic re-verification: no match arm matched discriminant {disc} of `{enum_unit}.{enum_name}`"
                        )
                    })?;
                    if let Flow::Return(v) = self.exec_scoped(unit, &arm.body, scopes)? {
                        return Ok(Flow::Return(v));
                    }
                }
                Stmt::Return { expr, .. } => {
                    let v = self.eval_expr(unit, scopes, expr)?;
                    return Ok(Flow::Return(v));
                }
            }
        }
        Ok(Flow::Normal)
    }

    fn eval_expr(
        &mut self,
        unit: &Unit,
        scopes: &mut Vec<BTreeMap<String, Value>>,
        expr: &Expr,
    ) -> Result<Value, String> {
        self.burn(1)?;
        match expr {
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Int(n) => Ok(Value::I32(*n)),
            Expr::Int64(n) => Ok(Value::I64(*n)),
            Expr::Ident(name) => {
                if let Some(v) = Self::lookup(scopes, name) {
                    return Ok(v.clone());
                }
                if let Some((rty, disc)) = self.sem.prog.resolve_variant_resolved(unit, name) {
                    let ResolvedType::Enum { unit, name } = rty else {
                        return Err(format!("variant `{name}` is not an enum"));
                    };
                    return Ok(Value::Enum { unit, name, disc });
                }
                Err(format!(
                    "semantic re-verification: unresolved identifier `{name}`"
                ))
            }
            Expr::Unary { op, expr } => {
                let v = self.eval_expr(unit, scopes, expr)?;
                match (op, v) {
                    (UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                    (UnOp::Neg, Value::I32(n)) => Ok(Value::I32(n.wrapping_neg())),
                    (UnOp::Neg, Value::I64(n)) => Ok(Value::I64(n.wrapping_neg())),
                    (op, other) => Err(format!("invalid unary `{op:?}` on {other:?}")),
                }
            }
            Expr::Cast { target, expr } => {
                let v = self.eval_expr(unit, scopes, expr)?;
                match (target, v) {
                    (CastTarget::I64, Value::I32(n)) => Ok(Value::I64(i64::from(n))),
                    (CastTarget::I32, Value::I64(n)) => Ok(Value::I32(n as i32)),
                    (CastTarget::I64, v @ Value::I64(_)) => Ok(v),
                    (CastTarget::I32, v @ Value::I32(_)) => Ok(v),
                    (target, other) => Err(format!("invalid cast `{target:?}` on {other:?}")),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let l = self.eval_expr(unit, scopes, lhs)?.as_bool()?;
                    if (matches!(op, BinOp::And) && !l) || (matches!(op, BinOp::Or) && l) {
                        return Ok(Value::Bool(l));
                    }
                    let r = self.eval_expr(unit, scopes, rhs)?.as_bool()?;
                    return Ok(Value::Bool(r));
                }
                let lv = self.eval_expr(unit, scopes, lhs)?;
                let rv = self.eval_expr(unit, scopes, rhs)?;
                match op {
                    BinOp::Eq => Ok(Value::Bool(values_equal(&lv, &rv))),
                    BinOp::Ne => Ok(Value::Bool(!values_equal(&lv, &rv))),
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let ord = match (&lv, &rv) {
                            (Value::I32(a), Value::I32(b)) => a.cmp(b),
                            (Value::I64(a), Value::I64(b)) => a.cmp(b),
                            _ => return Err(format!("invalid ordering operands {lv:?}, {rv:?}")),
                        };
                        let res = match op {
                            BinOp::Lt => ord.is_lt(),
                            BinOp::Le => ord.is_le(),
                            BinOp::Gt => ord.is_gt(),
                            BinOp::Ge => ord.is_ge(),
                            _ => unreachable!(),
                        };
                        Ok(Value::Bool(res))
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        match (&lv, &rv) {
                            (Value::I32(a), Value::I32(b)) => {
                                let v = match op {
                                    BinOp::Add => a.wrapping_add(*b),
                                    BinOp::Sub => a.wrapping_sub(*b),
                                    BinOp::Mul => a.wrapping_mul(*b),
                                    BinOp::Div => div_i32(*a, *b),
                                    BinOp::Rem => rem_i32(*a, *b),
                                    _ => unreachable!(),
                                };
                                Ok(Value::I32(v))
                            }
                            (Value::I64(a), Value::I64(b)) => {
                                let v = match op {
                                    BinOp::Add => a.wrapping_add(*b),
                                    BinOp::Sub => a.wrapping_sub(*b),
                                    BinOp::Mul => a.wrapping_mul(*b),
                                    BinOp::Div => div_i64(*a, *b),
                                    BinOp::Rem => rem_i64(*a, *b),
                                    _ => unreachable!(),
                                };
                                Ok(Value::I64(v))
                            }
                            _ => Err(format!("invalid arithmetic operands {lv:?}, {rv:?}")),
                        }
                    }
                    BinOp::And | BinOp::Or => unreachable!(),
                }
            }
            Expr::Call { callee, args } => {
                let q = self
                    .sem
                    .prog
                    .resolve_callee(unit, callee)
                    .ok_or_else(|| format!("unresolved callee `{callee}`"))?;
                let (owner_name, _) = &self.sem.prog.op_index[&q];
                let owner_unit = self
                    .sem
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner_name)
                    .ok_or_else(|| format!("missing owner unit `{owner_name}`"))?;
                let target = self
                    .sem
                    .prog
                    .find_op(&q)
                    .ok_or_else(|| format!("missing op `{q}`"))?;
                let mut values = Vec::with_capacity(args.len());
                for a in args {
                    values.push(self.eval_expr(unit, scopes, a)?);
                }
                self.exec_op(owner_unit, target, values)
            }
            Expr::StructLit { name, fields, .. } => {
                let owner = self
                    .sem
                    .prog
                    .struct_owner(unit, name)
                    .ok_or_else(|| format!("unknown struct `{name}`"))?
                    .to_string();
                let field_names: Vec<String> = self
                    .sem
                    .prog
                    .struct_fields(unit, name)
                    .ok_or_else(|| format!("unknown struct `{name}`"))?
                    .iter()
                    .map(|fd| fd.name.clone())
                    .collect();
                let mut vals = BTreeMap::new();
                for fname in field_names {
                    let fexpr = fields
                        .iter()
                        .find(|(n, _)| n == &fname)
                        .map(|(_, e)| e)
                        .ok_or_else(|| format!("missing field `{fname}` in struct literal"))?;
                    let v = self.eval_expr(unit, scopes, fexpr)?;
                    vals.insert(fname, v);
                }
                Ok(Value::Struct {
                    unit: owner,
                    name: name.clone(),
                    fields: vals,
                })
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && Self::lookup(scopes, tname).is_none()
                    && let Some((rty, disc)) = self
                        .sem
                        .prog
                        .resolve_variant_resolved(unit, &format!("{tname}.{field}"))
                {
                    let ResolvedType::Enum { unit, name } = rty else {
                        return Err(format!("`{tname}.{field}` is not an enum variant"));
                    };
                    return Ok(Value::Enum { unit, name, disc });
                }
                let bv = self.eval_expr(unit, scopes, base)?;
                match bv {
                    Value::Struct { fields, .. } => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| format!("unknown struct field `{field}`")),
                    other => Err(format!("field projection on non-struct {other:?}")),
                }
            }
        }
    }

    fn rule_env(params: &[Param], args: &[Value], out: &Value) -> BTreeMap<String, Value> {
        let mut env = BTreeMap::new();
        for (p, v) in params.iter().zip(args) {
            env.insert(p.name.clone(), v.clone());
        }
        env.insert("out".to_string(), out.clone());
        env
    }

    fn check_rules(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        args: &[Value],
        out: &Value,
    ) -> Result<(), String> {
        let saved = self.record_traces;
        self.record_traces = false;
        let result = (|| -> Result<(), String> {
            let env = Self::rule_env(&op.params, args, out);
            let mut scopes = vec![env, BTreeMap::new()];
            for (ridx, rule) in op.rules.iter().enumerate() {
                let when = self.eval_expr(unit, &mut scopes, &rule.when)?.as_bool()?;
                if when {
                    let assertion = self.eval_expr(unit, &mut scopes, &rule.assert)?.as_bool()?;
                    if !assertion {
                        return Err(format!(
                            "semantic re-verification failed: rule #{ridx} of `{}.{}` violated (line {}; SMT proves rule clauses only / semantic interpreter counterexample)",
                            unit.name, op.name, rule.span.line
                        ));
                    }
                }
            }
            Ok(())
        })();
        self.record_traces = saved;
        result
    }

    fn check_traces(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        args: &[Value],
        out: &Value,
    ) -> Result<(), String> {
        if self.trace_overflow {
            return Err(format!(
                "semantic re-verification failed: trace buffer overflow on `{}.{}`",
                unit.name, op.name
            ));
        }
        let env = Self::rule_env(&op.params, args, out);
        let mut scopes = vec![env, BTreeMap::new()];
        let saved = self.record_traces;
        self.record_traces = false;
        let result = (|| -> Result<(), String> {
            for tr in &op.traces {
                self.check_trace_clause(unit, op, &mut scopes, tr)?;
            }
            Ok(())
        })();
        self.record_traces = saved;
        result
    }

    fn check_trace_clause(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        scopes: &mut Vec<BTreeMap<String, Value>>,
        tr: &TraceClause,
    ) -> Result<(), String> {
        match tr {
            TraceClause::Forbid { target, span } => {
                if target == "io" {
                    let mut violator = None;
                    for id in &self.trace {
                        if let Some((q, _)) = self.sem.prog.trace_ids.iter().find(|(_, v)| *v == id)
                            && self.sem.prog.find_op(q).is_some_and(op_is_io_source)
                        {
                            violator = Some(q.clone());
                            break;
                        }
                    }
                    if let Some(q) = violator {
                        return Err(format!(
                            "semantic re-verification failed: trace `forbid io` violated by `{q}` on op `{}.{}` (line {})",
                            unit.name, op.name, span.line
                        ));
                    }
                    return Ok(());
                }
                let q = self
                    .sem
                    .prog
                    .resolve_callee(unit, target)
                    .ok_or_else(|| format!("unresolved trace target `{target}`"))?;
                let id = *self
                    .sem
                    .prog
                    .trace_ids
                    .get(&q)
                    .ok_or_else(|| format!("missing trace id for `{q}`"))?;
                if self.trace.iter().filter(|&&t| t == id).count() != 0 {
                    return Err(format!(
                        "semantic re-verification failed: trace `forbid {target}` violated on op `{}.{}` (line {})",
                        unit.name, op.name, span.line
                    ));
                }
            }
            TraceClause::Require { target, span } => {
                let q = self
                    .sem
                    .prog
                    .resolve_callee(unit, target)
                    .ok_or_else(|| format!("unresolved trace target `{target}`"))?;
                let id = *self
                    .sem
                    .prog
                    .trace_ids
                    .get(&q)
                    .ok_or_else(|| format!("missing trace id for `{q}`"))?;
                if !self.trace.contains(&id) {
                    return Err(format!(
                        "semantic re-verification failed: trace `require {target}` violated on op `{}.{}` (line {})",
                        unit.name, op.name, span.line
                    ));
                }
            }
            TraceClause::Order {
                first,
                second,
                span,
            } => {
                let q1 = self
                    .sem
                    .prog
                    .resolve_callee(unit, first)
                    .ok_or_else(|| format!("unresolved trace target `{first}`"))?;
                let q2 = self
                    .sem
                    .prog
                    .resolve_callee(unit, second)
                    .ok_or_else(|| format!("unresolved trace target `{second}`"))?;
                let id1 = *self
                    .sem
                    .prog
                    .trace_ids
                    .get(&q1)
                    .ok_or_else(|| format!("missing trace id for `{q1}`"))?;
                let id2 = *self
                    .sem
                    .prog
                    .trace_ids
                    .get(&q2)
                    .ok_or_else(|| format!("missing trace id for `{q2}`"))?;
                let first_idx = |id: i32| self.trace.iter().position(|&t| t == id);
                if let (Some(i2), i1) = (first_idx(id2), first_idx(id1))
                    && (i1.is_none() || i1.is_some_and(|i1| i1 >= i2))
                {
                    return Err(format!(
                        "semantic re-verification failed: trace order `{first} -> {second}` violated on op `{}.{}` (line {})",
                        unit.name, op.name, span.line
                    ));
                }
            }
            TraceClause::When { cond, clauses, .. } => {
                let c = self.eval_expr(unit, scopes, cond)?.as_bool()?;
                if c {
                    for cl in clauses {
                        self.check_trace_clause(unit, op, scopes, cl)?;
                    }
                }
            }
        }
        Ok(())
    }
}

// ===================== Fail-closed C subset interpreter =====================

#[derive(Debug, Clone, PartialEq)]
enum CType {
    Bool,
    I32,
    I64,
    Struct { unit: String, name: String },
}

#[derive(Debug, Clone)]
enum CVal {
    Int(i64, CType),
    Bool(bool),
    Struct(BTreeMap<String, CVal>),
}

fn wrap_c_i32(v: i64) -> i64 {
    i64::from(v as i32)
}

fn convert_cval(val: &CVal, target: &CType) -> Result<CVal, String> {
    match target {
        CType::Bool => Ok(CVal::Bool(match val {
            CVal::Bool(b) => *b,
            CVal::Int(v, _) => *v != 0,
            CVal::Struct(_) => return Err("cannot convert struct to bool".into()),
        })),
        CType::I32 => Ok(CVal::Int(
            match val {
                CVal::Bool(b) => i64::from(*b),
                CVal::Int(v, _) => wrap_c_i32(*v),
                CVal::Struct(_) => return Err("cannot convert struct to int32_t".into()),
            },
            CType::I32,
        )),
        CType::I64 => Ok(CVal::Int(
            match val {
                CVal::Bool(b) => i64::from(*b),
                CVal::Int(v, _) => *v,
                CVal::Struct(_) => return Err("cannot convert struct to int64_t".into()),
            },
            CType::I64,
        )),
        CType::Struct { unit, name } => {
            let CVal::Struct(fields) = val else {
                return Err(format!("cannot convert non-struct to {unit}.{name}"));
            };
            let mut out = BTreeMap::new();
            for (k, v) in fields {
                out.insert(k.clone(), v.clone());
            }
            Ok(CVal::Struct(out))
        }
    }
}

fn ctype_from_resolved(ty: &ResolvedType) -> Result<CType, String> {
    match ty {
        ResolvedType::Bool => Ok(CType::Bool),
        ResolvedType::I32 | ResolvedType::Enum { .. } => Ok(CType::I32),
        ResolvedType::I64 => Ok(CType::I64),
        ResolvedType::Struct { unit, name } => Ok(CType::Struct {
            unit: unit.clone(),
            name: name.clone(),
        }),
    }
}

fn value_to_loose_cval(prog: &ResolvedProgram, val: &Value) -> Result<CVal, String> {
    match val {
        Value::Bool(b) => Ok(CVal::Bool(*b)),
        Value::I32(v) => Ok(CVal::Int(i64::from(*v), CType::I32)),
        Value::I64(v) => Ok(CVal::Int(*v, CType::I64)),
        Value::Enum { disc, .. } => Ok(CVal::Int(i64::from(*disc), CType::I32)),
        Value::Struct { unit, name, fields } => {
            let decls = prog
                .structs
                .get(&(unit.clone(), name.clone()))
                .ok_or_else(|| format!("unknown struct `{unit}.{name}`"))?;
            let mut out = BTreeMap::new();
            for fd in decls {
                let v = fields
                    .get(&fd.name)
                    .ok_or_else(|| format!("missing struct field `{}`", fd.name))?;
                out.insert(c_ident(&fd.name), value_to_loose_cval(prog, v)?);
            }
            Ok(CVal::Struct(out))
        }
    }
}

fn cval_to_value(prog: &ResolvedProgram, val: &CVal, ty: &ResolvedType) -> Result<Value, String> {
    match ty {
        ResolvedType::Bool => match val {
            CVal::Bool(b) => Ok(Value::Bool(*b)),
            CVal::Int(v, _) => Ok(Value::Bool(*v != 0)),
            CVal::Struct(_) => Err("expected bool from C, got struct".into()),
        },
        ResolvedType::I32 => match val {
            CVal::Int(v, _) => Ok(Value::I32(*v as i32)),
            CVal::Bool(b) => Ok(Value::I32(i32::from(*b))),
            CVal::Struct(_) => Err("expected i32 from C, got struct".into()),
        },
        ResolvedType::I64 => match val {
            CVal::Int(v, _) => Ok(Value::I64(*v)),
            CVal::Bool(b) => Ok(Value::I64(i64::from(*b))),
            CVal::Struct(_) => Err("expected i64 from C, got struct".into()),
        },
        ResolvedType::Enum { unit, name } => match val {
            CVal::Int(v, _) => Ok(Value::Enum {
                unit: unit.clone(),
                name: name.clone(),
                disc: *v as i32,
            }),
            _ => Err("expected enum discriminant int from C".into()),
        },
        ResolvedType::Struct {
            unit: su,
            name: sname,
        } => {
            let CVal::Struct(fields) = val else {
                return Err(format!("expected struct `{su}.{sname}` from C"));
            };
            let owner = prog
                .units
                .iter()
                .find(|u| &u.name == su)
                .ok_or_else(|| format!("missing owner unit `{su}`"))?;
            let decls = prog
                .structs
                .get(&(su.clone(), sname.clone()))
                .ok_or_else(|| format!("unknown struct `{su}.{sname}`"))?;
            let mut out = BTreeMap::new();
            for fd in decls {
                let key = c_ident(&fd.name);
                let fv = fields
                    .get(&key)
                    .or_else(|| fields.get(&fd.name))
                    .ok_or_else(|| format!("C struct `{su}.{sname}` missing field `{key}`"))?;
                let rty = prog
                    .resolve_type(owner, &fd.ty)
                    .map_err(|e| format!("resolve field type: {}", e.message()))?;
                out.insert(fd.name.clone(), cval_to_value(prog, fv, &rty)?);
            }
            Ok(Value::Struct {
                unit: su.clone(),
                name: sname.clone(),
                fields: out,
            })
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
enum CTokKind {
    Ident(String),
    Num(i64, bool),
    Char(i64),
    Str,
    Punct(String),
}

#[derive(Debug, Clone)]
struct CTok {
    kind: CTokKind,
    line: usize,
}

impl CTok {
    fn is_punct(&self, p: &str) -> bool {
        matches!(&self.kind, CTokKind::Punct(x) if x == p)
    }
    fn is_ident(&self, name: &str) -> bool {
        matches!(&self.kind, CTokKind::Ident(x) if x == name)
    }
    fn ident(&self) -> Option<&str> {
        match &self.kind {
            CTokKind::Ident(x) => Some(x),
            _ => None,
        }
    }
}

fn lex_c(text: &str) -> Result<Vec<CTok>, String> {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut out = Vec::new();
    let mut line_start = true;
    while i < bytes.len() {
        if out.len() >= C_MAX_TOKENS {
            return Err(format!(
                "line {line}: C token count exceeds cap of {C_MAX_TOKENS} tokens"
            ));
        }
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            line_start = true;
            i += 1;
            continue;
        }
        if b == b'\r' {
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'\\' {
            return Err(format!(
                "line {line}: backslash line continuation / character is not supported in C source"
            ));
        }
        if line_start && b == b'#' {
            let mut j = i + 1;
            while j < bytes.len() && matches!(bytes[j], b' ' | b'\t') {
                j += 1;
            }
            let dstart = j;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            let directive = &text[dstart..j];
            if directive != "include" {
                return Err(format!(
                    "line {line}: unsupported C preprocessor directive `#{directive}`"
                ));
            }
            let mut k = j;
            while k < bytes.len() && bytes[k] != b'\n' {
                if bytes[k] == b'\\' {
                    return Err(format!(
                        "line {line}: backslash line continuation in C preprocessor directive is not supported"
                    ));
                }
                k += 1;
            }
            let rest = text[j..k].trim();
            if rest.starts_with('"') {
                return Err(format!(
                    "line {line}: quoted C `#include \"...\"` directive `{rest}` is not supported (only pure standard system headers are allowed)"
                ));
            }
            let Some(after) = rest.strip_prefix('<') else {
                return Err(format!(
                    "line {line}: malformed C `#include` directive `{rest}`"
                ));
            };
            let Some(pos) = after.find('>') else {
                return Err(format!(
                    "line {line}: malformed C `#include` directive `{rest}`"
                ));
            };
            let header = &after[..pos];
            let tail = after[pos + 1..].trim();
            if !(tail.is_empty() || tail.starts_with("//") || tail.starts_with("/*")) {
                return Err(format!(
                    "line {line}: malformed C `#include` directive `{rest}`"
                ));
            }
            if !matches!(header, "stdint.h" | "stdbool.h" | "stddef.h" | "limits.h") {
                return Err(format!(
                    "line {line}: unsupported C system header `#include <{header}>` (allowed headers: <stdint.h>, <stdbool.h>, <stddef.h>, <limits.h>)"
                ));
            }
            i = k;
            continue;
        }
        line_start = false;
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\n' | b'\r')
                {
                    return Err(format!(
                        "line {line}: backslash line continuation in C comment is not supported"
                    ));
                }
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                if bytes[i] == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\n' | b'\r')
                {
                    return Err(format!(
                        "line {line}: backslash line continuation in C comment is not supported"
                    ));
                }
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(format!(
                    "line {line}: unterminated block comment in C source"
                ));
            }
            continue;
        }
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                        return Err(format!(
                            "line {line}: backslash line continuation in C string literal is not supported"
                        ));
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    return Err(format!("line {line}: unterminated C string literal"));
                }
                i += 1;
            }
            if !closed {
                return Err(format!("line {line}: unterminated C string literal"));
            }
            out.push(CTok {
                kind: CTokKind::Str,
                line,
            });
            continue;
        }
        if b == b'\'' {
            i += 1;
            let v = if i < bytes.len() && bytes[i] == b'\\' {
                i += 1;
                let esc = *bytes
                    .get(i)
                    .ok_or_else(|| format!("line {line}: bad char literal"))?;
                i += 1;
                match esc {
                    b'n' => b'\n',
                    b't' => b'\t',
                    b'r' => b'\r',
                    b'0' => 0,
                    b'\\' => b'\\',
                    b'\'' => b'\'',
                    b'"' => b'"',
                    other => {
                        return Err(format!(
                            "line {line}: unsupported C character escape `\\{}`",
                            other as char
                        ));
                    }
                }
            } else {
                let c = *bytes
                    .get(i)
                    .ok_or_else(|| format!("line {line}: bad char literal"))?;
                i += 1;
                c
            };
            if bytes.get(i) != Some(&b'\'') {
                return Err(format!("line {line}: unterminated C char literal"));
            }
            i += 1;
            out.push(CTok {
                kind: CTokKind::Char(i64::from(v)),
                line,
            });
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            let mut is_hex = false;
            let mut digit_start = i;
            if b == b'0' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'x' | b'X') {
                is_hex = true;
                i += 2;
                digit_start = i;
                while i < bytes.len() && bytes[i].is_ascii_hexdigit() {
                    i += 1;
                }
                if i == digit_start {
                    return Err(format!("line {line}: invalid C hex integer literal"));
                }
            } else {
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if bytes[start] == b'0' && i - start > 1 {
                    return Err(format!(
                        "line {line}: octal C integer literal `{}` is not supported",
                        &text[start..i]
                    ));
                }
            }
            let digits = &text[digit_start..i];
            let suffix_start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let suffix = &text[suffix_start..i];
            let mut suffix_l = false;
            for ch in suffix.chars() {
                match ch {
                    'l' | 'L' => {
                        if suffix_l {
                            return Err(format!(
                                "line {line}: invalid C integer suffix `{suffix}`"
                            ));
                        }
                        suffix_l = true;
                    }
                    'u' | 'U' => {
                        return Err(format!(
                            "line {line}: unsigned C integer suffix `{suffix}` is not supported"
                        ));
                    }
                    other => {
                        return Err(format!(
                            "line {line}: unsupported C integer suffix `{suffix}` (saw `{other}`)"
                        ));
                    }
                }
            }
            let radix = if is_hex { 16 } else { 10 };
            let raw_val = u128::from_str_radix(digits, radix)
                .map_err(|_| format!("line {line}: invalid C integer literal `{digits}`"))?;
            let val: i64 = if is_hex {
                if suffix_l {
                    if raw_val > i64::MAX as u128 {
                        return Err(format!(
                            "line {line}: C hex integer literal `{}` out of i64 range",
                            &text[start..suffix_start]
                        ));
                    }
                    raw_val as i64
                } else {
                    if raw_val > i32::MAX as u128 {
                        return Err(format!(
                            "line {line}: C hex literal `{}` exceeds signed 32-bit int range; unsigned/long hex promotion is not supported",
                            &text[start..suffix_start]
                        ));
                    }
                    raw_val as i64
                }
            } else {
                if raw_val > i64::MAX as u128 {
                    return Err(format!(
                        "line {line}: C integer literal `{}` out of i64 range",
                        &text[start..suffix_start]
                    ));
                }
                raw_val as i64
            };
            out.push(CTok {
                kind: CTokKind::Num(val, suffix_l),
                line,
            });
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(CTok {
                kind: CTokKind::Ident(text[start..i].to_string()),
                line,
            });
            continue;
        }
        let rest = &text[i..];
        let mut matched = None;
        for op in [
            "<<=", ">>=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=",
            "%=", "&=", "|=", "^=", "++", "--", "->",
        ] {
            if rest.starts_with(op) {
                matched = Some(op);
                break;
            }
        }
        if let Some(op) = matched {
            out.push(CTok {
                kind: CTokKind::Punct(op.to_string()),
                line,
            });
            i += op.len();
            continue;
        }
        if b"+-*/%(){}[]<>=!&|^~?:;,. ".contains(&b) {
            out.push(CTok {
                kind: CTokKind::Punct((b as char).to_string()),
                line,
            });
            i += 1;
            continue;
        }
        return Err(format!(
            "line {line}: unsupported C character `{}`",
            b as char
        ));
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct CFunction {
    name: String,
    ret_type: CType,
    params: Vec<(String, CType)>,
    body: Vec<CTok>,
    line: usize,
    is_static: bool,
    tu_id: usize,
}

struct Semantics<'a> {
    prog: &'a ResolvedProgram,
    /// Non-`static` C function definitions, globally linkable from extern "c".
    cfuncs: BTreeMap<String, CFunction>,
    /// Per-translation-unit `static` functions (internal linkage).
    tu_statics: Vec<BTreeMap<String, CFunction>>,
    /// Fail-closed diagnostics for duplicate or invalid global definitions.
    c_name_errors: BTreeMap<String, String>,
    /// Names of C functions/prototypes declared in any bound input.
    c_declared_names: BTreeSet<String>,
    macros: BTreeMap<String, i64>,
    c_errors: Vec<String>,
    binary_input_present: bool,
    c_input_present: bool,
}

impl<'a> Semantics<'a> {
    fn new(prog: &'a ResolvedProgram, extern_inputs: &[Vec<u8>]) -> Self {
        let mut macros = BTreeMap::new();
        for u in &prog.units {
            let uprefix = u.name.replace('.', "_").to_uppercase();
            for td in &u.types {
                if let TypeKind::Enum { variants } = &td.kind {
                    for (idx, v) in variants.iter().enumerate() {
                        macros.insert(
                            format!(
                                "CAIRN_{uprefix}_{}_{}",
                                td.name.to_uppercase(),
                                v.to_uppercase()
                            ),
                            idx as i64,
                        );
                    }
                }
            }
        }
        let mut sem = Self {
            prog,
            cfuncs: BTreeMap::new(),
            tu_statics: Vec::new(),
            c_name_errors: BTreeMap::new(),
            c_declared_names: BTreeSet::new(),
            macros,
            c_errors: Vec::new(),
            binary_input_present: false,
            c_input_present: false,
        };
        for bytes in extern_inputs {
            if bytes.starts_with(b"\x7fELF") || bytes.starts_with(b"!<arch>") || bytes.contains(&0)
            {
                sem.binary_input_present = true;
                continue;
            }
            let Ok(text) = std::str::from_utf8(bytes) else {
                sem.binary_input_present = true;
                continue;
            };
            sem.c_input_present = true;
            let tu_id = sem.tu_statics.len();
            sem.tu_statics.push(BTreeMap::new());
            match sem.parse_c_translation_unit(text, tu_id) {
                Ok((funcs, declared)) => {
                    sem.c_declared_names.extend(declared);
                    for f in funcs {
                        if f.is_static {
                            if sem.tu_statics[tu_id].contains_key(&f.name) {
                                sem.c_errors.push(format!(
                                    "duplicate static C definition of `{}` in the same translation unit (line {})",
                                    f.name, f.line
                                ));
                                sem.c_name_errors.insert(
                                    f.name.clone(),
                                    format!(
                                        "duplicate static C definition of `{}` in the same translation unit (line {})",
                                        f.name, f.line
                                    ),
                                );
                            } else {
                                sem.tu_statics[tu_id].insert(f.name.clone(), f);
                            }
                        } else if sem.cfuncs.contains_key(&f.name)
                            || sem.c_name_errors.contains_key(&f.name)
                        {
                            let msg = format!(
                                "duplicate non-static C definition of `{}` across extern inputs (line {})",
                                f.name, f.line
                            );
                            sem.c_errors.push(msg.clone());
                            sem.c_name_errors.insert(f.name.clone(), msg);
                        } else {
                            sem.cfuncs.insert(f.name.clone(), f);
                        }
                    }
                }
                Err(e) => sem.c_errors.push(e),
            }
        }
        sem
    }

    fn resolve_c_type(&self, toks: &[CTok]) -> Result<CType, String> {
        let mut idents = Vec::new();
        for t in toks {
            let Some(id) = t.ident() else {
                if t.is_punct("*") {
                    return Err("C pointer types are not supported".into());
                }
                continue;
            };
            if matches!(
                id,
                "static" | "inline" | "const" | "volatile" | "register" | "extern" | "struct"
            ) {
                continue;
            }
            idents.push(id.to_string());
        }
        if idents.is_empty() {
            return Err("missing C type".into());
        }
        let joined = idents.join(" ");
        match joined.as_str() {
            "bool" => return Ok(CType::Bool),
            "int" | "int32_t" | "signed" => {
                return Ok(CType::I32);
            }
            "int64_t" | "long" | "long long" | "int64" => {
                return Ok(CType::I64);
            }
            _ => {}
        }
        for u in &self.prog.units {
            for td in &u.types {
                let tbase = crate::llvm::cairn_type_base(&u.name, &td.name);
                if joined == tbase || idents.last().is_some_and(|last| last == &tbase) {
                    return match &td.kind {
                        TypeKind::Struct { .. } => Ok(CType::Struct {
                            unit: u.name.clone(),
                            name: td.name.clone(),
                        }),
                        TypeKind::Enum { .. } => Ok(CType::I32),
                    };
                }
            }
        }
        Err(format!("unsupported C type `{joined}`"))
    }

    fn parse_c_translation_unit(
        &mut self,
        text: &str,
        tu_id: usize,
    ) -> Result<(Vec<CFunction>, BTreeSet<String>), String> {
        let toks = lex_c(text)?;
        let mut funcs = Vec::new();
        let mut declared = BTreeSet::new();
        let mut i = 0usize;
        while i < toks.len() {
            if toks[i].is_punct(";") {
                i += 1;
                continue;
            }
            let start = i;
            let mut paren = 0i32;
            let mut delim = None;
            while i < toks.len() {
                if toks[i].is_punct("(") {
                    paren += 1;
                } else if toks[i].is_punct(")") {
                    paren -= 1;
                    if paren < 0 {
                        return Err(format!("line {}: unbalanced parentheses", toks[i].line));
                    }
                } else if paren == 0 && toks[i].is_punct(";") {
                    delim = Some((false, i));
                    break;
                } else if paren == 0 && toks[i].is_punct("{") {
                    delim = Some((true, i));
                    break;
                }
                i += 1;
            }
            let Some((is_fn, at)) = delim else {
                return Err("unterminated C top-level declaration".into());
            };
            if !is_fn {
                let decl = &toks[start..at];
                if decl.is_empty() {
                    i = at + 1;
                    continue;
                }
                // Benign type declarations: `typedef ...;` or forward
                // `struct/union/enum Tag;` declarations carry no runtime
                // semantics for the interpreter.
                let benign_type = decl[0].is_ident("typedef")
                    || (matches!(
                        decl.first().and_then(CTok::ident),
                        Some("struct" | "union" | "enum")
                    ) && decl.len() == 2
                        && decl[1].ident().is_some());
                if benign_type {
                    for t in decl {
                        if let Some(id) = t.ident() {
                            declared.insert(id.to_string());
                        }
                    }
                    i = at + 1;
                    continue;
                }
                // Function prototypes are declarations, not definitions; accept
                // them but record the name so magic constants cannot shadow them.
                if let Some(pname) = c_function_prototype_name(decl) {
                    declared.insert(pname);
                    i = at + 1;
                    continue;
                }
                return Err(format!(
                    "line {}: unsupported C top-level non-function declaration (global variables/initializers are not supported)",
                    decl[0].line
                ));
            }
            let header = &toks[start..at];
            let is_type_prefix = matches!(
                header.first().and_then(CTok::ident),
                Some("typedef" | "struct" | "union" | "enum")
            );
            if is_type_prefix && !header.iter().any(|t| t.is_punct("(")) {
                // `struct S { ... };` / `typedef struct { ... } Name;`
                let mut brace_depth = 1i32;
                let mut j = at + 1;
                while j < toks.len() && brace_depth > 0 {
                    if toks[j].is_punct("{") {
                        brace_depth += 1;
                    } else if toks[j].is_punct("}") {
                        brace_depth -= 1;
                    }
                    j += 1;
                }
                if brace_depth != 0 {
                    return Err(format!(
                        "line {}: unterminated C type declaration",
                        toks[at].line
                    ));
                }
                if header[0].is_ident("typedef") {
                    while j < toks.len() && !toks[j].is_punct(";") {
                        j += 1;
                    }
                    if j >= toks.len() {
                        return Err(format!(
                            "line {}: unterminated C typedef declaration",
                            toks[at].line
                        ));
                    }
                    i = j + 1;
                } else if j < toks.len() && toks[j].is_punct(";") {
                    i = j + 1;
                } else {
                    return Err(format!(
                        "line {}: unsupported C top-level global declaration with brace initializer",
                        toks[start].line
                    ));
                }
                for t in &toks[start..i] {
                    if let Some(id) = t.ident() {
                        declared.insert(id.to_string());
                    }
                }
                continue;
            }
            if header.last().is_none_or(|t| !t.is_punct(")")) {
                return Err(format!(
                    "line {}: unsupported C top-level brace construct",
                    toks[at].line
                ));
            }
            let close = header.len() - 1;
            let mut depth = 0i32;
            let mut open = None;
            for j in (0..=close).rev() {
                if header[j].is_punct(")") {
                    depth += 1;
                } else if header[j].is_punct("(") {
                    depth -= 1;
                    if depth == 0 {
                        open = Some(j);
                        break;
                    }
                }
            }
            let open = open.ok_or_else(|| {
                format!("line {}: malformed C function declaration", toks[at].line)
            })?;
            if open == 0 {
                return Err(format!("line {}: missing C function name", toks[at].line));
            }
            let name = header[open - 1].ident().ok_or_else(|| {
                format!(
                    "line {}: C function name is not an identifier",
                    toks[at].line
                )
            })?;
            let is_static = header[..open - 1].iter().any(|t| t.is_ident("static"));
            let ret_type = self.resolve_c_type(&header[..open - 1])?;
            let params_toks = &header[open + 1..close];
            let params = if params_toks.is_empty()
                || (params_toks.len() == 1 && params_toks[0].is_ident("void"))
            {
                Vec::new()
            } else {
                self.parse_c_params(params_toks)?
            };
            // Collect function body matching braces.
            let body_start = at + 1;
            let mut brace_depth = 1i32;
            let mut j = body_start;
            while j < toks.len() && brace_depth > 0 {
                if toks[j].is_punct("{") {
                    brace_depth += 1;
                } else if toks[j].is_punct("}") {
                    brace_depth -= 1;
                }
                j += 1;
            }
            if brace_depth != 0 {
                return Err(format!(
                    "line {}: unterminated C function `{name}`",
                    toks[at].line
                ));
            }
            let body = toks[body_start..j - 1].to_vec();
            declared.insert(name.to_string());
            funcs.push(CFunction {
                name: name.to_string(),
                ret_type,
                params,
                body,
                line: toks[at].line,
                is_static,
                tu_id,
            });
            i = j;
        }
        Ok((funcs, declared))
    }

    fn parse_c_params(&self, toks: &[CTok]) -> Result<Vec<(String, CType)>, String> {
        let mut params = Vec::new();
        let mut start = 0usize;
        let mut depth = 0i32;
        let mut segments = Vec::new();
        for (idx, t) in toks.iter().enumerate() {
            if t.is_punct("(") {
                depth += 1;
            } else if t.is_punct(")") {
                depth -= 1;
            } else if depth == 0 && t.is_punct(",") {
                segments.push(&toks[start..idx]);
                start = idx + 1;
            }
        }
        segments.push(&toks[start..]);
        for seg in segments {
            if seg.is_empty() {
                continue;
            }
            let Some(last) = seg.last() else { continue };
            let pname = last
                .ident()
                .ok_or_else(|| "unsupported C parameter syntax".to_string())?;
            let ty = self.resolve_c_type(&seg[..seg.len() - 1])?;
            params.push((pname.to_string(), ty));
        }
        Ok(params)
    }

    fn resolve_c_function(
        &self,
        name: &str,
        caller_tu: Option<usize>,
    ) -> Result<CFunction, String> {
        if let Some(err) = self.c_name_errors.get(name) {
            return Err(format!(
                "semantic re-verification cannot cover extern symbol `{name}`: {err}"
            ));
        }
        if let Some(tu) = caller_tu
            && let Some(f) = self.tu_statics.get(tu).and_then(|m| m.get(name))
        {
            return Ok(f.clone());
        }
        if let Some(f) = self.cfuncs.get(name) {
            return Ok(f.clone());
        }
        if self
            .tu_statics
            .iter()
            .any(|m| m.get(name).is_some_and(|f| f.is_static))
        {
            return Err(format!(
                "semantic re-verification cannot cover extern symbol `{name}`: definition is `static` (internal linkage) and not externally visible"
            ));
        }
        Err(if self.binary_input_present {
            format!(
                "semantic re-verification cannot cover extern symbol `{name}` from binary/object input"
            )
        } else if !self.c_errors.is_empty() {
            format!(
                "semantic re-verification cannot cover extern symbol `{name}`: {}",
                self.c_errors[0]
            )
        } else if !self.c_input_present {
            format!(
                "semantic re-verification cannot cover extern symbol `{name}`: no extern C source is bound"
            )
        } else {
            format!(
                "semantic re-verification cannot find C definition of `{name}` in bound extern inputs"
            )
        })
    }

    fn call_c_function(
        &self,
        name: &str,
        args: &[CVal],
        fuel: &mut Fuel,
        depth: usize,
        caller_tu: Option<usize>,
        expected_sig: Option<(&[CType], &CType)>,
    ) -> Result<CVal, String> {
        if depth > C_MAX_RECURSION {
            return Err("semantic C interpreter recursion depth exceeded".into());
        }
        let f = self.resolve_c_function(name, caller_tu)?;
        if let Some((expected_params, expected_ret)) = expected_sig {
            if f.params.len() != expected_params.len() {
                return Err(format!(
                    "semantic re-verification: C signature mismatch for extern symbol `{name}`: Cairn declares {} parameter(s) but C definition has {} (line {})",
                    expected_params.len(),
                    f.params.len(),
                    f.line
                ));
            }
            for (idx, ((pname, pty), expected)) in
                f.params.iter().zip(expected_params.iter()).enumerate()
            {
                if pty != expected {
                    return Err(format!(
                        "semantic re-verification: C signature mismatch for extern symbol `{name}`: parameter #{} (`{pname}`) has type {pty:?}, but Cairn declaration expects {expected:?} (line {})",
                        idx + 1,
                        f.line
                    ));
                }
            }
            if &f.ret_type != expected_ret {
                return Err(format!(
                    "semantic re-verification: C signature mismatch for extern symbol `{name}`: C return type is {:?}, but Cairn declaration expects {expected_ret:?} (line {})",
                    f.ret_type, f.line
                ));
            }
        }
        if args.len() != f.params.len() {
            return Err(format!(
                "C function `{name}` expects {} args, got {} (line {})",
                f.params.len(),
                args.len(),
                f.line
            ));
        }
        let mut frame = BTreeMap::new();
        for ((pname, pty), arg) in f.params.iter().zip(args) {
            frame.insert(pname.clone(), (pty.clone(), Some(convert_cval(arg, pty)?)));
        }
        let mut cx = Cx {
            toks: &f.body,
            pos: 0,
            scopes: vec![frame],
            fuel,
            evaluate: true,
            rec_depth: depth,
            tu_id: f.tu_id,
        };
        let flow = cx.exec_stmts(self, &f.ret_type, depth + 1)?;
        match flow {
            Flow::Return(v) => convert_cval(&v, &f.ret_type),
            Flow::Normal => Err(format!(
                "C function `{name}` fell off the end without returning (line {})",
                f.line
            )),
        }
    }

    fn struct_field_ctype(&self, unit: &str, name: &str, field: &str) -> Result<CType, String> {
        let decls = self
            .prog
            .structs
            .get(&(unit.to_string(), name.to_string()))
            .ok_or_else(|| format!("unknown struct `{unit}.{name}`"))?;
        let owner = self
            .prog
            .units
            .iter()
            .find(|u| u.name == unit)
            .ok_or_else(|| format!("missing owner unit `{unit}`"))?;
        let fd = decls
            .iter()
            .find(|fd| c_ident(&fd.name) == field || fd.name == field)
            .ok_or_else(|| format!("unknown field `{field}` on `{unit}.{name}`"))?;
        let rty = self
            .prog
            .resolve_type(owner, &fd.ty)
            .map_err(|e| format!("resolve field type: {}", e.message()))?;
        ctype_from_resolved(&rty)
    }
}

// ===================== C expression/statement interpreter =====================

const MAX_CAST_LOOKAHEAD: usize = 32;

struct Cx<'a> {
    toks: &'a [CTok],
    pos: usize,
    scopes: Vec<BTreeMap<String, (CType, Option<CVal>)>>,
    fuel: &'a mut Fuel,
    evaluate: bool,
    rec_depth: usize,
    tu_id: usize,
}

fn c_typed_dummy(ty: &CType) -> CVal {
    match ty {
        CType::Bool => CVal::Bool(false),
        CType::I32 => CVal::Int(0, CType::I32),
        CType::I64 => CVal::Int(0, CType::I64),
        CType::Struct { .. } => CVal::Struct(BTreeMap::new()),
    }
}

impl<'a> Cx<'a> {
    fn burn(&mut self) -> Result<(), String> {
        self.fuel.burn(1)
    }

    fn enter_rec(&mut self) -> Result<(), String> {
        if self.rec_depth >= C_MAX_RECURSION {
            return Err(format!(
                "semantic C interpreter recursion depth limit ({C_MAX_RECURSION}) exceeded"
            ));
        }
        self.rec_depth += 1;
        Ok(())
    }

    fn leave_rec(&mut self) {
        self.rec_depth -= 1;
    }

    fn peek(&self) -> Option<&CTok> {
        self.toks.get(self.pos)
    }

    fn peek_punct(&self, p: &str) -> bool {
        self.peek().is_some_and(|t| t.is_punct(p))
    }

    fn take_punct(&mut self, p: &str) -> bool {
        if self.peek_punct(p) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_punct(&mut self, p: &str) -> Result<(), String> {
        if self.take_punct(p) {
            Ok(())
        } else {
            Err(format!(
                "C parse error: expected `{p}` at token {}",
                self.pos
            ))
        }
    }

    fn take_ident(&mut self) -> Option<String> {
        if let Some(CTok {
            kind: CTokKind::Ident(s),
            ..
        }) = self.peek()
        {
            let out = s.clone();
            self.pos += 1;
            Some(out)
        } else {
            None
        }
    }

    fn lookup(&self, name: &str) -> Option<(CType, Option<CVal>)> {
        self.scopes
            .iter()
            .rev()
            .find_map(|frame| frame.get(name).cloned())
    }

    fn exec_stmts(
        &mut self,
        sem: &Semantics<'_>,
        ret_type: &CType,
        depth: usize,
    ) -> Result<CFlow, String> {
        while let Some(tok) = self.peek() {
            if tok.is_punct("}") {
                return Ok(Flow::Normal);
            }
            self.burn()?;
            if let Flow::Return(v) = self.exec_stmt(sem, ret_type, depth)? {
                return Ok(Flow::Return(v));
            }
        }
        Ok(Flow::Normal)
    }

    fn exec_stmt(
        &mut self,
        sem: &Semantics<'_>,
        ret_type: &CType,
        depth: usize,
    ) -> Result<CFlow, String> {
        self.enter_rec()?;
        let r = self.exec_stmt_inner(sem, ret_type, depth);
        self.leave_rec();
        r
    }

    fn exec_stmt_inner(
        &mut self,
        sem: &Semantics<'_>,
        ret_type: &CType,
        depth: usize,
    ) -> Result<CFlow, String> {
        self.burn()?;
        if self.take_punct(";") {
            return Ok(Flow::Normal);
        }
        if self.take_punct("{") {
            self.scopes.push(BTreeMap::new());
            let flow = self.exec_stmts(sem, ret_type, depth);
            self.scopes.pop();
            let flow = flow?;
            self.expect_punct("}")?;
            return Ok(flow);
        }
        if let Some(kw) = self.peek().and_then(CTok::ident).map(str::to_string) {
            match kw.as_str() {
                "return" => {
                    self.pos += 1;
                    let val = self.parse_expr(sem, depth)?;
                    self.expect_punct(";")?;
                    return Ok(Flow::Return(convert_cval(&val, ret_type)?));
                }
                "if" => {
                    self.pos += 1;
                    self.expect_punct("(")?;
                    let cond = self.parse_expr(sem, depth)?;
                    self.expect_punct(")")?;
                    let truthy = cval_truthy(&cond)?;
                    if truthy {
                        let flow = self.exec_stmt(sem, ret_type, depth)?;
                        if matches!(flow, Flow::Return(_)) {
                            return Ok(flow);
                        }
                        if self.peek().is_some_and(|t| t.is_ident("else")) {
                            self.pos += 1;
                            self.skip_stmt()?;
                        }
                    } else {
                        self.skip_stmt()?;
                        if self.peek().is_some_and(|t| t.is_ident("else")) {
                            self.pos += 1;
                            let flow = self.exec_stmt(sem, ret_type, depth)?;
                            if matches!(flow, Flow::Return(_)) {
                                return Ok(flow);
                            }
                        }
                    }
                    return Ok(Flow::Normal);
                }
                "while" => {
                    self.pos += 1;
                    self.expect_punct("(")?;
                    let cond_start = self.pos;
                    let mut guard = 0usize;
                    loop {
                        guard += 1;
                        if guard > 100_000 {
                            return Err("semantic C interpreter while-loop guard exceeded".into());
                        }
                        self.pos = cond_start;
                        self.burn()?;
                        let cond = self.parse_expr(sem, depth)?;
                        self.expect_punct(")")?;
                        if !cval_truthy(&cond)? {
                            self.skip_stmt()?;
                            return Ok(Flow::Normal);
                        }
                        let flow = self.exec_stmt(sem, ret_type, depth)?;
                        if matches!(flow, Flow::Return(_)) {
                            return Ok(flow);
                        }
                    }
                }
                "for" | "switch" | "do" | "break" | "continue" | "goto" => {
                    return Err(format!(
                        "semantic re-verification cannot cover C `{kw}` statement"
                    ));
                }
                _ => {}
            }
            // Local variable declaration: `<known C type> <ident> ...`
            if self
                .toks
                .get(self.pos..self.pos + 2)
                .is_some_and(|w| self.peek_type_tokens(sem, w).is_some())
            {
                self.exec_decl(sem, depth)?;
                return Ok(Flow::Normal);
            }
        }
        // Assignment to local / field lvalue.
        let save = self.pos;
        if let Some(root) = self.take_ident() {
            let mut fields = Vec::new();
            while self.take_punct(".") {
                let Some(f) = self.take_ident() else {
                    break;
                };
                fields.push(f);
            }
            if let Some(op) = self.peek_assign_op() {
                self.pos += 1;
                let rhs = self.parse_expr(sem, depth)?;
                self.expect_punct(";")?;
                let (root_ty, root_val) = self
                    .lookup(&root)
                    .ok_or_else(|| format!("assignment to unknown C variable `{root}`"))?;
                let target_ty = if fields.is_empty() {
                    root_ty.clone()
                } else {
                    let mut cur = root_ty.clone();
                    for f in &fields {
                        let CType::Struct { unit, name } = cur else {
                            return Err(format!("field assignment on non-struct `{root}`"));
                        };
                        cur = sem.struct_field_ctype(&unit, &name, f)?;
                    }
                    cur
                };
                let new_val = if op == "=" {
                    rhs
                } else {
                    if !matches!(target_ty, CType::I32 | CType::I64) {
                        return Err("compound assignment target is not integer".into());
                    }
                    let old_val = if fields.is_empty() {
                        root_val
                            .ok_or_else(|| format!("read of uninitialized C variable `{root}`"))?
                    } else {
                        let mut v = root_val
                            .ok_or_else(|| format!("read of uninitialized C variable `{root}`"))?;
                        for f in &fields {
                            let CVal::Struct(map) = v else {
                                return Err("field assignment on non-struct".into());
                            };
                            v = map
                                .get(f)
                                .cloned()
                                .ok_or_else(|| format!("unknown field `{f}`"))?;
                        }
                        v
                    };
                    let binop = match op {
                        "+=" => "+",
                        "-=" => "-",
                        "*=" => "*",
                        "/=" => "/",
                        "%=" => "%",
                        _ => return Err(format!("unsupported C assignment operator `{op}`")),
                    };
                    let res = apply_c_binop(binop, old_val, rhs)?;
                    convert_cval(&res, &target_ty)?
                };
                let converted = convert_cval(&new_val, &target_ty)?;
                for frame in self.scopes.iter_mut().rev() {
                    if let Some((_, slot)) = frame.get_mut(&root) {
                        if fields.is_empty() {
                            *slot = Some(converted);
                        } else {
                            let target = slot.as_mut().ok_or_else(|| {
                                format!("write to uninitialized C struct `{root}`")
                            })?;
                            assign_c_field(target, &fields, converted)?;
                        }
                        return Ok(Flow::Normal);
                    }
                }
                return Err(format!("assignment to unknown C variable `{root}`"));
            }
            self.pos = save;
        }
        let _ = self.parse_expr(sem, depth)?;
        self.expect_punct(";")?;
        Ok(Flow::Normal)
    }

    fn skip_stmt(&mut self) -> Result<(), String> {
        self.enter_rec()?;
        let r = self.skip_stmt_inner();
        self.leave_rec();
        r
    }

    fn skip_stmt_inner(&mut self) -> Result<(), String> {
        self.burn()?;
        if self.take_punct(";") {
            return Ok(());
        }
        if self.peek_punct("{") {
            let mut depth = 0i32;
            while let Some(tok) = self.peek().cloned() {
                self.burn()?;
                self.pos += 1;
                if tok.is_punct("{") {
                    depth += 1;
                } else if tok.is_punct("}") {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(());
                    }
                }
            }
            return Err("unterminated C block".into());
        }
        if let Some(kw) = self.peek().and_then(CTok::ident).map(str::to_string) {
            if kw == "if" {
                self.pos += 1;
                self.expect_punct("(")?;
                self.skip_balanced_parens()?;
                self.skip_stmt()?;
                if self.peek().is_some_and(|t| t.is_ident("else")) {
                    self.pos += 1;
                    self.skip_stmt()?;
                }
                return Ok(());
            }
            if kw == "while" || kw == "for" || kw == "switch" {
                self.pos += 1;
                self.expect_punct("(")?;
                self.skip_balanced_parens()?;
                self.skip_stmt()?;
                return Ok(());
            }
        }
        let mut paren = 0i32;
        let mut brace = 0i32;
        while let Some(tok) = self.peek().cloned() {
            self.burn()?;
            if tok.is_punct("(") {
                paren += 1;
            } else if tok.is_punct(")") {
                paren -= 1;
            } else if tok.is_punct("{") {
                brace += 1;
            } else if tok.is_punct("}") {
                if brace == 0 {
                    break;
                }
                brace -= 1;
            } else if tok.is_punct(";") && paren == 0 && brace == 0 {
                self.pos += 1;
                return Ok(());
            }
            self.pos += 1;
        }
        Err("unterminated C statement".into())
    }

    fn skip_balanced_parens(&mut self) -> Result<(), String> {
        let mut depth = 1i32;
        while let Some(tok) = self.peek().cloned() {
            self.burn()?;
            self.pos += 1;
            if tok.is_punct("(") {
                depth += 1;
            } else if tok.is_punct(")") {
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            }
        }
        Err("unterminated C parentheses".into())
    }

    fn peek_type_tokens(&self, sem: &Semantics<'_>, window: &[CTok]) -> Option<()> {
        if window.len() < 2 {
            return None;
        }
        if window[0].ident().is_none() || window[1].ident().is_none() {
            return None;
        }
        sem.resolve_c_type(&window[..1]).ok()?;
        Some(())
    }

    fn exec_decl(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<(), String> {
        let type_start = self.pos;
        self.pos += 1;
        let cty = sem.resolve_c_type(&self.toks[type_start..type_start + 1])?;
        let name = self
            .take_ident()
            .ok_or_else(|| "C declaration missing variable name".to_string())?;
        if self.peek_punct("[") {
            return Err("C array declarations are not supported".into());
        }
        let val = if self.take_punct("=") {
            let v = self.parse_expr(sem, depth)?;
            if self.evaluate {
                Some(convert_cval(&v, &cty)?)
            } else {
                None
            }
        } else {
            None
        };
        self.expect_punct(";")?;
        if self.scopes.last().is_some_and(|f| f.contains_key(&name)) {
            return Err(format!("duplicate C local `{name}` in same scope"));
        }
        self.scopes
            .last_mut()
            .expect("C scope frame")
            .insert(name, (cty, val));
        Ok(())
    }

    fn peek_assign_op(&self) -> Option<&'static str> {
        let CTok {
            kind: CTokKind::Punct(p),
            ..
        } = self.peek()?
        else {
            return None;
        };
        match p.as_str() {
            "=" => Some("="),
            "+=" => Some("+="),
            "-=" => Some("-="),
            "*=" => Some("*="),
            "/=" => Some("/="),
            "%=" => Some("%="),
            _ => None,
        }
    }

    fn parse_expr(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        self.enter_rec()?;
        let r = self.parse_ternary(sem, depth);
        self.leave_rec();
        r
    }

    fn parse_with_eval(
        &mut self,
        sem: &Semantics<'_>,
        depth: usize,
        eval: bool,
    ) -> Result<CVal, String> {
        let saved = self.evaluate;
        self.evaluate = eval && saved;
        let r = self.parse_expr(sem, depth);
        self.evaluate = saved;
        r
    }

    fn parse_ternary(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        self.enter_rec()?;
        let r = self.parse_ternary_inner(sem, depth);
        self.leave_rec();
        r
    }

    fn parse_ternary_inner(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        let cond = self.parse_binary(sem, depth, 0)?;
        if self.take_punct("?") {
            let evaluate = self.evaluate;
            let truthy = if evaluate { cval_truthy(&cond)? } else { false };
            // Both arms are parsed; only the selected arm is evaluated. The
            // unselected arm is parsed in type-only mode so the conditional's
            // C usual-arithmetic common type can still be computed.
            let then_val = self.parse_with_eval(sem, depth, evaluate && truthy)?;
            self.expect_punct(":")?;
            let else_val = self.parse_with_eval(sem, depth, evaluate && !truthy)?;
            let common = conditional_common_type(&then_val, &else_val)?;
            if !evaluate {
                return Ok(match common {
                    Some(ty) => c_typed_dummy(&ty),
                    None => then_val,
                });
            }
            let selected = if truthy { then_val } else { else_val };
            match common {
                Some(ty) => convert_cval(&selected, &ty),
                None => Ok(selected),
            }
        } else {
            Ok(cond)
        }
    }

    fn parse_binary(
        &mut self,
        sem: &Semantics<'_>,
        depth: usize,
        min_prec: u8,
    ) -> Result<CVal, String> {
        let mut lhs = self.parse_unary(sem, depth)?;
        while let Some((op, prec)) = self.peek_binop() {
            if prec < min_prec {
                break;
            }
            self.pos += 1;
            self.burn()?;
            if op == "&&" {
                if !self.evaluate {
                    let _ = self.parse_binary(sem, depth, prec + 1)?;
                    lhs = CVal::Bool(false);
                    continue;
                }
                let lt = cval_truthy(&lhs)?;
                if !lt {
                    let saved = self.evaluate;
                    self.evaluate = false;
                    let r = self.parse_binary(sem, depth, prec + 1);
                    self.evaluate = saved;
                    r?;
                    lhs = CVal::Bool(false);
                    continue;
                }
                let rhs = self.parse_binary(sem, depth, prec + 1)?;
                lhs = CVal::Bool(cval_truthy(&rhs)?);
                continue;
            }
            if op == "||" {
                if !self.evaluate {
                    let _ = self.parse_binary(sem, depth, prec + 1)?;
                    lhs = CVal::Bool(false);
                    continue;
                }
                let lt = cval_truthy(&lhs)?;
                if lt {
                    let saved = self.evaluate;
                    self.evaluate = false;
                    let r = self.parse_binary(sem, depth, prec + 1);
                    self.evaluate = saved;
                    r?;
                    lhs = CVal::Bool(true);
                    continue;
                }
                let rhs = self.parse_binary(sem, depth, prec + 1)?;
                lhs = CVal::Bool(cval_truthy(&rhs)?);
                continue;
            }
            let rhs = self.parse_binary(sem, depth, prec + 1)?;
            lhs = if self.evaluate {
                apply_c_binop(op, lhs, rhs)?
            } else {
                c_binop_type_dummy(op, &lhs, &rhs)?
            };
        }
        Ok(lhs)
    }

    fn peek_binop(&self) -> Option<(&'static str, u8)> {
        let CTok {
            kind: CTokKind::Punct(p),
            ..
        } = self.peek()?
        else {
            return None;
        };
        Some(match p.as_str() {
            "||" => ("||", 1),
            "&&" => ("&&", 2),
            "|" => ("|", 3),
            "^" => ("^", 4),
            "&" => ("&", 5),
            "==" => ("==", 6),
            "!=" => ("!=", 6),
            "<" => ("<", 7),
            "<=" => ("<=", 7),
            ">" => (">", 7),
            ">=" => (">=", 7),
            "<<" => ("<<", 8),
            ">>" => (">>", 8),
            "+" => ("+", 9),
            "-" => ("-", 9),
            "*" => ("*", 10),
            "/" => ("/", 10),
            "%" => ("%", 10),
            _ => return None,
        })
    }

    fn parse_unary(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        self.enter_rec()?;
        let r = self.parse_unary_inner(sem, depth);
        self.leave_rec();
        r
    }

    fn parse_unary_inner(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        self.burn()?;
        if self.peek_punct("(") {
            // Try a cast `(type) unary`; otherwise parse parenthesized expr.
            let start = self.pos + 1;
            let looks_like_cast = self.toks.get(start).and_then(CTok::ident).is_some();
            if looks_like_cast {
                let mut depth_p = 1i32;
                let mut j = start;
                let mut scanned = 0usize;
                while j < self.toks.len() && scanned < MAX_CAST_LOOKAHEAD {
                    let t = &self.toks[j];
                    if t.is_punct("(") {
                        depth_p += 1;
                    } else if t.is_punct(")") {
                        depth_p -= 1;
                        if depth_p == 0 {
                            break;
                        }
                    } else if t.is_punct(";")
                        || t.is_punct("{")
                        || t.is_punct("}")
                        || t.is_punct(",")
                        || t.is_punct("?")
                        || t.is_punct(":")
                    {
                        depth_p = -1;
                        break;
                    }
                    j += 1;
                    scanned += 1;
                }
                if depth_p == 0
                    && scanned <= MAX_CAST_LOOKAHEAD
                    && let Ok(cty) = sem.resolve_c_type(&self.toks[start..j])
                {
                    self.pos = j + 1;
                    let inner = self.parse_unary(sem, depth)?;
                    return if self.evaluate {
                        convert_cval(&inner, &cty)
                    } else {
                        Ok(c_typed_dummy(&cty))
                    };
                }
            }
            self.pos += 1;
            let inner = self.parse_expr(sem, depth)?;
            self.expect_punct(")")?;
            let projected = self.parse_postfix(inner)?;
            return Ok(projected);
        }
        if let Some(CTok {
            kind: CTokKind::Punct(p),
            ..
        }) = self.peek()
        {
            let op = p.clone();
            if matches!(op.as_str(), "!" | "~" | "-" | "+") {
                self.pos += 1;
                let inner = self.parse_unary(sem, depth)?;
                if !self.evaluate {
                    let ty = match op.as_str() {
                        "!" => CType::Bool,
                        _ => match cval_promoted_type(&inner)? {
                            Some(ty) => ty,
                            None => CType::I32,
                        },
                    };
                    return Ok(c_typed_dummy(&ty));
                }
                return match (op.as_str(), inner) {
                    ("!", v) => Ok(CVal::Bool(!cval_truthy(&v)?)),
                    ("+", CVal::Bool(b)) => Ok(CVal::Int(i64::from(b), CType::I32)),
                    ("+", v @ CVal::Int(_, _)) => Ok(v),
                    ("-", CVal::Int(v, ty)) => {
                        let out = match ty {
                            CType::I32 => {
                                if v == i64::from(i32::MIN) {
                                    return Err(
                                        "C signed overflow in unary negation of INT32_MIN".into()
                                    );
                                }
                                wrap_c_i32(-v)
                            }
                            CType::I64 => v
                                .checked_neg()
                                .ok_or_else(|| "C signed overflow in unary negation".to_string())?,
                            _ => return Err("invalid integer width".into()),
                        };
                        Ok(CVal::Int(out, ty))
                    }
                    ("~", CVal::Int(v, ty)) => {
                        let out = match ty {
                            CType::I32 => wrap_c_i32(!v),
                            CType::I64 => !v,
                            _ => return Err("invalid integer width".into()),
                        };
                        Ok(CVal::Int(out, ty))
                    }
                    _ => Err(format!("invalid C unary operator `{op}` on operand")),
                };
            }
            if matches!(op.as_str(), "++" | "--") {
                return Err("C increment/decrement is not supported".into());
            }
        }
        let primary = self.parse_primary(sem, depth)?;
        let projected = self.parse_postfix(primary)?;
        Ok(projected)
    }

    fn parse_postfix(&mut self, mut val: CVal) -> Result<CVal, String> {
        while self.take_punct(".") {
            let field = self
                .take_ident()
                .ok_or_else(|| "expected field name after `.`".to_string())?;
            if !self.evaluate {
                continue;
            }
            let CVal::Struct(mut fields) = val else {
                return Err("field projection `.` on non-struct".to_string());
            };
            val = fields
                .remove(&field)
                .ok_or_else(|| format!("unknown C struct field `{field}`"))?;
        }
        if self.peek_punct("(") {
            return Err("call of non-function value is not supported".into());
        }
        Ok(val)
    }

    fn parse_primary(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<CVal, String> {
        let tok = self
            .peek()
            .cloned()
            .ok_or_else(|| "unexpected end of C expression".to_string())?;
        match tok.kind {
            CTokKind::Num(v, is64) => {
                self.pos += 1;
                let ty = if is64 || v < i64::from(i32::MIN) || v > i64::from(i32::MAX) {
                    CType::I64
                } else {
                    CType::I32
                };
                if !self.evaluate {
                    return Ok(c_typed_dummy(&ty));
                }
                Ok(CVal::Int(v, ty))
            }
            CTokKind::Char(c) => {
                self.pos += 1;
                Ok(if self.evaluate {
                    CVal::Int(c, CType::I32)
                } else {
                    c_typed_dummy(&CType::I32)
                })
            }
            CTokKind::Str => Err("C string literals are not supported in expressions".into()),
            CTokKind::Punct(p) if p == "(" => {
                self.pos += 1;
                let v = self.parse_expr(sem, depth)?;
                self.expect_punct(")")?;
                Ok(v)
            }
            CTokKind::Punct(p) => Err(format!("unexpected C token `{p}` in expression")),
            CTokKind::Ident(name) => {
                self.pos += 1;
                self.burn()?;
                // Local/parameter bindings resolve before `true`/`false`
                // keywords and magic constants, matching C scoping.
                if let Some((ty, slot)) = self.lookup(&name) {
                    if self.peek_punct("(") {
                        return Err(format!(
                            "call of non-function value `{name}` is not supported"
                        ));
                    }
                    if !self.evaluate {
                        return Ok(c_typed_dummy(&ty));
                    }
                    let Some(v) = slot else {
                        return Err(format!(
                            "semantic C interpreter: read of uninitialized C variable `{name}` (line {})",
                            tok.line
                        ));
                    };
                    return Ok(v);
                }
                if name == "true" {
                    return Ok(if self.evaluate {
                        CVal::Bool(true)
                    } else {
                        c_typed_dummy(&CType::Bool)
                    });
                }
                if name == "false" {
                    return Ok(if self.evaluate {
                        CVal::Bool(false)
                    } else {
                        c_typed_dummy(&CType::Bool)
                    });
                }
                if self.take_punct("(") {
                    let mut args = Vec::new();
                    if !self.take_punct(")") {
                        loop {
                            args.push(self.parse_expr(sem, depth)?);
                            if self.take_punct(")") {
                                break;
                            }
                            self.expect_punct(",")?;
                        }
                    }
                    if self.evaluate {
                        return sem.call_c_function(
                            &name,
                            &args,
                            self.fuel,
                            depth + 1,
                            Some(self.tu_id),
                            None,
                        );
                    }
                    let f = sem.resolve_c_function(&name, Some(self.tu_id))?;
                    if args.len() != f.params.len() {
                        return Err(format!(
                            "C function `{name}` expects {} args, got {} (line {})",
                            f.params.len(),
                            args.len(),
                            f.line
                        ));
                    }
                    return Ok(c_typed_dummy(&f.ret_type));
                }
                // Never substitute magic `CAIRN_*`/`INT*` constants when a C
                // function/prototype with that name is declared.
                let const_val = if sem.c_declared_names.contains(&name) {
                    None
                } else {
                    match name.as_str() {
                        "INT32_MIN" => Some((i64::from(i32::MIN), CType::I32)),
                        "INT32_MAX" => Some((i64::from(i32::MAX), CType::I32)),
                        "INT64_MIN" => Some((i64::MIN, CType::I64)),
                        "INT64_MAX" => Some((i64::MAX, CType::I64)),
                        _ => sem.macros.get(&name).map(|v| (*v, CType::I32)),
                    }
                };
                if let Some((v, ty)) = const_val {
                    return Ok(if self.evaluate {
                        CVal::Int(v, ty)
                    } else {
                        c_typed_dummy(&ty)
                    });
                }
                Err(format!(
                    "semantic C interpreter: unresolved identifier `{name}` (line {})",
                    tok.line
                ))
            }
        }
    }
}

/// Return the function name for a top-level prototype declaration (`T name(params);`)
/// or `None` for other non-definition declarations.
fn c_function_prototype_name(decl: &[CTok]) -> Option<String> {
    if decl.first().is_some_and(|t| t.is_ident("typedef")) {
        return None;
    }
    if decl.iter().any(|t| t.is_punct("=")) {
        return None;
    }
    let open = decl.iter().position(|t| t.is_punct("("))?;
    if open < 2 {
        return None;
    }
    let name = decl[open - 1].ident()?.to_string();
    if decl[open - 2].is_punct("*") {
        return None;
    }
    let mut depth = 0i32;
    let mut close = None;
    for (idx, t) in decl.iter().enumerate().skip(open) {
        if t.is_punct("(") {
            depth += 1;
        } else if t.is_punct(")") {
            depth -= 1;
            if depth == 0 {
                close = Some(idx);
                break;
            }
        }
    }
    let close = close?;
    if close + 1 != decl.len() {
        return None;
    }
    Some(name)
}

fn assign_c_field(target: &mut CVal, fields: &[String], val: CVal) -> Result<(), String> {
    if fields.is_empty() {
        *target = val;
        return Ok(());
    }
    let CVal::Struct(map) = target else {
        return Err("field assignment on non-struct".into());
    };
    let next = map
        .get_mut(&fields[0])
        .ok_or_else(|| format!("unknown C struct field `{}`", fields[0]))?;
    assign_c_field(next, &fields[1..], val)
}

fn cval_truthy(val: &CVal) -> Result<bool, String> {
    match val {
        CVal::Bool(b) => Ok(*b),
        CVal::Int(v, _) => Ok(*v != 0),
        CVal::Struct(_) => Err("struct used as boolean condition".into()),
    }
}

fn cval_as_int(val: &CVal) -> Result<(i64, CType), String> {
    match val {
        CVal::Int(v, ty) => Ok((*v, ty.clone())),
        CVal::Bool(b) => Ok((i64::from(*b), CType::I32)),
        CVal::Struct(_) => Err("struct used in integer expression".into()),
    }
}

fn cval_promoted_type(val: &CVal) -> Result<Option<CType>, String> {
    match val {
        CVal::Bool(_) => Ok(Some(CType::I32)),
        CVal::Int(_, CType::I64) => Ok(Some(CType::I64)),
        CVal::Int(_, _) => Ok(Some(CType::I32)),
        CVal::Struct(_) => Ok(None),
    }
}

/// Usual-arithmetic common type for the C conditional operator, or `None`
/// when both branches are structs (returned as-is; mixed struct/scalar fails).
fn conditional_common_type(then_val: &CVal, else_val: &CVal) -> Result<Option<CType>, String> {
    let t1 = cval_promoted_type(then_val)?;
    let t2 = cval_promoted_type(else_val)?;
    Ok(match (t1, t2) {
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => {
            return Err("C conditional operator mixes struct and arithmetic operands".into());
        }
        (Some(a), Some(b)) => Some(if matches!(a, CType::I64) || matches!(b, CType::I64) {
            CType::I64
        } else {
            CType::I32
        }),
    })
}

fn c_binop_type_dummy(op: &str, lhs: &CVal, rhs: &CVal) -> Result<CVal, String> {
    match op {
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" => Ok(CVal::Bool(false)),
        "<<" | ">>" => {
            let ty = cval_promoted_type(lhs)?
                .ok_or_else(|| "struct used in integer expression".to_string())?;
            Ok(c_typed_dummy(&ty))
        }
        "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => {
            let ta = cval_promoted_type(lhs)?
                .ok_or_else(|| "struct used in integer expression".to_string())?;
            let tb = cval_promoted_type(rhs)?
                .ok_or_else(|| "struct used in integer expression".to_string())?;
            let ty = if matches!(ta, CType::I64) || matches!(tb, CType::I64) {
                CType::I64
            } else {
                CType::I32
            };
            Ok(c_typed_dummy(&ty))
        }
        _ => Err(format!("unsupported C binary operator `{op}`")),
    }
}

fn apply_c_binop(op: &str, lhs: CVal, rhs: CVal) -> Result<CVal, String> {
    match op {
        "==" | "!=" => {
            let eq = match (&lhs, &rhs) {
                (CVal::Struct(a), CVal::Struct(b)) => {
                    a.len() == b.len()
                        && a.iter()
                            .all(|(k, va)| b.get(k).is_some_and(|vb| cval_equal(va, vb)))
                }
                (CVal::Bool(a), CVal::Bool(b)) => a == b,
                (CVal::Struct(_), _) | (_, CVal::Struct(_)) => false,
                _ => cval_as_int(&lhs)?.0 == cval_as_int(&rhs)?.0,
            };
            Ok(CVal::Bool(if op == "==" { eq } else { !eq }))
        }
        "<" | "<=" | ">" | ">=" => {
            let (a, ta) = cval_as_int(&lhs)?;
            let (b, tb) = cval_as_int(&rhs)?;
            let ty = if matches!(ta, CType::I64) || matches!(tb, CType::I64) {
                CType::I64
            } else {
                CType::I32
            };
            let res = if matches!(ty, CType::I32) {
                let (a, b) = (a as i32, b as i32);
                match op {
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    ">=" => a >= b,
                    _ => unreachable!(),
                }
            } else {
                match op {
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    ">=" => a >= b,
                    _ => unreachable!(),
                }
            };
            Ok(CVal::Bool(res))
        }
        "<<" | ">>" => {
            let (v, ty) = cval_as_int(&lhs)?;
            let (b, _) = cval_as_int(&rhs)?;
            let width: i64 = if matches!(ty, CType::I64) { 64 } else { 32 };
            if b < 0 || b >= width {
                return Err(format!(
                    "C shift count {b} is out of range for {width}-bit operand (undefined behavior)"
                ));
            }
            if op == "<<" {
                let res = if matches!(ty, CType::I32) {
                    if v < 0 {
                        return Err(
                            "C left shift of negative signed value is undefined behavior".into(),
                        );
                    }
                    let widened = (v as i128).checked_shl(b as u32).ok_or_else(|| {
                        "C signed left shift overflows result type (undefined behavior)".to_string()
                    })?;
                    if widened > i128::from(i32::MAX) {
                        return Err(
                            "C signed left shift overflows result type (undefined behavior)".into(),
                        );
                    }
                    widened as i64
                } else {
                    if v < 0 {
                        return Err(
                            "C left shift of negative signed value is undefined behavior".into(),
                        );
                    }
                    let widened = (v as i128).checked_shl(b as u32).ok_or_else(|| {
                        "C signed left shift overflows result type (undefined behavior)".to_string()
                    })?;
                    if widened > i128::from(i64::MAX) {
                        return Err(
                            "C signed left shift overflows result type (undefined behavior)".into(),
                        );
                    }
                    widened as i64
                };
                Ok(CVal::Int(res, ty))
            } else {
                let res = if matches!(ty, CType::I32) {
                    wrap_c_i32(i64::from((v as i32) >> (b as u32)))
                } else {
                    v >> (b as u32)
                };
                Ok(CVal::Int(res, ty))
            }
        }
        "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => {
            let (a, ta) = cval_as_int(&lhs)?;
            let (b, tb) = cval_as_int(&rhs)?;
            let ty = if matches!(ta, CType::I64) || matches!(tb, CType::I64) {
                CType::I64
            } else {
                CType::I32
            };
            if matches!(ty, CType::I32) {
                let (ai, bi) = (a as i32, b as i32);
                let raw = match op {
                    "+" => ai
                        .checked_add(bi)
                        .ok_or_else(|| "C signed overflow in int32_t addition".to_string())?,
                    "-" => ai
                        .checked_sub(bi)
                        .ok_or_else(|| "C signed overflow in int32_t subtraction".to_string())?,
                    "*" => ai
                        .checked_mul(bi)
                        .ok_or_else(|| "C signed overflow in int32_t multiplication".to_string())?,
                    "/" => {
                        if bi == 0 {
                            return Err("C division by zero".into());
                        }
                        if ai == i32::MIN && bi == -1 {
                            return Err("C signed overflow in int32_t division".into());
                        }
                        ai / bi
                    }
                    "%" => {
                        if bi == 0 {
                            return Err("C remainder by zero".into());
                        }
                        if ai == i32::MIN && bi == -1 {
                            return Err("C signed overflow in int32_t remainder".into());
                        }
                        ai % bi
                    }
                    "&" => ai & bi,
                    "|" => ai | bi,
                    "^" => ai ^ bi,
                    _ => unreachable!(),
                };
                return Ok(CVal::Int(i64::from(raw), CType::I32));
            }
            let raw = match op {
                "+" => a
                    .checked_add(b)
                    .ok_or_else(|| "C signed overflow in int64_t addition".to_string())?,
                "-" => a
                    .checked_sub(b)
                    .ok_or_else(|| "C signed overflow in int64_t subtraction".to_string())?,
                "*" => a
                    .checked_mul(b)
                    .ok_or_else(|| "C signed overflow in int64_t multiplication".to_string())?,
                "/" => {
                    if b == 0 {
                        return Err("C division by zero".into());
                    }
                    if a == i64::MIN && b == -1 {
                        return Err("C signed overflow in int64_t division".into());
                    }
                    a / b
                }
                "%" => {
                    if b == 0 {
                        return Err("C remainder by zero".into());
                    }
                    if a == i64::MIN && b == -1 {
                        return Err("C signed overflow in int64_t remainder".into());
                    }
                    a % b
                }
                "&" => a & b,
                "|" => a | b,
                "^" => a ^ b,
                _ => unreachable!(),
            };
            Ok(CVal::Int(raw, CType::I64))
        }
        _ => Err(format!("unsupported C binary operator `{op}`")),
    }
}

fn cval_equal(a: &CVal, b: &CVal) -> bool {
    match (a, b) {
        (CVal::Bool(x), CVal::Bool(y)) => x == y,
        (CVal::Bool(x), CVal::Int(y, _)) | (CVal::Int(y, _), CVal::Bool(x)) => i64::from(*x) == *y,
        (CVal::Int(x, _), CVal::Int(y, _)) => x == y,
        (CVal::Struct(fa), CVal::Struct(fb)) => {
            fa.len() == fb.len()
                && fa
                    .iter()
                    .all(|(k, va)| fb.get(k).is_some_and(|vb| cval_equal(va, vb)))
        }
        _ => false,
    }
}
