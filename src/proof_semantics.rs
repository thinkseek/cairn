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
use std::rc::Rc;

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::llvm::c_ident;
use crate::proof::validate_c_source_preprocessor as validate_c_source_preprocessor_base;
use crate::smt::op_is_smt_eligible;
use crate::verify::{
    Domain, TRACE_CAPACITY, all_traces_statically_proven, op_exceeds_concrete_cap, op_is_io_source,
    op_param_domains,
};

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Value {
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
    pub(crate) fn as_bool(&self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(*b),
            _ => Err(format!("expected bool value, got {self:?}")),
        }
    }
}

pub(crate) fn default_value(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
) -> Result<Value, String> {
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

pub(crate) fn values_equal(a: &Value, b: &Value) -> bool {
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

pub(crate) fn div_i32(a: i32, b: i32) -> i32 {
    if b == 0 {
        0
    } else if a == i32::MIN && b == -1 {
        i32::MIN
    } else {
        a / b
    }
}

pub(crate) fn rem_i32(a: i32, b: i32) -> i32 {
    if b == 0 || (a == i32::MIN && b == -1) {
        0
    } else {
        a % b
    }
}

pub(crate) fn div_i64(a: i64, b: i64) -> i64 {
    if b == 0 {
        0
    } else if a == i64::MIN && b == -1 {
        i64::MIN
    } else {
        a / b
    }
}

pub(crate) fn rem_i64(a: i64, b: i64) -> i64 {
    if b == 0 || (a == i64::MIN && b == -1) {
        0
    } else {
        a % b
    }
}

pub(crate) fn mul_div_i64(a: i64, b: i64, c: i64, ceil: bool) -> i64 {
    if c == 0 {
        return 0;
    }
    let mut num = i128::from(a) * i128::from(b);
    let mut den = i128::from(c);
    if den < 0 {
        num = -num;
        den = -den;
    }
    let q = if ceil {
        -((-num).div_euclid(den))
    } else {
        num.div_euclid(den)
    };
    q.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

enum Flow<T> {
    Normal,
    Return(T),
}

type CFlow = Flow<CVal>;

pub(crate) fn enumerate_values(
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
pub(crate) const SEMANTIC_FUEL_OVERALL: usize = 500_000_000;

/// Split fuel tracker: `case` resets for every representative argument tuple,
/// `overall` is shared across the whole semantic verification pass.
pub(crate) struct Fuel {
    case: usize,
    overall: usize,
}

impl Fuel {
    pub(crate) fn new(overall: usize) -> Self {
        Self { case: 0, overall }
    }

    pub(crate) fn reset_case(&mut self) {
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

pub(crate) fn walk_param_cases(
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
/// covered by SMT rule proving or by conservative static trace proof. Every
/// non-stubbed `extern "c"` op is signature-checked and its bound C body is
/// validated even when it has no rules/traces; any parse/lex error in any
/// bound translation unit fails closed.
pub fn verify_proof_semantics(
    prog: &ResolvedProgram,
    stubbed_symbols: &BTreeSet<String>,
    extern_inputs: &[Vec<u8>],
) -> Result<(), String> {
    let sem = Semantics::new(prog, extern_inputs);
    let mut fuel = Fuel::new(SEMANTIC_FUEL_OVERALL);
    if let Some(err) = sem.c_errors.first() {
        return Err(format!("semantic re-verification failed: {err}"));
    }
    if let Some((name, err)) = sem.c_name_errors.iter().next() {
        return Err(format!(
            "semantic re-verification failed for `{name}`: {err}"
        ));
    }
    sem.validate_all_c_bodies()?;

    for unit in &prog.units {
        for op in &unit.ops {
            let mut force_validate = false;
            if let OpBody::ExternC { symbol } = &op.body
                && !stubbed_symbols.contains(symbol)
            {
                // P0-7: exact C ABI signature validation runs unconditionally
                // before any rule/trace-static skip.
                let expected_params: Vec<CType> = op
                    .params
                    .iter()
                    .map(|p| {
                        prog.resolve_type(unit, &p.ty)
                            .map_err(|e| e.message().to_string())
                            .and_then(|r| ctype_from_resolved(prog, &r))
                    })
                    .collect::<Result<_, String>>()?;
                let expected_ret = ctype_from_resolved(
                    prog,
                    &prog
                        .resolve_type(unit, &op.ret)
                        .map_err(|e| e.message().to_string())?,
                )?;
                let f = sem
                    .resolve_c_function(symbol, None)
                    .map_err(|e| format!("semantic re-verification failed: {e}"))?;
                sem.check_c_signature(symbol, &f, &expected_params, &expected_ret)?;
                force_validate = true;
            }
            let static_traces = all_traces_statically_proven(prog, unit, op);
            let smt_covers_rules = !op.rules.is_empty() && op_is_smt_eligible(prog, unit, op);
            let needs_trace_check = !op.traces.is_empty() && !static_traces;
            let needs_rule_check = !op.rules.is_empty() && !smt_covers_rules;
            if !needs_trace_check && !needs_rule_check && !force_validate {
                continue;
            }
            if (needs_trace_check || needs_rule_check) && op_exceeds_concrete_cap(prog, unit, op) {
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
                let out = interp.exec_op(unit, op, args)?;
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

pub(crate) struct Interp<'s, 'p> {
    sem: &'s Semantics<'p>,
    stubbed_symbols: &'s BTreeSet<String>,
    trace: Vec<i32>,
    trace_overflow: bool,
    pub(crate) record_traces: bool,
    fuel: &'s mut Fuel,
    depth: usize,
    pub(crate) steps: u64,
}

impl<'s, 'p> Interp<'s, 'p> {
    pub(crate) fn new(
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
            steps: 0,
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

    pub(crate) fn exec_op(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        args: &[Value],
    ) -> Result<Value, String> {
        if self.depth >= 128 {
            return Err("semantic evaluation recursion depth exceeded".into());
        }
        self.burn(1)?;
        let q = format!("{}.{}", unit.name, op.name);
        if self.record_traces {
            let trace_id = *self
                .sem
                .prog
                .trace_ids
                .get(&q)
                .ok_or_else(|| format!("internal: missing trace id for `{q}`"))?;
            self.record_trace(trace_id);
        }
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
                        .zip(args.iter().cloned())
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
                                    .and_then(|r| ctype_from_resolved(self.sem.prog, &r))
                            })
                            .collect::<Result<_, String>>()?;
                        let expected_ret = ctype_from_resolved(self.sem.prog, &ret_rty)?;
                        let cargs: Vec<CVal> = args
                            .iter()
                            .map(|v| value_to_loose_cval(self.sem.prog, v))
                            .collect::<Result<_, String>>()?;
                        let ret_cval = self.sem.call_c(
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
                        self.check_rules(unit, op, args, &out)?;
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
            self.steps = self.steps.saturating_add(1);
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
                if self.sem.prog.resolve_callee(unit, callee).is_none()
                    && crate::check::is_i64_mul_div_builtin(callee)
                {
                    let mut values = Vec::with_capacity(args.len());
                    for a in args {
                        values.push(self.eval_expr(unit, scopes, a)?);
                    }
                    if values.len() != 3 {
                        return Err(format!(
                            "cairn builtin `{callee}` expects 3 arguments, got {}",
                            values.len()
                        ));
                    }
                    let (a, b, c) = match (&values[0], &values[1], &values[2]) {
                        (Value::I64(a), Value::I64(b), Value::I64(c)) => (*a, *b, *c),
                        _ => return Err(format!("cairn builtin `{callee}` expects i64 arguments")),
                    };
                    self.steps = self.steps.saturating_add(4);
                    return Ok(Value::I64(mul_div_i64(
                        a,
                        b,
                        c,
                        callee == "i64_mul_div_ceil",
                    )));
                }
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
                self.exec_op(owner_unit, target, &values)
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

    pub(crate) fn check_rules(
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

    pub(crate) fn check_traces(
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum CType {
    Bool,
    I32,
    I64,
    Struct {
        unit: String,
        name: String,
        fields: Vec<(String, CType)>,
    },
}

#[derive(Debug, Clone)]
enum CVal {
    Int(i64, CType),
    Bool(bool),
    Struct {
        unit: String,
        name: String,
        fields: BTreeMap<String, CVal>,
    },
}

fn wrap_c_i32(v: i64) -> i64 {
    i64::from(v as i32)
}

fn convert_cval(val: &CVal, target: &CType) -> Result<CVal, String> {
    match target {
        CType::Bool => Ok(CVal::Bool(match val {
            CVal::Bool(b) => *b,
            CVal::Int(v, _) => *v != 0,
            CVal::Struct { .. } => return Err("cannot convert struct to bool".into()),
        })),
        CType::I32 => Ok(CVal::Int(
            match val {
                CVal::Bool(b) => i64::from(*b),
                CVal::Int(v, _) => wrap_c_i32(*v),
                CVal::Struct { .. } => return Err("cannot convert struct to int32_t".into()),
            },
            CType::I32,
        )),
        CType::I64 => Ok(CVal::Int(
            match val {
                CVal::Bool(b) => i64::from(*b),
                CVal::Int(v, _) => *v,
                CVal::Struct { .. } => return Err("cannot convert struct to int64_t".into()),
            },
            CType::I64,
        )),
        CType::Struct { unit, name, .. } => {
            let CVal::Struct {
                unit: su,
                name: sn,
                fields,
            } = val
            else {
                return Err(format!("cannot convert non-struct to {unit}.{name}"));
            };
            if su != unit || sn != name {
                return Err(format!(
                    "cannot convert struct `{su}.{sn}` to `{unit}.{name}`"
                ));
            }
            Ok(CVal::Struct {
                unit: unit.clone(),
                name: name.clone(),
                fields: fields.clone(),
            })
        }
    }
}

fn ctype_from_resolved(prog: &ResolvedProgram, ty: &ResolvedType) -> Result<CType, String> {
    match ty {
        ResolvedType::Bool => Ok(CType::Bool),
        ResolvedType::I32 | ResolvedType::Enum { .. } => Ok(CType::I32),
        ResolvedType::I64 => Ok(CType::I64),
        ResolvedType::Struct { unit, name } => {
            let decls = prog
                .structs
                .get(&(unit.clone(), name.clone()))
                .ok_or("unknown struct")?;
            let owner = prog
                .units
                .iter()
                .find(|u| &u.name == unit)
                .ok_or("missing owner unit")?;
            let mut fields = Vec::with_capacity(decls.len());
            for fd in decls {
                let rty = prog
                    .resolve_type(owner, &fd.ty)
                    .map_err(|e| e.message().to_string())?;
                fields.push((c_ident(&fd.name), ctype_from_resolved(prog, &rty)?));
            }
            Ok(CType::Struct {
                unit: unit.clone(),
                name: name.clone(),
                fields,
            })
        }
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
            Ok(CVal::Struct {
                unit: unit.clone(),
                name: name.clone(),
                fields: out,
            })
        }
    }
}

fn cval_to_value(prog: &ResolvedProgram, val: &CVal, ty: &ResolvedType) -> Result<Value, String> {
    match ty {
        ResolvedType::Bool => match val {
            CVal::Bool(b) => Ok(Value::Bool(*b)),
            CVal::Int(v, _) => Ok(Value::Bool(*v != 0)),
            CVal::Struct { .. } => Err("expected bool from C, got struct".into()),
        },
        ResolvedType::I32 => match val {
            CVal::Int(v, _) => Ok(Value::I32(*v as i32)),
            CVal::Bool(b) => Ok(Value::I32(i32::from(*b))),
            CVal::Struct { .. } => Err("expected i32 from C, got struct".into()),
        },
        ResolvedType::I64 => match val {
            CVal::Int(v, _) => Ok(Value::I64(*v)),
            CVal::Bool(b) => Ok(Value::I64(i64::from(*b))),
            CVal::Struct { .. } => Err("expected i64 from C, got struct".into()),
        },
        ResolvedType::Enum { unit, name } => match val {
            CVal::Int(v, _) => {
                let n = prog
                    .enums
                    .get(&(unit.clone(), name.clone()))
                    .ok_or("unknown enum")?
                    .len();
                if *v < 0 || (*v as usize) >= n {
                    return Err(format!(
                        "C returned out-of-range discriminant {v} for enum `{unit}.{name}`"
                    ));
                }
                Ok(Value::Enum {
                    unit: unit.clone(),
                    name: name.clone(),
                    disc: *v as i32,
                })
            }
            _ => Err("expected enum discriminant int from C".into()),
        },
        ResolvedType::Struct {
            unit: su,
            name: sname,
        } => {
            let CVal::Struct {
                unit: vu,
                name: vn,
                fields,
            } = val
            else {
                return Err(format!("expected struct `{su}.{sname}` from C"));
            };
            if vu != su || vn != sname {
                return Err(format!(
                    "C returned struct `{vu}.{vn}` where `{su}.{sname}` was expected"
                ));
            }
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
    idx: usize,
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

fn validate_c_source_preprocessor(text: &str) -> Result<(), String> {
    let b = text.as_bytes();
    if b.windows(3).any(|w| {
        w[0] == b'?'
            && w[1] == b'?'
            && matches!(
                w[2],
                b'=' | b'/' | b'\'' | b'(' | b')' | b'!' | b'<' | b'>' | b'-'
            )
    }) {
        return Err("C trigraph sequence is not supported".to_string());
    }
    validate_c_source_preprocessor_base(text)
}

fn lex_c(text: &str) -> Result<Vec<CTok>, String> {
    validate_c_source_preprocessor(text)?;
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
            if bytes.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += 1;
            }
            line += 1;
            line_start = true;
            continue;
        }
        if b.is_ascii_whitespace() || b == 0x0b {
            i += 1;
            continue;
        }
        if b == b'\\' {
            return Err(format!(
                "line {line}: backslash line continuation / character is not supported in C source"
            ));
        }
        if line_start && b == b'#' {
            let mut k = i + 1;
            while k < bytes.len() && !matches!(bytes[k], b'\n' | b'\r') {
                if bytes[k] == b'\\' {
                    return ce("bad C preprocessor directive");
                }
                k += 1;
            }
            i = k;
            continue;
        }
        line_start = false;
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && !matches!(bytes[i], b'\n' | b'\r') {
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
                if matches!(bytes[i], b'\n' | b'\r') {
                    line += 1;
                    if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                        i += 1;
                    }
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
                if matches!(bytes[i], b'\n' | b'\r') {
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
                idx: out.len(),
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
                idx: out.len(),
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
            let suffix_l = match suffix {
                "" => false,
                "l" | "L" | "ll" | "LL" => true,
                _ if suffix.bytes().any(|b| matches!(b, b'u' | b'U')) => {
                    return Err(format!(
                        "line {line}: unsigned C integer suffix `{suffix}` is not supported"
                    ));
                }
                _ => {
                    return Err(format!("line {line}: invalid C integer suffix `{suffix}`"));
                }
            };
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
                idx: out.len(),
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
                idx: out.len(),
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
                idx: out.len(),
            });
            i += op.len();
            continue;
        }
        if b"+-*/%(){}[]<>=!&|^~?:;,. ".contains(&b) {
            out.push(CTok {
                kind: CTokKind::Punct((b as char).to_string()),
                line,
                idx: out.len(),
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

type R<T> = Result<T, String>;
type Fields = Vec<(String, CType)>;
type Ids = BTreeSet<String>;
type OptU = Option<usize>;
type SigOpt<'a> = Option<(&'a [CType], &'a CType)>;

#[derive(Clone, PartialEq, Eq)]
struct CProto {
    ret: CType,
    params: Vec<CType>,
}

#[derive(Default)]
struct CTypes {
    typedefs: BTreeMap<String, CType>,
    unions: BTreeSet<String>,
    tags: BTreeMap<String, CType>,
    enum_tags: BTreeSet<String>,
    enum_consts: BTreeMap<String, i64>,
    protos: BTreeMap<String, Vec<(usize, CProto, usize)>>,
}

enum Spec {
    Scalar(CType),
    Struct(CType),
    Union,
    Enum(Vec<i64>),
}

struct CFunction {
    name: String,
    ret_type: CType,
    params: Vec<(String, CType)>,
    body: Vec<CTok>,
    line: usize,
    is_static: bool,
    tu_id: usize,
}

struct CT {
    unit: String,
    name: String,
    st: Option<CType>,
    en: usize,
}

type CTbl = BTreeMap<String, CT>;

fn ce<T>(msg: &str) -> R<T> {
    Err(msg.to_string())
}

macro_rules! chk {
    ($c:expr, $m:expr) => {
        if !$c {
            return Err($m.to_string());
        }
    };
}

fn word_in(s: &str, list: &str) -> bool {
    list.split_ascii_whitespace().any(|x| x == s)
}

fn collect_ids(toks: &[CTok], out: &mut BTreeSet<String>) {
    for t in toks {
        if let Some(id) = t.ident() {
            out.insert(id.to_string());
        }
    }
}

const QUALS: &str = "static inline const volatile register extern restrict";
const BUILTINS: &str = "bool _Bool int signed unsigned short long char float double void int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t int8 int16 int32 int64 size_t ssize_t ptrdiff_t intptr_t uintptr_t wchar_t";

fn build_cairn_types(prog: &ResolvedProgram, c_names: &crate::check::CSymbolTable) -> R<CTbl> {
    let mut m = BTreeMap::new();
    for u in &prog.units {
        for td in &u.types {
            let (mut st, mut en) = (None, 0);
            match &td.kind {
                TypeKind::Enum { variants } => en = variants.len(),
                TypeKind::Struct { fields } => {
                    let mut fs = Vec::with_capacity(fields.len());
                    for fd in fields {
                        let rty = prog
                            .resolve_type(u, &fd.ty)
                            .map_err(|e| e.message().to_string())?;
                        fs.push((c_ident(&fd.name), ctype_from_resolved(prog, &rty)?));
                    }
                    st = Some(CType::Struct {
                        unit: u.name.clone(),
                        name: td.name.clone(),
                        fields: fs,
                    });
                }
            }
            let base = c_names.type_name(&u.name, &td.name);
            m.insert(
                base,
                CT {
                    unit: u.name.clone(),
                    name: td.name.clone(),
                    st,
                    en,
                },
            );
        }
    }
    Ok(m)
}

fn resolve_words(tu: &CTypes, cairn: &CTbl, w: &[String]) -> R<CType> {
    let j = w.join(" ");
    match j.as_str() {
        "bool" | "_Bool" => return Ok(CType::Bool),
        "int" | "signed" | "signed int" | "int32" | "int32_t" => return Ok(CType::I32),
        "int64"
        | "int64_t"
        | "long"
        | "long int"
        | "long long"
        | "long long int"
        | "signed long"
        | "signed long long"
        | "signed long int"
        | "signed long long int" => return Ok(CType::I64),
        _ => {}
    }
    if w.len() != 1 {
        return Err(format!("unsupported C type `{j}`"));
    }
    let k = &w[0];
    if let Some(t) = tu.typedefs.get(k) {
        return Ok(t.clone());
    }
    if tu.unions.contains(k) {
        return Err(format!("C union type `{k}` is not supported"));
    }
    if let Some(i) = cairn.get(k) {
        return Ok(i.st.clone().unwrap_or(CType::I32));
    }
    Err(format!("unsupported C type `{j}`"))
}

fn is_type_word(id: &str, tu: &CTypes, cairn: &CTbl) -> bool {
    word_in(id, BUILTINS)
        || tu.typedefs.contains_key(id)
        || tu.unions.contains(id)
        || cairn.contains_key(id)
}

fn consume_type(cairn: &CTbl, tu: &CTypes, toks: &[CTok], mut p: usize) -> R<(CType, usize)> {
    while toks
        .get(p)
        .and_then(CTok::ident)
        .is_some_and(|i| word_in(i, QUALS))
    {
        p += 1;
    }
    let Some(first) = toks.get(p).and_then(CTok::ident) else {
        return ce("missing C type");
    };
    if matches!(first, "struct" | "union" | "enum") {
        let Some(tag) = toks.get(p + 1).and_then(CTok::ident) else {
            return ce("anonymous C aggregate type");
        };
        if toks.get(p + 2).is_some_and(|t| t.is_punct("{")) {
            return ce("inline C aggregate definition");
        }
        p += 2;
        if first == "struct" {
            if let Some(t) = tu.tags.get(tag) {
                return Ok((t.clone(), p));
            }
            return match cairn.get(tag) {
                Some(i) if i.st.is_some() => Ok((i.st.clone().unwrap_or(CType::I32), p)),
                Some(_) => ce("C struct conflicts with Cairn enum"),
                None => ce("unknown C struct type"),
            };
        }
        if first == "union" {
            return if cairn.contains_key(tag) {
                ce("C union cannot satisfy Cairn type")
            } else {
                ce("C union type is not supported")
            };
        }
        return match cairn.get(tag) {
            Some(i) if i.st.is_none() => Ok((CType::I32, p)),
            Some(_) => ce("C enum conflicts with Cairn struct"),
            None if tu.enum_tags.contains(tag) => Ok((CType::I32, p)),
            None => ce("unknown C enum type"),
        };
    }
    let mut ws: Vec<String> = Vec::new();
    while let Some(id) = toks.get(p).and_then(CTok::ident) {
        if word_in(id, QUALS) {
            p += 1;
            continue;
        }
        if !is_type_word(id, tu, cairn) {
            break;
        }
        let cont = ws.len() == 1
            && matches!(ws[0].as_str(), "long" | "signed" | "unsigned" | "short")
            && matches!(id, "int" | "long" | "short" | "char");
        if !ws.is_empty() && !cont {
            break;
        }
        ws.push(id.to_string());
        p += 1;
        if ws.len() == 2
            && matches!(ws[0].as_str(), "signed" | "long")
            && matches!(id, "int" | "long")
            && toks
                .get(p)
                .and_then(CTok::ident)
                .is_some_and(|n| n == "int" || n == "long")
        {
            continue;
        }
        if resolve_words(tu, cairn, &ws).is_ok() {
            break;
        }
    }
    chk!(!(ws.is_empty()), "missing C type");
    resolve_words(tu, cairn, &ws).map(|t| (t, p))
}

fn type_slice(cairn: &CTbl, tu: &CTypes, toks: &[CTok]) -> R<CType> {
    chk!(!(toks.is_empty()), "missing C type");
    let (t, n) = consume_type(cairn, tu, toks, 0)?;
    if n != toks.len() {
        let tok = &toks[n];
        return if tok.is_punct("*") {
            ce("C pointer types are not supported")
        } else {
            ce("unsupported C type syntax")
        };
    }
    Ok(t)
}

fn enum_value(toks: &[CTok], cs: &BTreeMap<String, i64>) -> R<i64> {
    let mut i = 0usize;
    let neg = toks.get(i).is_some_and(|t| t.is_punct("-"));
    if toks
        .get(i)
        .is_some_and(|t| t.is_punct("+") || t.is_punct("-"))
    {
        i += 1;
    }
    let v = match toks.get(i).map(|t| &t.kind) {
        Some(CTokKind::Num(x, _)) => *x,
        Some(CTokKind::Ident(n)) => *cs.get(n).ok_or("C enum unknown constant")?,
        _ => return Err("unsupported C enum expression".into()),
    };
    let v = if neg {
        v.checked_neg().ok_or("C enum overflow")?
    } else {
        v
    };
    if i + 1 != toks.len() {
        return Err("unsupported C enum expression".into());
    }
    Ok(v)
}

fn parse_fields(c: &CTbl, tu: &CTypes, k: &[CTok], open: usize) -> R<(Fields, usize)> {
    let mut fs = Vec::new();
    let mut st = open + 1;
    let mut j = open + 1;
    loop {
        let Some(t) = k.get(j) else {
            return ce("unterminated C struct");
        };
        if t.is_punct("{") {
            return ce("nested C struct");
        }
        if t.is_punct("}") {
            chk!(st >= j, "missing `;` in C struct");
            break;
        }
        if !t.is_punct(";") {
            j += 1;
            continue;
        }
        let seg = &k[st..j];
        chk!(
            !(seg.is_empty() || seg.iter().any(|t| t.ident().is_none() && !t.is_punct(","))),
            "bad C struct field"
        );
        let (fty, mut n) = consume_type(c, tu, seg, 0)?;
        while n < seg.len() {
            let Some(name) = seg[n].ident() else {
                return ce("bad C struct field");
            };
            chk!(
                !(fs.iter().any(|(x, _): &(String, CType)| x == name)),
                "duplicate C struct field"
            );
            fs.push((name.to_string(), fty.clone()));
            n += 1;
            if n < seg.len() {
                chk!(seg[n].is_punct(","), "bad C struct field");
                n += 1;
            }
        }
        st = j + 1;
        j += 1;
    }
    chk!(!(fs.is_empty()), "empty C struct");
    Ok((fs, j + 1))
}

fn parse_enum_body(tu: &mut CTypes, k: &[CTok], open: usize) -> R<(Vec<i64>, usize)> {
    let Some(off) = k[open + 1..].iter().position(|t| t.is_punct("}")) else {
        return ce("unterminated C enum");
    };
    let close = open + 1 + off;
    let body = &k[open + 1..close];
    if body.iter().any(|t| t.is_punct("{") || t.is_punct("[")) {
        return ce("nested C enum");
    }
    let segs: Vec<&[CTok]> = body.split(|t| t.is_punct(",")).collect();
    let mut vals = Vec::new();
    let mut next = 0i64;
    for (i, seg) in segs.iter().enumerate() {
        if seg.is_empty() {
            if i + 1 == segs.len() {
                continue;
            }
            return ce("empty C enumerator");
        }
        let Some(name) = seg[0].ident() else {
            return ce("bad C enumerator");
        };
        chk!(
            !(tu.enum_consts.contains_key(name)),
            "duplicate C enumerator"
        );
        let val = if seg.len() == 1 {
            next
        } else if seg.get(1).is_some_and(|t| t.is_punct("=")) {
            enum_value(&seg[2..], &tu.enum_consts)?
        } else {
            return ce("C enumerator missing `=`");
        };
        chk!(
            !(val < i64::from(i32::MIN) || val > i64::from(i32::MAX)),
            "C enum out of range"
        );
        tu.enum_consts.insert(name.to_string(), val);
        vals.push(val);
        next = val.checked_add(1).ok_or("C enum overflow")?;
    }
    Ok((vals, close + 1))
}

fn check_named(cairn: &CTbl, name: &str, spec: &Spec) -> R<Option<CType>> {
    let Some(info) = cairn.get(name) else {
        return Ok(None);
    };
    let ok = match spec {
        Spec::Struct(c) | Spec::Scalar(c @ CType::Struct { .. }) if info.st.is_some() => {
            let CType::Struct {
                unit,
                name: n,
                fields,
                ..
            } = c
            else {
                unreachable!()
            };
            let CType::Struct { fields: wf, .. } = info.st.as_ref().unwrap() else {
                unreachable!()
            };
            fields == wf && (unit.is_empty() || (unit == &info.unit && n == &info.name))
        }
        Spec::Enum(v) if info.st.is_none() => {
            v.len() == info.en && v.iter().enumerate().all(|(i, x)| *x == i as i64)
        }
        Spec::Scalar(CType::I32) if info.st.is_none() => true,
        _ => false,
    };
    if ok {
        Ok(Some(info.st.clone().unwrap_or(CType::I32)))
    } else {
        Err(format!(
            "C definition incompatible with Cairn `{}.{}`",
            info.unit, info.name
        ))
    }
}

fn parse_agg(c: &CTbl, tu: &mut CTypes, k: &[CTok], start: usize) -> R<(Spec, usize)> {
    let Some(kw) = k[start].ident() else {
        return ce("C aggregate");
    };
    let mut p = start + 1;
    let tag = k.get(p).and_then(CTok::ident).and_then(|i| {
        if matches!(i, "struct" | "union" | "enum" | "const" | "volatile") {
            None
        } else {
            p += 1;
            Some(i.to_string())
        }
    });
    if kw == "enum" {
        if k.get(p).is_some_and(|t| t.is_punct("{")) {
            let (vs, nx) = parse_enum_body(tu, k, p)?;
            let sp = Spec::Enum(vs);
            if let Some(t) = &tag {
                chk!(
                    !(check_named(c, t, &sp)?.is_none() && t.starts_with("cairn_")),
                    "reserved C enum tag"
                );
                tu.enum_tags.insert(t.clone());
            }
            return Ok((sp, nx));
        }
        let Some(t) = tag else {
            return ce("malformed C enum");
        };
        return match c.get(&t) {
            Some(i) if i.st.is_some() => ce("C enum conflicts with Cairn struct"),
            Some(_) => Ok((Spec::Enum(vec![]), p)),
            None if tu.enum_tags.contains(&t) => Ok((Spec::Enum(vec![]), p)),
            None => ce("unknown C enum type"),
        };
    }
    if k.get(p).is_some_and(|t| t.is_punct("{")) {
        let (fs, nx) = parse_fields(c, tu, k, p)?;
        if kw == "struct" {
            let raw = CType::Struct {
                unit: String::new(),
                name: tag.clone().unwrap_or_default(),
                fields: fs,
            };
            if let Some(t) = &tag {
                if let Some(cn) = check_named(c, t, &Spec::Struct(raw.clone()))? {
                    tu.tags.insert(t.clone(), cn.clone());
                    return Ok((Spec::Struct(cn), nx));
                }
                chk!(!(t.starts_with("cairn_")), "reserved C struct tag");
                tu.tags.insert(t.clone(), raw.clone());
            }
            return Ok((Spec::Struct(raw), nx));
        }
        if let Some(t) = &tag {
            chk!(
                !(c.contains_key(t) || t.starts_with("cairn_")),
                "C union conflict"
            );
            tu.unions.insert(t.clone());
        }
        return Ok((Spec::Union, nx));
    }
    let Some(t) = tag else {
        return ce("expected C aggregate tag");
    };
    if kw == "struct" {
        if let Some(x) = tu.tags.get(&t) {
            return Ok((Spec::Struct(x.clone()), p));
        }
        return match c.get(&t) {
            Some(i) if i.st.is_some() => Ok((Spec::Struct(i.st.clone().unwrap_or(CType::I32)), p)),
            Some(_) => ce("C struct conflicts with Cairn enum"),
            None if t.starts_with("cairn_") => ce("reserved C struct tag"),
            None => ce("unknown C struct type"),
        };
    }
    chk!(!(c.contains_key(&t)), "C union conflict");
    ce("C union type is not supported")
}

fn insert_td(tu: &mut CTypes, name: &str, ct: CType) -> R<()> {
    if let Some(prev) = tu.typedefs.get(name) {
        chk!(!(prev != &ct), "incompatible C typedef");
        return Ok(());
    }
    chk!(!(tu.unions.contains(name)), "incompatible C typedef");
    tu.typedefs.insert(name.to_string(), ct);
    Ok(())
}

fn parse_typedef(c: &CTbl, k: &[CTok], p: usize, tu: &mut CTypes, decl: &mut Ids) -> R<usize> {
    let mut pos = p + 1;
    let spec = if matches!(
        k.get(pos).and_then(CTok::ident),
        Some("struct" | "union" | "enum")
    ) {
        let (s, n) = parse_agg(c, tu, k, pos)?;
        pos = n;
        s
    } else {
        let (t, n) = consume_type(c, tu, k, pos)?;
        pos = n;
        Spec::Scalar(t)
    };
    let Some(tok) = k.get(pos) else {
        return ce("unterminated C typedef");
    };
    let Some(name) = tok.ident() else {
        return ce("bad C typedef");
    };
    pos += 1;
    let bad = k
        .get(pos)
        .is_some_and(|t| t.is_punct("*") || t.is_punct("[") || t.is_punct("("));
    chk!(!bad, "bad C typedef declarator");
    chk!(
        k.get(pos).is_some_and(|t| t.is_punct(";")),
        "bad C typedef syntax"
    );
    pos += 1;
    collect_ids(&k[p..pos], decl);
    let nl = tok.line;
    if word_in(name, BUILTINS) {
        return Err(format!(
            "line {nl}: C typedef `{name}` must not rebind a builtin type spelling"
        ));
    }
    if let Some(t) = check_named(c, name, &spec)? {
        insert_td(tu, name, t)?;
        return Ok(pos);
    }
    chk!(!(name.starts_with("cairn_")), "reserved C typedef prefix");
    match &spec {
        Spec::Scalar(t) => insert_td(tu, name, t.clone())?,
        Spec::Struct(t) => {
            let ct = match t {
                CType::Struct { unit, .. } if !unit.is_empty() => t.clone(),
                CType::Struct { fields, .. } => CType::Struct {
                    unit: String::new(),
                    name: name.to_string(),
                    fields: fields.clone(),
                },
                _ => unreachable!(),
            };
            insert_td(tu, name, ct)?;
        }
        Spec::Union => {
            chk!(
                !tu.typedefs.contains_key(name) && tu.unions.insert(name.to_string()),
                "incompatible C typedef"
            );
        }
        Spec::Enum(_) => insert_td(tu, name, CType::I32)?,
    }
    Ok(pos)
}

fn parse_params(cairn: &CTbl, tu: &CTypes, toks: &[CTok]) -> R<Vec<(Option<String>, CType)>> {
    chk!(
        !(toks.is_empty()),
        "old-style C declaration `()` is not supported (use `(void)`)"
    );
    if toks.len() == 1 && toks[0].is_ident("void") {
        return Ok(Vec::new());
    }
    chk!(
        !(toks.iter().any(|t| t.is_punct("(") || t.is_punct(")"))),
        "C function pointer parameters are not supported"
    );
    let mut out = Vec::new();
    for seg in toks.split(|t| t.is_punct(",")) {
        chk!(!(seg.is_empty()), "empty C parameter");
        let (cty, n) = consume_type(cairn, tu, seg, 0)?;
        let name = if n == seg.len() {
            None
        } else if n + 1 == seg.len() {
            Some(seg[n].ident().ok_or("bad C parameter")?.to_string())
        } else {
            return ce("unsupported C parameter syntax");
        };
        out.push((name, cty));
    }
    Ok(out)
}

struct CAttrs {
    name: String,
    idx: usize,
    ret: CType,
    params: Vec<(Option<String>, CType)>,
    is_static: bool,
    line: usize,
}

fn parse_header(c: &CTbl, tu: &CTypes, h: &[CTok]) -> R<CAttrs> {
    chk!(
        h.last().is_some_and(|t| t.is_punct(")")),
        "malformed C function"
    );
    let Some(open) = h[..h.len() - 1].iter().rposition(|t| t.is_punct("(")) else {
        return ce("malformed C function");
    };
    chk!(open != 0, "missing C function name");
    let tok = &h[open - 1];
    let Some(name) = tok.ident() else {
        return ce("bad C function name");
    };
    chk!(open >= 2, "missing C return type");
    let rts = &h[..open - 1];
    let is_static = rts.iter().any(|t| t.is_ident("static"));
    let (ret, n) = consume_type(c, tu, rts, 0)?;
    chk!(n == rts.len(), "bad C return type");
    let params = parse_params(c, tu, &h[open + 1..h.len() - 1])?;
    Ok(CAttrs {
        name: name.to_string(),
        idx: tok.idx,
        ret,
        params,
        is_static,
        line: tok.line,
    })
}

fn add_proto(tu: &mut CTypes, name: &str, idx: usize, sig: CProto, line: usize) -> R<()> {
    if let Some(es) = tu.protos.get(name)
        && let Some((_, prev, pl)) = es.last()
        && *prev != sig
    {
        return Err(format!(
            "line {line}: incompatible C redeclaration of `{name}` (line {pl})"
        ));
    }
    tu.protos
        .entry(name.to_string())
        .or_default()
        .push((idx, sig, line));
    Ok(())
}

struct TuParse {
    funcs: Vec<CFunction>,
    declared: BTreeSet<String>,
    types: CTypes,
}

fn parse_tu(c: &CTbl, text: &str, tu_id: usize) -> R<TuParse> {
    let k = lex_c(text)?;
    let mut tu = CTypes::default();
    let mut funcs = Vec::new();
    let mut declared = BTreeSet::new();
    let mut p = 0usize;
    while p < k.len() {
        if k[p].is_punct(";") {
            p += 1;
            continue;
        }
        if k[p].is_ident("typedef") {
            p = parse_typedef(c, &k, p, &mut tu, &mut declared)?;
            continue;
        }
        if matches!(k[p].ident(), Some("struct" | "union" | "enum")) {
            let kw = k[p].ident().unwrap();
            let mut look = p + 1;
            let tag = k.get(look).and_then(CTok::ident).map(|id| {
                look += 1;
                id.to_string()
            });
            if let Some(t) = tag.as_deref()
                && k.get(look).is_some_and(|tok| tok.is_punct(";"))
            {
                let kind = c
                    .get(t)
                    .map(|i| if i.st.is_some() { "struct" } else { "enum" });
                chk!(
                    !(kind.is_some() && kind != Some(kw)),
                    "conflicting C aggregate kind"
                );
                if kind.is_none() {
                    chk!(!(t.starts_with("cairn_")), "reserved C aggregate prefix");
                    match kw {
                        "union" => {
                            tu.unions.insert(t.to_string());
                        }
                        "enum" => {
                            tu.enum_tags.insert(t.to_string());
                        }
                        _ => {}
                    }
                }
                declared.insert(t.to_string());
                p = look + 1;
                continue;
            }
            if k.get(look).is_some_and(|t| t.is_punct("{")) {
                let (_, nx) = parse_agg(c, &mut tu, &k, p)?;
                chk!(
                    k.get(nx).is_some_and(|t| t.is_punct(";")),
                    "unsupported C top-level declaration (global)"
                );
                collect_ids(&k[p..=nx], &mut declared);
                p = nx + 1;
                continue;
            }
        }
        let Some(at) = k[p..]
            .iter()
            .position(|t| t.is_punct(";") || t.is_punct("{"))
            .map(|x| x + p)
        else {
            return Err("unterminated C top-level declaration".into());
        };
        let is_fn = k[at].is_punct("{");
        let h = &k[p..at];
        if h.is_empty() {
            p = at + 1;
            continue;
        }
        if !is_fn {
            chk!(h.iter().any(|t| t.is_punct("(")), "unsupported C global");
        }
        let pr = parse_header(c, &tu, h)?;
        collect_ids(h, &mut declared);
        if !is_fn {
            let sig = CProto {
                ret: pr.ret,
                params: pr.params.iter().map(|(_, t)| t.clone()).collect(),
            };
            add_proto(&mut tu, &pr.name, pr.idx, sig, pr.line)?;
            p = at + 1;
            continue;
        }
        let mut params = Vec::with_capacity(pr.params.len());
        for (n, t) in &pr.params {
            let Some(name) = n else {
                return ce("C parameter missing a name");
            };
            params.push((name.clone(), t.clone()));
        }
        let mut bd = 1i32;
        let mut n = at + 1;
        while n < k.len() && bd > 0 {
            if k[n].is_punct("{") {
                bd += 1;
            } else if k[n].is_punct("}") {
                bd -= 1;
            }
            n += 1;
        }
        chk!(bd == 0, "unterminated C function");
        let sig = CProto {
            ret: pr.ret.clone(),
            params: params.iter().map(|(_, t)| t.clone()).collect(),
        };
        add_proto(&mut tu, &pr.name, pr.idx, sig, pr.line)?;
        declared.insert(pr.name.clone());
        funcs.push(CFunction {
            name: pr.name,
            ret_type: pr.ret,
            params,
            body: k[at + 1..n - 1].to_vec(),
            line: k[at].line,
            is_static: pr.is_static,
            tu_id,
        });
        p = n;
    }
    Ok(TuParse {
        funcs,
        declared,
        types: tu,
    })
}

pub(crate) struct Semantics<'a> {
    prog: &'a ResolvedProgram,
    cairn_types: CTbl,
    cfuncs: BTreeMap<String, Rc<CFunction>>,
    tu_statics: Vec<BTreeMap<String, Rc<CFunction>>>,
    tu_types: Vec<CTypes>,
    c_name_errors: BTreeMap<String, String>,
    c_declared_names: BTreeSet<String>,
    macros: BTreeMap<String, i64>,
    c_errors: Vec<String>,
}

impl<'a> Semantics<'a> {
    pub(crate) fn new(prog: &'a ResolvedProgram, inputs: &[Vec<u8>]) -> Self {
        let c_names = prog.c_symbol_table();
        let mut macros = BTreeMap::new();
        for u in &prog.units {
            for td in &u.types {
                if let TypeKind::Enum { variants } = &td.kind {
                    for (i, v) in variants.iter().enumerate() {
                        macros.insert(c_names.enum_macro(&u.name, &td.name, v), i as i64);
                    }
                }
            }
        }
        let (ct, initial) = match build_cairn_types(prog, &c_names) {
            Ok(t) => (t, Vec::new()),
            Err(e) => (CTbl::new(), vec![e]),
        };
        let mut sem = Self {
            prog,
            cairn_types: ct,
            cfuncs: BTreeMap::new(),
            tu_statics: Vec::new(),
            tu_types: Vec::new(),
            c_name_errors: BTreeMap::new(),
            c_declared_names: BTreeSet::new(),
            macros,
            c_errors: initial,
        };
        for bytes in inputs {
            let Ok(text) = std::str::from_utf8(bytes) else {
                continue;
            };
            let id = sem.tu_statics.len();
            sem.tu_statics.push(BTreeMap::new());
            sem.tu_types.push(CTypes::default());
            let parsed = match parse_tu(&sem.cairn_types, text, id) {
                Ok(p) => p,
                Err(e) => {
                    sem.c_errors.push(e);
                    continue;
                }
            };
            sem.c_declared_names.extend(parsed.declared);
            sem.tu_types[id] = parsed.types;
            for f in parsed.funcs {
                let f = Rc::new(f);
                let dup = if f.is_static {
                    sem.tu_statics[id].contains_key(&f.name)
                } else {
                    sem.cfuncs.contains_key(&f.name) || sem.c_name_errors.contains_key(&f.name)
                };
                if dup {
                    let msg = format!("duplicate C definition of `{}`", f.name);
                    sem.c_errors.push(msg.clone());
                    sem.c_name_errors.insert(f.name.clone(), msg);
                } else if f.is_static {
                    sem.tu_statics[id].insert(f.name.clone(), f);
                } else {
                    sem.cfuncs.insert(f.name.clone(), f);
                }
            }
        }
        for i in 0..sem.tu_types.len() {
            for (name, es) in sem.tu_types[i].protos.clone() {
                let Some(f) = sem.tu_statics[i]
                    .get(&name)
                    .cloned()
                    .or_else(|| sem.cfuncs.get(&name).cloned())
                else {
                    continue;
                };
                let fp: Vec<CType> = f.params.iter().map(|(_, t)| t.clone()).collect();
                if es
                    .iter()
                    .any(|(_, sig, _)| sig.ret != f.ret_type || sig.params != fp)
                {
                    sem.c_errors
                        .push(format!("incompatible C prototype/definition for `{name}`"));
                }
            }
        }
        sem
    }

    fn resolve_c_function(&self, name: &str, caller_tu: Option<usize>) -> R<Rc<CFunction>> {
        if let Some(e) = self.c_name_errors.get(name) {
            return Err(format!("semantic re-verification `{name}`: {e}"));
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
            return Err(format!("semantic re-verification `{name}`: static"));
        }
        if !self.c_errors.is_empty() {
            return Err(format!(
                "semantic re-verification `{name}`: {}",
                self.c_errors[0]
            ));
        }
        Err(format!(
            "semantic re-verification cannot find C definition of `{name}`"
        ))
    }

    fn check_c_signature(&self, name: &str, f: &CFunction, ep: &[CType], er: &CType) -> R<()> {
        if f.params.len() != ep.len() {
            return Err(format!(
                "signature mismatch `{name}`: parameter count {} != {}",
                ep.len(),
                f.params.len()
            ));
        }
        for (i, ((_, pt), e)) in f.params.iter().zip(ep).enumerate() {
            if pt != e {
                return Err(format!(
                    "signature mismatch `{name}`: parameter #{} {pt:?} != {e:?}",
                    i + 1
                ));
            }
        }
        if &f.ret_type != er {
            return Err(format!(
                "signature mismatch `{name}`: return {:?} != {er:?}",
                f.ret_type
            ));
        }
        Ok(())
    }

    fn resolve_c_call(&self, n: &str, tid: usize, idx: usize) -> R<(CProto, Rc<CFunction>)> {
        let entry = self
            .tu_types
            .get(tid)
            .and_then(|tu| tu.protos.get(n))
            .and_then(|es| es.iter().filter(|e| e.0 <= idx).max_by_key(|e| e.0))
            .ok_or_else(|| format!("C call to `{n}` has no visible prototype"))?;
        let f = self.resolve_c_function(n, Some(tid))?;
        let fp: Vec<CType> = f.params.iter().map(|(_, t)| t.clone()).collect();
        if entry.1.ret != f.ret_type || entry.1.params != fp {
            return Err(format!("incompatible C call-site prototype for `{n}`"));
        }
        Ok((entry.1.clone(), f))
    }

    fn validate_all_c_bodies(&self) -> R<()> {
        for f in self
            .cfuncs
            .values()
            .chain(self.tu_statics.iter().flat_map(|m| m.values()))
        {
            self.validate_c_body(f)?;
        }
        Ok(())
    }

    fn validate_c_body(&self, f: &CFunction) -> R<()> {
        const BAD: &str = "goto for switch do break continue sizeof _Alignof typeof typeof_unqual float double unsigned short char typedef auto asm __asm __asm__ _Complex _Generic _Static_assert static_assert _Atomic _Thread_local thread_local _Alignas alignas static extern";
        for (k, t) in f.body.iter().enumerate() {
            if let Some(id) = t.ident() {
                if word_in(id, BAD) {
                    return Err(format!(
                        "line {}: semantic re-verification cannot cover C construct",
                        t.line
                    ));
                }
                if !matches!(id, "if" | "while" | "return")
                    && f.body.get(k + 1).is_some_and(|x| x.is_punct("("))
                {
                    chk!(
                        !(k > 0 && f.body[k - 1].is_punct(".")),
                        "C field call unsupported"
                    );
                    self.resolve_c_call(id, f.tu_id, t.idx)
                        .map_err(|e| format!("line {}: unresolved C call `{id}`: {e}", t.line))?;
                }
            } else {
                chk!(
                    !(matches!(&t.kind, CTokKind::Punct(p) if matches!(p.as_str(), "++" | "--" | "->" | "[" | "]"))),
                    "semantic re-verification cannot cover C operator"
                );
            }
        }
        Ok(())
    }

    fn call_c(
        &self,
        n: &str,
        a: &[CVal],
        fu: &mut Fuel,
        d: usize,
        tu: OptU,
        s: SigOpt<'_>,
    ) -> R<CVal> {
        if d > C_MAX_RECURSION {
            return Err("semantic C interpreter recursion depth exceeded".into());
        }
        let f = self.resolve_c_function(n, tu)?;
        if let Some((ep, er)) = s {
            self.check_c_signature(n, &f, ep, er)?;
        }
        if a.len() != f.params.len() {
            return Err(format!(
                "C function `{n}` expects {} args, got {}",
                f.params.len(),
                a.len()
            ));
        }
        let mut frame = BTreeMap::new();
        for ((pn, pt), arg) in f.params.iter().zip(a) {
            frame.insert(pn.clone(), (pt.clone(), Some(convert_cval(arg, pt)?)));
        }
        let mut cx = Cx {
            toks: &f.body,
            pos: 0,
            scopes: vec![frame],
            fuel: fu,
            evaluate: true,
            rec_depth: d,
            tu_id: f.tu_id,
        };
        match cx.exec_stmts(self, &f.ret_type, d + 1)? {
            Flow::Return(v) => convert_cval(&v, &f.ret_type),
            Flow::Normal => Err(format!("C function `{n}` fell off the end")),
        }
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
        CType::Struct { unit, name, fields } => CVal::Struct {
            unit: unit.clone(),
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(n, ft)| (n.clone(), c_typed_dummy(ft)))
                .collect(),
        },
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
            if self.peek_decl_type(sem).is_some() {
                self.exec_decl(sem, depth)?;
                return Ok(Flow::Normal);
            }
        }
        // Benign discarded `(void)expr;` statement (common C idiom).
        if self
            .toks
            .get(self.pos..self.pos + 3)
            .is_some_and(|w| w[0].is_punct("(") && w[1].is_ident("void") && w[2].is_punct(")"))
        {
            self.pos += 3;
            let _ = self.parse_expr(sem, depth)?;
            self.expect_punct(";")?;
            return Ok(Flow::Normal);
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
                        let CType::Struct { fields: decls, .. } = cur else {
                            return Err(format!("field assignment on non-struct `{root}`"));
                        };
                        cur = decls
                            .iter()
                            .find(|(n, _)| n == f)
                            .map(|(_, t)| t.clone())
                            .ok_or_else(|| format!("unknown C struct field `{f}`"))?;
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
                            let CVal::Struct { fields: map, .. } = v else {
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
            if kw == "while" {
                self.pos += 1;
                self.expect_punct("(")?;
                self.skip_balanced_parens()?;
                self.skip_stmt()?;
                return Ok(());
            }
            if matches!(
                kw.as_str(),
                "for" | "switch" | "do" | "goto" | "break" | "continue"
            ) {
                return Err(format!(
                    "semantic re-verification cannot cover C `{kw}` statement"
                ));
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

    fn peek_decl_type(&self, sem: &Semantics<'_>) -> Option<CType> {
        let slice = self.toks.get(self.pos..)?;
        let tu = sem.tu_types.get(self.tu_id)?;
        let (cty, consumed) = consume_type(&sem.cairn_types, tu, slice, 0).ok()?;
        let name_tok = self.toks.get(self.pos + consumed)?;
        name_tok.ident()?;
        Some(cty)
    }

    fn exec_decl(&mut self, sem: &Semantics<'_>, depth: usize) -> Result<(), String> {
        let tu = sem
            .tu_types
            .get(self.tu_id)
            .ok_or_else(|| format!("internal: missing C translation unit #{}", self.tu_id))?;
        let (cty, consumed) = consume_type(&sem.cairn_types, tu, &self.toks[self.pos..], 0)?;
        self.pos += consumed;
        let name = self
            .take_ident()
            .ok_or_else(|| "C declaration missing variable name".to_string())?;
        if self.peek_punct("[") {
            return Err("C array declarations are not supported".into());
        }
        if self.scopes.last().is_some_and(|f| f.contains_key(&name)) {
            return Err(format!("duplicate C local `{name}` in same scope"));
        }
        // P1-6: C scope begins immediately after the declarator, so the new
        // binding is visible (uninitialized) while evaluating its initializer.
        self.scopes
            .last_mut()
            .expect("C scope frame")
            .insert(name.clone(), (cty.clone(), None));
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
        if let Some(v) = val
            && let Some((_, slot)) = self
                .scopes
                .last_mut()
                .expect("C scope frame")
                .get_mut(&name)
        {
            *slot = Some(v);
        }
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
            let looks_like_cast = self
                .toks
                .get(start)
                .and_then(CTok::ident)
                .is_some_and(|id| self.lookup(id).is_none());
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
                    && let Some(tu) = sem.tu_types.get(self.tu_id)
                    && let Ok(cty) = type_slice(&sem.cairn_types, tu, &self.toks[start..j])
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
                        "!" => {
                            cval_truthy(&inner)?;
                            CType::Bool
                        }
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
            let CVal::Struct { mut fields, .. } = val else {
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
                    let (proto, def) = sem.resolve_c_call(&name, self.tu_id, tok.idx)?;
                    if args.len() != proto.params.len() {
                        return Err(format!(
                            "C function `{name}` expects {} args, got {} (line {})",
                            proto.params.len(),
                            args.len(),
                            def.line
                        ));
                    }
                    if self.evaluate {
                        return sem.call_c(
                            &name,
                            &args,
                            self.fuel,
                            depth + 1,
                            Some(self.tu_id),
                            Some((&proto.params, &proto.ret)),
                        );
                    }
                    return Ok(c_typed_dummy(&proto.ret));
                }
                if let Some(v) = sem
                    .tu_types
                    .get(self.tu_id)
                    .and_then(|tu| tu.enum_consts.get(&name))
                    .copied()
                {
                    return Ok(if self.evaluate {
                        CVal::Int(v, CType::I32)
                    } else {
                        c_typed_dummy(&CType::I32)
                    });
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

fn assign_c_field(target: &mut CVal, fields: &[String], val: CVal) -> Result<(), String> {
    if fields.is_empty() {
        *target = val;
        return Ok(());
    }
    let CVal::Struct { fields: map, .. } = target else {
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
        CVal::Struct { .. } => Err("struct used as boolean condition".into()),
    }
}

fn cval_as_int(val: &CVal) -> Result<(i64, CType), String> {
    match val {
        CVal::Int(v, ty) => Ok((*v, ty.clone())),
        CVal::Bool(b) => Ok((i64::from(*b), CType::I32)),
        CVal::Struct { .. } => Err("struct used in integer expression".into()),
    }
}

fn cval_promoted_type(val: &CVal) -> Result<Option<CType>, String> {
    match val {
        CVal::Bool(_) => Ok(Some(CType::I32)),
        CVal::Int(_, CType::I64) => Ok(Some(CType::I64)),
        CVal::Int(_, _) => Ok(Some(CType::I32)),
        CVal::Struct { .. } => Ok(None),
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
        "==" | "!=" => {
            if matches!(lhs, CVal::Struct { .. }) || matches!(rhs, CVal::Struct { .. }) {
                return Err("C does not allow `==` or `!=` on structs".into());
            }
            Ok(CVal::Bool(false))
        }
        "<" | "<=" | ">" | ">=" => {
            if matches!(lhs, CVal::Struct { .. }) || matches!(rhs, CVal::Struct { .. }) {
                return Err("C does not allow relational comparison on structs".into());
            }
            Ok(CVal::Bool(false))
        }
        "&&" | "||" => Ok(CVal::Bool(false)),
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
            if matches!(&lhs, CVal::Struct { .. }) || matches!(&rhs, CVal::Struct { .. }) {
                return Err("C does not allow `==` or `!=` on structs".into());
            }
            let eq = match (&lhs, &rhs) {
                (CVal::Bool(a), CVal::Bool(b)) => a == b,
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
