//! Static type checker, `uses` DAG acyclicity checker, compositional `budget`
//! monotonic conservation checker, and `trace` effect-containment checker.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;

#[derive(Debug, Clone)]
pub struct ResolvedProgram {
    /// Units in deterministic topological order (dependencies first).
    pub units: Vec<Unit>,
    /// Map `(unit_name, type_name)` -> variant list.
    pub enums: BTreeMap<(String, String), Vec<String>>,
    /// Map `qualified_op_name` (`<unit>.<op>`) -> integer trace symbol id (`1..`).
    pub trace_ids: BTreeMap<String, i32>,
    /// Map `qualified_op_name` -> C ABI symbol name.
    pub c_symbols: BTreeMap<String, String>,
    /// Map `qualified_op_name` -> `(unit_name, op_index)`.
    pub op_index: BTreeMap<String, (String, usize)>,
}

impl ResolvedProgram {
    pub fn find_op(&self, qname: &str) -> Option<&OpDecl> {
        let (uname, idx) = self.op_index.get(qname)?;
        self.units
            .iter()
            .find(|u| &u.name == uname)
            .and_then(|u| u.ops.get(*idx))
    }

    pub fn enum_variants(&self, unit: &Unit, ty_name: &str) -> Option<&Vec<String>> {
        if let Some(vs) = self.enums.get(&(unit.name.clone(), ty_name.to_string())) {
            return Some(vs);
        }
        for dep in &unit.uses {
            if let Some(vs) = self.enums.get(&(dep.clone(), ty_name.to_string())) {
                return Some(vs);
            }
        }
        None
    }

    pub fn resolve_variant(&self, unit: &Unit, ident: &str) -> Option<(String, i32)> {
        // Qualified `TypeName.VariantName` form (always unambiguous).
        if let Some((tname, vname)) = ident.split_once('.') {
            let vs = self.enum_variants(unit, tname)?;
            let pos = vs.iter().position(|v| v == vname)?;
            return Some((tname.to_string(), pos as i32));
        }
        // Unqualified `VariantName` form (accepted iff unique across visible types).
        let mut matches: Vec<(String, i32)> = Vec::new();
        let mut search_unit = |uname: &str| {
            for ((u, tname), vs) in &self.enums {
                if u == uname
                    && let Some(pos) = vs.iter().position(|v| v == ident)
                {
                    matches.push((tname.clone(), pos as i32));
                }
            }
        };
        search_unit(&unit.name);
        for dep in &unit.uses {
            search_unit(dep);
        }
        if matches.len() == 1 {
            Some(matches.remove(0))
        } else {
            None
        }
    }

    pub fn resolve_callee(&self, unit: &Unit, raw: &str) -> Option<String> {
        if self.op_index.contains_key(raw) {
            // Must belong to `unit` or one of `unit.uses`.
            let (owner, _) = &self.op_index[raw];
            if owner == &unit.name || unit.uses.contains(owner) {
                return Some(raw.to_string());
            }
            return None;
        }
        let local = format!("{}.{raw}", unit.name);
        if self.op_index.contains_key(&local) {
            return Some(local);
        }
        let mut matches = Vec::new();
        for dep in &unit.uses {
            let q = format!("{dep}.{raw}");
            if self.op_index.contains_key(&q) {
                matches.push(q);
            }
        }
        if matches.len() == 1 {
            Some(matches.remove(0))
        } else {
            None
        }
    }
}

pub fn c_symbol_for(unit_name: &str, op: &OpDecl) -> String {
    match &op.body {
        OpBody::ExternC { symbol } => symbol.clone(),
        OpBody::Native(_) => format!("cairn_{}__{}", unit_name.replace('.', "_"), op.name),
    }
}

pub fn check_program(units: Vec<Unit>) -> Result<ResolvedProgram, String> {
    let mut by_name: BTreeMap<String, Unit> = BTreeMap::new();
    for u in units {
        if by_name.contains_key(&u.name) {
            return Err(format!("duplicate unit `{}`", u.name));
        }
        by_name.insert(u.name.clone(), u);
    }

    // 1. Validate `uses` references and topological sort (reject cycles).
    for u in by_name.values() {
        for dep in &u.uses {
            if !by_name.contains_key(dep) {
                return Err(format!("unit `{}` uses unknown unit `{dep}`", u.name));
            }
        }
    }
    let ordered_names = topo_sort(&by_name)?;
    let ordered: Vec<Unit> = ordered_names
        .iter()
        .map(|n| by_name[n].clone())
        .collect();

    // 2. Collect enums, op indices, trace ids, and C symbols.
    let mut enums: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut trace_ids: BTreeMap<String, i32> = BTreeMap::new();
    let mut c_symbols: BTreeMap<String, String> = BTreeMap::new();
    let mut op_index: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut next_trace_id = 1i32;

    for u in &ordered {
        for td in &u.types {
            if enums.contains_key(&(u.name.clone(), td.name.clone())) {
                return Err(format!(
                    "{}:{}: duplicate type `{}` in unit `{}`",
                    td.span.line, td.span.col, td.name, u.name
                ));
            }
            if td.variants.is_empty() {
                return Err(format!(
                    "{}:{}: type `{}` must have at least one variant",
                    td.span.line, td.span.col, td.name
                ));
            }
            let mut seen_variants = BTreeSet::new();
            for v in &td.variants {
                if !seen_variants.insert(v.clone()) {
                    return Err(format!(
                        "{}:{}: duplicate variant `{v}` in type `{}`",
                        td.span.line, td.span.col, td.name
                    ));
                }
            }
            enums.insert((u.name.clone(), td.name.clone()), td.variants.clone());
        }
        for (idx, op) in u.ops.iter().enumerate() {
            let qname = format!("{}.{}", u.name, op.name);
            if op_index.contains_key(&qname) {
                return Err(format!(
                    "{}:{}: duplicate op `{}` in unit `{}`",
                    op.span.line, op.span.col, op.name, u.name
                ));
            }
            op_index.insert(qname.clone(), (u.name.clone(), idx));
            trace_ids.insert(qname.clone(), next_trace_id);
            next_trace_id += 1;
            c_symbols.insert(qname, c_symbol_for(&u.name, op));
        }
    }

    let prog = ResolvedProgram {
        units: ordered,
        enums,
        trace_ids,
        c_symbols,
        op_index,
    };

    // 3. Validate types, bodies, rules, traces, effect containment, and budget conservation.
    for u in &prog.units {
        for op in &u.ops {
            check_op(&prog, u, op)?;
        }
    }

    Ok(prog)
}

fn topo_sort(by_name: &BTreeMap<String, Unit>) -> Result<Vec<String>, String> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    let mut order = Vec::new();
    fn visit(
        name: &str,
        by_name: &BTreeMap<String, Unit>,
        state: &mut BTreeMap<String, u8>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        match state.get(name).copied().unwrap_or(0) {
            2 => return Ok(()),
            1 => return Err(format!("cyclic `uses` dependency involving unit `{name}`")),
            _ => {}
        }
        state.insert(name.to_string(), 1);
        for dep in &by_name[name].uses {
            visit(dep, by_name, state, order)?;
        }
        state.insert(name.to_string(), 2);
        order.push(name.to_string());
        Ok(())
    }
    for name in by_name.keys() {
        visit(name, by_name, &mut state, &mut order)?;
    }
    Ok(order)
}

fn validate_type_ref(prog: &ResolvedProgram, unit: &Unit, ty: &TypeRef, span: Span) -> Result<(), String> {
    if let TypeRef::Named(n) = ty
        && prog.enum_variants(unit, n).is_none()
    {
        return Err(format!(
            "{}:{}: unknown type `{n}` in unit `{}`",
            span.line, span.col, unit.name
        ));
    }
    Ok(())
}

fn op_forbids_io(op: &OpDecl) -> bool {
    op.traces
        .iter()
        .any(|t| matches!(t, TraceClause::Forbid { target, .. } if target == "io"))
}

fn check_op(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> Result<(), String> {
    for p in &op.params {
        validate_type_ref(prog, unit, &p.ty, op.span)?;
    }
    validate_type_ref(prog, unit, &op.ret, op.span)?;

    let mut env: BTreeMap<String, TypeRef> = BTreeMap::new();
    for p in &op.params {
        if env.insert(p.name.clone(), p.ty.clone()).is_some() {
            return Err(format!(
                "{}:{}: duplicate parameter `{}` in op `{}`",
                op.span.line, op.span.col, p.name, op.name
            ));
        }
    }

    // Rule checks (with `out` bound to return type).
    let mut rule_env = env.clone();
    rule_env.insert("out".to_string(), op.ret.clone());
    for r in &op.rules {
        let wt = check_expr(prog, unit, &rule_env, &r.when, false)?;
        if wt != TypeRef::Bool {
            return Err(format!(
                "{}:{}: rule `when` condition must be `bool`, got `{wt:?}`",
                r.span.line, r.span.col
            ));
        }
        let at = check_expr(prog, unit, &rule_env, &r.assert, false)?;
        if at != TypeRef::Bool {
            return Err(format!(
                "{}:{}: rule assertion must be `bool`, got `{at:?}`",
                r.span.line, r.span.col
            ));
        }
    }

    // Trace checks.
    for tr in &op.traces {
        check_trace_clause(prog, unit, &rule_env, tr)?;
    }

    // Body + compositional checks (for native ops).
    if let OpBody::Native(stmts) = &op.body {
        let mut local_env = env;
        let mut callees = Vec::new();
        let always_returns = check_stmts(
            prog,
            unit,
            op,
            &mut local_env,
            stmts,
            &mut callees,
        )?;
        if !always_returns {
            return Err(format!(
                "{}:{}: op `{}` does not return on all control-flow paths",
                op.span.line, op.span.col, op.name
            ));
        }

        // Effect containment: if `forbid io`, every callee must also `forbid io`.
        if op_forbids_io(op) {
            for q in &callees {
                let callee = prog.find_op(q).unwrap();
                if !op_forbids_io(callee) {
                    return Err(format!(
                        "{}:{}: pure op `{}` (`trace forbid io`) cannot call effectful op `{q}`",
                        op.span.line, op.span.col, op.name
                    ));
                }
            }
        }

        // Compositional monotonic budget conservation:
        // parent budget must cover worst-case path sum of callee budgets + own statements.
        let (path_mem, path_steps) = worst_case_path_budget(prog, unit, stmts);
        if op.budget.mem_bytes < path_mem {
            return Err(format!(
                "{}:{}: budget violation in `{}.{}`: declared mem <= {}B < worst-case callee mem {}B",
                op.span.line, op.span.col, unit.name, op.name, op.budget.mem_bytes, path_mem
            ));
        }
        if op.budget.steps < path_steps {
            return Err(format!(
                "{}:{}: budget violation in `{}.{}`: declared steps <= {} < worst-case path steps {}",
                op.span.line, op.span.col, unit.name, op.name, op.budget.steps, path_steps
            ));
        }
    }

    Ok(())
}

fn check_trace_clause(
    prog: &ResolvedProgram,
    unit: &Unit,
    rule_env: &BTreeMap<String, TypeRef>,
    tr: &TraceClause,
) -> Result<(), String> {
    match tr {
        TraceClause::Forbid { target, span } => {
            if target != "io" && prog.resolve_callee(unit, target).is_none() {
                return Err(format!(
                    "{}:{}: trace `forbid` references unknown op `{target}`",
                    span.line, span.col
                ));
            }
        }
        TraceClause::Require { target, span } => {
            if prog.resolve_callee(unit, target).is_none() {
                return Err(format!(
                    "{}:{}: trace `require` references unknown op `{target}`",
                    span.line, span.col
                ));
            }
        }
        TraceClause::Order {
            first,
            second,
            span,
        } => {
            if prog.resolve_callee(unit, first).is_none() {
                return Err(format!(
                    "{}:{}: trace order references unknown op `{first}`",
                    span.line, span.col
                ));
            }
            if prog.resolve_callee(unit, second).is_none() {
                return Err(format!(
                    "{}:{}: trace order references unknown op `{second}`",
                    span.line, span.col
                ));
            }
        }
        TraceClause::When {
            cond,
            clauses,
            span,
        } => {
            let ct = check_expr(prog, unit, rule_env, cond, false)?;
            if ct != TypeRef::Bool {
                return Err(format!(
                    "{}:{}: trace `when` condition must be `bool`, got `{ct:?}`",
                    span.line, span.col
                ));
            }
            for c in clauses {
                check_trace_clause(prog, unit, rule_env, c)?;
            }
        }
    }
    Ok(())
}

fn check_stmts(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    env: &mut BTreeMap<String, TypeRef>,
    stmts: &[Stmt],
    callees: &mut Vec<String>,
) -> Result<bool, String> {
    let mut returned = false;
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                expr,
                span,
            } => {
                validate_type_ref(prog, unit, ty, *span)?;
                let et = check_expr_collecting(prog, unit, env, expr, callees)?;
                if &et != ty {
                    return Err(format!(
                        "{}:{}: `let {name}` declared `{ty:?}`, got `{et:?}`",
                        span.line, span.col
                    ));
                }
                env.insert(name.clone(), ty.clone());
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let ct = check_expr_collecting(prog, unit, env, cond, callees)?;
                if ct != TypeRef::Bool {
                    return Err(format!(
                        "{}:{}: `if` condition must be `bool`, got `{ct:?}`",
                        span.line, span.col
                    ));
                }
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                let tr = check_stmts(prog, unit, op, &mut then_env, then_body, callees)?;
                let er = check_stmts(prog, unit, op, &mut else_env, else_body, callees)?;
                if tr && er {
                    returned = true;
                }
            }
            Stmt::Return { expr, span } => {
                let et = check_expr_collecting(prog, unit, env, expr, callees)?;
                if et != op.ret {
                    return Err(format!(
                        "{}:{}: `return` expected `{:?}`, got `{et:?}`",
                        span.line, span.col, op.ret
                    ));
                }
                returned = true;
            }
        }
    }
    Ok(returned)
}

fn check_expr(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, TypeRef>,
    expr: &Expr,
    allow_calls: bool,
) -> Result<TypeRef, String> {
    let mut dummy = Vec::new();
    let ty = check_expr_collecting(prog, unit, env, expr, &mut dummy)?;
    if !allow_calls && !dummy.is_empty() {
        return Err("op calls are not allowed inside `rule` or `trace` predicates".to_string());
    }
    Ok(ty)
}

fn check_expr_collecting(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, TypeRef>,
    expr: &Expr,
    callees: &mut Vec<String>,
) -> Result<TypeRef, String> {
    match expr {
        Expr::Bool(_) => Ok(TypeRef::Bool),
        Expr::Int(_) => Ok(TypeRef::I32),
        Expr::Ident(name) => {
            if let Some(ty) = env.get(name) {
                return Ok(ty.clone());
            }
            if let Some((tname, _)) = prog.resolve_variant(unit, name) {
                return Ok(TypeRef::Named(tname));
            }
            Err(format!(
                "unknown identifier or variant `{name}` in unit `{}`",
                unit.name
            ))
        }
        Expr::Unary { op, expr } => {
            let t = check_expr_collecting(prog, unit, env, expr, callees)?;
            match op {
                UnOp::Not if t == TypeRef::Bool => Ok(TypeRef::Bool),
                UnOp::Neg if t == TypeRef::I32 => Ok(TypeRef::I32),
                _ => Err(format!("invalid unary op `{op:?}` on `{t:?}`")),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let lt = check_expr_collecting(prog, unit, env, lhs, callees)?;
            let rt = check_expr_collecting(prog, unit, env, rhs, callees)?;
            if lt != rt {
                return Err(format!(
                    "type mismatch in binary `{op:?}`: `{lt:?}` vs `{rt:?}`"
                ));
            }
            match op {
                BinOp::Eq | BinOp::Ne => Ok(TypeRef::Bool),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge if lt == TypeRef::I32 => {
                    Ok(TypeRef::Bool)
                }
                BinOp::Add | BinOp::Sub if lt == TypeRef::I32 => Ok(TypeRef::I32),
                BinOp::And | BinOp::Or if lt == TypeRef::Bool => Ok(TypeRef::Bool),
                _ => Err(format!("invalid binary op `{op:?}` on `{lt:?}`")),
            }
        }
        Expr::Call { callee, args } => {
            let q = prog
                .resolve_callee(unit, callee)
                .ok_or_else(|| format!("unknown callee `{callee}` in unit `{}`", unit.name))?;
            let target = prog.find_op(&q).unwrap();
            if args.len() != target.params.len() {
                return Err(format!(
                    "call to `{q}` expected {} args, got {}",
                    target.params.len(),
                    args.len()
                ));
            }
            for (arg, param) in args.iter().zip(&target.params) {
                let at = check_expr_collecting(prog, unit, env, arg, callees)?;
                if at != param.ty {
                    return Err(format!(
                        "arg `{}` of `{q}` expected `{:?}`, got `{at:?}`",
                        param.name, param.ty
                    ));
                }
            }
            callees.push(q);
            Ok(target.ret.clone())
        }
    }
}

fn worst_case_path_budget(prog: &ResolvedProgram, unit: &Unit, stmts: &[Stmt]) -> (u64, u64) {
    let mut mem = 0u64;
    let mut steps = 0u64;
    for stmt in stmts {
        match stmt {
            Stmt::Let { expr, .. } => {
                let (em, es) = expr_budget(prog, unit, expr);
                mem = mem.saturating_add(em);
                steps = steps.saturating_add(es).saturating_add(1);
            }
            Stmt::Return { expr, .. } => {
                let (em, es) = expr_budget(prog, unit, expr);
                mem = mem.saturating_add(em);
                steps = steps.saturating_add(es).saturating_add(1);
                break;
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let (cm, cs) = expr_budget(prog, unit, cond);
                let (tm, ts) = worst_case_path_budget(prog, unit, then_body);
                let (em, es) = worst_case_path_budget(prog, unit, else_body);
                mem = mem.saturating_add(cm).saturating_add(tm.max(em));
                steps = steps
                    .saturating_add(cs)
                    .saturating_add(1)
                    .saturating_add(ts.max(es));
            }
        }
    }
    (mem, steps)
}

fn expr_budget(prog: &ResolvedProgram, unit: &Unit, expr: &Expr) -> (u64, u64) {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Ident(_) => (0, 0),
        Expr::Unary { expr, .. } => expr_budget(prog, unit, expr),
        Expr::Binary { lhs, rhs, .. } => {
            let (lm, ls) = expr_budget(prog, unit, lhs);
            let (rm, rs) = expr_budget(prog, unit, rhs);
            (lm.saturating_add(rm), ls.saturating_add(rs))
        }
        Expr::Call { callee, args } => {
            let mut m = 0u64;
            let mut s = 0u64;
            for a in args {
                let (am, as_) = expr_budget(prog, unit, a);
                m = m.saturating_add(am);
                s = s.saturating_add(as_);
            }
            if let Some(q) = prog.resolve_callee(unit, callee)
                && let Some(op) = prog.find_op(&q)
            {
                m = m.saturating_add(op.budget.mem_bytes);
                s = s.saturating_add(op.budget.steps);
            }
            (m, s)
        }
    }
}
