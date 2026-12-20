//! Static type checker, `uses` DAG acyclicity checker, compositional `budget`
//! monotonic conservation checker, and `trace` effect-containment checker.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct BudgetCost {
    pub mem_bytes: u64,
    pub steps: u64,
}

impl BudgetCost {
    const ZERO: Self = Self {
        mem_bytes: 0,
        steps: 0,
    };

    fn checked_add(self, rhs: Self, unit: &str, op: &str) -> Result<Self, BudgetError> {
        let mem_bytes =
            self.mem_bytes
                .checked_add(rhs.mem_bytes)
                .ok_or_else(|| BudgetError::Overflow {
                    dimension: BudgetDimension::Memory,
                    unit: unit.to_string(),
                    op: op.to_string(),
                })?;
        let steps = self
            .steps
            .checked_add(rhs.steps)
            .ok_or_else(|| BudgetError::Overflow {
                dimension: BudgetDimension::Steps,
                unit: unit.to_string(),
                op: op.to_string(),
            })?;
        Ok(Self { mem_bytes, steps })
    }

    fn checked_add_steps(self, extra_steps: u64, unit: &str, op: &str) -> Result<Self, BudgetError> {
        let steps = self
            .steps
            .checked_add(extra_steps)
            .ok_or_else(|| BudgetError::Overflow {
                dimension: BudgetDimension::Steps,
                unit: unit.to_string(),
                op: op.to_string(),
            })?;
        Ok(Self {
            mem_bytes: self.mem_bytes,
            steps,
        })
    }

    fn checked_mul(self, factor: u64, unit: &str, op: &str) -> Result<Self, BudgetError> {
        let mem_bytes =
            self.mem_bytes
                .checked_mul(factor)
                .ok_or_else(|| BudgetError::Overflow {
                    dimension: BudgetDimension::Memory,
                    unit: unit.to_string(),
                    op: op.to_string(),
                })?;
        let steps = self
            .steps
            .checked_mul(factor)
            .ok_or_else(|| BudgetError::Overflow {
                dimension: BudgetDimension::Steps,
                unit: unit.to_string(),
                op: op.to_string(),
            })?;
        Ok(Self { mem_bytes, steps })
    }

    fn max_branch(self, other: Self) -> Self {
        Self {
            mem_bytes: self.mem_bytes.max(other.mem_bytes),
            steps: self.steps.max(other.steps),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BudgetDimension {
    Memory,
    Steps,
}

impl BudgetDimension {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Memory => "mem",
            Self::Steps => "steps",
        }
    }
}

impl fmt::Display for BudgetDimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetError {
    Overflow {
        dimension: BudgetDimension,
        unit: String,
        op: String,
    },
    UnderDeclared {
        dimension: BudgetDimension,
        unit: String,
        op: String,
        declared: u64,
        required: u64,
    },
}

impl BudgetError {
    pub fn message(&self) -> String {
        match self {
            Self::Overflow {
                dimension,
                unit,
                op,
            } => format!("budget overflow in {unit}.{op}: {dimension}"),
            Self::UnderDeclared {
                dimension,
                unit,
                op,
                declared,
                required,
            } => format!(
                "budget violation in {unit}.{op}: declared {dimension} <= {declared} < required {required}"
            ),
        }
    }
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for BudgetError {}

pub fn check_op_budget(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
) -> Result<BudgetCost, BudgetError> {
    match &op.body {
        OpBody::Native(stmts) => {
            let required = worst_case_path_budget(prog, unit, &op.name, stmts)?;
            if op.budget.mem_bytes < required.mem_bytes {
                return Err(BudgetError::UnderDeclared {
                    dimension: BudgetDimension::Memory,
                    unit: unit.name.clone(),
                    op: op.name.clone(),
                    declared: op.budget.mem_bytes,
                    required: required.mem_bytes,
                });
            }
            if op.budget.steps < required.steps {
                return Err(BudgetError::UnderDeclared {
                    dimension: BudgetDimension::Steps,
                    unit: unit.name.clone(),
                    op: op.name.clone(),
                    declared: op.budget.steps,
                    required: required.steps,
                });
            }
            Ok(required)
        }
        OpBody::ExternC { .. } | OpBody::ExternExec { .. } => Ok(BudgetCost {
            mem_bytes: op.budget.mem_bytes,
            steps: op.budget.steps,
        }),
    }
}

fn format_budget_diagnostic(span: Span, err: &BudgetError) -> String {
    match err {
        BudgetError::Overflow { .. } => format!("{}:{}: {}", span.line, span.col, err.message()),
        BudgetError::UnderDeclared {
            dimension,
            required,
            ..
        } => format!(
            "{}:{}: {} (worst-case path {dimension} {required})",
            span.line,
            span.col,
            err.message()
        ),
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedProgram {
    /// Units in deterministic topological order (dependencies first).
    pub units: Vec<Unit>,
    /// Map `(unit_name, type_name)` -> variant list.
    pub enums: BTreeMap<(String, String), Vec<String>>,
    /// Map `(unit_name, type_name)` -> struct field declarations (declaration order).
    pub structs: BTreeMap<(String, String), Vec<FieldDecl>>,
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

    /// Struct fields visible from `unit` (declared locally or in a `uses` unit).
    pub fn struct_fields(&self, unit: &Unit, ty_name: &str) -> Option<&Vec<FieldDecl>> {
        if let Some(fs) = self.structs.get(&(unit.name.clone(), ty_name.to_string())) {
            return Some(fs);
        }
        for dep in &unit.uses {
            if let Some(fs) = self.structs.get(&(dep.clone(), ty_name.to_string())) {
                return Some(fs);
            }
        }
        None
    }

    /// `true` when `ty` names a product struct visible from `unit`.
    pub fn is_struct_type(&self, unit: &Unit, ty: &TypeRef) -> bool {
        matches!(ty, TypeRef::Named(n) if self.struct_fields(unit, n).is_some())
    }

    /// Owning unit name of a visible struct type (`unit` itself or a `uses`
    /// dependency), used for deterministic C/LLVM type naming across units.
    pub fn struct_owner<'a>(&'a self, unit: &'a Unit, ty_name: &str) -> Option<&'a str> {
        if self
            .structs
            .contains_key(&(unit.name.clone(), ty_name.to_string()))
        {
            return Some(unit.name.as_str());
        }
        for dep in &unit.uses {
            if self
                .structs
                .contains_key(&(dep.clone(), ty_name.to_string()))
            {
                return Some(dep.as_str());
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
        OpBody::Native(_) | OpBody::ExternExec { .. } => {
            format!("cairn_{}__{}", unit_name.replace('.', "_"), op.name)
        }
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
    let ordered: Vec<Unit> = ordered_names.iter().map(|n| by_name[n].clone()).collect();

    // 2. Collect enums, structs, op indices, trace ids, and C symbols.
    let mut enums: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut structs: BTreeMap<(String, String), Vec<FieldDecl>> = BTreeMap::new();
    let mut trace_ids: BTreeMap<String, i32> = BTreeMap::new();
    let mut c_symbols: BTreeMap<String, String> = BTreeMap::new();
    let mut op_index: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut next_trace_id = 1i32;

    for u in &ordered {
        for td in &u.types {
            let key = (u.name.clone(), td.name.clone());
            if enums.contains_key(&key) || structs.contains_key(&key) {
                return Err(format!(
                    "{}:{}: duplicate type `{}` in unit `{}`",
                    td.span.line, td.span.col, td.name, u.name
                ));
            }
            match &td.kind {
                TypeKind::Enum { variants } => {
                    if variants.is_empty() {
                        return Err(format!(
                            "{}:{}: type `{}` must have at least one variant",
                            td.span.line, td.span.col, td.name
                        ));
                    }
                    let mut seen_variants = BTreeSet::new();
                    for v in variants {
                        if !seen_variants.insert(v.clone()) {
                            return Err(format!(
                                "{}:{}: duplicate variant `{v}` in type `{}`",
                                td.span.line, td.span.col, td.name
                            ));
                        }
                    }
                    enums.insert(key, variants.clone());
                }
                TypeKind::Struct { fields } => {
                    if fields.is_empty() {
                        return Err(format!(
                            "{}:{}: struct `{}` must have at least one field",
                            td.span.line, td.span.col, td.name
                        ));
                    }
                    let mut seen_fields = BTreeSet::new();
                    for f in fields {
                        if !seen_fields.insert(f.name.clone()) {
                            return Err(format!(
                                "{}:{}: duplicate field `{}` in struct `{}`",
                                td.span.line, td.span.col, f.name, td.name
                            ));
                        }
                    }
                    structs.insert(key, fields.clone());
                }
            }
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
        structs,
        trace_ids,
        c_symbols,
        op_index,
    };

    // 2b. Validate struct field types now that every enum/struct is collected.
    // Product fields may only be Bool, I32, or a closed Enum (deterministic C99
    // layout / ABI); nested product types are deferred to the lowering slice.
    for u in &prog.units {
        for td in &u.types {
            let Some(fields) = td.fields() else { continue };
            for f in fields {
                match &f.ty {
                    TypeRef::Bool | TypeRef::I32 => {}
                    TypeRef::Named(n) if prog.enum_variants(u, n).is_some() => {}
                    TypeRef::Named(n) => {
                        return Err(format!(
                            "{}:{}: struct field `{}.{}` has unsupported type `{n}`; \
                             fields may be `bool`, `i32`, or a closed enum",
                            td.span.line, td.span.col, td.name, f.name
                        ));
                    }
                }
            }
        }
    }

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

fn validate_type_ref(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
    span: Span,
) -> Result<(), String> {
    if let TypeRef::Named(n) = ty {
        let known_enum = prog.enum_variants(unit, n).is_some();
        let known_struct = prog.struct_fields(unit, n).is_some();
        if !known_enum && !known_struct {
            return Err(format!(
                "{}:{}: unknown type `{n}` in unit `{}`",
                span.line, span.col, unit.name
            ));
        }
    }
    Ok(())
}

fn trace_clause_forbids_io(tr: &TraceClause) -> bool {
    match tr {
        TraceClause::Forbid { target, .. } => target == "io",
        TraceClause::When { clauses, .. } => clauses.iter().any(trace_clause_forbids_io),
        TraceClause::Require { .. } | TraceClause::Order { .. } => false,
    }
}

fn op_forbids_io(op: &OpDecl) -> bool {
    op.traces
        .iter()
        .any(|t| matches!(t, TraceClause::Forbid { target, .. } if target == "io"))
}

fn op_has_any_forbid_io(op: &OpDecl) -> bool {
    op.traces.iter().any(trace_clause_forbids_io)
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

    // Body + compositional checks.
    if let OpBody::ExternExec { command } = &op.body {
        if !op.params.is_empty() {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` takes no parameters, got {}",
                op.span.line,
                op.span.col,
                op.name,
                op.params.len()
            ));
        }
        if op.ret != TypeRef::I32 {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` must return `i32`, got `{:?}`",
                op.span.line, op.span.col, op.name, op.ret
            ));
        }
        if command.contains('\0') {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` command must not contain NUL bytes",
                op.span.line, op.span.col, op.name
            ));
        }
        if split_exec_command(command).is_empty() {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` command must not be empty",
                op.span.line, op.span.col, op.name
            ));
        }
        if op_has_any_forbid_io(op) {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` is effectful and cannot declare `trace forbid io`",
                op.span.line, op.span.col, op.name
            ));
        }
    } else if let OpBody::Native(stmts) = &op.body {
        let mut local_env = env;
        let mut callees = Vec::new();
        let always_returns = check_stmts(prog, unit, op, &mut local_env, stmts, &mut callees)?;
        if !always_returns {
            return Err(format!(
                "{}:{}: op `{}` does not return on all control-flow paths",
                op.span.line, op.span.col, op.name
            ));
        }

        // Effect containment: if `forbid io`, every callee must also `forbid io`
        // and cannot be an effectful `extern "exec"` op.
        if op_forbids_io(op) {
            for q in &callees {
                let callee = prog.find_op(q).unwrap();
                if !op_forbids_io(callee) || matches!(callee.body, OpBody::ExternExec { .. }) {
                    return Err(format!(
                        "{}:{}: pure op `{}` (`trace forbid io`) cannot call effectful op `{q}`",
                        op.span.line, op.span.col, op.name
                    ));
                }
            }
        }

        // Compositional monotonic budget conservation:
        // parent budget must cover worst-case path sum of callee budgets + own statements.
        check_op_budget(prog, unit, op).map_err(|err| format_budget_diagnostic(op.span, &err))?;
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
            Stmt::Assign { name, expr, span } => {
                // Reassignment targets an already-declared local or parameter;
                // its type is fixed by the original binding.
                let expected = env.get(name).ok_or_else(|| {
                    format!(
                        "{}:{}: assignment to undeclared variable `{name}` in unit `{}`",
                        span.line, span.col, unit.name
                    )
                })?;
                let et = check_expr_collecting(prog, unit, env, expr, callees)?;
                if &et != expected {
                    return Err(format!(
                        "{}:{}: assignment to `{name}` expects `{expected:?}`, got `{et:?}`",
                        span.line, span.col
                    ));
                }
            }
            Stmt::Repeat { count, body, .. } => {
                // The body is checked in a cloned scope so `let` bindings inside
                // the loop do not leak to the surrounding block. Reassignment of
                // outer locals is still visible through the clone.
                let mut body_env = env.clone();
                let body_always_returns =
                    check_stmts(prog, unit, op, &mut body_env, body, callees)?;
                // A positive bound executes the body at least once; if every body
                // path returns, the loop itself always returns. `count == 0`
                // never executes the body, so it cannot guarantee a return.
                if *count > 0 && body_always_returns {
                    returned = true;
                }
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
            // The lexer folds `base.field[.field]` into one dotted identifier.
            if name.contains('.') {
                return resolve_field_projection(prog, unit, env, name);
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
        Expr::StructLit { name, fields } => {
            check_struct_literal(prog, unit, env, name, fields, callees)
        }
        Expr::Field { base, field } => {
            // Qualified closed-enum variant `TypeName.VariantName`.
            if let Expr::Ident(tname) = base.as_ref()
                && let Some((enum_name, _)) =
                    prog.resolve_variant(unit, &format!("{tname}.{field}"))
            {
                return Ok(TypeRef::Named(enum_name));
            }
            let base_ty = check_expr_collecting(prog, unit, env, base, callees)?;
            let TypeRef::Named(struct_name) = base_ty else {
                return Err(format!(
                    "field projection `.{field}` requires a struct, got `{base_ty:?}`"
                ));
            };
            let Some(fields) = prog.struct_fields(unit, &struct_name) else {
                return Err(format!(
                    "field projection `.{field}` requires a struct, got `TypeRef::Named({struct_name})`"
                ));
            };
            let decl = fields.iter().find(|f| &f.name == field).ok_or_else(|| {
                format!(
                    "unknown field `{field}` on struct `{struct_name}` in unit `{}`",
                    unit.name
                )
            })?;
            Ok(decl.ty.clone())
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

/// Resolve a dotted field projection `root.field[.field]` against the value
/// environment. `root` must name a struct-typed local/parameter; each segment
/// must name a declared field of the current struct.
fn resolve_field_projection(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, TypeRef>,
    dotted: &str,
) -> Result<TypeRef, String> {
    let mut segments = dotted.split('.');
    let root = segments.next().unwrap_or("");
    let root_ty = env.get(root).ok_or_else(|| {
        format!(
            "unknown identifier or variant `{root}` in unit `{}`",
            unit.name
        )
    })?;
    let mut current = root_ty.clone();
    let mut field = segments.next().unwrap_or("").to_string();
    loop {
        let TypeRef::Named(struct_name) = &current else {
            return Err(format!(
                "field projection `.{field}` requires a struct, got `{current:?}`"
            ));
        };
        let Some(fields) = prog.struct_fields(unit, struct_name) else {
            return Err(format!(
                "field projection `.{field}` requires a struct, got `{current:?}`"
            ));
        };
        let Some(decl) = fields.iter().find(|f| f.name == field) else {
            return Err(format!(
                "unknown field `{field}` on struct `{struct_name}` in unit `{}`",
                unit.name
            ));
        };
        current = decl.ty.clone();
        match segments.next() {
            Some(next) => field = next.to_string(),
            None => break,
        }
    }
    Ok(current)
}

/// Type-check a struct literal `Name { field: expr, ... }`.
/// Field names are order-independent; every declared field must be supplied
/// exactly once and each value must match the declared field type.
fn check_struct_literal(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, TypeRef>,
    name: &str,
    fields: &[(String, Expr)],
    callees: &mut Vec<String>,
) -> Result<TypeRef, String> {
    let decls = prog
        .struct_fields(unit, name)
        .ok_or_else(|| format!("unknown struct type `{name}` in unit `{}`", unit.name))?;
    let mut provided = BTreeSet::new();
    for (fname, value) in fields {
        if !provided.insert(fname.clone()) {
            return Err(format!(
                "duplicate field `{fname}` in struct literal `{name}`"
            ));
        }
        let declared = decls
            .iter()
            .find(|f| &f.name == fname)
            .ok_or_else(|| format!("unknown field `{fname}` in struct `{name}`"))?;
        let value_ty = check_expr_collecting(prog, unit, env, value, callees)?;
        if value_ty != declared.ty {
            return Err(format!(
                "struct literal `{name}` field `{fname}` expected `{:?}`, got `{value_ty:?}`",
                declared.ty
            ));
        }
    }
    for decl in decls {
        if !provided.contains(&decl.name) {
            return Err(format!(
                "struct literal `{name}` is missing field `{}`",
                decl.name
            ));
        }
    }
    Ok(TypeRef::Named(name.to_string()))
}

pub fn worst_case_path_budget(
    prog: &ResolvedProgram,
    unit: &Unit,
    op_name: &str,
    stmts: &[Stmt],
) -> Result<BudgetCost, BudgetError> {
    let mut total = BudgetCost::ZERO;
    for stmt in stmts {
        match stmt {
            Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } => {
                // Both `let` and reassignment cost one statement step plus their expression cost.
                let cost = expr_budget(prog, unit, op_name, expr)?.checked_add_steps(
                    1,
                    &unit.name,
                    op_name,
                )?;
                total = total.checked_add(cost, &unit.name, op_name)?;
            }
            Stmt::Repeat { count, body, .. } => {
                // Statically bounded iteration: the body's worst-case cost is
                // multiplied by the constant bound with checked arithmetic. The
                // `repeat` header itself is instrumented once as a single step,
                // matching `emit_stmts` in `llvm.rs` and `verify.rs`.
                let body_cost = worst_case_path_budget(prog, unit, op_name, body)?;
                let repeat_cost = body_cost
                    .checked_mul(u64::from(*count), &unit.name, op_name)?
                    .checked_add_steps(1, &unit.name, op_name)?;
                total = total.checked_add(repeat_cost, &unit.name, op_name)?;
            }
            Stmt::Return { expr, .. } => {
                let cost = expr_budget(prog, unit, op_name, expr)?.checked_add_steps(
                    1,
                    &unit.name,
                    op_name,
                )?;
                total = total.checked_add(cost, &unit.name, op_name)?;
                break;
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let cond_cost = expr_budget(prog, unit, op_name, cond)?;
                let then_cost = worst_case_path_budget(prog, unit, op_name, then_body)?;
                let else_cost = worst_case_path_budget(prog, unit, op_name, else_body)?;
                let branch_cost = then_cost.max_branch(else_cost);
                let if_cost = cond_cost
                    .checked_add_steps(1, &unit.name, op_name)?
                    .checked_add(branch_cost, &unit.name, op_name)?;
                total = total.checked_add(if_cost, &unit.name, op_name)?;
            }
        }
    }
    Ok(total)
}

pub fn expr_budget(
    prog: &ResolvedProgram,
    unit: &Unit,
    op_name: &str,
    expr: &Expr,
) -> Result<BudgetCost, BudgetError> {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Ident(_) => Ok(BudgetCost::ZERO),
        Expr::Field { base, .. } => expr_budget(prog, unit, op_name, base),
        Expr::StructLit { fields, .. } => {
            let mut total = BudgetCost::ZERO;
            for (_, value) in fields {
                let field_cost = expr_budget(prog, unit, op_name, value)?;
                total = total.checked_add(field_cost, &unit.name, op_name)?;
            }
            Ok(total)
        }
        Expr::Unary { expr, .. } => expr_budget(prog, unit, op_name, expr),
        Expr::Binary { lhs, rhs, .. } => {
            let left = expr_budget(prog, unit, op_name, lhs)?;
            let right = expr_budget(prog, unit, op_name, rhs)?;
            left.checked_add(right, &unit.name, op_name)
        }
        Expr::Call { callee, args } => {
            let mut total = BudgetCost::ZERO;
            for arg in args {
                let arg_cost = expr_budget(prog, unit, op_name, arg)?;
                total = total.checked_add(arg_cost, &unit.name, op_name)?;
            }
            if let Some(q) = prog.resolve_callee(unit, callee)
                && let Some(op) = prog.find_op(&q)
            {
                let callee_cost = BudgetCost {
                    mem_bytes: op.budget.mem_bytes,
                    steps: op.budget.steps,
                };
                total = total.checked_add(callee_cost, &unit.name, op_name)?;
            }
            Ok(total)
        }
    }
}

#[cfg(test)]
mod struct_frontend_tests {
    use super::*;
    use crate::ir::emit_canonical_ir;
    use crate::parser::parse_unit;

    fn check(src: &str) -> Result<ResolvedProgram, String> {
        let unit = parse_unit(src).expect("parse fixture");
        check_program(vec![unit])
    }

    const POLICY_SRC: &str = r#"
unit structpolicy v1
type RiskLevel = Low | Medium | High
type PolicyInput = { risk: RiskLevel, denied: bool, allowed: bool }
type PolicyDecision = { allow: bool, code: i32 }
op decide(in: PolicyInput) -> PolicyDecision
  budget mem <= 64B, steps <= 256
  trace  forbid io
  rule   when in.denied == true => out.allow == false
  rule   when in.denied == false && in.allowed == true && in.risk == Low => out.allow == true
{
  if in.denied {
    return PolicyDecision { allow: false, code: 0 };
  }
  if in.allowed {
    if in.risk == Low {
      return PolicyDecision { allow: true, code: 1 };
    }
    return PolicyDecision { allow: false, code: 2 };
  }
  return PolicyDecision { allow: false, code: 3 };
}
op code_of(code: i32) -> PolicyDecision
  budget mem <= 64B, steps <= 64
  trace  forbid io
  rule   when true => out.code == code
{
  return PolicyDecision { allow: true, code: code };
}
"#;

    #[test]
    fn struct_declaration_collects_fields_in_order() {
        let prog = check(POLICY_SRC).expect("struct fixture must check");
        let unit = &prog.units[0];
        let fields = prog
            .struct_fields(unit, "PolicyInput")
            .expect("PolicyInput fields");
        assert_eq!(fields.len(), 3);
        assert_eq!(fields[0].name, "risk");
        assert_eq!(fields[0].ty, TypeRef::Named("RiskLevel".into()));
        assert_eq!(fields[1].name, "denied");
        assert_eq!(fields[1].ty, TypeRef::Bool);
        assert_eq!(fields[2].name, "allowed");
        assert_eq!(fields[2].ty, TypeRef::Bool);
        assert!(prog.is_struct_type(unit, &TypeRef::Named("PolicyInput".into())));
        // The enum is not mistaken for a struct.
        assert!(!prog.is_struct_type(unit, &TypeRef::Named("RiskLevel".into())));
        assert_eq!(prog.enum_variants(unit, "RiskLevel").unwrap().len(), 3);
    }

    #[test]
    fn struct_literal_and_projection_check_in_body_and_rules() {
        check(POLICY_SRC).expect("body + rule projections and literals type-check");
    }

    #[test]
    fn field_projection_allowed_in_trace_predicate() {
        let src = r#"
unit t v1
type P = { ok: bool }
op f(p: P) -> i32
  budget mem <= 64B, steps <= 64
  trace when p.ok == true => forbid io
{
  return 1;
}
"#;
        check(src).expect("projection inside a trace predicate must check");
    }

    #[test]
    fn unknown_struct_field_is_rejected() {
        let src = r#"
unit t v1
type P = { a: bool }
op f(p: P) -> bool
  budget mem <= 64B, steps <= 64
{
  return p.missing;
}
"#;
        let err = check(src).expect_err("unknown field must fail");
        assert!(err.contains("unknown field `missing`"), "got: {err}");
    }

    #[test]
    fn struct_field_type_mismatch_is_rejected_with_expected_shape() {
        let src = r#"
unit struct_bad v1
type P = { denied: bool }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { denied: 1 };
}
"#;
        let err = check(src).expect_err("bool field fed an int must fail");
        assert!(err.contains("struct literal"), "got: {err}");
        assert!(err.contains("`denied`"), "got: {err}");
        assert!(err.contains("expected `Bool`"), "got: {err}");
    }

    #[test]
    fn projection_on_scalar_is_rejected() {
        let src = r#"
unit struct_proj_bad v1
op f(x: i32) -> i32
  budget mem <= 64B, steps <= 64
{
  return x.field;
}
"#;
        let err = check(src).expect_err("field projection on i32 must fail");
        assert!(err.contains("requires a struct"), "got: {err}");
    }

    #[test]
    fn missing_struct_literal_field_is_rejected() {
        let src = r#"
unit t v1
type P = { a: bool, b: i32 }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { a: true };
}
"#;
        let err = check(src).expect_err("missing field must fail");
        assert!(err.contains("missing field `b`"), "got: {err}");
    }

    #[test]
    fn unknown_struct_literal_field_is_rejected() {
        let src = r#"
unit t v1
type P = { a: bool }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { a: true, ghost: 1 };
}
"#;
        let err = check(src).expect_err("unknown literal field must fail");
        assert!(err.contains("unknown field `ghost`"), "got: {err}");
    }

    #[test]
    fn duplicate_struct_field_declaration_is_rejected() {
        let src = r#"
unit t v1
type P = { a: bool, a: i32 }
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  return 1;
}
"#;
        let err = check(src).expect_err("duplicate field must fail");
        assert!(err.contains("duplicate field `a`"), "got: {err}");
    }

    #[test]
    fn nested_struct_field_is_unsupported() {
        let src = r#"
unit t v1
type Inner = { x: i32 }
type Outer = { inner: Inner }
op f() -> i32
  budget mem <= 64B, steps <= 64
{
  return 1;
}
"#;
        let err = check(src).expect_err("struct-typed field must be rejected");
        assert!(err.contains("unsupported type `Inner`"), "got: {err}");
    }

    #[test]
    fn unknown_type_reference_is_rejected() {
        let src = r#"
unit t v1
op f(x: Nope) -> i32
  budget mem <= 64B, steps <= 64
{
  return x;
}
"#;
        let err = check(src).expect_err("unknown named type must fail");
        assert!(err.contains("unknown type `Nope`"), "got: {err}");
    }

    #[test]
    fn canonical_ir_emits_ordered_struct_fields_and_keeps_enum_shape() {
        let prog = check(POLICY_SRC).expect("check");
        let (ir, digest) = emit_canonical_ir(&prog);
        assert_eq!(digest.len(), 64, "sha-256 hex digest");
        // Struct descriptor in declaration order.
        assert!(ir.contains(
            r#"{"name": "PolicyInput", "variants": [], "kind": "struct", "fields": [{"name": "risk", "type": "RiskLevel"}, {"name": "denied", "type": "bool"}, {"name": "allowed", "type": "bool"}]}"#
        ), "IR: {ir}");
        // Enum shape remains the legacy variants-only object.
        assert!(
            ir.contains(r#"{"name": "RiskLevel", "variants": ["Low", "Medium", "High"]}"#),
            "IR: {ir}"
        );
    }
}
