//! Static type checker, `uses` DAG acyclicity checker, compositional `budget`
//! monotonic conservation checker, and `trace` effect-containment checker.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast::*;

/// Hard fail-closed caps for statically inferred `budget auto` bounds.
pub const MAX_AUTO_BUDGET_MEM_BYTES: u64 = 65_536;
pub const MAX_AUTO_BUDGET_STEPS: u64 = 4_096;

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

    fn checked_add_steps(
        self,
        extra_steps: u64,
        unit: &str,
        op: &str,
    ) -> Result<Self, BudgetError> {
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

/// Canonical nominal type identity across multi-unit programs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResolvedType {
    Bool,
    I32,
    I64,
    Enum { unit: String, name: String },
    Struct { unit: String, name: String },
}

impl ResolvedType {
    pub fn display_name(&self) -> String {
        match self {
            Self::Bool => "bool".to_string(),
            Self::I32 => "i32".to_string(),
            Self::I64 => "i64".to_string(),
            Self::Enum { unit, name } | Self::Struct { unit, name } => format!("{unit}.{name}"),
        }
    }
}

impl fmt::Display for ResolvedType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.display_name())
    }
}

/// Format a [`ResolvedType`] for diagnostics while keeping `Bool`/`I32`/`I64`
/// spellings expected by existing tests and qualifying nominal types.
fn diag_type(ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "Bool".to_string(),
        ResolvedType::I32 => "I32".to_string(),
        ResolvedType::I64 => "I64".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => {
            format!("{unit}.{name}")
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeResolveError {
    Unknown {
        unit: String,
        name: String,
    },
    Ambiguous {
        unit: String,
        name: String,
        candidates: Vec<String>,
    },
}

impl TypeResolveError {
    pub fn message(&self) -> String {
        match self {
            Self::Unknown { unit, name } => format!("unknown type `{name}` in unit `{unit}`"),
            Self::Ambiguous {
                unit,
                name,
                candidates,
            } => format!(
                "ambiguous type `{name}` in unit `{unit}`: declared in multiple `uses` units ({})",
                candidates.join(", ")
            ),
        }
    }
}

impl fmt::Display for TypeResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for TypeResolveError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallCycle {
    pub cycle: Vec<String>,
}

impl CallCycle {
    pub fn message(&self) -> String {
        format!("cyclic op call graph: {}", self.cycle.join(" -> "))
    }
}

impl fmt::Display for CallCycle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for CallCycle {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceConsistencyError {
    Contradictory {
        unit: String,
        op: String,
        target: String,
    },
    SelfOrder {
        unit: String,
        op: String,
        target: String,
    },
    UnsupportedOnExtern {
        unit: String,
        op: String,
        clause: String,
    },
}

impl TraceConsistencyError {
    pub fn message(&self) -> String {
        match self {
            Self::Contradictory { unit, op, target } => format!(
                "contradictory trace clauses in `{unit}.{op}`: cannot both unconditionally `forbid {target}` and `require {target}`"
            ),
            Self::SelfOrder { unit, op, target } => {
                format!("invalid self-order trace clause in `{unit}.{op}`: `{target} -> {target}`")
            }
            Self::UnsupportedOnExtern { unit, op, clause } => {
                format!("unsupported trace `{clause}` clause on extern op `{unit}.{op}`")
            }
        }
    }
}

impl fmt::Display for TraceConsistencyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for TraceConsistencyError {}

pub fn check_op_budget(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
) -> Result<BudgetCost, BudgetError> {
    match &op.body {
        OpBody::Native(stmts) => {
            let required = worst_case_path_budget(prog, unit, &op.name, stmts)?;
            if !op.budget_auto {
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
            }
            Ok(required)
        }
        OpBody::ExternC { .. } | OpBody::ExternExec { .. } => Ok(BudgetCost {
            mem_bytes: op.budget.mem_bytes,
            steps: op.budget.steps,
        }),
    }
}

fn format_budget_diagnostic(span: Span, err: &BudgetError, tight: Option<BudgetCost>) -> String {
    match err {
        BudgetError::Overflow { .. } => format!("{}:{}: {}", span.line, span.col, err.message()),
        BudgetError::UnderDeclared {
            dimension,
            required,
            ..
        } => {
            let base = format!(
                "{}:{}: {} (worst-case path {dimension} {required})",
                span.line,
                span.col,
                err.message()
            );
            match tight {
                Some(bound) => format!(
                    "{base}; hint: minimum tight budget is `budget mem <= {}B, steps <= {}` (or use `budget auto`)",
                    bound.mem_bytes, bound.steps
                ),
                None => base,
            }
        }
    }
}

/// Deterministic callee-before-caller order across the acyclic op call graph.
/// Assumes `check_call_graph_dag` already accepted the program.
fn op_dependency_order(prog: &ResolvedProgram) -> Vec<String> {
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for unit in &prog.units {
        for op in &unit.ops {
            let qname = format!("{}.{}", unit.name, op.name);
            let mut edges = BTreeSet::new();
            if let OpBody::Native(stmts) = &op.body {
                collect_resolved_stmt_callees(prog, unit, stmts, &mut edges);
            }
            graph.insert(qname, edges);
        }
    }
    let mut state: BTreeMap<String, u8> = BTreeMap::new();
    let mut order = Vec::new();
    for root in graph.keys() {
        if state.get(root).copied().unwrap_or(0) != 0 {
            continue;
        }
        let root_callees: Vec<String> = graph
            .get(root)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        state.insert(root.clone(), 1);
        let mut stack: Vec<(String, Vec<String>, usize)> = vec![(root.clone(), root_callees, 0)];
        while let Some((_node, callees, idx)) = stack.last_mut() {
            if *idx < callees.len() {
                let callee = callees[*idx].clone();
                *idx += 1;
                if state.get(&callee).copied().unwrap_or(0) == 0 {
                    let next: Vec<String> = graph
                        .get(&callee)
                        .map(|s| s.iter().cloned().collect())
                        .unwrap_or_default();
                    state.insert(callee.clone(), 1);
                    stack.push((callee, next, 0));
                }
            } else {
                let (done, _, _) = stack.pop().expect("non-empty DFS stack");
                state.insert(done.clone(), 2);
                order.push(done);
            }
        }
    }
    order
}

fn materialize_auto_budgets(prog: &mut ResolvedProgram) -> Result<(), String> {
    for qname in op_dependency_order(prog) {
        let Some((uname, op_idx)) = prog.op_index.get(&qname).cloned() else {
            continue;
        };
        let Some(unit_pos) = prog.units.iter().position(|u| u.name == uname) else {
            continue;
        };
        let unit = prog.units[unit_pos].clone();
        let op = unit.ops[op_idx].clone();
        if !op.budget_auto {
            continue;
        }
        let required = match &op.body {
            OpBody::Native(stmts) => worst_case_path_budget(prog, &unit, &op.name, stmts)
                .map_err(|err| format_budget_diagnostic(op.span, &err, None))?,
            OpBody::ExternC { .. } | OpBody::ExternExec { .. } => {
                return Err(format!(
                    "{}:{}: `budget auto` cannot be statically inferred for extern op `{}.{}`; declare an explicit `budget mem <= ..., steps <= ...`",
                    op.span.line, op.span.col, unit.name, op.name
                ));
            }
        };
        if required.mem_bytes > MAX_AUTO_BUDGET_MEM_BYTES || required.steps > MAX_AUTO_BUDGET_STEPS
        {
            return Err(format!(
                "{}:{}: `budget auto` on `{}.{}` exceeds hard safety cap: inferred mem <= {}B, steps <= {} (max auto budget mem <= {}B, steps <= {}); reduce worst-case work or declare an explicit budget",
                op.span.line,
                op.span.col,
                unit.name,
                op.name,
                required.mem_bytes,
                required.steps,
                MAX_AUTO_BUDGET_MEM_BYTES,
                MAX_AUTO_BUDGET_STEPS
            ));
        }
        prog.units[unit_pos].ops[op_idx].budget = Budget {
            mem_bytes: required.mem_bytes,
            steps: required.steps,
        };
    }
    Ok(())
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
    pub fn c_symbol_table(&self) -> CSymbolTable {
        c_symbol_table_for_units(&self.units)
    }

    pub fn find_op(&self, qname: &str) -> Option<&OpDecl> {
        let (uname, idx) = self.op_index.get(qname)?;
        self.units
            .iter()
            .find(|u| &u.name == uname)
            .and_then(|u| u.ops.get(*idx))
    }

    fn find_unit(&self, name: &str) -> Option<&Unit> {
        self.units.iter().find(|u| u.name == name)
    }

    pub fn resolve_match_pattern(
        &self,
        unit: &Unit,
        enum_unit: &str,
        enum_name: &str,
        pat: &MatchPat,
    ) -> Result<Option<(usize, String)>, String> {
        match pat {
            MatchPat::Wildcard { .. } => Ok(None),
            MatchPat::Variant {
                type_name,
                variant,
                span,
            } => {
                if let Some(tn) = type_name {
                    let resolved = self
                        .resolve_type(unit, &TypeRef::Named(tn.clone()))
                        .map_err(|e| format!("{}:{}: {}", span.line, span.col, e.message()))?;
                    match resolved {
                        ResolvedType::Enum {
                            unit: ref u,
                            name: ref n,
                        } if u == enum_unit && n == enum_name => {}
                        other => {
                            return Err(format!(
                                "{}:{}: match pattern type `{}` does not match scrutinee enum `{enum_unit}.{enum_name}`",
                                span.line,
                                span.col,
                                diag_type(&other)
                            ));
                        }
                    }
                }
                let variants = self
                    .enums
                    .get(&(enum_unit.to_string(), enum_name.to_string()))
                    .ok_or_else(|| format!("unknown enum `{enum_unit}.{enum_name}`"))?;
                if let Some(idx) = variants.iter().position(|v| v == variant) {
                    Ok(Some((idx, variant.clone())))
                } else {
                    Err(format!(
                        "{}:{}: unknown variant `{variant}` for enum `{enum_unit}.{enum_name}`",
                        span.line, span.col
                    ))
                }
            }
        }
    }

    pub fn resolve_type(
        &self,
        unit: &Unit,
        ty: &TypeRef,
    ) -> Result<ResolvedType, TypeResolveError> {
        match ty {
            TypeRef::Bool => Ok(ResolvedType::Bool),
            TypeRef::I32 => Ok(ResolvedType::I32),
            TypeRef::I64 => Ok(ResolvedType::I64),
            TypeRef::Named(name) => {
                let local_key = (unit.name.clone(), name.clone());
                if self.enums.contains_key(&local_key) {
                    return Ok(ResolvedType::Enum {
                        unit: unit.name.clone(),
                        name: name.clone(),
                    });
                }
                if self.structs.contains_key(&local_key) {
                    return Ok(ResolvedType::Struct {
                        unit: unit.name.clone(),
                        name: name.clone(),
                    });
                }
                let mut matches: BTreeMap<String, ResolvedType> = BTreeMap::new();
                for dep in &unit.uses {
                    if dep == &unit.name {
                        continue;
                    }
                    let key = (dep.clone(), name.clone());
                    if self.enums.contains_key(&key) {
                        matches.insert(
                            dep.clone(),
                            ResolvedType::Enum {
                                unit: dep.clone(),
                                name: name.clone(),
                            },
                        );
                    } else if self.structs.contains_key(&key) {
                        matches.insert(
                            dep.clone(),
                            ResolvedType::Struct {
                                unit: dep.clone(),
                                name: name.clone(),
                            },
                        );
                    }
                }
                match matches.len() {
                    0 => Err(TypeResolveError::Unknown {
                        unit: unit.name.clone(),
                        name: name.clone(),
                    }),
                    1 => Ok(matches.into_values().next().unwrap()),
                    _ => Err(TypeResolveError::Ambiguous {
                        unit: unit.name.clone(),
                        name: name.clone(),
                        candidates: matches.into_keys().collect(),
                    }),
                }
            }
        }
    }

    pub fn enum_variants(&self, unit: &Unit, ty_name: &str) -> Option<&Vec<String>> {
        match self.resolve_type(unit, &TypeRef::Named(ty_name.to_string())) {
            Ok(ResolvedType::Enum { unit: owner, name }) => self.enums.get(&(owner, name)),
            _ => None,
        }
    }

    /// Struct fields visible from `unit` (declared locally or unambiguously in a `uses` unit).
    pub fn struct_fields(&self, unit: &Unit, ty_name: &str) -> Option<&Vec<FieldDecl>> {
        match self.resolve_type(unit, &TypeRef::Named(ty_name.to_string())) {
            Ok(ResolvedType::Struct { unit: owner, name }) => self.structs.get(&(owner, name)),
            _ => None,
        }
    }

    /// `true` when `ty` names a product struct visible from `unit`.
    pub fn is_struct_type(&self, unit: &Unit, ty: &TypeRef) -> bool {
        matches!(self.resolve_type(unit, ty), Ok(ResolvedType::Struct { .. }))
    }

    /// Owning unit name of a visible struct type (`unit` itself or an unambiguous
    /// `uses` dependency), used for deterministic C/LLVM type naming across units.
    pub fn struct_owner<'a>(&'a self, unit: &'a Unit, ty_name: &str) -> Option<&'a str> {
        match self.resolve_type(unit, &TypeRef::Named(ty_name.to_string())) {
            Ok(ResolvedType::Struct { unit: owner, name }) => self
                .structs
                .get_key_value(&(owner, name))
                .map(|((u, _), _)| u.as_str()),
            _ => None,
        }
    }

    pub fn resolve_variant_resolved(
        &self,
        unit: &Unit,
        ident: &str,
    ) -> Option<(ResolvedType, i32)> {
        // Qualified `TypeName.VariantName` form.
        if let Some((tname, vname)) = ident.split_once('.') {
            return match self.resolve_type(unit, &TypeRef::Named(tname.to_string())) {
                Ok(ResolvedType::Enum { unit: owner, name }) => {
                    let vs = self.enums.get(&(owner.clone(), name.clone()))?;
                    let pos = vs.iter().position(|v| v == vname)?;
                    Some((ResolvedType::Enum { unit: owner, name }, pos as i32))
                }
                _ => None,
            };
        }
        // Unqualified `VariantName` form (accepted iff unique across visible non-shadowed types).
        let local_types: BTreeSet<&str> = self
            .enums
            .keys()
            .chain(self.structs.keys())
            .filter(|(u, _)| u == &unit.name)
            .map(|(_, t)| t.as_str())
            .collect();
        let mut matches: Vec<(ResolvedType, i32)> = Vec::new();
        for ((u, tname), vs) in &self.enums {
            if u == &unit.name
                && let Some(pos) = vs.iter().position(|v| v == ident)
            {
                matches.push((
                    ResolvedType::Enum {
                        unit: u.clone(),
                        name: tname.clone(),
                    },
                    pos as i32,
                ));
            }
        }
        let unique_deps: BTreeSet<&str> = unit
            .uses
            .iter()
            .map(String::as_str)
            .filter(|dep| *dep != unit.name)
            .collect();
        for dep in unique_deps {
            for ((u, tname), vs) in &self.enums {
                if u == dep
                    && !local_types.contains(tname.as_str())
                    && let Some(pos) = vs.iter().position(|v| v == ident)
                {
                    matches.push((
                        ResolvedType::Enum {
                            unit: u.clone(),
                            name: tname.clone(),
                        },
                        pos as i32,
                    ));
                }
            }
        }
        if matches.len() == 1 {
            Some(matches.remove(0))
        } else {
            None
        }
    }

    /// Return sorted enum names matching an unqualified variant when it is
    /// ambiguous (matches 2+ visible enums) so diagnostics can suggest `Type.Variant`.
    pub(crate) fn ambiguous_variant_enums(&self, unit: &Unit, ident: &str) -> Vec<String> {
        if ident.contains('.') {
            return Vec::new();
        }
        let local_types: BTreeSet<&str> = self
            .enums
            .keys()
            .chain(self.structs.keys())
            .filter(|(u, _)| u == &unit.name)
            .map(|(_, t)| t.as_str())
            .collect();
        let mut names = BTreeSet::new();
        for ((u, tname), vs) in &self.enums {
            if u == &unit.name && vs.iter().any(|v| v == ident) {
                names.insert(tname.clone());
            }
        }
        let unique_deps: BTreeSet<&str> = unit
            .uses
            .iter()
            .map(String::as_str)
            .filter(|dep| *dep != unit.name)
            .collect();
        for dep in unique_deps {
            for ((u, tname), vs) in &self.enums {
                if u == dep
                    && !local_types.contains(tname.as_str())
                    && vs.iter().any(|v| v == ident)
                {
                    names.insert(tname.clone());
                }
            }
        }
        if names.len() > 1 {
            names.into_iter().collect()
        } else {
            Vec::new()
        }
    }

    pub fn check_call_graph_dag(&self) -> Result<(), CallCycle> {
        let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for unit in &self.units {
            for op in &unit.ops {
                let qname = format!("{}.{}", unit.name, op.name);
                let mut edges = BTreeSet::new();
                if let OpBody::Native(stmts) = &op.body {
                    collect_resolved_stmt_callees(self, unit, stmts, &mut edges);
                }
                graph.insert(qname, edges);
            }
        }

        // 0 = unvisited, 1 = visiting, 2 = done. Iterative explicit-stack DFS
        // so deep (thousands of ops) call chains never overflow the host stack.
        let mut state: BTreeMap<String, u8> = BTreeMap::new();
        for root in graph.keys() {
            if state.get(root).copied().unwrap_or(0) != 0 {
                continue;
            }
            let root_callees: Vec<String> = graph
                .get(root)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            state.insert(root.clone(), 1);
            let mut stack: Vec<(String, Vec<String>, usize)> =
                vec![(root.clone(), root_callees, 0)];
            while let Some((_node, callees, idx)) = stack.last_mut() {
                if *idx < callees.len() {
                    let callee = callees[*idx].clone();
                    *idx += 1;
                    match state.get(&callee).copied().unwrap_or(0) {
                        2 => continue,
                        1 => {
                            let pos = stack
                                .iter()
                                .position(|(n, _, _)| n == &callee)
                                .unwrap_or(stack.len());
                            let mut cycle: Vec<String> =
                                stack[pos..].iter().map(|(n, _, _)| n.clone()).collect();
                            cycle.push(callee);
                            return Err(CallCycle { cycle });
                        }
                        _ => {
                            state.insert(callee.clone(), 1);
                            let next: Vec<String> = graph
                                .get(&callee)
                                .map(|s| s.iter().cloned().collect())
                                .unwrap_or_default();
                            stack.push((callee, next, 0));
                        }
                    }
                } else {
                    let (done, _, _) = stack.pop().expect("non-empty DFS stack");
                    state.insert(done, 2);
                }
            }
        }
        Ok(())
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

pub fn is_i64_mul_div_builtin(name: &str) -> bool {
    matches!(name, "i64_mul_div_floor" | "i64_mul_div_ceil")
}

/// Built-in `i64_min`/`i64_max`/`i64_clamp`/`i64_{add,sub,abs,uadd,usub}_sat`
/// and their `i32` counterparts: `(arity, scalar type)`. Desugared into
/// `Stmt::If` in op bodies (and shadowable by user-defined ops of the same name).
fn desugared_body_builtin(name: &str) -> Option<(usize, ResolvedType)> {
    match name {
        "i64_min" | "i64_max" | "i64_add_sat" | "i64_sub_sat" | "i64_uadd_sat" | "i64_usub_sat" => {
            Some((2, ResolvedType::I64))
        }
        "i64_clamp" => Some((3, ResolvedType::I64)),
        "i64_abs_sat" => Some((1, ResolvedType::I64)),
        "i32_min" | "i32_max" | "i32_add_sat" | "i32_sub_sat" => Some((2, ResolvedType::I32)),
        "i32_clamp" => Some((3, ResolvedType::I32)),
        "i32_abs_sat" => Some((1, ResolvedType::I32)),
        _ => None,
    }
}

/// Built-in unsigned bit-pattern comparison builtins (`(BinOp, arg scalar type)`).
/// Usable in op bodies, `rule` predicates, `trace when` conditions, and
/// `protocol` invariants; shadowable by user-defined ops of the same name.
fn unsigned_cmp_builtin(name: &str) -> Option<(BinOp, ResolvedType)> {
    match name {
        "i64_ult" => Some((BinOp::Lt, ResolvedType::I64)),
        "i64_ule" => Some((BinOp::Le, ResolvedType::I64)),
        "i64_ugt" => Some((BinOp::Gt, ResolvedType::I64)),
        "i64_uge" => Some((BinOp::Ge, ResolvedType::I64)),
        "i32_ult" => Some((BinOp::Lt, ResolvedType::I32)),
        "i32_ule" => Some((BinOp::Le, ResolvedType::I32)),
        "i32_ugt" => Some((BinOp::Gt, ResolvedType::I32)),
        "i32_uge" => Some((BinOp::Ge, ResolvedType::I32)),
        _ => None,
    }
}

/// Lower unsigned two's-complement comparison on `lhs`, `rhs` to pure linear QF_LIA.
fn build_unsigned_cmp_expr(cmp_op: BinOp, arg_ty: &ResolvedType, lhs: Expr, rhs: Expr) -> Expr {
    let zero = if matches!(arg_ty, ResolvedType::I32) {
        Expr::Int(0)
    } else {
        Expr::Int64(0)
    };
    let bin = |op: BinOp, l: Expr, r: Expr| Expr::Binary {
        op,
        lhs: Box::new(l),
        rhs: Box::new(r),
    };
    let sign_diff = match cmp_op {
        BinOp::Lt | BinOp::Le => bin(
            BinOp::And,
            bin(BinOp::Ge, lhs.clone(), zero.clone()),
            bin(BinOp::Lt, rhs.clone(), zero.clone()),
        ),
        BinOp::Gt | BinOp::Ge => bin(
            BinOp::And,
            bin(BinOp::Lt, lhs.clone(), zero.clone()),
            bin(BinOp::Ge, rhs.clone(), zero.clone()),
        ),
        _ => unreachable!("unsigned comparison op"),
    };
    let same_sign = bin(
        BinOp::Eq,
        bin(BinOp::Lt, lhs.clone(), zero.clone()),
        bin(BinOp::Lt, rhs.clone(), zero),
    );
    bin(
        BinOp::Or,
        sign_diff,
        bin(BinOp::And, same_sign, bin(cmp_op, lhs, rhs)),
    )
}

const C_RESERVED_ORDINARY: &[&str] = &[
    "main",
    "cairn_rt_reset",
    "cairn_rt_step",
    "cairn_rt_trace",
    "cairn_rt_extern_budget",
    "cairn_rt_extern_fail",
    "cairn_rt_suspend_rule_effects",
    "cairn_rt_resume_rule_effects",
    "cairn_rt_exec",
    "cairn_i32_div",
    "cairn_i32_rem",
    "cairn_i64_div",
    "cairn_i64_rem",
    "cairn_u32_to_i32",
    "cairn_u64_to_i64",
    "__cairn_sdiv",
    "__cairn_sdiv64",
    "__cairn_srem",
    "__cairn_srem64",
    "TRACE_NAMES",
    "TRACE_IS_IO",
];

fn alloc_unique_c_name(base: &str, used: &mut BTreeSet<String>) -> String {
    let mut cand = base.to_string();
    let mut n = 2usize;
    while !used.insert(cand.clone()) {
        cand = format!("{base}__{n}");
        n += 1;
    }
    cand
}

/// Program-wide deterministic, injective C/LLVM symbol and macro table.
///
/// Preserves legacy `cairn_<unit>__<op>`, `cairn_<unit>_<Type>`,
/// `cairn_extwrap_<unit>__<op>`, `cairn_eq_<tbase>`, and
/// `CAIRN_<UNIT>_<TYPE>_<VARIANT>` spellings whenever they are collision-free,
/// and disambiguates collisions deterministically across unit dot/underscore
/// boundaries, cross-boundary type/op names, and case-colliding macros.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CSymbolTable {
    pub ops: BTreeMap<(String, String), String>,
    pub types: BTreeMap<(String, String), String>,
    pub extern_wrappers: BTreeMap<(String, String), String>,
    pub struct_eqs: BTreeMap<(String, String), String>,
    pub enum_macros: BTreeMap<(String, String, String), String>,
}

impl CSymbolTable {
    pub fn op_symbol(&self, unit_name: &str, op_name: &str) -> String {
        self.ops
            .get(&(unit_name.to_string(), op_name.to_string()))
            .cloned()
            .unwrap_or_else(|| format!("cairn_{}__{}", unit_name.replace('.', "_"), op_name))
    }

    pub fn type_name(&self, unit_name: &str, type_name: &str) -> String {
        self.types
            .get(&(unit_name.to_string(), type_name.to_string()))
            .cloned()
            .unwrap_or_else(|| format!("cairn_{}_{}", unit_name.replace('.', "_"), type_name))
    }

    pub fn extern_wrapper(&self, unit_name: &str, op_name: &str) -> String {
        self.extern_wrappers
            .get(&(unit_name.to_string(), op_name.to_string()))
            .cloned()
            .unwrap_or_else(|| {
                format!("cairn_extwrap_{}__{}", unit_name.replace('.', "_"), op_name)
            })
    }

    pub fn struct_eq_helper(&self, unit_name: &str, type_name: &str) -> String {
        self.struct_eqs
            .get(&(unit_name.to_string(), type_name.to_string()))
            .cloned()
            .unwrap_or_else(|| format!("cairn_eq_{}", self.type_name(unit_name, type_name)))
    }

    pub fn enum_macro(&self, unit_name: &str, type_name: &str, variant: &str) -> String {
        self.enum_macros
            .get(&(
                unit_name.to_string(),
                type_name.to_string(),
                variant.to_string(),
            ))
            .cloned()
            .unwrap_or_else(|| {
                format!(
                    "CAIRN_{}_{}_{}",
                    unit_name.replace('.', "_").to_uppercase(),
                    type_name.to_uppercase(),
                    variant.to_uppercase()
                )
            })
    }
}

pub fn c_symbol_table_for_units(units: &[Unit]) -> CSymbolTable {
    let mut used_ordinary: BTreeSet<String> = C_RESERVED_ORDINARY
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut ops = BTreeMap::new();
    let mut native_ops: Vec<(&str, &OpDecl)> = Vec::new();
    let mut extern_c_ops: Vec<(&str, &str)> = Vec::new();
    let mut all_types: Vec<(&str, &TypeDecl)> = Vec::new();

    for u in units {
        for td in &u.types {
            all_types.push((u.name.as_str(), td));
            if let Some(fields) = td.fields() {
                for f in fields {
                    used_ordinary.insert(crate::llvm::c_ident(&f.name));
                }
            }
        }
        for op in &u.ops {
            for p in &op.params {
                used_ordinary.insert(crate::llvm::c_ident(&p.name));
            }
            match &op.body {
                OpBody::ExternC { symbol } => {
                    used_ordinary.insert(symbol.clone());
                    ops.insert((u.name.clone(), op.name.clone()), symbol.clone());
                    extern_c_ops.push((u.name.as_str(), op.name.as_str()));
                }
                OpBody::Native(_) | OpBody::ExternExec { .. } => {
                    native_ops.push((u.name.as_str(), op));
                }
            }
        }
    }

    native_ops.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.name.cmp(&b.1.name)));
    for (uname, op) in native_ops {
        let base = c_symbol_for(uname, op);
        let sym = alloc_unique_c_name(&base, &mut used_ordinary);
        ops.insert((uname.to_string(), op.name.clone()), sym);
    }

    all_types.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.name.cmp(&b.1.name)));
    let mut types = BTreeMap::new();
    for (uname, td) in &all_types {
        let base = format!("cairn_{}_{}", uname.replace('.', "_"), td.name);
        let tname = alloc_unique_c_name(&base, &mut used_ordinary);
        types.insert(((*uname).to_string(), td.name.clone()), tname);
    }

    extern_c_ops.sort_unstable();
    let mut extern_wrappers = BTreeMap::new();
    for (uname, oname) in extern_c_ops {
        let base = format!("cairn_extwrap_{}__{}", uname.replace('.', "_"), oname);
        let wname = alloc_unique_c_name(&base, &mut used_ordinary);
        extern_wrappers.insert((uname.to_string(), oname.to_string()), wname);
    }

    let mut struct_eqs = BTreeMap::new();
    for (uname, td) in &all_types {
        if td.fields().is_some() {
            let tbase = &types[&((*uname).to_string(), td.name.clone())];
            let eq_name = alloc_unique_c_name(&format!("cairn_eq_{tbase}"), &mut used_ordinary);
            struct_eqs.insert(((*uname).to_string(), td.name.clone()), eq_name);
        }
    }

    let mut used_macros = used_ordinary;
    used_macros.insert("CAIRN_GENERATED_H".to_string());
    let mut enum_macros = BTreeMap::new();
    for (uname, td) in &all_types {
        if let TypeKind::Enum { variants } = &td.kind {
            let uprefix = uname.replace('.', "_").to_uppercase();
            let tupper = td.name.to_uppercase();
            for v in variants {
                let base = format!("CAIRN_{uprefix}_{tupper}_{}", v.to_uppercase());
                let mname = alloc_unique_c_name(&base, &mut used_macros);
                enum_macros.insert(((*uname).to_string(), td.name.clone(), v.clone()), mname);
            }
        }
    }

    CSymbolTable {
        ops,
        types,
        extern_wrappers,
        struct_eqs,
        enum_macros,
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

fn reject_dotted_decl_name(kind: &str, name: &str, span: Span) -> Result<(), String> {
    if name.contains('.') {
        return Err(format!(
            "{}:{}: invalid {kind} name `{name}`: dotted identifiers are only allowed in unit names and qualified references",
            span.line, span.col
        ));
    }
    Ok(())
}

fn reject_builtin_decl_name(kind: &str, name: &str, span: Span) -> Result<(), String> {
    if matches!(name, "i32" | "i64" | "bool" | "true" | "false") {
        return Err(format!(
            "{}:{}: invalid {kind} name `{name}`: collides with built-in primitive/cast keyword",
            span.line, span.col
        ));
    }
    Ok(())
}

fn trace_clause_eq(a: &TraceClause, b: &TraceClause) -> bool {
    match (a, b) {
        (TraceClause::Forbid { target: x, .. }, TraceClause::Forbid { target: y, .. })
        | (TraceClause::Require { target: x, .. }, TraceClause::Require { target: y, .. }) => {
            x == y
        }
        (
            TraceClause::Order {
                first: af,
                second: as_,
                ..
            },
            TraceClause::Order {
                first: bf,
                second: bs,
                ..
            },
        ) => af == bf && as_ == bs,
        (
            TraceClause::When {
                cond: ac,
                clauses: al,
                ..
            },
            TraceClause::When {
                cond: bc,
                clauses: bl,
                ..
            },
        ) => {
            ac == bc
                && al.len() == bl.len()
                && al.iter().zip(bl).all(|(x, y)| trace_clause_eq(x, y))
        }
        _ => false,
    }
}

type ConstMap = BTreeMap<(String, String), ConstVal>;

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstVal {
    Bool(bool),
    I32(i32),
    I64(i64),
    Enum(String, String, String),
    Struct {
        unit: String,
        name: String,
        fields: BTreeMap<String, ConstVal>,
    },
}

impl ConstVal {
    fn ty(&self) -> ResolvedType {
        match self {
            Self::Bool(_) => ResolvedType::Bool,
            Self::I32(_) => ResolvedType::I32,
            Self::I64(_) => ResolvedType::I64,
            Self::Enum(u, n, _) => ResolvedType::Enum {
                unit: u.clone(),
                name: n.clone(),
            },
            Self::Struct { unit, name, .. } => ResolvedType::Struct {
                unit: unit.clone(),
                name: name.clone(),
            },
        }
    }
    fn to_lit(&self) -> Expr {
        match self {
            Self::Bool(b) => Expr::Bool(*b),
            Self::I32(n) => Expr::Int(*n),
            Self::I64(n) => Expr::Int64(*n),
            Self::Enum(_, n, v) => Expr::Field {
                base: Box::new(Expr::Ident(n.clone())),
                field: v.clone(),
            },
            Self::Struct { name, fields, .. } => Expr::StructLit {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.to_lit()))
                    .collect(),
                spread: None,
            },
        }
    }
}

fn dotted_parts(mut cur: &Expr) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    while let Expr::Field { base, field } = cur {
        parts.push(field.as_str());
        cur = base;
    }
    let Expr::Ident(s) = cur else { return None };
    parts.push(s.as_str());
    parts.reverse();
    Some(parts)
}

fn is_enum_prefix(
    prog: &ResolvedProgram,
    unit: &Unit,
    parts: &[&str],
    has: &dyn Fn(&str, &str) -> bool,
) -> bool {
    parts.len() == 2
        && !has(&unit.name, parts[0])
        && matches!(
            prog.resolve_type(unit, &TypeRef::Named(parts[0].into())),
            Ok(ResolvedType::Enum { .. })
        )
}

fn resolve_const(
    prog: &ResolvedProgram,
    unit: &Unit,
    parts: &[&str],
    has: &dyn Fn(&str, &str) -> bool,
    sp: Span,
) -> Result<Option<(String, String)>, String> {
    let (ln, col, un) = (sp.line, sp.col, unit.name.as_str());
    if parts.len() > 1 {
        let (p, leaf) = (parts[..parts.len() - 1].join("."), parts[parts.len() - 1]);
        if p != un && !unit.uses.contains(&p) {
            return Ok(None);
        }
        if has(&p, leaf) {
            return Ok(Some((p, leaf.into())));
        }
        if (parts.len() == 2 && has(un, parts[0])) || is_enum_prefix(prog, unit, parts, has) {
            return Ok(None);
        }
        return Err(format!("{ln}:{col}: unknown const `{p}.{leaf}` in `{un}`"));
    }
    let name = parts[0];
    if has(un, name) {
        return Ok(Some((un.into(), name.into())));
    }
    if prog
        .enums
        .iter()
        .any(|((u, _), vs)| u == un && vs.iter().any(|v| v == name))
    {
        return Ok(None);
    }
    let deps: BTreeSet<&str> = unit
        .uses
        .iter()
        .map(String::as_str)
        .filter(|d| *d != un && has(d, name))
        .collect();
    if deps.len() > 1 {
        return Err(format!(
            "{ln}:{col}: ambiguous const `{name}` in `{un}` ({})",
            deps.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    let Some(&dep) = deps.first() else {
        return Ok(None);
    };
    if prog.resolve_variant_resolved(unit, name).is_some()
        || !prog.ambiguous_variant_enums(unit, name).is_empty()
    {
        return Err(format!(
            "{ln}:{col}: ambiguous `{name}` in `{un}`: `{dep}.{name}` vs variant"
        ));
    }
    Ok(Some((dep.into(), name.into())))
}

fn lookup_const_path<'c>(
    prog: &ResolvedProgram,
    unit: &Unit,
    consts: &'c ConstMap,
    parts: &[&str],
    sp: Span,
) -> Result<Option<&'c ConstVal>, String> {
    let has = |u: &str, c: &str| consts.contains_key(&(u.into(), c.into()));
    if let Some(k) = resolve_const(prog, unit, parts, &has, sp)? {
        return Ok(Some(&consts[&k]));
    }
    if parts.len() >= 2
        && !is_enum_prefix(prog, unit, parts, &has)
        && let Some(k) = resolve_const(prog, unit, &parts[..parts.len() - 1], &has, sp)?
    {
        let field = parts[parts.len() - 1];
        return match &consts[&k] {
            ConstVal::Struct { name, fields, .. } => fields.get(field).map(Some).ok_or_else(|| {
                format!(
                    "{}:{}: unknown field `{field}` on struct `{name}`",
                    sp.line, sp.col
                )
            }),
            other => Err(format!(
                "{}:{}: field projection `.{field}` requires a struct, got `{}`",
                sp.line,
                sp.col,
                diag_type(&other.ty())
            )),
        };
    }
    Ok(None)
}

fn resolve_bound_const(
    prog: &ResolvedProgram,
    unit: &Unit,
    consts: &ConstMap,
    parts: &[String],
    sp: Span,
    is_proto: bool,
) -> Result<u32, String> {
    let (kind, min, max) = if is_proto {
        ("protocol", 1, 32)
    } else {
        ("repeat", 0, i64::from(u32::MAX))
    };
    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
    let path = parts.join(".");
    let cv = lookup_const_path(prog, unit, consts, &refs, sp)?.ok_or_else(|| {
        format!(
            "{}:{}: unknown const `{path}` in `{}`",
            sp.line, sp.col, unit.name
        )
    })?;
    let val = match cv {
        ConstVal::I32(n) => i64::from(*n),
        ConstVal::I64(n) => *n,
        other => {
            return Err(format!(
                "{}:{}: {kind} bound const `{path}` must have integer type (`i32` or `i64`), got `{}`",
                sp.line,
                sp.col,
                diag_type(&other.ty())
            ));
        }
    };
    if !(min..=max).contains(&val) {
        return Err(format!(
            "{}:{}: {kind} bound const `{path}` must be in {min}..={max}, got {val}",
            sp.line, sp.col
        ));
    }
    Ok(val as u32)
}

fn match_pats_from_exprs(exprs: &[Expr], span: Span) -> Result<Vec<MatchPat>, String> {
    let invalid = || format!("{}:{}: invalid match pattern", span.line, span.col);
    exprs
        .iter()
        .map(|expr| match expr {
            Expr::Ident(name) if name == "_" => Ok(MatchPat::Wildcard { span }),
            Expr::Ident(name) => Ok(MatchPat::Variant {
                type_name: None,
                variant: name.clone(),
                span,
            }),
            Expr::Field { base, field } => match base.as_ref() {
                Expr::Ident(ty) => Ok(MatchPat::Variant {
                    type_name: Some(ty.clone()),
                    variant: field.clone(),
                    span,
                }),
                _ => Err(invalid()),
            },
            _ => Err(invalid()),
        })
        .collect()
}

struct ConstEval<'a> {
    prog: &'a ResolvedProgram,
    decls: BTreeMap<(String, String), &'a ConstDecl>,
    vals: ConstMap,
    stack: Vec<(String, String)>,
}

fn check_const_spread(
    prog: &ResolvedProgram,
    unit: &Unit,
    name: &str,
    cv: &ConstVal,
    path: &str,
    sp: Span,
) -> Result<BTreeMap<String, ConstVal>, String> {
    let want = prog
        .resolve_type(unit, &TypeRef::Named(name.into()))
        .map_err(|e| format!("{}:{}: {}", sp.line, sp.col, e.message()))?;
    match cv {
        ConstVal::Struct { fields, .. } if cv.ty() == want => Ok(fields.clone()),
        _ => Err(format!(
            "{}:{}: struct update `..{path}` in `{name}` expected `{}`, got `{}`",
            sp.line,
            sp.col,
            diag_type(&want),
            diag_type(&cv.ty())
        )),
    }
}

impl<'a> ConstEval<'a> {
    fn new(prog: &'a ResolvedProgram) -> Result<Self, String> {
        let mut decls = BTreeMap::new();
        for u in &prog.units {
            for cd in &u.consts {
                let (ln, col, cn, un) = (cd.span.line, cd.span.col, &cd.name, &u.name);
                reject_dotted_decl_name("const", cn, cd.span)?;
                reject_builtin_decl_name("const", cn, cd.span)?;
                if prog
                    .enums
                    .iter()
                    .any(|((eu, _), vs)| eu == un && vs.iter().any(|v| v == cn))
                {
                    return Err(format!(
                        "{ln}:{col}: const `{cn}` collides with enum variant"
                    ));
                }
                validate_type_ref(prog, u, &cd.ty, cd.span)?;
                if decls.insert((un.clone(), cn.clone()), cd).is_some() {
                    return Err(format!("{ln}:{col}: duplicate const `{cn}` in `{un}`"));
                }
            }
        }
        Ok(Self {
            prog,
            decls,
            vals: BTreeMap::new(),
            stack: Vec::new(),
        })
    }

    fn eval_units(prog: &'a ResolvedProgram, filter: Option<&[Unit]>) -> Result<ConstMap, String> {
        let mut ev = Self::new(prog)?;
        for u in filter.unwrap_or(&prog.units) {
            for c in &u.consts {
                ev.eval_decl(&u.name, &c.name)?;
            }
        }
        Ok(ev.vals)
    }

    fn eval_decl(&mut self, uname: &str, cname: &str) -> Result<ConstVal, String> {
        let key = (uname.into(), cname.into());
        if let Some(v) = self.vals.get(&key) {
            return Ok(v.clone());
        }
        if let Some(pos) = self.stack.iter().position(|k| k == &key) {
            let sp = self.decls[&self.stack[pos]].span;
            let same = self.stack[pos..].iter().all(|(u, _)| u == uname);
            let chain: Vec<_> = self.stack[pos..]
                .iter()
                .chain([&key])
                .map(|(u, c)| if same { c.clone() } else { format!("{u}.{c}") })
                .collect();
            return Err(format!(
                "{}:{}: cyclic const definition: {}",
                sp.line,
                sp.col,
                chain.join(" -> ")
            ));
        }
        let (cd, u) = (self.decls[&key], self.prog.find_unit(uname).unwrap());
        let (ln, col) = (cd.span.line, cd.span.col);
        if self.stack.len() >= 256 {
            return Err(format!("{ln}:{col}: const depth limit exceeded"));
        }
        let want = validate_type_ref(self.prog, u, &cd.ty, cd.span)?;
        self.stack.push(key.clone());
        let val = self.eval_expr(u, cd, &cd.expr);
        self.stack.pop();
        let val = val?;
        if val.ty() != want {
            let (wt, vt) = (diag_type(&want), diag_type(&val.ty()));
            return Err(format!(
                "{ln}:{col}: const `{cname}` type mismatch: declared `{wt}`, got `{vt}`"
            ));
        }
        self.vals.insert(key, val.clone());
        Ok(val)
    }

    fn eval_builtin(
        &mut self,
        u: &'a Unit,
        cd: &ConstDecl,
        callee: &str,
        args: &[Expr],
    ) -> Result<Option<ConstVal>, String> {
        let spec = desugared_body_builtin(callee)
            .or_else(|| unsigned_cmp_builtin(callee).map(|(_, t)| (2, t)))
            .or_else(|| match callee {
                "i64_neg_sat" => Some((1, ResolvedType::I64)),
                "i32_neg_sat" => Some((1, ResolvedType::I32)),
                _ if is_i64_mul_div_builtin(callee) => Some((3, ResolvedType::I64)),
                _ => None,
            });
        let Some((arity, arg_ty)) = spec else {
            return Ok(None);
        };
        let err = |m: String| format!("{}:{}: {m}", cd.span.line, cd.span.col);
        if args.len() != arity {
            return Err(err(format!(
                "call to `{callee}` expected {arity} args, got {}",
                args.len()
            )));
        }
        let mut args_v = Vec::with_capacity(arity);
        for (i, arg) in args.iter().enumerate() {
            let v = self.eval_expr(u, cd, arg)?;
            if v.ty() != arg_ty {
                return Err(err(format!(
                    "arg {i} of `{callee}` expected `{}`, got `{}`",
                    diag_type(&arg_ty),
                    diag_type(&v.ty())
                )));
            }
            args_v.push(match v {
                ConstVal::I32(n) => (i64::from(n), u64::from(n as u32)),
                ConstVal::I64(n) => (n, n as u64),
                _ => unreachable!(),
            });
        }
        if let Some((op, _)) = unsigned_cmp_builtin(callee) {
            let (a, b) = (args_v[0].1, args_v[1].1);
            return Ok(Some(ConstVal::Bool(match op {
                BinOp::Lt => a < b,
                BinOp::Le => a <= b,
                BinOp::Gt => a > b,
                _ => a >= b,
            })));
        }
        let is_i64 = arg_ty == ResolvedType::I64;
        let (min_v, max_v) = if is_i64 {
            (i64::MIN, i64::MAX)
        } else {
            (i64::from(i32::MIN), i64::from(i32::MAX))
        };
        let wrap = |v: i64| {
            if is_i64 {
                ConstVal::I64(v)
            } else {
                ConstVal::I32(v as i32)
            }
        };
        let sat = |v: i128| wrap(v.clamp(i128::from(min_v), i128::from(max_v)) as i64);
        let a = args_v[0].0;
        let b = args_v.get(1).map_or(0, |p| p.0);
        let c = args_v.get(2).map_or(0, |p| p.0);
        Ok(Some(
            match callee
                .strip_prefix(if is_i64 { "i64_" } else { "i32_" })
                .unwrap()
            {
                "abs_sat" => sat(i128::from(a).abs()),
                "neg_sat" => sat(-i128::from(a)),
                "min" => wrap(a.min(b)),
                "max" => wrap(a.max(b)),
                "add_sat" => sat(i128::from(a) + i128::from(b)),
                "sub_sat" => sat(i128::from(a) - i128::from(b)),
                "uadd_sat" => ConstVal::I64(args_v[0].1.saturating_add(args_v[1].1) as i64),
                "usub_sat" => ConstVal::I64(args_v[0].1.saturating_sub(args_v[1].1) as i64),
                "clamp" => wrap(if a < b {
                    b
                } else if a > c {
                    c
                } else {
                    a
                }),
                _ => ConstVal::I64(crate::proof_semantics::mul_div_i64(
                    a,
                    b,
                    c,
                    callee == "i64_mul_div_ceil",
                )),
            },
        ))
    }

    fn eval_match(
        &mut self,
        u: &'a Unit,
        cd: &ConstDecl,
        args: &[Expr],
    ) -> Result<ConstVal, String> {
        let (sp, cn) = (cd.span, cd.name.as_str());
        let err = |m: String| format!("{}:{}: {m}", sp.line, sp.col);
        let Some((scrutinee, arm_exprs)) = args.split_first() else {
            return Err(err(format!(
                "non-constant expression: non-const `match` in `{cn}`"
            )));
        };
        let ConstVal::Enum(eu, en, scr_var) = self.eval_expr(u, cd, scrutinee)? else {
            return Err(err(format!(
                "`match` scrutinee in `{cn}` must be a closed enum"
            )));
        };
        if arm_exprs.is_empty() {
            return Err(err(format!(
                "`match` on `{eu}.{en}` must have at least one arm"
            )));
        }
        let variants = self.prog.enums[&(eu.clone(), en.clone())].clone();
        let scr_idx = variants
            .iter()
            .position(|v| v == &scr_var)
            .ok_or_else(|| err(format!("unknown variant `{scr_var}` on enum `{eu}.{en}`")))?;
        let (mut covered, mut has_wild, mut arm_ty, mut chosen) =
            (BTreeSet::new(), false, None, None);
        for arm_expr in arm_exprs {
            if has_wild {
                return Err(err("unreachable match arm after wildcard `_`".into()));
            }
            let (pat_exprs, value_expr) =
                unpack_arm_expr(arm_expr).ok_or_else(|| err("malformed match arm".into()))?;
            let pats = match_pats_from_exprs(pat_exprs, sp)?;
            let mut matched = false;
            for pat in &pats {
                match self.prog.resolve_match_pattern(u, &eu, &en, pat)? {
                    None if pats.len() > 1 => {
                        return Err(err(
                            "wildcard `_` cannot be combined with other patterns".into()
                        ));
                    }
                    None if covered.len() == variants.len() => {
                        return Err(err(format!(
                            "unreachable wildcard `_` in match on `{eu}.{en}` (all variants already covered)"
                        )));
                    }
                    None => {
                        has_wild = true;
                        matched = true;
                    }
                    Some((idx, vname)) if !covered.insert(idx) => {
                        return Err(err(format!("duplicate match pattern `{en}.{vname}`")));
                    }
                    Some((idx, _)) => matched |= idx == scr_idx,
                }
            }
            let val = self.eval_expr(u, cd, value_expr)?;
            if let Some(prev) = &arm_ty
                && prev != &val.ty()
            {
                return Err(err(format!(
                    "`match` arms in `{cn}` have mismatched types: `{}` vs `{}`",
                    diag_type(prev),
                    diag_type(&val.ty())
                )));
            }
            arm_ty = Some(val.ty());
            if matched && chosen.is_none() {
                chosen = Some(val);
            }
        }
        if !has_wild && covered.len() < variants.len() {
            let missing: Vec<_> = variants
                .iter()
                .enumerate()
                .filter(|(i, _)| !covered.contains(i))
                .map(|(_, v)| format!("{en}.{v}"))
                .collect();
            return Err(err(format!(
                "non-exhaustive match on `{eu}.{en}`: missing variants {}",
                missing.join(", ")
            )));
        }
        chosen.ok_or_else(|| err(format!("no match arm matched `{en}.{scr_var}`")))
    }

    fn eval_struct_lit(
        &mut self,
        u: &'a Unit,
        cd: &ConstDecl,
        name: &str,
        fields: &[(String, Expr)],
        spread: Option<&Expr>,
    ) -> Result<ConstVal, String> {
        let err = |m: String| format!("{}:{}: {m}", cd.span.line, cd.span.col);
        let (su, sn) = match self.prog.resolve_type(u, &TypeRef::Named(name.to_string())) {
            Ok(ResolvedType::Struct { unit, name }) => (unit, name),
            Err(e @ TypeResolveError::Ambiguous { .. }) => return Err(err(e.message())),
            Ok(_) | Err(TypeResolveError::Unknown { .. }) => {
                return Err(err(format!(
                    "unknown struct type `{name}` in unit `{}`",
                    u.name
                )));
            }
        };
        let decls = self.prog.structs[&(su.clone(), sn.clone())].clone();
        let owner = self.prog.find_unit(&su).unwrap();
        let mut map = if let Some(b) = spread {
            let bv = self.eval_expr(u, cd, b)?;
            check_const_spread(self.prog, u, name, &bv, "base", cd.span)?
        } else {
            BTreeMap::new()
        };
        let mut provided = BTreeSet::new();
        for (fname, fexpr) in fields {
            if !provided.insert(fname.as_str()) {
                return Err(err(format!(
                    "duplicate field `{fname}` in struct literal `{name}`"
                )));
            }
            let decl = decls
                .iter()
                .find(|f| &f.name == fname)
                .ok_or_else(|| err(format!("unknown field `{fname}` in struct `{name}`")))?;
            let want = self
                .prog
                .resolve_type(owner, &decl.ty)
                .map_err(|e| err(e.message()))?;
            let val = self.eval_expr(u, cd, fexpr)?;
            if val.ty() != want {
                return Err(err(format!(
                    "struct literal `{name}` field `{fname}` expected `{}`, got `{}`",
                    diag_type(&want),
                    diag_type(&val.ty())
                )));
            }
            map.insert(fname.clone(), val);
        }
        if let Some(d) = decls.iter().find(|d| !map.contains_key(&d.name)) {
            return Err(err(format!(
                "struct literal `{name}` is missing field `{}`",
                d.name
            )));
        }
        Ok(ConstVal::Struct {
            unit: su,
            name: sn,
            fields: map,
        })
    }

    fn eval_expr(&mut self, u: &'a Unit, cd: &ConstDecl, expr: &Expr) -> Result<ConstVal, String> {
        let (sp, cn) = (cd.span, cd.name.as_str());
        let err = |m: String| format!("{}:{}: {m}", sp.line, sp.col);
        let has = |un: &str, k: &str| self.decls.contains_key(&(un.into(), k.into()));
        let arith = |op: BinOp, a: i64, b: i64, w: fn(i64) -> ConstVal| match op {
            BinOp::Lt => Some(ConstVal::Bool(a < b)),
            BinOp::Le => Some(ConstVal::Bool(a <= b)),
            BinOp::Gt => Some(ConstVal::Bool(a > b)),
            BinOp::Ge => Some(ConstVal::Bool(a >= b)),
            BinOp::Add => Some(w(a.wrapping_add(b))),
            BinOp::Sub => Some(w(a.wrapping_sub(b))),
            BinOp::Mul => Some(w(a.wrapping_mul(b))),
            BinOp::Div => Some(w(crate::proof_semantics::div_i64(a, b))),
            BinOp::Rem => Some(w(crate::proof_semantics::rem_i64(a, b))),
            _ => None,
        };
        match expr {
            Expr::Bool(b) => Ok(ConstVal::Bool(*b)),
            Expr::Int(n) => Ok(ConstVal::I32(*n)),
            Expr::Int64(n) => Ok(ConstVal::I64(*n)),
            Expr::Unary { op, expr } => match (op, self.eval_expr(u, cd, expr)?) {
                (UnOp::Not, ConstVal::Bool(b)) => Ok(ConstVal::Bool(!b)),
                (UnOp::Neg, ConstVal::I32(n)) => Ok(ConstVal::I32(n.wrapping_neg())),
                (UnOp::Neg, ConstVal::I64(n)) => Ok(ConstVal::I64(n.wrapping_neg())),
                _ => Err(err(format!("invalid unary `{op:?}` in `{cn}`"))),
            },
            Expr::Cast { target, expr } => match (target, self.eval_expr(u, cd, expr)?) {
                (CastTarget::I32, ConstVal::I32(n)) => Ok(ConstVal::I32(n)),
                (CastTarget::I32, ConstVal::I64(n)) => Ok(ConstVal::I32(n as i32)),
                (CastTarget::I64, ConstVal::I32(n)) => Ok(ConstVal::I64(i64::from(n))),
                (CastTarget::I64, ConstVal::I64(n)) => Ok(ConstVal::I64(n)),
                _ => Err(err(format!("invalid cast `{target:?}` in `{cn}`"))),
            },
            Expr::Binary { op, lhs, rhs } => {
                let (lv, rv) = (self.eval_expr(u, cd, lhs)?, self.eval_expr(u, cd, rhs)?);
                if lv.ty() != rv.ty() {
                    return Err(err(format!("type mismatch in `{cn}`")));
                }
                match (op, lv, rv) {
                    (BinOp::Eq, a, b) => Some(ConstVal::Bool(a == b)),
                    (BinOp::Ne, a, b) => Some(ConstVal::Bool(a != b)),
                    (BinOp::And | BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                        Some(ConstVal::Bool(if *op == BinOp::And {
                            a && b
                        } else {
                            a || b
                        }))
                    }
                    (op, ConstVal::I32(a), ConstVal::I32(b)) => {
                        arith(*op, i64::from(a), i64::from(b), |v| ConstVal::I32(v as i32))
                    }
                    (op, ConstVal::I64(a), ConstVal::I64(b)) => arith(*op, a, b, ConstVal::I64),
                    _ => None,
                }
                .ok_or_else(|| err(format!("invalid binary `{op:?}` in `{cn}`")))
            }
            Expr::Ident(_) | Expr::Field { .. } => {
                if let Some(parts) = dotted_parts(expr) {
                    let path = parts.join(".");
                    if let Some((cu, k)) = resolve_const(self.prog, u, &parts, &has, sp)? {
                        return self.eval_decl(&cu, &k);
                    }
                    if let Some((ResolvedType::Enum { unit: eu, name: en }, _)) =
                        self.prog.resolve_variant_resolved(u, &path)
                    {
                        return Ok(ConstVal::Enum(eu, en, parts[parts.len() - 1].into()));
                    }
                    if parts.len() == 1
                        && !self.prog.ambiguous_variant_enums(u, parts[0]).is_empty()
                    {
                        return Err(err(format!("ambiguous variant `{path}`")));
                    }
                    if parts.len() == 2 && is_enum_prefix(self.prog, u, &parts, &has) {
                        return Err(err(format!(
                            "unknown variant `{}` on enum `{}`",
                            parts[1], parts[0]
                        )));
                    }
                    if parts.len() == 1 {
                        return Err(err(format!("unknown or non-const `{path}` in `{cn}`")));
                    }
                }
                let Expr::Field { base, field } = expr else {
                    unreachable!()
                };
                match self.eval_expr(u, cd, base)? {
                    ConstVal::Struct { name, fields, .. } => {
                        fields.get(field).cloned().ok_or_else(|| {
                            err(format!(
                                "unknown field `{field}` on struct `{name}` in `{cn}`"
                            ))
                        })
                    }
                    other => Err(err(format!(
                        "field projection `.{field}` requires a struct, got `{}` in `{cn}`",
                        diag_type(&other.ty())
                    ))),
                }
            }
            Expr::StructLit {
                name,
                fields,
                spread,
            } => self.eval_struct_lit(u, cd, name, fields, spread.as_deref()),
            Expr::Call { callee, args } if callee == "__cairn_if" && args.len() == 3 => {
                let ConstVal::Bool(c) = self.eval_expr(u, cd, &args[0])? else {
                    return Err(err(format!("`if` condition in `{cn}` must be `Bool`")));
                };
                let (tv, ev) = (
                    self.eval_expr(u, cd, &args[1])?,
                    self.eval_expr(u, cd, &args[2])?,
                );
                if tv.ty() != ev.ty() {
                    return Err(err(format!(
                        "`if` branches in `{cn}` have mismatched types: `{}` vs `{}`",
                        diag_type(&tv.ty()),
                        diag_type(&ev.ty())
                    )));
                }
                Ok(if c { tv } else { ev })
            }
            Expr::Call { callee, args } if callee == "__cairn_match" => {
                self.eval_match(u, cd, args)
            }
            Expr::Call { callee, args } => {
                if self.prog.resolve_callee(u, callee).is_none()
                    && let Some(val) = self.eval_builtin(u, cd, callee, args)?
                {
                    return Ok(val);
                }
                let shown = match callee.as_str() {
                    "__cairn_if" => "`if`",
                    "__cairn_match" | "__cairn_arm" => "`match`",
                    c => c,
                };
                Err(err(format!(
                    "non-constant expression: non-const {shown} in `{cn}`"
                )))
            }
        }
    }
}

struct ConstSubst<'a>(&'a ResolvedProgram, &'a Unit, &'a ConstMap);

impl<'a> ConstSubst<'a> {
    fn expand(
        &self,
        cv: &ConstVal,
        name: &str,
        sh: &BTreeSet<String>,
        sp: Span,
    ) -> Result<Expr, String> {
        let (ln, col) = (sp.line, sp.col);
        match cv {
            ConstVal::Enum(eu, en, v) => {
                let want = ResolvedType::Enum {
                    unit: eu.clone(),
                    name: en.clone(),
                };
                if self.0.resolve_type(self.1, &TypeRef::Named(en.clone())) != Ok(want.clone()) {
                    return Err(format!("{ln}:{col}: enum `{eu}.{en}` not visible"));
                }
                if !sh.contains(en.as_str()) {
                    return Ok(cv.to_lit());
                }
                if !sh.contains(v.as_str())
                    && self
                        .0
                        .resolve_variant_resolved(self.1, v)
                        .is_some_and(|(t, _)| t == want)
                {
                    return Ok(Expr::Ident(v.clone()));
                }
                Err(format!(
                    "{ln}:{col}: enum const `{name}` shadowed by `{en}`"
                ))
            }
            ConstVal::Struct {
                unit: su,
                name: sn,
                fields,
            } => {
                let want = ResolvedType::Struct {
                    unit: su.clone(),
                    name: sn.clone(),
                };
                if self.0.resolve_type(self.1, &TypeRef::Named(sn.clone())) != Ok(want) {
                    return Err(format!("{ln}:{col}: struct `{su}.{sn}` not visible"));
                }
                let expanded = fields
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), self.expand(v, name, sh, sp)?)))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(Expr::StructLit {
                    name: sn.clone(),
                    fields: expanded,
                    spread: None,
                })
            }
            _ => Ok(cv.to_lit()),
        }
    }

    fn expr(&self, sh: &BTreeSet<String>, e: &mut Expr, sp: Span) -> Result<(), String> {
        if matches!(e, Expr::Field { .. }) {
            if let Some(parts) = dotted_parts(e)
                && !sh.contains(parts[0])
                && let Some(cv) = lookup_const_path(self.0, self.1, self.2, &parts, sp)?
            {
                *e = self.expand(cv, &parts.join("."), sh, sp)?;
                return Ok(());
            }
            if let Expr::Field { base, .. } = e
                && !matches!(base.as_ref(), Expr::Ident(t) if !sh.contains(t) && matches!(self.0.resolve_type(self.1, &TypeRef::Named(t.clone())), Ok(ResolvedType::Enum { .. })))
            {
                self.expr(sh, base, sp)?;
            }
            return Ok(());
        }
        match e {
            Expr::Ident(n) if !sh.contains(n.as_str()) => {
                if let Some(cv) = lookup_const_path(self.0, self.1, self.2, &[n], sp)? {
                    *e = self.expand(cv, n, sh, sp)?;
                }
            }
            Expr::Unary { expr: x, .. } | Expr::Cast { expr: x, .. } => self.expr(sh, x, sp)?,
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(sh, lhs, sp)?;
                self.expr(sh, rhs, sp)?;
            }
            Expr::Call { callee, args } if callee == "__cairn_arm" && !args.is_empty() => {
                self.expr(sh, args.last_mut().unwrap(), sp)?
            }
            Expr::Call { args, .. } => args.iter_mut().try_for_each(|a| self.expr(sh, a, sp))?,
            Expr::StructLit {
                name,
                fields,
                spread,
            } => {
                for (_, v) in fields.iter_mut() {
                    self.expr(sh, v, sp)?;
                }
                if let Some(b) = spread.as_mut() {
                    if let Some(parts) = dotted_parts(b)
                        && !sh.contains(parts[0])
                        && let Some(cv) = lookup_const_path(self.0, self.1, self.2, &parts, sp)?
                    {
                        let path = parts.join(".");
                        let bf = check_const_spread(self.0, self.1, name, cv, &path, sp)?;
                        let provided: BTreeSet<_> = fields.iter().map(|(k, _)| k.clone()).collect();
                        for (fk, fv) in &bf {
                            if !provided.contains(fk) {
                                fields.push((fk.clone(), self.expand(fv, &path, sh, sp)?));
                            }
                        }
                        *spread = None;
                    } else {
                        self.expr(sh, b, sp)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn trace(&self, sh: &BTreeSet<String>, tr: &mut TraceClause) -> Result<(), String> {
        if let TraceClause::When {
            cond,
            clauses,
            span,
        } = tr
        {
            self.expr(sh, cond, *span)?;
            clauses.iter_mut().try_for_each(|c| self.trace(sh, c))?;
        }
        Ok(())
    }

    fn stmts(
        &self,
        sh: &mut BTreeSet<String>,
        stmts: &mut [Stmt],
        pending_repeats: &mut BTreeMap<(usize, usize), Vec<String>>,
    ) -> Result<(), String> {
        for s in stmts {
            match s {
                Stmt::Let {
                    name, expr, span, ..
                } => {
                    self.expr(sh, expr, *span)?;
                    sh.insert(name.clone());
                }
                Stmt::Assign { expr, span, .. } | Stmt::Return { expr, span } => {
                    self.expr(sh, expr, *span)?
                }
                Stmt::Repeat { count, body, span } => {
                    if let Some(parts) = pending_repeats.remove(&(span.line, span.col)) {
                        if parts.len() == 1 && sh.contains(&parts[0]) {
                            return Err(format!(
                                "{}:{}: repeat bound `{}` is shadowed by a local or parameter (expected a compile-time const)",
                                span.line, span.col, parts[0]
                            ));
                        }
                        *count = resolve_bound_const(self.0, self.1, self.2, &parts, *span, false)?;
                    }
                    self.stmts(&mut sh.clone(), body, pending_repeats)?;
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                } => {
                    self.expr(sh, cond, *span)?;
                    self.stmts(&mut sh.clone(), then_body, pending_repeats)?;
                    self.stmts(&mut sh.clone(), else_body, pending_repeats)?;
                }
                Stmt::Match {
                    scrutinee,
                    arms,
                    span,
                } => {
                    self.expr(sh, scrutinee, *span)?;
                    arms.iter_mut().try_for_each(|a| {
                        self.stmts(&mut sh.clone(), &mut a.body, pending_repeats)
                    })?;
                }
            }
        }
        Ok(())
    }
}

fn fold_and_substitute_program_consts(prog: &mut ResolvedProgram) -> Result<(), String> {
    if prog.units.iter().all(|u| {
        u.consts.is_empty()
            && u.repeat_const_bounds.is_empty()
            && u.protocols.iter().all(|p| p.bound_const.is_none())
    }) {
        return Ok(());
    }
    let consts = ConstEval::eval_units(prog, None)?;
    let inv_sh = BTreeSet::from(["state".to_string()]);
    for ui in 0..prog.units.len() {
        let unit = prog.units[ui].clone();
        let (mut ops, mut protos) = (unit.ops.clone(), unit.protocols.clone());
        let mut pending_repeats = BTreeMap::new();
        for (sp, parts) in &unit.repeat_const_bounds {
            if pending_repeats
                .insert((sp.line, sp.col), parts.clone())
                .is_some()
            {
                return Err(format!(
                    "{}:{}: duplicate repeat const bound entry in `{}`",
                    sp.line, sp.col, unit.name
                ));
            }
        }
        let sub = ConstSubst(prog, &unit, &consts);
        for op in &mut ops {
            let mut sh: BTreeSet<String> = op.params.iter().map(|p| p.name.clone()).collect();
            if let OpBody::Native(stmts) = &mut op.body {
                sub.stmts(&mut sh.clone(), stmts, &mut pending_repeats)?;
            }
            sh.insert("out".into());
            for r in &mut op.rules {
                sub.expr(&sh, &mut r.when, r.span)?;
                sub.expr(&sh, &mut r.assert, r.span)?;
            }
            op.traces.iter_mut().try_for_each(|tr| sub.trace(&sh, tr))?;
        }
        if let Some(((line, col), parts)) = pending_repeats.into_iter().next() {
            return Err(format!(
                "{line}:{col}: unresolved repeat const bound `{}` in `{}`",
                parts.join("."),
                unit.name
            ));
        }
        for p in &mut protos {
            if let Some((parts, bspan)) = p.bound_const.take() {
                p.bound = resolve_bound_const(prog, &unit, &consts, &parts, bspan, true)?;
            }
            for i in &mut p.invariants {
                sub.expr(&inv_sh, &mut i.expr, i.span)?;
            }
        }
        prog.units[ui].ops = ops;
        prog.units[ui].protocols = protos;
        prog.units[ui].repeat_const_bounds.clear();
        for cd in &mut prog.units[ui].consts {
            if let Some(cv) = consts.get(&(unit.name.clone(), cd.name.clone())) {
                cd.expr = cv.to_lit();
            }
        }
    }
    Ok(())
}

fn eval_types(
    units: Vec<Unit>,
    filter: Option<&[Unit]>,
) -> Result<(ResolvedProgram, ConstMap), String> {
    let (mut enums, mut structs, mut op_index) =
        (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for u in &units {
        for t in &u.types {
            let k = (u.name.clone(), t.name.clone());
            if let TypeKind::Enum { variants } = &t.kind {
                enums.insert(k, variants.clone());
            } else if let Some(f) = t.fields() {
                structs.insert(k, f.to_vec());
            }
        }
        for (idx, op) in u.ops.iter().enumerate() {
            op_index.insert(format!("{}.{}", u.name, op.name), (u.name.clone(), idx));
        }
    }
    let prog = ResolvedProgram {
        units,
        enums,
        structs,
        trace_ids: BTreeMap::new(),
        c_symbols: BTreeMap::new(),
        op_index,
    };
    let vals = ConstEval::eval_units(&prog, filter)?;
    Ok((prog, vals))
}

fn apply_contract_consts(
    impl_units: &mut [Unit],
    contract_units: &[Unit],
) -> Result<Option<(ResolvedProgram, ResolvedProgram, ConstMap)>, String> {
    if impl_units
        .iter()
        .chain(contract_units)
        .all(|u| u.consts.is_empty() && u.protocols.iter().all(|p| p.bound_const.is_none()))
    {
        return Ok(None);
    }
    let mut c_view = impl_units.to_vec();
    for cu in contract_units {
        let vu = c_view.iter_mut().find(|u| u.name == cu.name).expect("unit");
        vu.consts = cu.consts.clone();
        for d in &cu.uses {
            if !vu.uses.contains(d) {
                vu.uses.push(d.clone());
            }
        }
    }
    let (c_prog, c_vals) = eval_types(c_view, Some(contract_units))?;
    for cu in contract_units {
        let iu = impl_units.iter_mut().find(|u| u.name == cu.name).unwrap();
        for cc in &cu.consts {
            if !iu.consts.iter().any(|ic| ic.name == cc.name) {
                iu.consts.push(ConstDecl {
                    expr: c_vals[&(cu.name.clone(), cc.name.clone())].to_lit(),
                    ..cc.clone()
                });
            }
        }
    }
    let (i_prog, i_vals) = eval_types(impl_units.to_vec(), None)?;
    for cu in contract_units {
        for cc in &cu.consts {
            let k = (cu.name.clone(), cc.name.clone());
            if i_vals[&k] != c_vals[&k] {
                return Err(format!(
                    "CONTRACT MISMATCH: const `{}.{}` differs ({:?} vs {:?})",
                    k.0, k.1, c_vals[&k], i_vals[&k]
                ));
            }
        }
    }
    Ok(Some((c_prog, i_prog, i_vals)))
}

/// Merge immutable external contract declarations into implementation units.
/// Enforces identical types/signatures/protocol geometry and budget ceilings,
/// and injects every contract rule, trace, and protocol invariant so a weakened
/// or omitted implementation cannot bypass the contract.
pub fn apply_contracts(impl_units: &mut [Unit], contract_units: &[Unit]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    if contract_units
        .iter()
        .any(|cu| !seen.insert(cu.name.as_str()))
    {
        return contract_units
            .iter()
            .try_for_each(|cu| apply_contracts(impl_units, std::slice::from_ref(cu)));
    }
    for cu in contract_units {
        let iu = impl_units
            .iter()
            .find(|u| u.name == cu.name)
            .ok_or_else(|| {
                format!(
                    "CONTRACT MISMATCH: missing unit `{}` required by contract",
                    cu.name
                )
            })?;
        for ct in &cu.types {
            let it = iu.types.iter().find(|t| t.name == ct.name).ok_or_else(|| {
                format!(
                    "CONTRACT MISMATCH: type `{}.{}` missing from implementation",
                    cu.name, ct.name
                )
            })?;
            if it.kind != ct.kind {
                return Err(format!(
                    "CONTRACT MISMATCH: type `{}.{}` differs from contract (variants/fields/order must match exactly)",
                    cu.name, ct.name
                ));
            }
        }
    }
    let ctx = apply_contract_consts(impl_units, contract_units)?;
    let inv_sh = BTreeSet::from(["state".to_string()]);
    for cu in contract_units {
        let iu = impl_units
            .iter_mut()
            .find(|u| u.name == cu.name)
            .expect("unit");
        let sub = ctx
            .as_ref()
            .and_then(|(_, p, c)| p.find_unit(&cu.name).map(|u| ConstSubst(p, u, c)));
        let ne = |sh: &BTreeSet<String>, e: &Expr, sp| {
            let mut o = e.clone();
            if let Some(s) = &sub
                && s.expr(sh, &mut o, sp).is_ok()
            {
                o
            } else {
                e.clone()
            }
        };
        for cop in &cu.ops {
            let iop = iu
                .ops
                .iter_mut()
                .find(|o| o.name == cop.name)
                .ok_or_else(|| {
                    format!(
                        "CONTRACT MISMATCH: missing op `{}.{}` required by contract",
                        cu.name, cop.name
                    )
                })?;
            if iop.is_contract_stub {
                return Err(format!(
                    "CONTRACT MISMATCH: op `{}.{}` has no implementation body",
                    cu.name, cop.name
                ));
            }
            if iop.params != cop.params || iop.ret != cop.ret {
                return Err(format!(
                    "CONTRACT MISMATCH: op `{}.{}` signature differs from contract",
                    cu.name, cop.name
                ));
            }
            if !cop.budget_auto {
                if !iop.budget_auto
                    && (iop.budget.mem_bytes > cop.budget.mem_bytes
                        || iop.budget.steps > cop.budget.steps)
                {
                    return Err(format!(
                        "CONTRACT MISMATCH: op `{}.{}` budget mem <= {}B, steps <= {} exceeds contract ceiling mem <= {}B, steps <= {}",
                        cu.name,
                        cop.name,
                        iop.budget.mem_bytes,
                        iop.budget.steps,
                        cop.budget.mem_bytes,
                        cop.budget.steps
                    ));
                }
                iop.budget_ceiling = Some(match iop.budget_ceiling {
                    Some(c) => Budget {
                        mem_bytes: c.mem_bytes.min(cop.budget.mem_bytes),
                        steps: c.steps.min(cop.budget.steps),
                    },
                    None => cop.budget,
                });
            }
            let mut sh: BTreeSet<String> = cop.params.iter().map(|p| p.name.clone()).collect();
            sh.insert("out".into());
            for cr in &cop.rules {
                let (cw, ca) = (ne(&sh, &cr.when, cr.span), ne(&sh, &cr.assert, cr.span));
                if !iop
                    .rules
                    .iter()
                    .any(|r| ne(&sh, &r.when, r.span) == cw && ne(&sh, &r.assert, r.span) == ca)
                {
                    iop.rules.push(cr.clone());
                }
            }
            let nt = |t: &TraceClause| {
                let mut o = t.clone();
                if let Some(s) = &sub
                    && s.trace(&sh, &mut o).is_ok()
                {
                    o
                } else {
                    t.clone()
                }
            };
            for ct in &cop.traces {
                let cn = nt(ct);
                if !iop.traces.iter().any(|t| trace_clause_eq(&nt(t), &cn)) {
                    iop.traces.push(ct.clone());
                }
            }
        }
        for cp in &cu.protocols {
            let cp_bound = match (&ctx, &cp.bound_const) {
                (Some((c_prog, i_prog, i_vals)), Some((parts, sp))) => resolve_bound_const(
                    i_prog,
                    c_prog.find_unit(&cu.name).unwrap_or(cu),
                    i_vals,
                    parts,
                    *sp,
                    true,
                )?,
                _ => cp.bound,
            };
            if let Some(ip) = iu.protocols.iter_mut().find(|p| p.name == cp.name) {
                if ip.state_ty != cp.state_ty
                    || ip.init_op != cp.init_op
                    || ip.step_ops != cp.step_ops
                {
                    return Err(format!(
                        "CONTRACT MISMATCH: protocol `{}.{}` differs from contract (state/init/step)",
                        cu.name, cp.name
                    ));
                }
                if let (Some((_, i_prog, i_vals)), Some((parts, sp))) =
                    (&ctx, ip.bound_const.take())
                {
                    ip.bound = resolve_bound_const(
                        i_prog,
                        i_prog.find_unit(&cu.name).unwrap(),
                        i_vals,
                        &parts,
                        sp,
                        true,
                    )?;
                }
                if ip.bound < cp_bound {
                    return Err(format!(
                        "CONTRACT MISMATCH: protocol `{}.{}` bound {} is below contract bound {}",
                        cu.name, cp.name, ip.bound, cp_bound
                    ));
                }
                for inv in &cp.invariants {
                    if let Some(ex) = ip.invariants.iter().find(|x| x.name == inv.name) {
                        if ne(&inv_sh, &ex.expr, ex.span) != ne(&inv_sh, &inv.expr, inv.span) {
                            return Err(format!(
                                "CONTRACT MISMATCH: protocol `{}.{}` invariant `{}` differs from contract",
                                cu.name, cp.name, inv.name
                            ));
                        }
                    } else {
                        ip.invariants.push(inv.clone());
                    }
                }
            } else {
                let mut cloned = cp.clone();
                cloned.bound = cp_bound;
                cloned.bound_const = None;
                iu.protocols.push(cloned);
            }
        }
    }
    Ok(())
}

pub fn check_program(units: Vec<Unit>) -> Result<ResolvedProgram, String> {
    let mut by_name: BTreeMap<String, Unit> = BTreeMap::new();
    for u in units {
        if by_name.contains_key(&u.name) {
            return Err(format!("duplicate unit `{}`", u.name));
        }
        by_name.insert(u.name.clone(), u);
    }

    // 1. Validate `uses` references and topological sort (reject self/duplicate/cycles).
    for u in by_name.values() {
        let mut seen_uses: BTreeSet<&str> = BTreeSet::new();
        for dep in &u.uses {
            if dep == &u.name {
                return Err(format!("unit `{}` cannot `uses` itself", u.name));
            }
            if !seen_uses.insert(dep.as_str()) {
                return Err(format!(
                    "duplicate `uses` entry `{dep}` in unit `{}`",
                    u.name
                ));
            }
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
            reject_dotted_decl_name("type", &td.name, td.span)?;
            reject_builtin_decl_name("type", &td.name, td.span)?;
            match &td.kind {
                TypeKind::Enum { variants } => {
                    for v in variants {
                        reject_dotted_decl_name("variant", v, td.span)?;
                    }
                }
                TypeKind::Struct { fields } => {
                    for f in fields {
                        reject_dotted_decl_name("field", &f.name, td.span)?;
                    }
                }
            }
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
            reject_dotted_decl_name("op", &op.name, op.span)?;
            reject_builtin_decl_name("op", &op.name, op.span)?;
            for p in &op.params {
                reject_dotted_decl_name("parameter", &p.name, op.span)?;
            }
            let qname = format!("{}.{}", u.name, op.name);
            if op_index.contains_key(&qname) {
                return Err(format!(
                    "{}:{}: duplicate op `{}` in unit `{}`",
                    op.span.line, op.span.col, op.name, u.name
                ));
            }
            op_index.insert(qname.clone(), (u.name.clone(), idx));
            trace_ids.insert(qname, next_trace_id);
            next_trace_id += 1;
        }
    }

    let c_names = c_symbol_table_for_units(&ordered);
    for u in &ordered {
        for op in &u.ops {
            let qname = format!("{}.{}", u.name, op.name);
            c_symbols.insert(qname, c_names.op_symbol(&u.name, &op.name));
        }
    }

    let mut prog = ResolvedProgram {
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
                match prog.resolve_type(u, &f.ty) {
                    Ok(
                        ResolvedType::Bool
                        | ResolvedType::I32
                        | ResolvedType::I64
                        | ResolvedType::Enum { .. },
                    ) => {}
                    Ok(ResolvedType::Struct { .. }) => {
                        let n = type_ref_name(&f.ty);
                        return Err(format!(
                            "{}:{}: struct field `{}.{}` has unsupported type `{n}`; \
                             fields may be `bool`, `i32`, or a closed enum",
                            td.span.line, td.span.col, td.name, f.name
                        ));
                    }
                    Err(err) => {
                        return Err(format!(
                            "{}:{}: struct field `{}.{}`: {}",
                            td.span.line,
                            td.span.col,
                            td.name,
                            f.name,
                            err.message()
                        ));
                    }
                }
            }
        }
    }

    // 2b-bis. Evaluate and fold module-level typed `const` declarations into
    //     literals before desugaring `if`/`match` expressions, inferring `let`
    //     types, or running call-graph and budget analysis.
    fold_and_substitute_program_consts(&mut prog)?;

    // 2b-ter. Desugar Rust-style `if` expressions and infer omitted `let`
    //     type annotations before call-graph and budget analysis see the bodies.
    desugar_program_if_exprs(&mut prog)?;

    // 2b-ter. Duplicate `extern "c"` declarations sharing one C symbol must
    // agree on their exact resolved C ABI signature (return + parameter types).
    let mut extern_c_abi: BTreeMap<String, (ResolvedType, Vec<ResolvedType>)> = BTreeMap::new();
    for u in &prog.units {
        for op in &u.ops {
            let OpBody::ExternC { symbol } = &op.body else {
                continue;
            };
            let ret = prog
                .resolve_type(u, &op.ret)
                .map_err(|err| format!("{}:{}: {}", op.span.line, op.span.col, err.message()))?;
            let mut params = Vec::with_capacity(op.params.len());
            for p in &op.params {
                params.push(prog.resolve_type(u, &p.ty).map_err(|err| {
                    format!("{}:{}: {}", op.span.line, op.span.col, err.message())
                })?);
            }
            if let Some((prev_ret, prev_params)) = extern_c_abi.get(symbol) {
                if *prev_ret != ret || *prev_params != params {
                    return Err(format!(
                        "{}:{}: extern \"c\" op `{}.{}` conflicts with an earlier declaration of C symbol `{symbol}` (return/parameter ABI types differ)",
                        op.span.line, op.span.col, u.name, op.name
                    ));
                }
            } else {
                extern_c_abi.insert(symbol.clone(), (ret, params));
            }
        }
    }

    // 2c. Reject intra-unit/cross-unit op call cycles (including inside `repeat 0`)
    // before budget checks can mask recursion as an under-declared budget.
    prog.check_call_graph_dag()
        .map_err(|cycle| cycle.message())?;

    // 2d. Materialize exact tight worst-case bounds for `budget auto` ops in
    //     callee-before-caller DAG order so every downstream IR/proof/LLVM
    //     artifact sees deterministic explicit tight budgets.
    materialize_auto_budgets(&mut prog)?;

    // 2e. Enforce contract budget ceilings after `budget auto` materialization.
    for u in &prog.units {
        for op in &u.ops {
            if let Some(ceiling) = op.budget_ceiling
                && (op.budget.mem_bytes > ceiling.mem_bytes || op.budget.steps > ceiling.steps)
            {
                return Err(format!(
                    "CONTRACT MISMATCH: op `{}.{}` budget mem <= {}B, steps <= {} exceeds contract ceiling mem <= {}B, steps <= {}",
                    u.name,
                    op.name,
                    op.budget.mem_bytes,
                    op.budget.steps,
                    ceiling.mem_bytes,
                    ceiling.steps
                ));
            }
        }
    }

    // 3. Validate types, bodies, rules, traces, effect containment, and budget conservation.
    for u in &prog.units {
        for op in &u.ops {
            check_op(&prog, u, op)?;
        }
        let mut seen_protos = BTreeSet::new();
        for proto in &u.protocols {
            if !seen_protos.insert(proto.name.as_str()) {
                return Err(format!(
                    "{}:{}: duplicate protocol `{}` in unit `{}`",
                    proto.span.line, proto.span.col, proto.name, u.name
                ));
            }
            check_protocol(&prog, u, proto)?;
        }
    }

    // 4. Desugar `Struct { f: v, ..base }` into explicit fields so all IR, SMT,
    //    LLVM, and polyglot emitters stay simple and deterministic.
    desugar_program_struct_spreads(&mut prog);

    Ok(prog)
}

fn is_pure_spread_base(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => is_pure_spread_base(base),
        _ => false,
    }
}

fn desugar_program_struct_spreads(prog: &mut ResolvedProgram) {
    fn rewrite_expr(resolve_fields: &dyn Fn(&str) -> Option<Vec<String>>, expr: &mut Expr) {
        match expr {
            Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
            Expr::Unary { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Field { base: inner, .. } => rewrite_expr(resolve_fields, inner),
            Expr::Binary { lhs, rhs, .. } => {
                rewrite_expr(resolve_fields, lhs);
                rewrite_expr(resolve_fields, rhs);
            }
            Expr::Call { args, .. } => {
                for a in args {
                    rewrite_expr(resolve_fields, a);
                }
            }
            Expr::StructLit {
                name,
                fields,
                spread,
            } => {
                for (_, v) in fields.iter_mut() {
                    rewrite_expr(resolve_fields, v);
                }
                if let Some(base_box) = spread.take() {
                    let mut base_expr = *base_box;
                    rewrite_expr(resolve_fields, &mut base_expr);
                    let mut by_name: BTreeMap<String, Expr> = fields.drain(..).collect();
                    if let Some(decl_names) = resolve_fields(name) {
                        for fname in decl_names {
                            let val = by_name.remove(&fname).unwrap_or_else(|| Expr::Field {
                                base: Box::new(base_expr.clone()),
                                field: fname.clone(),
                            });
                            fields.push((fname, val));
                        }
                    } else {
                        for (k, v) in by_name {
                            fields.push((k, v));
                        }
                    }
                }
            }
        }
    }

    fn rewrite_trace(resolve_fields: &dyn Fn(&str) -> Option<Vec<String>>, tr: &mut TraceClause) {
        if let TraceClause::When { cond, clauses, .. } = tr {
            rewrite_expr(resolve_fields, cond);
            for c in clauses {
                rewrite_trace(resolve_fields, c);
            }
        }
    }

    fn rewrite_stmts(resolve_fields: &dyn Fn(&str) -> Option<Vec<String>>, stmts: &mut [Stmt]) {
        for s in stmts {
            match s {
                Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                    rewrite_expr(resolve_fields, expr);
                }
                Stmt::Repeat { body, .. } => rewrite_stmts(resolve_fields, body),
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    rewrite_expr(resolve_fields, cond);
                    rewrite_stmts(resolve_fields, then_body);
                    rewrite_stmts(resolve_fields, else_body);
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    rewrite_expr(resolve_fields, scrutinee);
                    for arm in arms {
                        rewrite_stmts(resolve_fields, &mut arm.body);
                    }
                }
            }
        }
    }

    let structs = &prog.structs;
    for u in &mut prog.units {
        let unit_name = u.name.as_str();
        let uses = u.uses.as_slice();
        let resolve_fields = |name: &str| -> Option<Vec<String>> {
            if let Some(fs) = structs.get(&(unit_name.to_string(), name.to_string())) {
                return Some(fs.iter().map(|f| f.name.clone()).collect());
            }
            for dep in uses {
                if let Some(fs) = structs.get(&(dep.clone(), name.to_string())) {
                    return Some(fs.iter().map(|f| f.name.clone()).collect());
                }
            }
            None
        };
        for op in &mut u.ops {
            if let OpBody::Native(stmts) = &mut op.body {
                rewrite_stmts(&resolve_fields, stmts);
            }
            for r in &mut op.rules {
                rewrite_expr(&resolve_fields, &mut r.when);
                rewrite_expr(&resolve_fields, &mut r.assert);
            }
            for tr in &mut op.traces {
                rewrite_trace(&resolve_fields, tr);
            }
        }
        for proto in &mut u.protocols {
            for inv in &mut proto.invariants {
                rewrite_expr(&resolve_fields, &mut inv.expr);
            }
        }
    }
}

fn check_protocol(prog: &ResolvedProgram, unit: &Unit, proto: &ProtocolDecl) -> Result<(), String> {
    if proto.bound == 0 || proto.bound > 32 {
        return Err(format!(
            "{}:{}: protocol `{}` bound {} must be in 1..=32",
            proto.span.line, proto.span.col, proto.name, proto.bound
        ));
    }
    let state_ty = validate_type_ref(prog, unit, &proto.state_ty, proto.span)?;

    let init_q = prog.resolve_callee(unit, &proto.init_op).ok_or_else(|| {
        format!(
            "{}:{}: protocol `{}` init op `{}` not found",
            proto.span.line, proto.span.col, proto.name, proto.init_op
        )
    })?;
    let init_op = prog.find_op(&init_q).expect("resolved init op");
    let (init_u_name, _) = &prog.op_index[&init_q];
    let init_unit = prog.units.iter().find(|u| &u.name == init_u_name).unwrap();
    if !matches!(init_op.body, OpBody::Native(_)) {
        return Err(format!(
            "{}:{}: protocol `{}` init op `{}` must be a native op",
            proto.span.line, proto.span.col, proto.name, proto.init_op
        ));
    }
    let init_ret = validate_type_ref(prog, init_unit, &init_op.ret, proto.span)?;
    if init_ret != state_ty {
        return Err(format!(
            "{}:{}: protocol `{}` init op `{}` returns `{:?}`, expected state `{:?}`",
            proto.span.line, proto.span.col, proto.name, proto.init_op, init_ret, state_ty
        ));
    }

    for step_name in &proto.step_ops {
        let step_q = prog.resolve_callee(unit, step_name).ok_or_else(|| {
            format!(
                "{}:{}: protocol `{}` step op `{step_name}` not found",
                proto.span.line, proto.span.col, proto.name
            )
        })?;
        let step_op = prog.find_op(&step_q).expect("resolved step op");
        let (step_u_name, _) = &prog.op_index[&step_q];
        let step_unit = prog.units.iter().find(|u| &u.name == step_u_name).unwrap();
        if !matches!(step_op.body, OpBody::Native(_)) {
            return Err(format!(
                "{}:{}: protocol `{}` step op `{step_name}` must be a native op",
                proto.span.line, proto.span.col, proto.name
            ));
        }
        if step_op.params.is_empty() {
            return Err(format!(
                "{}:{}: protocol `{}` step op `{step_name}` must take state as its first parameter",
                proto.span.line, proto.span.col, proto.name
            ));
        }
        let p0_ty = validate_type_ref(prog, step_unit, &step_op.params[0].ty, proto.span)?;
        if p0_ty != state_ty {
            return Err(format!(
                "{}:{}: protocol `{}` step op `{step_name}` first parameter has type `{:?}`, expected state `{:?}`",
                proto.span.line, proto.span.col, proto.name, p0_ty, state_ty
            ));
        }
        let s_ret = validate_type_ref(prog, step_unit, &step_op.ret, proto.span)?;
        if s_ret != state_ty {
            return Err(format!(
                "{}:{}: protocol `{}` step op `{step_name}` returns `{:?}`, expected state `{:?}`",
                proto.span.line, proto.span.col, proto.name, s_ret, state_ty
            ));
        }
    }

    let mut inv_env = BTreeMap::new();
    inv_env.insert("state".to_string(), state_ty);
    let mut seen_invs = BTreeSet::new();
    for inv in &proto.invariants {
        if !seen_invs.insert(inv.name.as_str()) {
            return Err(format!(
                "{}:{}: duplicate invariant `{}` in protocol `{}`",
                inv.span.line, inv.span.col, inv.name, proto.name
            ));
        }
        let it = check_expr(prog, unit, &inv_env, &inv.expr, false)?;
        if it != ResolvedType::Bool {
            return Err(format!(
                "{}:{}: protocol `{}` invariant `{}` must evaluate to `bool`, got `{:?}`",
                inv.span.line, inv.span.col, proto.name, inv.name, it
            ));
        }
        if expr_is_trivially_true(&inv.expr) {
            return Err(format!(
                "{}:{}: tautological protocol `{}`: invariant `{}` is trivially true (TAUTOLOGICAL INVARIANT: holds for all states independent of reachability)",
                inv.span.line, inv.span.col, proto.name, inv.name
            ));
        }
    }
    Ok(())
}

fn topo_sort(by_name: &BTreeMap<String, Unit>) -> Result<Vec<String>, String> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    let mut order = Vec::new();
    for root in by_name.keys() {
        if state.get(root).copied().unwrap_or(0) != 0 {
            continue;
        }
        let root_uses: Vec<String> = by_name[root].uses.clone();
        state.insert(root.clone(), 1);
        let mut stack: Vec<(String, Vec<String>, usize)> = vec![(root.clone(), root_uses, 0)];
        while let Some((name, uses, idx)) = stack.last_mut() {
            if *idx < uses.len() {
                let dep = uses[*idx].clone();
                *idx += 1;
                match state.get(&dep).copied().unwrap_or(0) {
                    2 => continue,
                    1 => {
                        return Err(format!("cyclic `uses` dependency involving unit `{name}`"));
                    }
                    _ => {
                        let Some(dep_unit) = by_name.get(&dep) else {
                            return Err(format!("uses unknown unit `{dep}`"));
                        };
                        state.insert(dep.clone(), 1);
                        stack.push((dep, dep_unit.uses.clone(), 0));
                    }
                }
            } else {
                let (done, _, _) = stack.pop().expect("non-empty topo stack");
                state.insert(done.clone(), 2);
                order.push(done);
            }
        }
    }
    Ok(order)
}

/// Visit every raw callee identifier invoked inside `stmts`.
pub(crate) fn visit_stmt_callees(stmts: &[Stmt], f: &mut impl FnMut(&str)) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                visit_expr_callees(expr, f);
            }
            Stmt::Repeat { body, .. } => visit_stmt_callees(body, f),
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                visit_expr_callees(cond, f);
                visit_stmt_callees(then_body, f);
                visit_stmt_callees(else_body, f);
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                visit_expr_callees(scrutinee, f);
                for arm in arms {
                    visit_stmt_callees(&arm.body, f);
                }
            }
        }
    }
}

/// Visit every raw callee identifier invoked inside `expr`.
pub(crate) fn visit_expr_callees(expr: &Expr, f: &mut impl FnMut(&str)) {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            visit_expr_callees(expr, f);
        }
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_callees(lhs, f);
            visit_expr_callees(rhs, f);
        }
        Expr::StructLit { fields, spread, .. } => {
            for (_, value) in fields {
                visit_expr_callees(value, f);
            }
            if let Some(base) = spread {
                visit_expr_callees(base, f);
            }
        }
        Expr::Call { callee, args } => {
            f(callee);
            for arg in args {
                visit_expr_callees(arg, f);
            }
        }
    }
}

/// Collect resolved qualified callee names invoked inside `stmts`.
pub(crate) fn collect_resolved_stmt_callees(
    prog: &ResolvedProgram,
    unit: &Unit,
    stmts: &[Stmt],
    edges: &mut BTreeSet<String>,
) {
    visit_stmt_callees(stmts, &mut |callee| {
        if let Some(q) = prog.resolve_callee(unit, callee) {
            edges.insert(q);
        }
    });
}

fn validate_type_ref(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
    span: Span,
) -> Result<ResolvedType, String> {
    prog.resolve_type(unit, ty)
        .map_err(|err| format!("{}:{}: {}", span.line, span.col, err.message()))
}

/// Convert a resolved type back into its source-level [`TypeRef`].
pub fn resolved_type_to_type_ref(ty: &ResolvedType) -> TypeRef {
    match ty {
        ResolvedType::Bool => TypeRef::Bool,
        ResolvedType::I32 => TypeRef::I32,
        ResolvedType::I64 => TypeRef::I64,
        ResolvedType::Enum { name, .. } | ResolvedType::Struct { name, .. } => {
            TypeRef::Named(name.clone())
        }
    }
}

fn unpack_if_expr(expr: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    let Expr::Call { callee, args } = expr else {
        return None;
    };
    (callee == "__cairn_if" && args.len() == 3).then(|| (&args[0], &args[1], &args[2]))
}

/// Split a parsed match expression `__cairn_match(scrutinee, arm...)` into its
/// scrutinee and arm expressions.
fn unpack_match_expr(expr: &Expr) -> Option<(&Expr, &[Expr])> {
    let Expr::Call { callee, args } = expr else {
        return None;
    };
    (callee == "__cairn_match" && !args.is_empty()).then(|| (&args[0], &args[1..]))
}

/// Split a parsed match arm `__cairn_arm(pat..., value)` into patterns and value.
fn unpack_arm_expr(expr: &Expr) -> Option<(&[Expr], &Expr)> {
    let Expr::Call { callee, args } = expr else {
        return None;
    };
    if callee != "__cairn_arm" || args.is_empty() {
        return None;
    }
    Some((&args[..args.len() - 1], &args[args.len() - 1]))
}

fn zero_expr_for(prog: &ResolvedProgram, unit: &Unit, ty: &ResolvedType) -> Result<Expr, String> {
    Ok(match ty {
        ResolvedType::Bool => Expr::Bool(false),
        ResolvedType::I32 => Expr::Int(0),
        ResolvedType::I64 => Expr::Int64(0),
        ResolvedType::Enum { unit: u, name } => {
            let first = prog
                .enums
                .get(&(u.clone(), name.clone()))
                .and_then(|v| v.first())
                .ok_or_else(|| format!("empty enum `{u}.{name}`"))?
                .clone();
            Expr::Field {
                base: Box::new(Expr::Ident(name.clone())),
                field: first,
            }
        }
        ResolvedType::Struct { unit: u, name } => {
            let decls = prog
                .structs
                .get(&(u.clone(), name.clone()))
                .ok_or_else(|| format!("unknown struct `{u}.{name}`"))?;
            let owner = prog.find_unit(u).unwrap_or(unit);
            let fields = decls
                .iter()
                .map(|d| {
                    let ft = prog.resolve_type(owner, &d.ty).map_err(|e| e.message())?;
                    Ok((d.name.clone(), zero_expr_for(prog, owner, &ft)?))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Expr::StructLit {
                name: name.clone(),
                fields,
                spread: None,
            }
        }
    })
}

fn walk_expr(
    expr: &mut Expr,
    f: &mut dyn FnMut(&mut Expr) -> Result<bool, String>,
) -> Result<(), String> {
    if f(expr)? {
        return Ok(());
    }
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => Ok(()),
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            walk_expr(expr, f)
        }
        Expr::Binary { lhs, rhs, .. } => [lhs, rhs].into_iter().try_for_each(|e| walk_expr(e, f)),
        Expr::Call { args, .. } => args.iter_mut().try_for_each(|a| walk_expr(a, f)),
        Expr::StructLit { fields, .. } => fields.iter_mut().try_for_each(|(_, v)| walk_expr(v, f)),
    }
}

fn s_let(name: String, ty: TypeRef, expr: Expr, span: Span) -> Stmt {
    Stmt::Let {
        name,
        ty,
        expr,
        span,
    }
}

fn s_if(cond: Expr, then_body: Vec<Stmt>, else_body: Vec<Stmt>, span: Span) -> Stmt {
    Stmt::If {
        cond,
        then_body,
        else_body,
        span,
    }
}

fn desugar_pred_unsigned_cmps(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, ResolvedType>,
    expr: &mut Expr,
    span: Span,
) -> Result<(), String> {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
        Expr::Unary { expr: inner, .. }
        | Expr::Cast { expr: inner, .. }
        | Expr::Field { base: inner, .. } => {
            desugar_pred_unsigned_cmps(prog, unit, env, inner, span)?;
        }
        Expr::Binary { lhs, rhs, .. } => {
            desugar_pred_unsigned_cmps(prog, unit, env, lhs, span)?;
            desugar_pred_unsigned_cmps(prog, unit, env, rhs, span)?;
        }
        Expr::StructLit { fields, spread, .. } => {
            for (_, v) in fields {
                desugar_pred_unsigned_cmps(prog, unit, env, v, span)?;
            }
            if let Some(base) = spread {
                desugar_pred_unsigned_cmps(prog, unit, env, base, span)?;
            }
        }
        Expr::Call { callee, args } => {
            for arg in args.iter_mut() {
                desugar_pred_unsigned_cmps(prog, unit, env, arg, span)?;
            }
            if prog.resolve_callee(unit, callee).is_none()
                && let Some((cmp_op, arg_ty)) = unsigned_cmp_builtin(callee)
            {
                if args.len() != 2 {
                    return Err(format!(
                        "{}:{}: call to `{callee}` expected 2 args, got {}",
                        span.line,
                        span.col,
                        args.len()
                    ));
                }
                for (i, arg) in args.iter().enumerate() {
                    let at = check_expr_collecting(prog, unit, env, arg, &mut Vec::new())
                        .map_err(|e| format!("{}:{}: {e}", span.line, span.col))?;
                    if at != arg_ty {
                        return Err(format!(
                            "{}:{}: arg {i} of `{callee}` expected `{}`, got `{}`",
                            span.line,
                            span.col,
                            diag_type(&arg_ty),
                            diag_type(&at)
                        ));
                    }
                }
                *expr = build_unsigned_cmp_expr(cmp_op, &arg_ty, args[0].clone(), args[1].clone());
            }
        }
    }
    Ok(())
}

fn desugar_trace_unsigned_cmps(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, ResolvedType>,
    clauses: &mut [TraceClause],
) -> Result<(), String> {
    for clause in clauses {
        if let TraceClause::When {
            cond,
            clauses: inner,
            span,
        } = clause
        {
            desugar_pred_unsigned_cmps(prog, unit, env, cond, *span)?;
            desugar_trace_unsigned_cmps(prog, unit, env, inner)?;
        }
    }
    Ok(())
}

fn desugar_program_if_exprs(prog: &mut ResolvedProgram) -> Result<(), String> {
    for ui in 0..prog.units.len() {
        let unit = prog.units[ui].clone();
        let mut ops = unit.ops.clone();
        for op in &mut ops {
            if let OpBody::Native(stmts) = &op.body {
                let mut d = IfDesugarer::new(prog, &unit, op)?;
                let out = d.desugar_block(stmts)?;
                op.body = OpBody::Native(out);
            }
            if (!op.rules.is_empty() || !op.traces.is_empty())
                && let Ok(ret_ty) = prog.resolve_type(&unit, &op.ret)
            {
                let mut rule_env = BTreeMap::new();
                let mut ok = true;
                for p in &op.params {
                    if let Ok(pty) = prog.resolve_type(&unit, &p.ty) {
                        rule_env.insert(p.name.clone(), pty);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    rule_env.insert("out".to_string(), ret_ty);
                    for r in &mut op.rules {
                        desugar_pred_unsigned_cmps(prog, &unit, &rule_env, &mut r.when, r.span)?;
                        desugar_pred_unsigned_cmps(prog, &unit, &rule_env, &mut r.assert, r.span)?;
                    }
                    desugar_trace_unsigned_cmps(prog, &unit, &rule_env, &mut op.traces)?;
                }
            }
        }
        let mut protos = unit.protocols.clone();
        for proto in &mut protos {
            if let Ok(state_ty) = prog.resolve_type(&unit, &proto.state_ty) {
                let mut inv_env = BTreeMap::new();
                inv_env.insert("state".to_string(), state_ty);
                for inv in &mut proto.invariants {
                    desugar_pred_unsigned_cmps(prog, &unit, &inv_env, &mut inv.expr, inv.span)?;
                }
            }
        }
        prog.units[ui].ops = ops;
        prog.units[ui].protocols = protos;
    }
    Ok(())
}

struct IfDesugarer<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    env: BTreeMap<String, ResolvedType>,
    next_if: usize,
    next_match: usize,
    next_builtin: usize,
    cur_span: Span,
}

#[derive(Clone, Copy)]
enum Branch<'a> {
    Assign(&'a str),
    Return,
}

impl<'a> IfDesugarer<'a> {
    fn new(prog: &'a ResolvedProgram, unit: &'a Unit, op: &OpDecl) -> Result<Self, String> {
        let env = op
            .params
            .iter()
            .map(|p| {
                let ty = prog.resolve_type(unit, &p.ty).map_err(|e| e.message())?;
                Ok((p.name.clone(), ty))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        Ok(Self {
            prog,
            unit,
            env,
            next_if: 0,
            next_match: 0,
            next_builtin: 0,
            cur_span: op.span,
        })
    }

    fn infer_type(&self, expr: &Expr) -> Result<ResolvedType, String> {
        let mut flat = expr.clone();
        let span = self.cur_span;
        walk_expr(&mut flat, &mut |e| {
            loop {
                if let Some((_, t, _)) = unpack_if_expr(e) {
                    *e = t.clone();
                    continue;
                }
                if let Some((_, arms)) = unpack_match_expr(e) {
                    let value = match arms.first() {
                        None => {
                            return Err(format!(
                                "{}:{}: `match` expression must have at least one arm",
                                span.line, span.col
                            ));
                        }
                        Some(arm) => match unpack_arm_expr(arm) {
                            Some((_, value)) => value.clone(),
                            None => {
                                return Err(format!(
                                    "{}:{}: malformed match arm",
                                    span.line, span.col
                                ));
                            }
                        },
                    };
                    *e = value;
                    continue;
                }
                break;
            }
            Ok(false)
        })?;
        check_expr_collecting(self.prog, self.unit, &self.env, &flat, &mut Vec::new())
    }

    fn hoist_if(&mut self, expr: &Expr, prep: &mut Vec<Stmt>) -> Result<Expr, String> {
        let (c, t, e) = unpack_if_expr(expr).expect("if expression has 3 args");
        let ty = self.infer_type(expr)?;
        let temp = format!("__if_{}", self.next_if);
        self.next_if += 1;
        let span = self.cur_span;
        let tref = resolved_type_to_type_ref(&ty);
        let zero = zero_expr_for(self.prog, self.unit, &ty)?;
        prep.push(s_let(temp.clone(), tref, zero, span));
        let cond = self.rewrite_expr(c, prep)?;
        let tb = self.branch(Branch::Assign(&temp), t)?;
        let eb = self.branch(Branch::Assign(&temp), e)?;
        prep.push(s_if(cond, tb, eb, span));
        Ok(Expr::Ident(temp))
    }

    fn fresh_match_temp(&mut self) -> String {
        loop {
            let name = format!("__match_tmp_{}", self.next_match);
            self.next_match += 1;
            if !self.env.contains_key(&name) {
                return name;
            }
        }
    }

    fn hoist_match(&mut self, expr: &Expr, prep: &mut Vec<Stmt>) -> Result<Expr, String> {
        let ty = self.infer_type(expr)?;
        let temp = self.fresh_match_temp();
        let span = self.cur_span;
        let tref = resolved_type_to_type_ref(&ty);
        let zero = zero_expr_for(self.prog, self.unit, &ty)?;
        prep.push(s_let(temp.clone(), tref, zero, span));
        prep.extend(self.branch(Branch::Assign(&temp), expr)?);
        Ok(Expr::Ident(temp))
    }

    fn rewrite_expr(&mut self, expr: &Expr, prep: &mut Vec<Stmt>) -> Result<Expr, String> {
        let mut out = expr.clone();
        walk_expr(&mut out, &mut |e| {
            if unpack_if_expr(e).is_some() {
                let repl = self.hoist_if(e, prep)?;
                *e = repl;
                return Ok(true);
            }
            if unpack_match_expr(e).is_some() {
                let repl = self.hoist_match(e, prep)?;
                *e = repl;
                return Ok(true);
            }
            if let Expr::Call { callee, args } = e
                && self.prog.resolve_callee(self.unit, callee).is_none()
            {
                if desugared_body_builtin(callee).is_some() {
                    let repl = self.hoist_builtin(callee, args, prep)?;
                    *e = repl;
                    return Ok(true);
                }
                if unsigned_cmp_builtin(callee).is_some() {
                    let repl = self.hoist_unsigned_cmp(callee, args, prep)?;
                    *e = repl;
                    return Ok(true);
                }
            }
            Ok(false)
        })?;
        Ok(out)
    }

    fn hoist_unsigned_cmp(
        &mut self,
        callee: &str,
        args: &[Expr],
        prep: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        let span = self.cur_span;
        let (cmp_op, arg_ty) = unsigned_cmp_builtin(callee).expect("unsigned cmp builtin");
        if args.len() != 2 {
            return Err(format!(
                "{}:{}: call to `{callee}` expected 2 args, got {}",
                span.line,
                span.col,
                args.len()
            ));
        }
        for (i, arg) in args.iter().enumerate() {
            let at = self.infer_type(arg)?;
            if at != arg_ty {
                return Err(format!(
                    "{}:{}: arg {i} of `{callee}` expected `{}`, got `{}`",
                    span.line,
                    span.col,
                    diag_type(&arg_ty),
                    diag_type(&at)
                ));
            }
        }
        let tref = resolved_type_to_type_ref(&arg_ty);
        let mut temps = Vec::with_capacity(2);
        for arg in args {
            let value = self.rewrite_expr(arg, prep)?;
            let temp = self.fresh_builtin_temp();
            prep.push(s_let(temp.clone(), tref.clone(), value, span));
            temps.push(temp);
        }
        Ok(build_unsigned_cmp_expr(
            cmp_op,
            &arg_ty,
            Expr::Ident(temps[0].clone()),
            Expr::Ident(temps[1].clone()),
        ))
    }

    fn fresh_builtin_temp(&mut self) -> String {
        loop {
            let name = format!("__b_{}", self.next_builtin);
            self.next_builtin += 1;
            if !self.env.contains_key(&name) {
                return name;
            }
        }
    }

    fn hoist_builtin(
        &mut self,
        callee: &str,
        args: &[Expr],
        prep: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        let span = self.cur_span;
        let (arity, ty) = desugared_body_builtin(callee).expect("builtin call");
        if args.len() != arity {
            return Err(format!(
                "{}:{}: call to `{callee}` expected {arity} args, got {}",
                span.line,
                span.col,
                args.len()
            ));
        }
        for (i, arg) in args.iter().enumerate() {
            let at = self.infer_type(arg)?;
            if at != ty {
                return Err(format!(
                    "{}:{}: arg {i} of `{callee}` expected `{}`, got `{}`",
                    span.line,
                    span.col,
                    diag_type(&ty),
                    diag_type(&at)
                ));
            }
        }
        let tref = resolved_type_to_type_ref(&ty);
        let zero = zero_expr_for(self.prog, self.unit, &ty)?;
        let mut temps = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.rewrite_expr(arg, prep)?;
            let temp = self.fresh_builtin_temp();
            prep.push(s_let(temp.clone(), tref.clone(), value, span));
            temps.push(temp);
        }
        let result = self.fresh_builtin_temp();
        prep.push(s_let(result.clone(), tref, zero, span));
        let ident = |name: &str| Expr::Ident(name.to_string());
        let assign = |name: &str, expr: Expr| Stmt::Assign {
            name: name.to_string(),
            expr,
            span,
        };
        let cmp = |op: BinOp, lhs: &str, rhs: &str| Expr::Binary {
            op,
            lhs: Box::new(ident(lhs)),
            rhs: Box::new(ident(rhs)),
        };
        let bin = |op: BinOp, lhs: Expr, rhs: Expr| Expr::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        };
        let is_i32 = matches!(ty, ResolvedType::I32);
        let kconst = |v: i64| {
            if is_i32 {
                Expr::Int(v as i32)
            } else {
                Expr::Int64(v)
            }
        };
        let (min_v, max_v) = if is_i32 {
            (i64::from(i32::MIN), i64::from(i32::MAX))
        } else {
            (i64::MIN, i64::MAX)
        };
        let body = if callee.ends_with("_clamp") {
            let inner = s_if(
                cmp(BinOp::Gt, &temps[0], &temps[2]),
                vec![assign(&result, ident(&temps[2]))],
                vec![assign(&result, ident(&temps[0]))],
                span,
            );
            s_if(
                cmp(BinOp::Lt, &temps[0], &temps[1]),
                vec![assign(&result, ident(&temps[1]))],
                vec![inner],
                span,
            )
        } else if callee.ends_with("_min") || callee.ends_with("_max") {
            let op = if callee.ends_with("_min") {
                BinOp::Lt
            } else {
                BinOp::Gt
            };
            s_if(
                cmp(op, &temps[0], &temps[1]),
                vec![assign(&result, ident(&temps[0]))],
                vec![assign(&result, ident(&temps[1]))],
                span,
            )
        } else if callee == "i64_uadd_sat" {
            let (a, b) = (ident(&temps[0]), ident(&temps[1]));
            let sum = bin(BinOp::Add, a.clone(), b.clone());
            let u64_max = Expr::Int64(-1);
            let both_neg = bin(
                BinOp::And,
                bin(BinOp::Lt, a.clone(), kconst(0)),
                bin(BinOp::Lt, b.clone(), kconst(0)),
            );
            let both_nonneg = bin(
                BinOp::And,
                bin(BinOp::Ge, a, kconst(0)),
                bin(BinOp::Ge, b, kconst(0)),
            );
            let mixed = s_if(
                bin(BinOp::Ge, sum.clone(), kconst(0)),
                vec![assign(&result, u64_max.clone())],
                vec![assign(&result, sum.clone())],
                span,
            );
            let nonneg_or_mixed = s_if(both_nonneg, vec![assign(&result, sum)], vec![mixed], span);
            s_if(
                both_neg,
                vec![assign(&result, u64_max)],
                vec![nonneg_or_mixed],
                span,
            )
        } else if callee == "i64_usub_sat" {
            let (a, b) = (ident(&temps[0]), ident(&temps[1]));
            let cond_lt =
                build_unsigned_cmp_expr(BinOp::Lt, &ResolvedType::I64, a.clone(), b.clone());
            s_if(
                cond_lt,
                vec![assign(&result, kconst(0))],
                vec![assign(&result, bin(BinOp::Sub, a, b))],
                span,
            )
        } else if callee.ends_with("_add_sat") || callee.ends_with("_sub_sat") {
            let is_add = callee.ends_with("_add_sat");
            let (a, b) = (ident(&temps[0]), ident(&temps[1]));
            let (max_guard_op, min_guard_op) = if is_add {
                (BinOp::Gt, BinOp::Lt)
            } else {
                (BinOp::Lt, BinOp::Gt)
            };
            let max_guard = bin(max_guard_op, b.clone(), kconst(0));
            let min_guard = bin(min_guard_op, b.clone(), kconst(0));
            let (max_bound_op, min_bound_op) = if is_add {
                (BinOp::Sub, BinOp::Sub)
            } else {
                (BinOp::Add, BinOp::Add)
            };
            let cond_max = bin(
                BinOp::And,
                max_guard,
                bin(
                    BinOp::Gt,
                    a.clone(),
                    bin(max_bound_op, kconst(max_v), b.clone()),
                ),
            );
            let cond_min = bin(
                BinOp::And,
                min_guard,
                bin(
                    BinOp::Lt,
                    a.clone(),
                    bin(min_bound_op, kconst(min_v), b.clone()),
                ),
            );
            let normal_op = if is_add { BinOp::Add } else { BinOp::Sub };
            let inner = s_if(
                cond_min,
                vec![assign(&result, kconst(min_v))],
                vec![assign(&result, bin(normal_op, a, b))],
                span,
            );
            s_if(
                cond_max,
                vec![assign(&result, kconst(max_v))],
                vec![inner],
                span,
            )
        } else {
            let a = ident(&temps[0]);
            let cond_min = bin(BinOp::Eq, a.clone(), kconst(min_v));
            let cond_neg = bin(BinOp::Lt, a.clone(), kconst(0));
            let neg = Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(a.clone()),
            };
            let inner = s_if(
                cond_neg,
                vec![assign(&result, neg)],
                vec![assign(&result, a)],
                span,
            );
            s_if(
                cond_min,
                vec![assign(&result, kconst(max_v))],
                vec![inner],
                span,
            )
        };
        prep.push(body);
        Ok(ident(&result))
    }

    fn match_patterns_from_exprs(&self, exprs: &[Expr]) -> Result<Vec<MatchPat>, String> {
        match_pats_from_exprs(exprs, self.cur_span)
    }

    fn branch(&mut self, target: Branch<'_>, expr: &Expr) -> Result<Vec<Stmt>, String> {
        let span = self.cur_span;
        let mut prep = Vec::new();
        if let Some((c, t, e)) = unpack_if_expr(expr) {
            let cond = self.rewrite_expr(c, &mut prep)?;
            let tb = self.branch(target, t)?;
            let eb = self.branch(target, e)?;
            prep.push(s_if(cond, tb, eb, span));
            return Ok(prep);
        }
        if let Some((scrutinee, arm_exprs)) = unpack_match_expr(expr) {
            if arm_exprs.is_empty() {
                return Err(format!(
                    "{}:{}: `match` expression must have at least one arm",
                    span.line, span.col
                ));
            }
            let scrutinee = self.rewrite_expr(scrutinee, &mut prep)?;
            let mut arms = Vec::with_capacity(arm_exprs.len());
            for arm_expr in arm_exprs {
                let (pat_exprs, value) = unpack_arm_expr(arm_expr)
                    .ok_or_else(|| format!("{}:{}: malformed match arm", span.line, span.col))?;
                let patterns = self.match_patterns_from_exprs(pat_exprs)?;
                let body = self.branch(target, value)?;
                arms.push(MatchArm {
                    patterns,
                    body,
                    span,
                });
            }
            prep.push(Stmt::Match {
                scrutinee,
                arms,
                span,
            });
            return Ok(prep);
        }
        let expr = self.rewrite_expr(expr, &mut prep)?;
        let st = match target {
            Branch::Assign(name) => Stmt::Assign {
                name: name.to_string(),
                expr,
                span,
            },
            Branch::Return => Stmt::Return { expr, span },
        };
        prep.push(st);
        Ok(prep)
    }

    fn desugar_block(&mut self, stmts: &[Stmt]) -> Result<Vec<Stmt>, String> {
        let mut out = Vec::new();
        for s in stmts {
            out.extend(self.desugar_stmt(s)?);
        }
        Ok(out)
    }

    fn desugar_stmt(&mut self, stmt: &Stmt) -> Result<Vec<Stmt>, String> {
        let span = match stmt {
            Stmt::Let { span, .. }
            | Stmt::Assign { span, .. }
            | Stmt::Return { span, .. }
            | Stmt::If { span, .. }
            | Stmt::Repeat { span, .. }
            | Stmt::Match { span, .. } => *span,
        };
        self.cur_span = span;
        let mut out = Vec::new();
        match stmt {
            Stmt::Let { name, ty, expr, .. } => {
                let inferred = matches!(ty, TypeRef::Named(n) if n.is_empty());
                let resolved = match inferred {
                    true => self.infer_type(expr)?,
                    false => validate_type_ref(self.prog, self.unit, ty, span)?,
                };
                let tref = resolved_type_to_type_ref(&resolved);
                let out_ty = if inferred { tref } else { ty.clone() };
                if matches!(expr, Expr::Call { callee, args } if callee == "__cairn_zero" && args.is_empty())
                {
                    let zero = zero_expr_for(self.prog, self.unit, &resolved)?;
                    out.push(s_let(name.clone(), out_ty, zero, span));
                } else if let Some((c, t, e)) = unpack_if_expr(expr) {
                    let zero = zero_expr_for(self.prog, self.unit, &resolved)?;
                    out.push(s_let(name.clone(), out_ty, zero, span));
                    let cond = self.rewrite_expr(c, &mut out)?;
                    let tb = self.branch(Branch::Assign(name), t)?;
                    let eb = self.branch(Branch::Assign(name), e)?;
                    out.push(s_if(cond, tb, eb, span));
                } else if unpack_match_expr(expr).is_some() {
                    let zero = zero_expr_for(self.prog, self.unit, &resolved)?;
                    out.push(s_let(name.clone(), out_ty, zero, span));
                    out.extend(self.branch(Branch::Assign(name), expr)?);
                } else {
                    let expr = self.rewrite_expr(expr, &mut out)?;
                    out.push(s_let(name.clone(), out_ty, expr, span));
                }
                self.env.insert(name.clone(), resolved);
            }
            Stmt::Assign { name, expr, .. } => {
                out.extend(self.branch(Branch::Assign(name), expr)?);
            }
            Stmt::Return { expr, .. } => {
                out.extend(self.branch(Branch::Return, expr)?);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let cond = self.rewrite_expr(cond, &mut out)?;
                let tb = self.desugar_block(then_body)?;
                let eb = self.desugar_block(else_body)?;
                out.push(s_if(cond, tb, eb, span));
            }
            Stmt::Repeat { count, body, .. } => {
                let body = self.desugar_block(body)?;
                out.push(Stmt::Repeat {
                    count: *count,
                    body,
                    span,
                });
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                let scrutinee = self.rewrite_expr(scrutinee, &mut out)?;
                let arms = arms
                    .iter()
                    .map(|arm| {
                        self.cur_span = arm.span;
                        Ok(MatchArm {
                            patterns: arm.patterns.clone(),
                            body: self.desugar_block(&arm.body)?,
                            span: arm.span,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                out.push(Stmt::Match {
                    scrutinee,
                    arms,
                    span: *span,
                });
            }
        }
        Ok(out)
    }
}

pub fn check_trace_consistency(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
) -> Result<(), TraceConsistencyError> {
    let is_extern = matches!(op.body, OpBody::ExternC { .. } | OpBody::ExternExec { .. });
    let canon = |t: &str| {
        prog.resolve_callee(unit, t)
            .unwrap_or_else(|| t.to_string())
    };

    fn check_clause(
        unit: &Unit,
        op: &OpDecl,
        is_extern: bool,
        canon: &dyn Fn(&str) -> String,
        tr: &TraceClause,
    ) -> Result<(), TraceConsistencyError> {
        match tr {
            TraceClause::Forbid { .. } => Ok(()),
            TraceClause::Require { target, .. } => {
                if is_extern {
                    return Err(TraceConsistencyError::UnsupportedOnExtern {
                        unit: unit.name.clone(),
                        op: op.name.clone(),
                        clause: format!("require {target}"),
                    });
                }
                Ok(())
            }
            TraceClause::Order { first, second, .. } => {
                if is_extern {
                    return Err(TraceConsistencyError::UnsupportedOnExtern {
                        unit: unit.name.clone(),
                        op: op.name.clone(),
                        clause: format!("{first} -> {second}"),
                    });
                }
                let q1 = canon(first);
                let q2 = canon(second);
                if q1 == q2 {
                    return Err(TraceConsistencyError::SelfOrder {
                        unit: unit.name.clone(),
                        op: op.name.clone(),
                        target: q1,
                    });
                }
                Ok(())
            }
            TraceClause::When { clauses, .. } => {
                for c in clauses {
                    check_clause(unit, op, is_extern, canon, c)?;
                }
                Ok(())
            }
        }
    }

    let mut forbidden: BTreeSet<String> = BTreeSet::new();
    let mut required: BTreeSet<String> = BTreeSet::new();
    for tr in &op.traces {
        check_clause(unit, op, is_extern, &canon, tr)?;
        match tr {
            TraceClause::Forbid { target, .. } if target != "io" => {
                forbidden.insert(canon(target));
            }
            TraceClause::Require { target, .. } => {
                required.insert(canon(target));
            }
            _ => {}
        }
    }
    if let Some(target) = forbidden.intersection(&required).next() {
        return Err(TraceConsistencyError::Contradictory {
            unit: unit.name.clone(),
            op: op.name.clone(),
            target: target.clone(),
        });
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

/// True when `expr` is syntactically a tautology (`true`, `x == x`,
/// `x <= x`, `x >= x`, `e || !e`-shaped Boolean constants, etc.). Used to
/// reject rules that prove nothing before invoking SMT.
fn expr_is_trivially_true(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(true) => true,
        Expr::Unary {
            op: UnOp::Not,
            expr,
        } => expr_is_trivially_false(expr),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Eq | BinOp::Le | BinOp::Ge => {
                lhs == rhs || (expr_is_trivially_true(lhs) && expr_is_trivially_true(rhs))
            }
            BinOp::Or => expr_is_trivially_true(lhs) || expr_is_trivially_true(rhs),
            BinOp::And => expr_is_trivially_true(lhs) && expr_is_trivially_true(rhs),
            _ => false,
        },
        _ => false,
    }
}

/// True when `expr` is syntactically contradictory (`false`, `x != x`,
/// `x < x`, `x > x`, Boolean constants that cannot hold).
fn expr_is_trivially_false(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(false) => true,
        Expr::Unary {
            op: UnOp::Not,
            expr,
        } => expr_is_trivially_true(expr),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Ne | BinOp::Lt | BinOp::Gt => lhs == rhs,
            BinOp::And => expr_is_trivially_false(lhs) || expr_is_trivially_false(rhs),
            BinOp::Or => expr_is_trivially_false(lhs) && expr_is_trivially_false(rhs),
            _ => false,
        },
        _ => false,
    }
}

fn check_op(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> Result<(), String> {
    let mut param_types: Vec<(String, ResolvedType)> = Vec::with_capacity(op.params.len());
    for p in &op.params {
        let resolved = validate_type_ref(prog, unit, &p.ty, op.span)?;
        param_types.push((p.name.clone(), resolved));
    }
    let ret_ty = validate_type_ref(prog, unit, &op.ret, op.span)?;

    let mut env: BTreeMap<String, ResolvedType> = BTreeMap::new();
    for (pname, pty) in param_types {
        if env.insert(pname.clone(), pty).is_some() {
            return Err(format!(
                "{}:{}: duplicate parameter `{pname}` in op `{}`",
                op.span.line, op.span.col, op.name
            ));
        }
    }

    // Rule checks (with `out` bound to return type). Pure native helper `op`
    // calls are allowed inside rule predicates (never recursive/extern/IO).
    let mut rule_env = env.clone();
    rule_env.insert("out".to_string(), ret_ty.clone());
    let self_q = format!("{}.{}", unit.name, op.name);
    let mut seen_rules: Vec<(&Expr, &Expr, usize)> = Vec::new();
    for r in &op.rules {
        if let Some((_, _, first_line)) = seen_rules
            .iter()
            .find(|(w, a, _)| *w == &r.when && *a == &r.assert)
        {
            return Err(format!(
                "{}:{}: duplicate rule clause in op `{}`: identical `when`/`assert` repeats the rule at line {first_line}",
                r.span.line, r.span.col, op.name
            ));
        }
        seen_rules.push((&r.when, &r.assert, r.span.line));
        let rule_ctx = |e: String| {
            format!(
                "{}:{}: in op `{}` rule: {e}",
                r.span.line, r.span.col, op.name
            )
        };
        reject_body_only_builtins(prog, unit, &r.when).map_err(&rule_ctx)?;
        reject_body_only_builtins(prog, unit, &r.assert).map_err(&rule_ctx)?;
        let mut rule_callees = Vec::new();
        let wt = check_expr_collecting(prog, unit, &rule_env, &r.when, &mut rule_callees).map_err(
            |e| {
                format!(
                    "{}:{}: in op `{}` rule: {e}",
                    r.span.line, r.span.col, op.name
                )
            },
        )?;
        if wt != ResolvedType::Bool {
            return Err(format!(
                "{}:{}: rule `when` condition must be `bool`, got `{}`",
                r.span.line,
                r.span.col,
                diag_type(&wt)
            ));
        }
        let at = check_expr_collecting(prog, unit, &rule_env, &r.assert, &mut rule_callees)
            .map_err(|e| {
                format!(
                    "{}:{}: in op `{}` rule: {e}",
                    r.span.line, r.span.col, op.name
                )
            })?;
        if at != ResolvedType::Bool {
            return Err(format!(
                "{}:{}: rule assertion must be `bool`, got `{}`",
                r.span.line,
                r.span.col,
                diag_type(&at)
            ));
        }
        for callee in &rule_callees {
            validate_rule_callee(prog, unit, &self_q, callee, r.span, &op.name)?;
        }
        if expr_is_trivially_false(&r.when) {
            return Err(format!(
                "{}:{}: VACUOUS RULE: vacuous rule in op `{}`: rule precondition `when` is trivially false and can never hold",
                r.span.line, r.span.col, op.name
            ));
        }
        if expr_is_trivially_true(&r.assert) {
            return Err(format!(
                "{}:{}: tautological rule in op `{}`: assertion is trivially true (TAUTOLOGICAL RULE: assertion holds for all inputs independent of `out`)",
                r.span.line, r.span.col, op.name
            ));
        }
        if !expr_references_ident(&r.assert, "out") && !expr_references_ident(&r.when, "out") {
            return Err(format!(
                "{}:{}: vacuous rule in op `{}`: rule must reference `out`",
                r.span.line, r.span.col, op.name
            ));
        }
        if r.assert == r.when {
            return Err(format!(
                "{}:{}: tautological rule in op `{}`: assertion repeats the `when` precondition (TAUTOLOGICAL RULE: assertion is unconditionally true)",
                r.span.line, r.span.col, op.name
            ));
        }
    }

    // Trace checks.
    for tr in &op.traces {
        check_trace_clause(prog, unit, &rule_env, tr)?;
    }
    check_trace_consistency(prog, unit, op)
        .map_err(|err| format!("{}:{}: {}", op.span.line, op.span.col, err.message()))?;

    if op.is_contract_stub {
        return Ok(());
    }
    // Body + compositional checks.
    if let OpBody::ExternC { symbol } = &op.body {
        validate_extern_c_symbol(symbol).map_err(|msg| {
            format!(
                "{}:{}: extern \"c\" op `{}`: {msg}",
                op.span.line, op.span.col, op.name
            )
        })?;
    } else if let OpBody::ExternExec { command } = &op.body {
        if !op.params.is_empty() {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` takes no parameters, got {}",
                op.span.line,
                op.span.col,
                op.name,
                op.params.len()
            ));
        }
        if ret_ty != ResolvedType::I32 {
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
        let argv = split_exec_command(command);
        if argv.is_empty() {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` command must not be empty",
                op.span.line, op.span.col, op.name
            ));
        }
        if !argv[0].starts_with('/') {
            return Err(format!(
                "{}:{}: extern \"exec\" op `{}` command `{}` must use an absolute path starting with `/`",
                op.span.line, op.span.col, op.name, argv[0]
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
        let always_returns = check_stmts(prog, unit, &ret_ty, &mut local_env, stmts, &mut callees)?;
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
        if let Err(err) = check_op_budget(prog, unit, op) {
            let tight = if matches!(err, BudgetError::UnderDeclared { .. }) {
                worst_case_path_budget(prog, unit, &op.name, stmts).ok()
            } else {
                None
            };
            return Err(format_budget_diagnostic(op.span, &err, tight));
        }
    }

    Ok(())
}

/// C99/C11 keywords: never valid as an `extern "c"` C symbol name, and escaped
/// in generated C headers/harnesses.
pub(crate) const C_RESERVED_KEYWORDS: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "asm",
    "typeof",
    "typeof_unqual",
    "__attribute__",
    "constexpr",
    "nullptr",
    "static_assert",
    "thread_local",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_BitInt",
    "_Bool",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "alignas",
    "alignof",
    "bool",
    "false",
    "true",
    "NULL",
];

/// Fixed-include C stdlib/stdio functions that generated C99 fallback/driver
/// translation units declare or include; extern symbols must not shadow them.
const FIXED_INCLUDE_C_FUNCS: &[&str] = &[
    "abort",
    "abs",
    "aligned_alloc",
    "atexit",
    "atof",
    "atoi",
    "atol",
    "atoll",
    "at_quick_exit",
    "bsearch",
    "calloc",
    "clearerr",
    "div",
    "exit",
    "_Exit",
    "fclose",
    "fdopen",
    "feof",
    "ferror",
    "fflush",
    "fgetc",
    "fgetpos",
    "fgets",
    "fileno",
    "fopen",
    "fprintf",
    "fputc",
    "fputs",
    "fread",
    "free",
    "freopen",
    "fscanf",
    "fseek",
    "fsetpos",
    "ftell",
    "fwrite",
    "getc",
    "getchar",
    "getdelim",
    "getenv",
    "getline",
    "llabs",
    "lldiv",
    "labs",
    "ldiv",
    "malloc",
    "mblen",
    "mbstowcs",
    "mbtowc",
    "memchr",
    "memcmp",
    "memcpy",
    "memmove",
    "memset",
    "mkstemp",
    "perror",
    "pclose",
    "popen",
    "posix_memalign",
    "printf",
    "putc",
    "putchar",
    "puts",
    "putenv",
    "qsort",
    "quick_exit",
    "rand",
    "realpath",
    "realloc",
    "remove",
    "rename",
    "rewind",
    "scanf",
    "setbuf",
    "setenv",
    "setvbuf",
    "snprintf",
    "sprintf",
    "srand",
    "sscanf",
    "strcat",
    "strchr",
    "strcmp",
    "strcpy",
    "strdup",
    "strerror",
    "strlen",
    "strncat",
    "strncmp",
    "strncpy",
    "strndup",
    "strnlen",
    "strrchr",
    "strstr",
    "strtod",
    "strtof",
    "strtok",
    "strtol",
    "strtold",
    "strtoll",
    "strtoul",
    "strtoull",
    "system",
    "tmpfile",
    "tmpnam",
    "ungetc",
    "unsetenv",
    "vfprintf",
    "vfscanf",
    "vprintf",
    "vscanf",
    "vsnprintf",
    "vsprintf",
    "vsscanf",
    "wctomb",
    "wcstombs",
];

/// Verifier-driver runtime globals/helpers and the CRT entry point that are
/// defined in generated C translation units; extern C symbols must not shadow them.
const FIXED_DRIVER_C_SYMBOLS: &[&str] = &[
    "TRACE_NAMES",
    "TRACE_IS_IO",
    "g_steps",
    "g_mem",
    "g_trace",
    "g_trace_len",
    "g_trace_overflow",
    "g_extern_failed",
    "g_extern_fail_sym",
    "g_extern_fail_rule",
    "g_rule_saved_steps",
    "g_rule_saved_trace_len",
    "g_rule_saved_trace_overflow",
    "trace_first_idx",
    "trace_first_io_idx",
    "trace_count",
    "print_trace",
    "_start",
];

/// Validate an `extern "c"` symbol name so it can be spliced verbatim into
/// generated LLVM IR / C99 declarations without injection or collisions.
///
/// Accepts only `^[A-Za-z_][A-Za-z0-9_]*$`, rejects C/C++ keywords, compiler-
/// reserved `__`/`_cairn` names, `main`, fixed-include stdlib/stdio functions,
/// any name `c_ident` would escape, and the generator-owned `cairn_` prefix.
pub fn validate_extern_c_symbol(symbol: &str) -> Result<(), String> {
    if symbol.is_empty() {
        return Err("C symbol name must not be empty".to_string());
    }
    let bytes = symbol.as_bytes();
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        || !bytes[1..]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return Err(format!(
            "C symbol `{symbol}` must match [A-Za-z_][A-Za-z0-9_]*"
        ));
    }
    if C_RESERVED_KEYWORDS.contains(&symbol) {
        return Err(format!("C symbol `{symbol}` is a reserved C keyword/macro"));
    }
    if symbol.starts_with("__") {
        return Err(format!(
            "C symbol `{symbol}` uses the compiler-reserved `__` prefix"
        ));
    }
    if symbol.starts_with("cairn_") {
        return Err(format!(
            "C symbol `{symbol}` collides with the generated `cairn_` symbol namespace"
        ));
    }
    if symbol.starts_with("_cairn") {
        return Err(format!(
            "C symbol `{symbol}` collides with the compiler-reserved `_cairn` namespace"
        ));
    }
    if symbol == "main" {
        return Err(format!(
            "C symbol `{symbol}` is reserved for the C `main` entry point"
        ));
    }
    if FIXED_INCLUDE_C_FUNCS.contains(&symbol) {
        return Err(format!(
            "C symbol `{symbol}` collides with a fixed-include C stdlib/stdio function"
        ));
    }
    if FIXED_DRIVER_C_SYMBOLS.contains(&symbol) {
        return Err(format!(
            "C symbol `{symbol}` collides with a verifier-driver runtime symbol or CRT entry point"
        ));
    }
    let escaped = crate::llvm::c_ident(symbol);
    if escaped != symbol {
        return Err(format!(
            "C symbol `{symbol}` collides with a reserved C/C++ keyword, macro, typedef, or namespace (escaped as `{escaped}`)"
        ));
    }
    Ok(())
}

fn check_trace_clause(
    prog: &ResolvedProgram,
    unit: &Unit,
    rule_env: &BTreeMap<String, ResolvedType>,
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
            if ct != ResolvedType::Bool {
                return Err(format!(
                    "{}:{}: trace `when` condition must be `bool`, got `{}`",
                    span.line,
                    span.col,
                    diag_type(&ct)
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
    ret_ty: &ResolvedType,
    env: &mut BTreeMap<String, ResolvedType>,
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
                reject_dotted_decl_name("local", name, *span)?;
                let declared = validate_type_ref(prog, unit, ty, *span)?;
                let et = check_expr_collecting(prog, unit, env, expr, callees)?;
                if et != declared {
                    return Err(format!(
                        "{}:{}: `let {name}` declared `{}`, got `{}` (type mismatch)",
                        span.line,
                        span.col,
                        diag_type(&declared),
                        diag_type(&et)
                    ));
                }
                env.insert(name.clone(), declared);
            }
            Stmt::Assign { name, expr, span } => {
                reject_dotted_decl_name("local", name, *span)?;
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
                        "{}:{}: assignment to `{name}` expects `{}`, got `{}` (type mismatch)",
                        span.line,
                        span.col,
                        diag_type(expected),
                        diag_type(&et)
                    ));
                }
            }
            Stmt::Repeat { count, body, .. } => {
                // The body is checked in a cloned scope so `let` bindings inside
                // the loop do not leak to the surrounding block. Reassignment of
                // outer locals is still visible through the clone.
                let mut body_env = env.clone();
                let body_always_returns =
                    check_stmts(prog, unit, ret_ty, &mut body_env, body, callees)?;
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
                if ct != ResolvedType::Bool {
                    return Err(format!(
                        "{}:{}: `if` condition must be `bool`, got `{}`",
                        span.line,
                        span.col,
                        diag_type(&ct)
                    ));
                }
                if expr_is_trivially_false(cond) && !then_body.is_empty() {
                    return Err(format!(
                        "{}:{}: DEAD BRANCH: `if` condition is trivially false in unit `{}`",
                        span.line, span.col, unit.name
                    ));
                }
                if expr_is_trivially_true(cond) && !else_body.is_empty() {
                    return Err(format!(
                        "{}:{}: DEAD BRANCH: `else` branch after trivially true `if` condition in unit `{}`",
                        span.line, span.col, unit.name
                    ));
                }
                if let Some(Stmt::If {
                    cond: inner_cond,
                    span: inner_span,
                    ..
                }) = else_body.first()
                    && inner_cond == cond
                {
                    return Err(format!(
                        "{}:{}: shadowed `else if` condition in unit `{}` repeats the outer `if` condition at line {} and can never be taken",
                        inner_span.line, inner_span.col, unit.name, span.line
                    ));
                }
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                let tr = check_stmts(prog, unit, ret_ty, &mut then_env, then_body, callees)?;
                let er = check_stmts(prog, unit, ret_ty, &mut else_env, else_body, callees)?;
                if tr && er {
                    returned = true;
                }
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                let st = check_expr_collecting(prog, unit, env, scrutinee, callees)?;
                let (enum_unit, enum_name) = match st {
                    ResolvedType::Enum { unit: u, name: n } => (u, n),
                    other => {
                        return Err(format!(
                            "{}:{}: `match` scrutinee must be a closed enum, got `{}`",
                            span.line,
                            span.col,
                            diag_type(&other)
                        ));
                    }
                };
                if arms.is_empty() {
                    return Err(format!(
                        "{}:{}: `match` on `{enum_unit}.{enum_name}` must have at least one arm",
                        span.line, span.col
                    ));
                }
                let variants = prog
                    .enums
                    .get(&(enum_unit.clone(), enum_name.clone()))
                    .cloned()
                    .unwrap_or_default();
                let mut covered: BTreeSet<usize> = BTreeSet::new();
                let mut has_wildcard = false;
                let mut all_arms_return = true;
                for arm in arms {
                    if has_wildcard {
                        return Err(format!(
                            "{}:{}: unreachable match arm after wildcard `_`",
                            arm.span.line, arm.span.col
                        ));
                    }
                    let mut arm_has_wildcard = false;
                    for pat in &arm.patterns {
                        match prog.resolve_match_pattern(unit, &enum_unit, &enum_name, pat)? {
                            None => {
                                if arm.patterns.len() > 1 {
                                    return Err(format!(
                                        "{}:{}: wildcard `_` cannot be combined with other patterns",
                                        arm.span.line, arm.span.col
                                    ));
                                }
                                if covered.len() == variants.len() {
                                    return Err(format!(
                                        "{}:{}: unreachable wildcard `_` in match on `{enum_unit}.{enum_name}` (all variants already covered)",
                                        arm.span.line, arm.span.col
                                    ));
                                }
                                arm_has_wildcard = true;
                            }
                            Some((idx, vname)) => {
                                if !covered.insert(idx) {
                                    return Err(format!(
                                        "{}:{}: duplicate match pattern `{enum_name}.{vname}`",
                                        arm.span.line, arm.span.col
                                    ));
                                }
                            }
                        }
                    }
                    if arm_has_wildcard {
                        has_wildcard = true;
                    }
                    let mut arm_env = env.clone();
                    let arm_ret =
                        check_stmts(prog, unit, ret_ty, &mut arm_env, &arm.body, callees)?;
                    if !arm_ret {
                        all_arms_return = false;
                    }
                }
                if !has_wildcard && covered.len() < variants.len() {
                    let missing: Vec<String> = variants
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| !covered.contains(i))
                        .map(|(_, v)| format!("{enum_name}.{v}"))
                        .collect();
                    return Err(format!(
                        "{}:{}: non-exhaustive match on `{enum_unit}.{enum_name}`: missing variants {}",
                        span.line,
                        span.col,
                        missing.join(", ")
                    ));
                }
                if all_arms_return {
                    returned = true;
                }
            }
            Stmt::Return { expr, span } => {
                let et = check_expr_collecting(prog, unit, env, expr, callees)?;
                if &et != ret_ty {
                    return Err(format!(
                        "{}:{}: `return` expected `{}`, got `{}`",
                        span.line,
                        span.col,
                        diag_type(ret_ty),
                        diag_type(&et)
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
    env: &BTreeMap<String, ResolvedType>,
    expr: &Expr,
    allow_calls: bool,
) -> Result<ResolvedType, String> {
    let mut dummy = Vec::new();
    let ty = check_expr_collecting(prog, unit, env, expr, &mut dummy)?;
    if !allow_calls && !dummy.is_empty() {
        return Err("op calls are not allowed inside `rule` or `trace` predicates".to_string());
    }
    reject_body_only_builtins(prog, unit, expr)?;
    Ok(ty)
}

fn reject_body_only_builtins(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
) -> Result<(), String> {
    let mut body_only = None;
    visit_expr_callees(expr, &mut |callee| {
        if body_only.is_none()
            && prog.resolve_callee(unit, callee).is_none()
            && desugared_body_builtin(callee).is_some()
        {
            body_only = Some(callee.to_string());
        }
    });
    if let Some(name) = body_only {
        return Err(format!(
            "`{name}` is only supported inside op bodies (wrap it in a helper `op` for rules/traces)"
        ));
    }
    Ok(())
}

fn check_expr_collecting(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, ResolvedType>,
    expr: &Expr,
    callees: &mut Vec<String>,
) -> Result<ResolvedType, String> {
    match expr {
        Expr::Bool(_) => Ok(ResolvedType::Bool),
        Expr::Int(_) => Ok(ResolvedType::I32),
        Expr::Int64(_) => Ok(ResolvedType::I64),
        Expr::Ident(name) => {
            if let Some(ty) = env.get(name) {
                return Ok(ty.clone());
            }
            if let Some((ty, _)) = prog.resolve_variant_resolved(unit, name) {
                return Ok(ty);
            }
            let ambig = prog.ambiguous_variant_enums(unit, name);
            if !ambig.is_empty() {
                let hints = ambig
                    .iter()
                    .map(|e| format!("`{e}.{name}`"))
                    .collect::<Vec<_>>()
                    .join(" or ");
                return Err(format!(
                    "ambiguous variant `{name}` in unit `{}` matches multiple enums ({}); qualify it as {hints}",
                    unit.name,
                    ambig.join(", ")
                ));
            }
            Err(format!(
                "unknown identifier or variant `{name}` in unit `{}`",
                unit.name
            ))
        }
        Expr::Unary { op, expr } => {
            let t = check_expr_collecting(prog, unit, env, expr, callees)?;
            match op {
                UnOp::Not if t == ResolvedType::Bool => Ok(ResolvedType::Bool),
                UnOp::Neg if matches!(t, ResolvedType::I32 | ResolvedType::I64) => Ok(t),
                _ => Err(format!("invalid unary op `{op:?}` on `{}`", diag_type(&t))),
            }
        }
        Expr::Cast { target, expr } => {
            let t = check_expr_collecting(prog, unit, env, expr, callees)?;
            if !matches!(t, ResolvedType::I32 | ResolvedType::I64) {
                let target_name = match target {
                    CastTarget::I32 => "i32",
                    CastTarget::I64 => "i64",
                };
                return Err(format!(
                    "invalid cast `{target_name}(...)` on `{}` (expected `I32` or `I64`)",
                    diag_type(&t)
                ));
            }
            Ok(match target {
                CastTarget::I32 => ResolvedType::I32,
                CastTarget::I64 => ResolvedType::I64,
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let lt = check_expr_collecting(prog, unit, env, lhs, callees)?;
            let rt = check_expr_collecting(prog, unit, env, rhs, callees)?;
            if lt != rt {
                return Err(format!(
                    "type mismatch in binary `{op:?}`: `{}` vs `{}`",
                    diag_type(&lt),
                    diag_type(&rt)
                ));
            }
            match op {
                BinOp::Eq | BinOp::Ne => Ok(ResolvedType::Bool),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    if matches!(lt, ResolvedType::I32 | ResolvedType::I64) =>
                {
                    Ok(ResolvedType::Bool)
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                    if matches!(lt, ResolvedType::I32 | ResolvedType::I64) =>
                {
                    Ok(lt)
                }
                BinOp::And | BinOp::Or if lt == ResolvedType::Bool => Ok(ResolvedType::Bool),
                _ => Err(format!(
                    "invalid binary op `{op:?}` on `{}`",
                    diag_type(&lt)
                )),
            }
        }
        Expr::StructLit {
            name,
            fields,
            spread,
        } => check_struct_literal(prog, unit, env, name, fields, spread.as_deref(), callees),
        Expr::Field { base, field } => {
            // Qualified closed-enum variant `TypeName.VariantName`.
            if let Expr::Ident(tname) = base.as_ref()
                && !env.contains_key(tname)
            {
                match prog.resolve_type(unit, &TypeRef::Named(tname.clone())) {
                    Ok(ResolvedType::Enum { unit: owner, name }) => {
                        let vs = prog.enums.get(&(owner.clone(), name.clone())).unwrap();
                        if vs.iter().any(|v| v == field) {
                            return Ok(ResolvedType::Enum { unit: owner, name });
                        }
                        return Err(format!(
                            "unknown variant `{field}` on enum `{owner}.{name}` in unit `{}`",
                            unit.name
                        ));
                    }
                    Err(err @ TypeResolveError::Ambiguous { .. }) => {
                        return Err(err.message());
                    }
                    Ok(_) | Err(TypeResolveError::Unknown { .. }) => {}
                }
            }
            let base_ty = check_expr_collecting(prog, unit, env, base, callees)?;
            let ResolvedType::Struct {
                unit: struct_unit,
                name: struct_name,
            } = base_ty
            else {
                return Err(format!(
                    "field projection `.{field}` requires a struct, got `{}`",
                    diag_type(&base_ty)
                ));
            };
            let fields = prog
                .structs
                .get(&(struct_unit.clone(), struct_name.clone()))
                .ok_or_else(|| {
                    format!("field projection `.{field}` requires a struct, got `{struct_unit}.{struct_name}`")
                })?;
            let decl = fields.iter().find(|f| &f.name == field).ok_or_else(|| {
                format!(
                    "unknown field `{field}` on struct `{struct_name}` in unit `{}`",
                    unit.name
                )
            })?;
            let owner_unit = prog
                .find_unit(&struct_unit)
                .expect("checked struct owner unit");
            prog.resolve_type(owner_unit, &decl.ty)
                .map_err(|err| err.message())
        }
        Expr::Call { callee, args } => {
            if callee == "__cairn_if" {
                return Err(
                    "if-expression is only allowed inside op bodies; use when/=> in rules"
                        .to_string(),
                );
            }
            if callee == "__cairn_match" || callee == "__cairn_arm" {
                return Err(format!(
                    "`{callee}` is a reserved compiler intrinsic; match expressions are only allowed inside op bodies (use a `match` statement or helper `op` in rules/traces)"
                ));
            }
            if callee == "__cairn_zero" {
                return Err(
                    "`__cairn_zero` is a reserved compiler intrinsic and is only valid as the initializer of a typed `let name: T;` statement"
                        .to_string(),
                );
            }
            if prog.resolve_callee(unit, callee).is_none()
                && let Some((arity, ty)) = desugared_body_builtin(callee)
            {
                if args.len() != arity {
                    return Err(format!(
                        "call to `{callee}` expected {arity} args, got {}",
                        args.len()
                    ));
                }
                for (i, arg) in args.iter().enumerate() {
                    let at = check_expr_collecting(prog, unit, env, arg, callees)?;
                    if at != ty {
                        return Err(format!(
                            "arg {i} of `{callee}` expected `{}`, got `{}`",
                            diag_type(&ty),
                            diag_type(&at)
                        ));
                    }
                }
                return Ok(ty);
            }
            if prog.resolve_callee(unit, callee).is_none()
                && let Some((_, arg_ty)) = unsigned_cmp_builtin(callee)
            {
                if args.len() != 2 {
                    return Err(format!(
                        "call to `{callee}` expected 2 args, got {}",
                        args.len()
                    ));
                }
                for (i, arg) in args.iter().enumerate() {
                    let at = check_expr_collecting(prog, unit, env, arg, callees)?;
                    if at != arg_ty {
                        return Err(format!(
                            "arg {i} of `{callee}` expected `{}`, got `{}`",
                            diag_type(&arg_ty),
                            diag_type(&at)
                        ));
                    }
                }
                return Ok(ResolvedType::Bool);
            }
            if prog.resolve_callee(unit, callee).is_none() && is_i64_mul_div_builtin(callee) {
                if args.len() != 3 {
                    return Err(format!(
                        "call to `{callee}` expected 3 args, got {}",
                        args.len()
                    ));
                }
                for (i, arg) in args.iter().enumerate() {
                    let at = check_expr_collecting(prog, unit, env, arg, callees)?;
                    if at != ResolvedType::I64 {
                        return Err(format!(
                            "arg {i} of `{callee}` expected `I64`, got `{}`",
                            diag_type(&at)
                        ));
                    }
                }
                return Ok(ResolvedType::I64);
            }
            let q = prog
                .resolve_callee(unit, callee)
                .ok_or_else(|| format!("unknown callee `{callee}` in unit `{}`", unit.name))?;
            let (callee_unit_name, op_idx) = &prog.op_index[&q];
            let callee_unit = prog
                .find_unit(callee_unit_name)
                .expect("checked callee unit");
            let target = &callee_unit.ops[*op_idx];
            if args.len() != target.params.len() {
                return Err(format!(
                    "call to `{q}` expected {} args, got {}",
                    target.params.len(),
                    args.len()
                ));
            }
            for (arg, param) in args.iter().zip(&target.params) {
                let at = check_expr_collecting(prog, unit, env, arg, callees)?;
                let expected = prog
                    .resolve_type(callee_unit, &param.ty)
                    .map_err(|err| err.message())?;
                if at != expected {
                    return Err(format!(
                        "arg `{}` of `{q}` expected `{}`, got `{}`",
                        param.name,
                        diag_type(&expected),
                        diag_type(&at)
                    ));
                }
            }
            callees.push(q);
            prog.resolve_type(callee_unit, &target.ret)
                .map_err(|err| err.message())
        }
    }
}

/// Type-check a struct literal `Name { field: expr, ... }`.
/// Field names are order-independent; every declared field must be supplied
/// exactly once and each value must match the declared field type.
fn validate_rule_callee(
    prog: &ResolvedProgram,
    unit: &Unit,
    self_q: &str,
    callee: &str,
    span: Span,
    op_name: &str,
) -> Result<(), String> {
    let Some(q) = prog.resolve_callee(unit, callee) else {
        return Err(format!(
            "{}:{}: unknown op `{callee}` called in rule of op `{op_name}`",
            span.line, span.col
        ));
    };
    if q == self_q {
        return Err(format!(
            "{}:{}: op `{op_name}` cannot call itself inside its own `rule`",
            span.line, span.col
        ));
    }
    let mut stack = vec![q];
    let mut seen = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur.clone()) {
            continue;
        }
        if cur == self_q {
            return Err(format!(
                "{}:{}: op `{callee}` called in rule of `{op_name}` transitively calls `{op_name}`",
                span.line, span.col
            ));
        }
        let Some(target) = prog.find_op(&cur) else {
            continue;
        };
        let (owner_name, _) = &prog.op_index[&cur];
        let owner = prog.find_unit(owner_name).expect("owner unit");
        let OpBody::Native(stmts) = &target.body else {
            return Err(format!(
                "{}:{}: rule in op `{op_name}` cannot call extern op `{cur}`",
                span.line, span.col
            ));
        };
        let mut edges = BTreeSet::new();
        collect_resolved_stmt_callees(prog, owner, stmts, &mut edges);
        for e in edges {
            stack.push(e);
        }
    }
    Ok(())
}

fn check_struct_literal(
    prog: &ResolvedProgram,
    unit: &Unit,
    env: &BTreeMap<String, ResolvedType>,
    name: &str,
    fields: &[(String, Expr)],
    spread: Option<&Expr>,
    callees: &mut Vec<String>,
) -> Result<ResolvedType, String> {
    let (struct_unit, struct_name) =
        match prog.resolve_type(unit, &TypeRef::Named(name.to_string())) {
            Ok(ResolvedType::Struct { unit, name }) => (unit, name),
            Err(err @ TypeResolveError::Ambiguous { .. }) => return Err(err.message()),
            Ok(_) | Err(TypeResolveError::Unknown { .. }) => {
                return Err(format!(
                    "unknown struct type `{name}` in unit `{}`",
                    unit.name
                ));
            }
        };
    let decls = prog
        .structs
        .get(&(struct_unit.clone(), struct_name.clone()))
        .ok_or_else(|| format!("unknown struct type `{name}` in unit `{}`", unit.name))?;
    let owner_unit = prog
        .find_unit(&struct_unit)
        .expect("checked struct owner unit");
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
        let declared_ty = prog
            .resolve_type(owner_unit, &declared.ty)
            .map_err(|err| err.message())?;
        let value_ty = check_expr_collecting(prog, unit, env, value, callees)?;
        if value_ty != declared_ty {
            return Err(format!(
                "struct literal `{name}` field `{fname}` expected `{}`, got `{}`",
                diag_type(&declared_ty),
                diag_type(&value_ty)
            ));
        }
    }
    if let Some(base) = spread {
        if !is_pure_spread_base(base) {
            return Err(format!(
                "struct update `..base` in `{name}` requires a variable or field path"
            ));
        }
        let base_ty = check_expr_collecting(prog, unit, env, base, callees)?;
        let expected_ty = ResolvedType::Struct {
            unit: struct_unit.clone(),
            name: struct_name.clone(),
        };
        if base_ty != expected_ty {
            return Err(format!(
                "struct update `..base` in `{name}` expected `{}`, got `{}`",
                diag_type(&expected_ty),
                diag_type(&base_ty)
            ));
        }
    } else {
        for decl in decls {
            if !provided.contains(&decl.name) {
                return Err(format!(
                    "struct literal `{name}` is missing field `{}`",
                    decl.name
                ));
            }
        }
    }
    Ok(ResolvedType::Struct {
        unit: struct_unit,
        name: struct_name,
    })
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
                let cost = expr_budget(prog, unit, op_name, expr)?
                    .checked_add_steps(1, &unit.name, op_name)?;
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
                let cost = expr_budget(prog, unit, op_name, expr)?
                    .checked_add_steps(1, &unit.name, op_name)?;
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
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                let scrut_cost = expr_budget(prog, unit, op_name, scrutinee)?;
                let mut branch_cost = BudgetCost::ZERO;
                for arm in arms {
                    let arm_cost = worst_case_path_budget(prog, unit, op_name, &arm.body)?;
                    branch_cost = branch_cost.max_branch(arm_cost);
                }
                let match_cost = scrut_cost
                    .checked_add_steps(1, &unit.name, op_name)?
                    .checked_add(branch_cost, &unit.name, op_name)?;
                total = total.checked_add(match_cost, &unit.name, op_name)?;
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
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => Ok(BudgetCost::ZERO),
        Expr::Field { base, .. } => expr_budget(prog, unit, op_name, base),
        Expr::StructLit { fields, .. } => {
            let mut total = BudgetCost::ZERO;
            for (_, value) in fields {
                let field_cost = expr_budget(prog, unit, op_name, value)?;
                total = total.checked_add(field_cost, &unit.name, op_name)?;
            }
            Ok(total)
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } => {
            expr_budget(prog, unit, op_name, expr)
        }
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
            } else if prog.resolve_callee(unit, callee).is_none() && is_i64_mul_div_builtin(callee)
            {
                total = total.checked_add_steps(4, &unit.name, op_name)?;
            }
            Ok(total)
        }
    }
}

pub(crate) fn expr_references_ident(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) => false,
        Expr::Ident(name) => name == target,
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_references_ident(expr, target)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_references_ident(lhs, target) || expr_references_ident(rhs, target)
        }
        Expr::Call { args, .. } => args.iter().any(|a| expr_references_ident(a, target)),
        Expr::StructLit { fields, spread, .. } => {
            fields.iter().any(|(_, e)| expr_references_ident(e, target))
                || spread
                    .as_ref()
                    .is_some_and(|base| expr_references_ident(base, target))
        }
    }
}

/// Returns `(uses_div, uses_rem)` across all native bodies, rules, and trace
/// predicates in `prog`, so code emitters only emit division/remainder helpers
/// when needed (preserving exact IR/Rust hashes for programs without them).
pub fn program_uses_div_rem(prog: &ResolvedProgram) -> (bool, bool) {
    fn scan_expr(expr: &Expr, div: &mut bool, rem: &mut bool) {
        match expr {
            Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
            Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
                scan_expr(expr, div, rem)
            }
            Expr::Binary { op, lhs, rhs } => {
                if *op == BinOp::Div {
                    *div = true;
                } else if *op == BinOp::Rem {
                    *rem = true;
                }
                scan_expr(lhs, div, rem);
                scan_expr(rhs, div, rem);
            }
            Expr::Call { args, .. } => {
                for a in args {
                    scan_expr(a, div, rem);
                }
            }
            Expr::StructLit { fields, .. } => {
                for (_, e) in fields {
                    scan_expr(e, div, rem);
                }
            }
        }
    }
    fn scan_stmts(stmts: &[Stmt], div: &mut bool, rem: &mut bool) {
        for s in stmts {
            match s {
                Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                    scan_expr(expr, div, rem);
                }
                Stmt::Repeat { body, .. } => scan_stmts(body, div, rem),
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    scan_expr(cond, div, rem);
                    scan_stmts(then_body, div, rem);
                    scan_stmts(else_body, div, rem);
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    scan_expr(scrutinee, div, rem);
                    for arm in arms {
                        scan_stmts(&arm.body, div, rem);
                    }
                }
            }
        }
    }
    fn scan_traces(clauses: &[TraceClause], div: &mut bool, rem: &mut bool) {
        for c in clauses {
            if let TraceClause::When { cond, clauses, .. } = c {
                scan_expr(cond, div, rem);
                scan_traces(clauses, div, rem);
            }
        }
    }
    let (mut div, mut rem) = (false, false);
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::Native(stmts) = &op.body {
                scan_stmts(stmts, &mut div, &mut rem);
            }
            for r in &op.rules {
                scan_expr(&r.when, &mut div, &mut rem);
                scan_expr(&r.assert, &mut div, &mut rem);
            }
            scan_traces(&op.traces, &mut div, &mut rem);
        }
    }
    (div, rem)
}

/// Returns `(uses_floor, uses_ceil)` for unshadowed `i64_mul_div_floor` /
/// `i64_mul_div_ceil` calls across native bodies, rules, and trace predicates.
pub fn program_i64_mul_div_usage(prog: &ResolvedProgram) -> (bool, bool) {
    fn record(prog: &ResolvedProgram, unit: &Unit, callee: &str, flags: &mut (bool, bool)) {
        if prog.resolve_callee(unit, callee).is_some() {
            return;
        }
        match callee {
            "i64_mul_div_floor" => flags.0 = true,
            "i64_mul_div_ceil" => flags.1 = true,
            _ => {}
        }
    }
    fn scan_traces(
        prog: &ResolvedProgram,
        unit: &Unit,
        tr: &TraceClause,
        flags: &mut (bool, bool),
    ) {
        if let TraceClause::When { cond, clauses, .. } = tr {
            visit_expr_callees(cond, &mut |c| record(prog, unit, c, flags));
            for c in clauses {
                scan_traces(prog, unit, c, flags);
            }
        }
    }
    let mut flags = (false, false);
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::Native(stmts) = &op.body {
                visit_stmt_callees(stmts, &mut |c| record(prog, u, c, &mut flags));
            }
            for r in &op.rules {
                visit_expr_callees(&r.when, &mut |c| record(prog, u, c, &mut flags));
                visit_expr_callees(&r.assert, &mut |c| record(prog, u, c, &mut flags));
            }
            for tr in &op.traces {
                scan_traces(prog, u, tr, &mut flags);
            }
        }
    }
    flags
}

/// True when any type declaration, op signature, binding, or literal in `prog` uses `i64`.
pub fn program_uses_i64(prog: &ResolvedProgram) -> bool {
    fn expr_uses_i64(expr: &Expr) -> bool {
        match expr {
            Expr::Int64(_)
            | Expr::Cast {
                target: CastTarget::I64,
                ..
            } => true,
            Expr::Bool(_) | Expr::Int(_) | Expr::Ident(_) => false,
            Expr::Unary { expr, .. }
            | Expr::Cast {
                target: CastTarget::I32,
                expr,
            }
            | Expr::Field { base: expr, .. } => expr_uses_i64(expr),
            Expr::Binary { lhs, rhs, .. } => expr_uses_i64(lhs) || expr_uses_i64(rhs),
            Expr::Call { callee, args } => {
                is_i64_mul_div_builtin(callee) || args.iter().any(expr_uses_i64)
            }
            Expr::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_uses_i64(e)),
        }
    }
    fn stmts_use_i64(stmts: &[Stmt]) -> bool {
        stmts.iter().any(|s| match s {
            Stmt::Let { ty, expr, .. } => *ty == TypeRef::I64 || expr_uses_i64(expr),
            Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => expr_uses_i64(expr),
            Stmt::Repeat { body, .. } => stmts_use_i64(body),
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => expr_uses_i64(cond) || stmts_use_i64(then_body) || stmts_use_i64(else_body),
            Stmt::Match {
                scrutinee, arms, ..
            } => expr_uses_i64(scrutinee) || arms.iter().any(|a| stmts_use_i64(&a.body)),
        })
    }
    fn traces_use_i64(clauses: &[TraceClause]) -> bool {
        clauses.iter().any(|c| match c {
            TraceClause::When { cond, clauses, .. } => {
                expr_uses_i64(cond) || traces_use_i64(clauses)
            }
            _ => false,
        })
    }
    prog.units.iter().any(|u| {
        u.types.iter().any(|td| match &td.kind {
            TypeKind::Struct { fields } => fields.iter().any(|f| f.ty == TypeRef::I64),
            TypeKind::Enum { .. } => false,
        }) || u.ops.iter().any(|op| {
            op.ret == TypeRef::I64
                || op.params.iter().any(|p| p.ty == TypeRef::I64)
                || matches!(&op.body, OpBody::Native(stmts) if stmts_use_i64(stmts))
                || op
                    .rules
                    .iter()
                    .any(|r| expr_uses_i64(&r.when) || expr_uses_i64(&r.assert))
                || traces_use_i64(&op.traces)
        })
    })
}

/// Resolve the nominal struct `(unit, name)` of a checked expression.
pub fn expr_struct_type(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    env: &BTreeMap<String, ResolvedType>,
) -> Option<(String, String)> {
    let mut dummy = Vec::new();
    match check_expr_collecting(prog, unit, env, expr, &mut dummy).ok()? {
        ResolvedType::Struct { unit, name } => Some((unit, name)),
        _ => None,
    }
}

/// Resolve the nominal enum `(unit, name)` of a checked expression.
pub fn expr_enum_type(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    env: &BTreeMap<String, ResolvedType>,
) -> Option<(String, String)> {
    let mut dummy = Vec::new();
    match check_expr_collecting(prog, unit, env, expr, &mut dummy).ok()? {
        ResolvedType::Enum { unit: eu, name: en } => Some((eu, en)),
        _ => None,
    }
}

/// Static type of an identifier, struct literal, call, or field projection;
/// `None` for scalar literals/operators and unqualified enum variants.
pub(crate) fn resolve_nonscalar_expr_type<'a>(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    lookup: &dyn Fn(&str) -> Option<&'a ResolvedType>,
) -> Option<ResolvedType> {
    match expr {
        Expr::Ident(name) => lookup(name).cloned(),
        Expr::StructLit { name, .. } => prog.resolve_type(unit, &TypeRef::Named(name.clone())).ok(),
        Expr::Call { callee, .. } => {
            if prog.resolve_callee(unit, callee).is_none() && unsigned_cmp_builtin(callee).is_some()
            {
                return Some(ResolvedType::Bool);
            }
            if prog.resolve_callee(unit, callee).is_none() && is_i64_mul_div_builtin(callee) {
                return Some(ResolvedType::I64);
            }
            let (owner, idx) = prog.op_index.get(&prog.resolve_callee(unit, callee)?)?;
            let ou = prog.units.iter().find(|u| u.name == *owner)?;
            prog.resolve_type(ou, &ou.ops[*idx].ret).ok()
        }
        Expr::Field { base, field } => {
            let ResolvedType::Struct {
                unit: sunit,
                name: sname,
            } = resolve_nonscalar_expr_type(prog, unit, base, lookup)?
            else {
                return None;
            };
            let ou = prog.units.iter().find(|u| u.name == sunit)?;
            let fd = prog
                .structs
                .get(&(sunit, sname))?
                .iter()
                .find(|f| &f.name == field)?;
            prog.resolve_type(ou, &fd.ty).ok()
        }
        _ => None,
    }
}

/// True when `expr` statically evaluates to `ResolvedType::I64`, using a
/// caller-supplied variable-type lookup closure (avoiding temporary env maps).
pub fn expr_is_i64_with<'a>(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    lookup: &dyn Fn(&str) -> Option<&'a ResolvedType>,
) -> bool {
    match expr {
        Expr::Int64(_)
        | Expr::Cast {
            target: CastTarget::I64,
            ..
        } => true,
        Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Cast {
            target: CastTarget::I32,
            ..
        }
        | Expr::StructLit { .. }
        | Expr::Unary { op: UnOp::Not, .. } => false,
        Expr::Ident(name) => lookup(name) == Some(&ResolvedType::I64),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => expr_is_i64_with(prog, unit, expr, lookup),
        Expr::Binary { op, lhs, .. } => {
            matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
            ) && expr_is_i64_with(prog, unit, lhs, lookup)
        }
        Expr::Call { .. } | Expr::Field { .. } => {
            resolve_nonscalar_expr_type(prog, unit, expr, lookup) == Some(ResolvedType::I64)
        }
    }
}

/// True when `expr` statically evaluates to `ResolvedType::I64`.
pub fn expr_is_i64(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    env: &BTreeMap<String, ResolvedType>,
) -> bool {
    expr_is_i64_with(prog, unit, expr, &|name| env.get(name))
}

/// Returns `(div32, rem32, div64, rem64)` across native op bodies only, so
/// zero-FFI source emitters never emit unused `i32` or `i64` helpers.
pub fn program_bodies_use_div_rem_by_width(prog: &ResolvedProgram) -> (bool, bool, bool, bool) {
    fn scan_expr(
        prog: &ResolvedProgram,
        unit: &Unit,
        env: &BTreeMap<String, ResolvedType>,
        expr: &Expr,
        flags: &mut (bool, bool, bool, bool),
    ) {
        match expr {
            Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
            Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
                scan_expr(prog, unit, env, expr, flags);
            }
            Expr::Binary { op, lhs, rhs } => {
                if *op == BinOp::Div {
                    if expr_is_i64(prog, unit, lhs, env) {
                        flags.2 = true;
                    } else {
                        flags.0 = true;
                    }
                } else if *op == BinOp::Rem {
                    if expr_is_i64(prog, unit, lhs, env) {
                        flags.3 = true;
                    } else {
                        flags.1 = true;
                    }
                }
                scan_expr(prog, unit, env, lhs, flags);
                scan_expr(prog, unit, env, rhs, flags);
            }
            Expr::Call { args, .. } => {
                for a in args {
                    scan_expr(prog, unit, env, a, flags);
                }
            }
            Expr::StructLit { fields, .. } => {
                for (_, e) in fields {
                    scan_expr(prog, unit, env, e, flags);
                }
            }
        }
    }
    fn scan_stmts(
        prog: &ResolvedProgram,
        unit: &Unit,
        env: &mut BTreeMap<String, ResolvedType>,
        stmts: &[Stmt],
        flags: &mut (bool, bool, bool, bool),
    ) {
        for s in stmts {
            match s {
                Stmt::Let { name, ty, expr, .. } => {
                    scan_expr(prog, unit, env, expr, flags);
                    if let Ok(rty) = prog.resolve_type(unit, ty) {
                        env.insert(name.clone(), rty);
                    }
                }
                Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                    scan_expr(prog, unit, env, expr, flags);
                }
                Stmt::Repeat { body, .. } => {
                    scan_stmts(prog, unit, &mut env.clone(), body, flags);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    scan_expr(prog, unit, env, cond, flags);
                    scan_stmts(prog, unit, &mut env.clone(), then_body, flags);
                    scan_stmts(prog, unit, &mut env.clone(), else_body, flags);
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    scan_expr(prog, unit, env, scrutinee, flags);
                    for arm in arms {
                        scan_stmts(prog, unit, &mut env.clone(), &arm.body, flags);
                    }
                }
            }
        }
    }
    let mut flags = (false, false, false, false);
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::Native(stmts) = &op.body {
                let mut env = BTreeMap::new();
                for p in &op.params {
                    if let Ok(rty) = prog.resolve_type(u, &p.ty) {
                        env.insert(p.name.clone(), rty);
                    }
                }
                scan_stmts(prog, u, &mut env, stmts, &mut flags);
            }
        }
    }
    flags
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

    #[test]
    fn ambiguous_cross_enum_variant_gives_qualification_hint() {
        let src = r#"
unit t v1
type A = InvalidInput | OkA
type B = InvalidInput | OkB
op f() -> A
  budget mem <= 64B, steps <= 64
{
  return InvalidInput;
}
"#;
        let err = check(src).expect_err("ambiguous variant must fail with hint");
        assert!(
            err.contains("ambiguous variant `InvalidInput`"),
            "got: {err}"
        );
        assert!(err.contains("`A.InvalidInput`"), "got: {err}");
        assert!(err.contains("`B.InvalidInput`"), "got: {err}");
    }
}
