//! Deterministic zero-FFI zero-dependency Python 3 (3.9+) codegen emitter (`--emit-py`).
//!
//! Lowers a checked pure/native [`ResolvedProgram`] directly into a standalone
//! Python 3 module matching LLVM IR wrapping `i32` and truncating-toward-zero
//! division/remainder semantics bit-for-bit.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::rust_emit::{
    compute_stmts_liveness, ensure_native_only, max_live_writes, reachable_prefix,
    rust_unit_prefix, stmts_rust_always_return,
};

const PREC_TOP: u8 = 0;
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_NOT: u8 = 3;
const PREC_CMP: u8 = 4;
const PREC_ADD: u8 = 5;
const PREC_MUL: u8 = 6;
const PREC_UNARY: u8 = 7;
const PREC_ATOM: u8 = 8;

/// Deterministic Python enum/struct class name for a nominal Cairn type.
pub fn py_type_name(unit_name: &str, type_name: &str) -> String {
    format!("{}{}", rust_unit_prefix(unit_name), type_name)
}

const PY_RESERVED_TYPES: &str = "False None True and as assert async await break class continue def del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield match case int bool str abs min max type id list dict set len range dataclass dataclasses enum IntEnum RuntimeError print object super Exception ValueError Enum tuple float bytes bytearray memoryview complex property staticmethod isinstance issubclass callable getattr setattr hasattr sorted reversed enumerate zip map filter sum any all chr ord hex oct bin divmod pow round slice format repr hash iter next open input vars dir globals locals eval exec compile builtins _cairn_i32 _cairn_i64 _cairn_i32_div _cairn_i32_rem _cairn_i64_div _cairn_i64_rem _cairn_enum _cairn_dataclasses _cairn_builtins";

/// Program-wide injective, collision-free Python type names for all nominal
/// types, preserving legacy spellings when collision-free.
pub fn py_type_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    let mut items: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for td in &u.types {
            items.push((u.name.clone(), td.name.clone()));
        }
    }
    items.sort_unstable();
    let mut used: BTreeSet<String> = PY_RESERVED_TYPES
        .split_ascii_whitespace()
        .map(str::to_string)
        .collect();
    let mut assigned = BTreeMap::new();
    for (uname, tname) in items {
        let base = py_type_name(&uname, &tname);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{base}__{n}");
            n += 1;
        }
        assigned.insert((uname, tname), cand);
    }
    assigned
}

/// Deterministic Python function name for a native Cairn op.
pub fn py_op_name(unit_name: &str, op_name: &str) -> String {
    format!("{}_{}", unit_name.replace('.', "_"), op_name)
}

/// Program-wide injective, collision-free Python function names for all native
/// ops, preserving legacy spellings when collision-free.
pub fn py_op_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    let mut used: BTreeSet<String> = BTreeSet::new();
    for t in py_type_name_map(prog).values() {
        used.insert(t.clone());
    }
    for helper in [
        "_cairn_i32",
        "_cairn_i32_div",
        "_cairn_i32_rem",
        "_cairn_i64",
        "_cairn_i64_div",
        "_cairn_i64_rem",
        "_cairn_enum",
        "_cairn_dataclasses",
        "_cairn_builtins",
    ] {
        used.insert(helper.to_string());
    }
    let mut ops: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for op in &u.ops {
            if matches!(op.body, OpBody::Native(_)) {
                ops.push((u.name.clone(), op.name.clone()));
            }
        }
    }
    ops.sort_unstable();
    let mut assigned: BTreeMap<(String, String), String> = BTreeMap::new();
    for (uname, oname) in ops {
        let base = py_op_name(&uname, &oname);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{base}__{n}");
            n += 1;
        }
        assigned.insert((uname, oname), cand);
    }
    assigned
}

/// Injective, collision-free Python function name for a native op across the
/// whole program. Preserves legacy spellings when collision-free.
pub fn py_op_name_in_program(prog: &ResolvedProgram, unit_name: &str, op_name: &str) -> String {
    py_op_name_map(prog)
        .get(&(unit_name.to_string(), op_name.to_string()))
        .cloned()
        .unwrap_or_else(|| py_op_name(unit_name, op_name))
}

pub(crate) fn py_ident(name: &str) -> String {
    // `_` is reserved for throwaway loop counters and `_cairn*`/`cairn_*`
    // names are reserved for emitter helpers/temporaries or escape output.
    // Escaping is injective: all escaped names start with `cairn_`, so user
    // identifiers already starting with `cairn_` or `_cairn` receive a
    // `cairn_u_` prefix that can never be produced by another raw name.
    if name == "_" || name.starts_with("_cairn") || name.starts_with("cairn_") {
        return format!("cairn_u_{name}");
    }
    match name {
        "False" | "None" | "True" | "and" | "as" | "assert" | "async" | "await" | "break"
        | "class" | "continue" | "def" | "del" | "elif" | "else" | "except" | "finally" | "for"
        | "from" | "global" | "if" | "import" | "in" | "is" | "lambda" | "nonlocal" | "not"
        | "or" | "pass" | "raise" | "return" | "try" | "while" | "with" | "yield" | "int"
        | "bool" | "str" | "abs" | "min" | "max" | "type" | "id" | "list" | "dict" | "set"
        | "len" | "range" | "match" | "case" | "dataclass" | "IntEnum" => {
            format!("cairn_{name}")
        }
        _ => name.to_string(),
    }
}

fn py_type_for_resolved(
    ty: &ResolvedType,
    type_names: &BTreeMap<(String, String), String>,
) -> String {
    match ty {
        ResolvedType::Bool => "bool".to_string(),
        ResolvedType::I32 | ResolvedType::I64 => "int".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => type_names
            .get(&(unit.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| py_type_name(unit, name)),
    }
}

fn alloc_py_name(raw: &str, used: &mut BTreeSet<String>) -> String {
    let base = py_ident(raw);
    if used.insert(base.clone()) {
        return base;
    }
    let mut n = 1usize;
    loop {
        let candidate = format!("{base}__{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn rename_expr(expr: &Expr, env: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Int(n) => Expr::Int(*n),
        Expr::Int64(n) => Expr::Int64(*n),
        Expr::Ident(name) => Expr::Ident(env.get(name).cloned().unwrap_or_else(|| name.clone())),
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(rename_expr(expr, env)),
        },
        Expr::Cast { target, expr } => Expr::Cast {
            target: *target,
            expr: Box::new(rename_expr(expr, env)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(rename_expr(lhs, env)),
            rhs: Box::new(rename_expr(rhs, env)),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| rename_expr(a, env)).collect(),
        },
        Expr::StructLit { name, fields, .. } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rename_expr(v, env)))
                .collect(),
            spread: None,
        },
        Expr::Field { base, field } => {
            // Preserve unqualified enum type qualifiers when not shadowed by a local.
            if let Expr::Ident(tname) = base.as_ref()
                && !env.contains_key(tname)
            {
                return Expr::Field {
                    base: base.clone(),
                    field: field.clone(),
                };
            }
            Expr::Field {
                base: Box::new(rename_expr(base, env)),
                field: field.clone(),
            }
        }
    }
}

/// Alpha-rename every `let` binding to a function-unique Python identifier.
///
/// Python `if`/`for` blocks share function scope, so shadowing an outer binding
/// or sibling branch with the same name would clobber it; unique names also keep
/// `compute_stmts_liveness` and `max_live_writes` exact across shadows.
fn rename_stmts(
    stmts: &[Stmt],
    env: &mut BTreeMap<String, String>,
    used: &mut BTreeSet<String>,
) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                expr,
                span,
            } => {
                // Evaluate RHS in the enclosing env before introducing the new binding.
                let expr = rename_expr(expr, env);
                let fresh = alloc_py_name(name, used);
                env.insert(name.clone(), fresh.clone());
                out.push(Stmt::Let {
                    name: fresh,
                    ty: ty.clone(),
                    expr,
                    span: *span,
                });
            }
            Stmt::Assign { name, expr, span } => {
                let target = env.get(name).cloned().unwrap_or_else(|| py_ident(name));
                out.push(Stmt::Assign {
                    name: target,
                    expr: rename_expr(expr, env),
                    span: *span,
                });
            }
            Stmt::Repeat { count, body, span } => {
                out.push(Stmt::Repeat {
                    count: *count,
                    body: rename_stmts(body, &mut env.clone(), used),
                    span: *span,
                });
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let cond = rename_expr(cond, env);
                out.push(Stmt::If {
                    cond,
                    then_body: rename_stmts(then_body, &mut env.clone(), used),
                    else_body: rename_stmts(else_body, &mut env.clone(), used),
                    span: *span,
                });
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                let scrutinee = rename_expr(scrutinee, env);
                let arms = arms
                    .iter()
                    .map(|arm| MatchArm {
                        patterns: arm.patterns.clone(),
                        body: rename_stmts(&arm.body, &mut env.clone(), used),
                        span: arm.span,
                    })
                    .collect();
                out.push(Stmt::Match {
                    scrutinee,
                    arms,
                    span: *span,
                });
            }
            Stmt::Return { expr, span } => out.push(Stmt::Return {
                expr: rename_expr(expr, env),
                span: *span,
            }),
        }
    }
    out
}

/// Emit a standalone zero-FFI zero-dependency Python 3 (3.9+) module for `prog`.
///
/// Fails closed if any unit contains an `extern "c"` or `extern "exec"` op.
pub fn emit_py_module(prog: &ResolvedProgram) -> Result<String, String> {
    ensure_native_only(prog, "Python")?;

    let (mut has_struct, mut has_enum) = (false, false);
    for u in &prog.units {
        for td in &u.types {
            match td.kind {
                TypeKind::Struct { .. } => has_struct = true,
                TypeKind::Enum { .. } => has_enum = true,
            }
        }
    }

    let mut out = String::from(
        "# Generated by cairnc --emit-py — verified zero-dependency Python 3 module; do not edit.\n",
    );
    let units: Vec<String> = prog
        .units
        .iter()
        .map(|u| format!("{} (v{})", u.name, u.version))
        .collect();
    let _ = writeln!(out, "# Canonical units: {}\n", units.join(", "));
    out.push_str("from __future__ import annotations\nimport builtins as _cairn_builtins\n");
    if has_struct {
        out.push_str("import dataclasses as _cairn_dataclasses\n");
    }
    if has_enum {
        out.push_str("import enum as _cairn_enum\n");
    }
    out.push_str("\ndef _cairn_i32(x: int) -> int:\n    x &= 0xFFFFFFFF\n    return x - 0x100000000 if x & 0x80000000 else x\n\n");

    let uses_i64 = crate::check::program_uses_i64(prog);
    let (div32, rem32, div64, rem64) = crate::check::program_bodies_use_div_rem_by_width(prog);
    let mut global_names = BTreeSet::from(["_cairn_i32".to_string()]);
    if div32 {
        global_names.insert("_cairn_i32_div".to_string());
        out.push_str("def _cairn_i32_div(a: int, b: int) -> int:\n    if b == 0:\n        return 0\n    q = _cairn_builtins.abs(a) // _cairn_builtins.abs(b)\n    if (a < 0) != (b < 0):\n        q = -q\n    return _cairn_i32(q)\n\n");
    }
    if rem32 {
        global_names.insert("_cairn_i32_rem".to_string());
        out.push_str("def _cairn_i32_rem(a: int, b: int) -> int:\n    if b == 0:\n        return 0\n    r = _cairn_builtins.abs(a) % _cairn_builtins.abs(b)\n    return -r if a < 0 else r\n\n");
    }
    if uses_i64 {
        global_names.insert("_cairn_i64".to_string());
        out.push_str("def _cairn_i64(x: int) -> int:\n    x &= 0xFFFFFFFFFFFFFFFF\n    return x - 0x10000000000000000 if x & 0x8000000000000000 else x\n\n");
    }
    if div64 {
        global_names.insert("_cairn_i64_div".to_string());
        out.push_str("def _cairn_i64_div(a: int, b: int) -> int:\n    if b == 0:\n        return 0\n    q = _cairn_builtins.abs(a) // _cairn_builtins.abs(b)\n    if (a < 0) != (b < 0):\n        q = -q\n    return _cairn_i64(q)\n\n");
    }
    if rem64 {
        global_names.insert("_cairn_i64_rem".to_string());
        out.push_str("def _cairn_i64_rem(a: int, b: int) -> int:\n    if b == 0:\n        return 0\n    r = _cairn_builtins.abs(a) % _cairn_builtins.abs(b)\n    return -r if a < 0 else r\n\n");
    }

    let op_names = py_op_name_map(prog);
    let type_names = py_type_name_map(prog);
    for u in &prog.units {
        for td in &u.types {
            let pname = type_names
                .get(&(u.name.clone(), td.name.clone()))
                .cloned()
                .unwrap_or_else(|| py_type_name(&u.name, &td.name));
            global_names.insert(pname.clone());
            match &td.kind {
                TypeKind::Enum { variants } => {
                    let _ = writeln!(out, "class {pname}(_cairn_enum.IntEnum):");
                    if variants.is_empty() {
                        out.push_str("    pass\n");
                    } else {
                        for (idx, v) in variants.iter().enumerate() {
                            let _ = writeln!(out, "    {} = {idx}", py_ident(v));
                        }
                    }
                    out.push('\n');
                }
                TypeKind::Struct { fields } => {
                    let _ = writeln!(
                        out,
                        "@_cairn_dataclasses.dataclass(frozen=True)\nclass {pname}:"
                    );
                    if fields.is_empty() {
                        out.push_str("    pass\n");
                    } else {
                        for f in fields {
                            let rty = prog.resolve_type(u, &f.ty).expect("checked field type");
                            let _ = writeln!(
                                out,
                                "    {}: {}",
                                py_ident(&f.name),
                                py_type_for_resolved(&rty, &type_names)
                            );
                        }
                    }
                    out.push('\n');
                }
            }
        }
        for op in &u.ops {
            if matches!(op.body, OpBody::Native(_))
                && let Some(name) = op_names.get(&(u.name.clone(), op.name.clone()))
            {
                global_names.insert(name.clone());
            }
        }
    }

    for u in &prog.units {
        for op in &u.ops {
            let OpBody::Native(raw_stmts) = &op.body else {
                continue;
            };
            let mut used = global_names.clone();
            let mut env = BTreeMap::new();
            let mut in_scope = BTreeSet::new();
            let mut params = Vec::with_capacity(op.params.len());
            let mut param_meta = Vec::with_capacity(op.params.len());
            for p in &op.params {
                let rty = prog.resolve_type(u, &p.ty).expect("checked param type");
                let pname = alloc_py_name(&p.name, &mut used);
                env.insert(p.name.clone(), pname.clone());
                in_scope.insert(pname.clone());
                params.push(format!(
                    "{pname}: {}",
                    py_type_for_resolved(&rty, &type_names)
                ));
                param_meta.push((pname, rty));
            }
            let stmts = rename_stmts(raw_stmts, &mut env, &mut used);
            let empty_live = BTreeSet::new();
            let (live_in, _) = compute_stmts_liveness(&stmts, &empty_live);
            let ret_rty = prog.resolve_type(u, &op.ret).expect("checked ret type");
            let fname = op_names
                .get(&(u.name.clone(), op.name.clone()))
                .cloned()
                .unwrap_or_else(|| py_op_name(&u.name, &op.name));
            let _ = writeln!(
                out,
                "def {fname}({}) -> {}:",
                params.join(", "),
                py_type_for_resolved(&ret_rty, &type_names)
            );
            let mut var_types = BTreeMap::new();
            for (pname, rty) in &param_meta {
                var_types.insert(pname.clone(), rty.clone());
                if *rty == ResolvedType::I32 && live_in.contains(pname) {
                    let _ = writeln!(out, "    {pname} = _cairn_i32({pname})");
                } else if *rty == ResolvedType::I64 && live_in.contains(pname) {
                    let _ = writeln!(out, "    {pname} = _cairn_i64({pname})");
                }
            }
            let mut py_gen = PyFnGen {
                prog,
                unit: u,
                op_names: &op_names,
                type_names: &type_names,
                used: &mut used,
            };
            py_gen.emit_stmts(
                &mut out,
                &stmts,
                &mut in_scope,
                &mut var_types,
                1,
                &empty_live,
            );
            if !stmts_rust_always_return(&stmts) {
                out.push_str("    raise _cairn_builtins.RuntimeError(\"unreachable\")\n");
            }
            out.push('\n');
        }
    }
    Ok(out)
}

struct PyFnGen<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op_names: &'a BTreeMap<(String, String), String>,
    type_names: &'a BTreeMap<(String, String), String>,
    used: &'a mut BTreeSet<String>,
}

impl<'a> PyFnGen<'a> {
    fn type_name(&self, unit: &str, name: &str) -> String {
        self.type_names
            .get(&(unit.to_string(), name.to_string()))
            .cloned()
            .unwrap_or_else(|| py_type_name(unit, name))
    }
    fn emit_block(
        &mut self,
        out: &mut String,
        stmts: &[Stmt],
        in_scope: &BTreeSet<String>,
        var_types: &BTreeMap<String, ResolvedType>,
        indent: usize,
        live_out: &BTreeSet<String>,
    ) {
        let before = out.len();
        self.emit_stmts(
            out,
            stmts,
            &mut in_scope.clone(),
            &mut var_types.clone(),
            indent,
            live_out,
        );
        if out.len() == before {
            let _ = writeln!(out, "{}pass", "    ".repeat(indent));
        }
    }

    fn emit_stmts(
        &mut self,
        out: &mut String,
        stmts: &[Stmt],
        in_scope: &mut BTreeSet<String>,
        var_types: &mut BTreeMap<String, ResolvedType>,
        indent: usize,
        live_out: &BTreeSet<String>,
    ) {
        let pad = "    ".repeat(indent);
        let prefix = reachable_prefix(stmts);
        let (_, live_after) = compute_stmts_liveness(prefix, live_out);
        for (idx, stmt) in prefix.iter().enumerate() {
            let after = &live_after[idx];
            match stmt {
                Stmt::Let { name, ty, expr, .. } => {
                    let init_live = after.contains(name);
                    let writes_in_rest = max_live_writes(name, &prefix[idx + 1..], live_out);
                    if init_live {
                        let _ = writeln!(
                            out,
                            "{pad}{name} = {}",
                            self.emit_expr(expr, in_scope, var_types, PREC_TOP)
                        );
                    }
                    if let Ok(rty) = self.prog.resolve_type(self.unit, ty) {
                        var_types.insert(name.clone(), rty);
                    }
                    if init_live || writes_in_rest > 0 {
                        in_scope.insert(name.clone());
                    }
                }
                Stmt::Assign { name, expr, .. } => {
                    if after.contains(name) && !matches!(expr, Expr::Ident(rhs) if rhs == name) {
                        let _ = writeln!(
                            out,
                            "{pad}{name} = {}",
                            self.emit_expr(expr, in_scope, var_types, PREC_TOP)
                        );
                    }
                }
                Stmt::Repeat { count, body, .. } => {
                    let mut loop_live = after.clone();
                    loop {
                        let (b_in, _) = compute_stmts_liveness(body, &loop_live);
                        let before = loop_live.len();
                        loop_live.extend(b_in);
                        if loop_live.len() == before {
                            break;
                        }
                    }
                    let counter = alloc_py_name("cairn_tmp_loop", self.used);
                    let _ = writeln!(out, "{pad}for {counter} in _cairn_builtins.range({count}):");
                    self.emit_block(out, body, in_scope, var_types, indent + 1, &loop_live);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let (mut cur_cond, mut cur_then, mut cur_else) = (cond, then_body, else_body);
                    let (mut first, mut all_return, mut branch_returns) = (true, true, false);
                    loop {
                        let kw = if first { "if" } else { "elif" };
                        first = false;
                        let _ = writeln!(
                            out,
                            "{pad}{kw} {}:",
                            self.emit_expr(cur_cond, in_scope, var_types, PREC_TOP)
                        );
                        all_return &= stmts_rust_always_return(cur_then);
                        self.emit_block(out, cur_then, in_scope, var_types, indent + 1, after);
                        if cur_else.is_empty() {
                            break;
                        }
                        if let [
                            Stmt::If {
                                cond: nc,
                                then_body: nt,
                                else_body: ne,
                                ..
                            },
                        ] = cur_else.as_slice()
                        {
                            (cur_cond, cur_then, cur_else) = (nc, nt, ne);
                            continue;
                        }
                        let _ = writeln!(out, "{pad}else:");
                        self.emit_block(out, cur_else, in_scope, var_types, indent + 1, after);
                        branch_returns = all_return && stmts_rust_always_return(cur_else);
                        break;
                    }
                    if branch_returns {
                        break;
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let (enum_unit, enum_name) =
                        crate::check::expr_enum_type(self.prog, self.unit, scrutinee, var_types)
                            .expect("checked match scrutinee is enum");
                    let py_enum = self.type_name(&enum_unit, &enum_name);
                    let sc = self.emit_expr(scrutinee, in_scope, var_types, PREC_TOP);
                    let mvar = alloc_py_name("cairn_tmp_match", self.used);
                    let _ = writeln!(out, "{pad}{mvar} = {sc}");
                    let last_idx = arms.len().saturating_sub(1);
                    let all_return =
                        !arms.is_empty() && arms.iter().all(|a| stmts_rust_always_return(&a.body));
                    for (idx, arm) in arms.iter().enumerate() {
                        let is_last = idx == last_idx;
                        let is_wild = arm
                            .patterns
                            .iter()
                            .any(|p| matches!(p, MatchPat::Wildcard { .. }));
                        if arms.len() == 1 && (is_wild || is_last) {
                            let _ = writeln!(out, "{pad}if True:");
                        } else if is_last || is_wild {
                            let _ = writeln!(out, "{pad}else:");
                        } else {
                            let kw = if idx == 0 { "if" } else { "elif" };
                            let conds: Vec<String> = arm
                                .patterns
                                .iter()
                                .map(|pat| {
                                    match self.prog.resolve_match_pattern(
                                        self.unit, &enum_unit, &enum_name, pat,
                                    ) {
                                        Ok(Some((_, vname))) => {
                                            format!("{mvar} == {py_enum}.{}", py_ident(&vname))
                                        }
                                        _ => panic!("checked match pattern"),
                                    }
                                })
                                .collect();
                            let _ = writeln!(out, "{pad}{kw} {}:", conds.join(" or "));
                        }
                        self.emit_block(out, &arm.body, in_scope, var_types, indent + 1, after);
                    }
                    if all_return {
                        break;
                    }
                }
                Stmt::Return { expr, .. } => {
                    let _ = writeln!(
                        out,
                        "{pad}return {}",
                        self.emit_expr(expr, in_scope, var_types, PREC_TOP)
                    );
                    break;
                }
            }
        }
    }

    fn emit_enum_variant(&self, unit: &str, name: &str, variant: &str) -> String {
        format!("{}.{}", self.type_name(unit, name), py_ident(variant))
    }

    fn emit_expr(
        &self,
        expr: &Expr,
        in_scope: &BTreeSet<String>,
        var_types: &BTreeMap<String, ResolvedType>,
        parent_prec: u8,
    ) -> String {
        match expr {
            Expr::Bool(b) => if *b { "True" } else { "False" }.to_string(),
            Expr::Int(n) if *n < 0 && parent_prec >= PREC_UNARY => format!("({n})"),
            Expr::Int(n) => format!("{n}"),
            Expr::Int64(n) if *n < 0 && parent_prec >= PREC_UNARY => format!("({n})"),
            Expr::Int64(n) => format!("{n}"),
            Expr::Ident(name) if in_scope.contains(name) => name.clone(),
            Expr::Ident(name) => {
                let (rty, _) = self
                    .prog
                    .resolve_variant_resolved(self.unit, name)
                    .expect("checked variant");
                let ResolvedType::Enum { unit, name: tname } = rty else {
                    panic!("checked variant `{name}` is not an enum")
                };
                self.emit_enum_variant(&unit, &tname, name)
            }
            Expr::Unary {
                op: UnOp::Not,
                expr,
            } => {
                let s = format!(
                    "not {}",
                    self.emit_expr(expr, in_scope, var_types, PREC_NOT)
                );
                if PREC_NOT < parent_prec {
                    format!("({s})")
                } else {
                    s
                }
            }
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                let wrap = if crate::check::expr_is_i64(self.prog, self.unit, expr, var_types) {
                    "_cairn_i64"
                } else {
                    "_cairn_i32"
                };
                format!(
                    "{wrap}(-{})",
                    self.emit_expr(expr, in_scope, var_types, PREC_UNARY)
                )
            }
            Expr::Cast { target, expr } => {
                let inner = self.emit_expr(expr, in_scope, var_types, PREC_TOP);
                match target {
                    CastTarget::I32 => format!("_cairn_i32({inner})"),
                    CastTarget::I64 => format!("_cairn_i64({inner})"),
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul),
                lhs,
                rhs,
            } => {
                let (sym, lp, rp) = match op {
                    BinOp::Add => ("+", PREC_ADD, PREC_ADD),
                    BinOp::Sub => ("-", PREC_ADD, PREC_UNARY),
                    BinOp::Mul => ("*", PREC_MUL, PREC_UNARY),
                    _ => unreachable!(),
                };
                let wrap = if crate::check::expr_is_i64(self.prog, self.unit, lhs, var_types) {
                    "_cairn_i64"
                } else {
                    "_cairn_i32"
                };
                format!(
                    "{wrap}({} {sym} {})",
                    self.emit_expr(lhs, in_scope, var_types, lp),
                    self.emit_expr(rhs, in_scope, var_types, rp)
                )
            }
            Expr::Binary {
                op: op @ (BinOp::Div | BinOp::Rem),
                lhs,
                rhs,
            } => {
                let is64 = crate::check::expr_is_i64(self.prog, self.unit, lhs, var_types);
                let f = match (*op, is64) {
                    (BinOp::Div, true) => "_cairn_i64_div",
                    (BinOp::Rem, true) => "_cairn_i64_rem",
                    (BinOp::Div, false) => "_cairn_i32_div",
                    (BinOp::Rem, false) => "_cairn_i32_rem",
                    _ => unreachable!(),
                };
                format!(
                    "{f}({}, {})",
                    self.emit_expr(lhs, in_scope, var_types, PREC_TOP),
                    self.emit_expr(rhs, in_scope, var_types, PREC_TOP)
                )
            }
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } if matches!(lhs.as_ref(), Expr::Bool(_)) || matches!(rhs.as_ref(), Expr::Bool(_)) => {
                match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Bool(l), Expr::Bool(r)) => if (*op == BinOp::Eq) == (l == r) {
                        "True"
                    } else {
                        "False"
                    }
                    .to_string(),
                    (Expr::Bool(b), other) | (other, Expr::Bool(b)) if (*op == BinOp::Eq) != *b => {
                        let s = format!(
                            "not {}",
                            self.emit_expr(other, in_scope, var_types, PREC_NOT)
                        );
                        if PREC_NOT < parent_prec {
                            format!("({s})")
                        } else {
                            s
                        }
                    }
                    (Expr::Bool(_), other) | (other, Expr::Bool(_)) => {
                        self.emit_expr(other, in_scope, var_types, parent_prec)
                    }
                    _ => unreachable!(),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let (own, lp, rp, sym) = match op {
                    BinOp::Or => (PREC_OR, PREC_OR, PREC_AND, "or"),
                    BinOp::And => (PREC_AND, PREC_AND, PREC_NOT, "and"),
                    BinOp::Eq => (PREC_CMP, PREC_ADD, PREC_ADD, "=="),
                    BinOp::Ne => (PREC_CMP, PREC_ADD, PREC_ADD, "!="),
                    BinOp::Lt => (PREC_CMP, PREC_ADD, PREC_ADD, "<"),
                    BinOp::Le => (PREC_CMP, PREC_ADD, PREC_ADD, "<="),
                    BinOp::Gt => (PREC_CMP, PREC_ADD, PREC_ADD, ">"),
                    BinOp::Ge => (PREC_CMP, PREC_ADD, PREC_ADD, ">="),
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        unreachable!()
                    }
                };
                let s = format!(
                    "{} {sym} {}",
                    self.emit_expr(lhs, in_scope, var_types, lp),
                    self.emit_expr(rhs, in_scope, var_types, rp)
                );
                if own < parent_prec {
                    format!("({s})")
                } else {
                    s
                }
            }
            Expr::Call { callee, args } => {
                let q = self
                    .prog
                    .resolve_callee(self.unit, callee)
                    .expect("checked callee");
                let (owner, idx) = &self.prog.op_index[&q];
                let target = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner)
                    .and_then(|u| u.ops.get(*idx))
                    .expect("checked op");
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| self.emit_expr(a, in_scope, var_types, PREC_TOP))
                    .collect();
                let fname = self
                    .op_names
                    .get(&(owner.clone(), target.name.clone()))
                    .cloned()
                    .unwrap_or_else(|| py_op_name(owner, &target.name));
                format!("{fname}({})", rendered.join(", "))
            }
            Expr::StructLit { name, fields, .. } => {
                let owner = self
                    .prog
                    .struct_owner(self.unit, name)
                    .expect("checked struct");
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
                        format!(
                            "{}={}",
                            py_ident(&fd.name),
                            self.emit_expr(fe, in_scope, var_types, PREC_TOP)
                        )
                    })
                    .collect();
                format!("{}({})", self.type_name(owner, name), inits.join(", "))
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && !in_scope.contains(tname)
                    && let Some((rty, _)) = self
                        .prog
                        .resolve_variant_resolved(self.unit, &format!("{tname}.{field}"))
                {
                    let ResolvedType::Enum { unit, name } = rty else {
                        panic!("checked variant `{tname}.{field}` is not an enum")
                    };
                    return self.emit_enum_variant(&unit, &name, field);
                }
                format!(
                    "{}.{}",
                    self.emit_expr(base, in_scope, var_types, PREC_ATOM),
                    py_ident(field)
                )
            }
        }
    }
}
