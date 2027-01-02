//! Lean zero-unsafe in-process AST evaluator for `cairnc build --fast`.
//!
//! Executes pure native ops over the exact same deterministic concrete
//! parameter domains as the native verifier, enforcing compile-time bounded
//! step budgets, runtime `trace` clauses, and `rule when => assert` contracts
//! without spawning `clang` or `ar`. The interpreter core lives in
//! `proof_semantics.rs` and is shared with `cairnc proof verify` so both paths
//! use identical wrapping arithmetic, division/remainder, cast, struct, enum,
//! `match`, `repeat`, and helper-op call semantics.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::ast::{OpBody, OpDecl, TraceClause, TypeRef, Unit, type_ref_name};
use crate::check::{ResolvedProgram, ResolvedType};
use crate::ir::{IrExpr, IrOp, IrOpKind, IrStmt, IrTrace, IrTypeRef, IrUnit, canonicalize_program};
use crate::proof_semantics::{Fuel, Interp, SEMANTIC_FUEL_OVERALL, Semantics, Value};
use crate::sha256::sha256_hex;
use crate::verify::{Domain, ParamDomain, domain_cardinality, op_param_domains};

const MAX_EVAL_WORKERS: usize = 192;
const PARALLEL_EVAL_MIN_CASES: u64 = 16_384;
static EVAL_CACHE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct OpWork<'a> {
    unit: &'a Unit,
    op: &'a OpDecl,
    domains: Vec<ParamDomain>,
    count: u64,
    key: String,
}

fn value_at(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
    dom: &Domain,
    mut idx: u64,
) -> Result<Value, String> {
    match (ty, dom) {
        (TypeRef::Bool, Domain::Exhaustive { .. }) => Ok(Value::Bool(idx != 0)),
        (TypeRef::I32, Domain::Representatives { values }) => values
            .get(idx as usize)
            .map(|v| Value::I32(*v))
            .ok_or_else(|| "i32 domain index out of range".to_string()),
        (TypeRef::I64, Domain::Representatives64 { values }) => values
            .get(idx as usize)
            .map(|v| Value::I64(*v))
            .ok_or_else(|| "i64 domain index out of range".to_string()),
        (TypeRef::Named(tname), Domain::Exhaustive { .. }) => {
            let rty = prog
                .resolve_type(unit, ty)
                .map_err(|e| e.message().to_string())?;
            let ResolvedType::Enum { unit, name } = rty else {
                return Err(format!("domain/type mismatch for `{tname}`"));
            };
            Ok(Value::Enum {
                unit,
                name,
                disc: idx as i32,
            })
        }
        (TypeRef::Named(tname), Domain::Product { fields }) => {
            let owner = prog
                .struct_owner(unit, tname)
                .ok_or_else(|| format!("unknown struct `{tname}`"))?
                .to_string();
            let owner_unit = prog.units.iter().find(|u| u.name == owner).unwrap_or(unit);
            let decls = prog
                .struct_fields(owner_unit, tname)
                .ok_or_else(|| format!("unknown struct `{owner}.{tname}`"))?;
            let mut fmap = BTreeMap::new();
            for (fd, (_, fdom)) in decls.iter().zip(fields).rev() {
                let n = domain_cardinality(fdom)
                    .ok_or_else(|| "domain cardinality overflowed u64".to_string())?;
                let v = value_at(prog, owner_unit, &fd.ty, fdom, idx % n)?;
                idx /= n;
                fmap.insert(fd.name.clone(), v);
            }
            Ok(Value::Struct {
                unit: owner,
                name: tname.clone(),
                fields: fmap,
            })
        }
        _ => Err(format!("domain/type mismatch for `{}`", type_ref_name(ty))),
    }
}

fn decode_args(
    prog: &ResolvedProgram,
    work: &OpWork<'_>,
    mut idx: u64,
) -> Result<Vec<Value>, String> {
    let mut args = Vec::with_capacity(work.op.params.len());
    for (p, pd) in work.op.params.iter().zip(&work.domains).rev() {
        let n = domain_cardinality(&pd.domain)
            .ok_or_else(|| "domain cardinality overflowed u64".to_string())?;
        args.push(value_at(prog, work.unit, &p.ty, &pd.domain, idx % n)?);
        idx /= n;
    }
    args.reverse();
    Ok(args)
}

fn counterexample_err(e: String) -> String {
    if e.contains("COUNTEREXAMPLE:") {
        e
    } else {
        format!("VERIFICATION FAILED (no artifact or proof emitted):\n\nCOUNTEREXAMPLE: {e}")
    }
}

fn eval_case(
    sem: &Semantics<'_>,
    stubs: &BTreeSet<String>,
    unit: &Unit,
    op: &OpDecl,
    args: &[Value],
) -> Result<(), String> {
    let mut fuel = Fuel::new(SEMANTIC_FUEL_OVERALL);
    fuel.reset_case();
    let mut interp = Interp::new(sem, stubs, &mut fuel);
    interp.record_traces = !op.traces.is_empty();
    let out = interp.exec_op(unit, op, args)?;
    if interp.steps > op.budget.steps {
        return Err(format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\nCOUNTEREXAMPLE: budget exceeded in op `{}.{}` (steps={} > budget={})",
            unit.name, op.name, interp.steps, op.budget.steps
        ));
    }
    if !op.traces.is_empty() {
        interp
            .check_traces(unit, op, args, &out)
            .map_err(counterexample_err)?;
    }
    interp
        .check_rules(unit, op, args, &out)
        .map_err(counterexample_err)
}

fn visit_trace_callees(tr: &TraceClause, push: &mut dyn FnMut(&str)) {
    if let TraceClause::When { cond, clauses, .. } = tr {
        crate::check::visit_expr_callees(cond, &mut |c| push(c));
        for cl in clauses {
            visit_trace_callees(cl, push);
        }
    }
}

fn collect_ir_expr_types(expr: &IrExpr, out: &mut BTreeSet<String>) {
    match expr {
        IrExpr::Bool(_) | IrExpr::Int(_) | IrExpr::Int64(_) | IrExpr::Var(_) => {}
        IrExpr::Unary { expr, .. } | IrExpr::Cast { expr, .. } => {
            collect_ir_expr_types(expr, out);
        }
        IrExpr::Binary { lhs, rhs, .. } => {
            collect_ir_expr_types(lhs, out);
            collect_ir_expr_types(rhs, out);
        }
        IrExpr::Call { args, .. } => {
            for arg in args {
                collect_ir_expr_types(arg, out);
            }
        }
        IrExpr::StructLit { name, fields } => {
            out.insert(name.clone());
            for (_, e) in fields {
                collect_ir_expr_types(e, out);
            }
        }
        IrExpr::Field { base, .. } => {
            if let IrExpr::Var(name) = base.as_ref() {
                out.insert(name.clone());
            }
            collect_ir_expr_types(base, out);
        }
    }
}

fn collect_ir_stmt_types(stmt: &IrStmt, out: &mut BTreeSet<String>) {
    match stmt {
        IrStmt::Let { ty, expr, .. } => {
            if let IrTypeRef::Named(name) = ty {
                out.insert(name.clone());
            }
            collect_ir_expr_types(expr, out);
        }
        IrStmt::Assign { expr, .. } | IrStmt::Return { expr } => {
            collect_ir_expr_types(expr, out);
        }
        IrStmt::If {
            cond,
            then_body,
            else_body,
        } => {
            collect_ir_expr_types(cond, out);
            for s in then_body.iter().chain(else_body) {
                collect_ir_stmt_types(s, out);
            }
        }
        IrStmt::Match { scrutinee, arms } => {
            collect_ir_expr_types(scrutinee, out);
            for (pats, body) in arms {
                for pat in pats {
                    if let Some((t, _)) = pat.split_once('.') {
                        out.insert(t.to_string());
                    }
                }
                for s in body {
                    collect_ir_stmt_types(s, out);
                }
            }
        }
        IrStmt::Repeat { body, .. } => {
            for s in body {
                collect_ir_stmt_types(s, out);
            }
        }
    }
}

fn collect_ir_trace_types(tr: &IrTrace, out: &mut BTreeSet<String>) {
    if let IrTrace::When { cond, clauses } = tr {
        collect_ir_expr_types(cond, out);
        for cl in clauses {
            collect_ir_trace_types(cl, out);
        }
    }
}

fn collect_ir_op_types(ir_op: &IrOp, uname: &str, out: &mut BTreeSet<(String, String)>) {
    let mut names = BTreeSet::new();
    for p in &ir_op.params {
        if let IrTypeRef::Named(name) = &p.ty {
            names.insert(name.clone());
        }
    }
    if let IrTypeRef::Named(name) = &ir_op.ret {
        names.insert(name.clone());
    }
    for rule in &ir_op.rules {
        collect_ir_expr_types(&rule.when, &mut names);
        collect_ir_expr_types(&rule.assert, &mut names);
    }
    for tr in &ir_op.traces {
        collect_ir_trace_types(tr, &mut names);
    }
    if let IrOpKind::Native { body } = &ir_op.kind {
        for stmt in body {
            collect_ir_stmt_types(stmt, &mut names);
        }
    }
    for name in names {
        out.insert((uname.to_string(), name));
    }
}

fn find_ir_op<'a>(ir_units: &'a [IrUnit], uname: &str, oname: &str) -> Option<&'a IrOp> {
    ir_units
        .iter()
        .find(|u| u.name == uname)?
        .ops
        .iter()
        .find(|o| o.name == oname)
}

fn op_closure_key(prog: &ResolvedProgram, ir_units: &[IrUnit], unit: &Unit, op: &OpDecl) -> String {
    let mut seen_ops = BTreeSet::new();
    let mut stack = vec![(unit, op)];
    while let Some((u, o)) = stack.pop() {
        let q = format!("{}.{}", u.name, o.name);
        if !seen_ops.insert(q) {
            continue;
        }
        let mut names = Vec::new();
        if let OpBody::Native(stmts) = &o.body {
            crate::check::visit_stmt_callees(stmts, &mut |c| names.push(c.to_string()));
        }
        for rule in &o.rules {
            crate::check::visit_expr_callees(&rule.when, &mut |c| names.push(c.to_string()));
            crate::check::visit_expr_callees(&rule.assert, &mut |c| names.push(c.to_string()));
        }
        for tr in &o.traces {
            visit_trace_callees(tr, &mut |c| names.push(c.to_string()));
        }
        for name in names {
            if let Some(cq) = prog.resolve_callee(u, &name)
                && let Some((owner_name, _)) = prog.op_index.get(&cq)
                && let Some(owner) = prog.units.iter().find(|x| &x.name == owner_name)
                && let Some(cop) = prog.find_op(&cq)
            {
                stack.push((owner, cop));
            }
        }
    }
    let mut closure = String::new();
    let mut type_refs = BTreeSet::new();
    for q in &seen_ops {
        let Some((owner_name, idx)) = prog.op_index.get(q) else {
            continue;
        };
        let Some(owner) = prog.units.iter().find(|u| &u.name == owner_name) else {
            continue;
        };
        let Some(op_ref) = owner.ops.get(*idx) else {
            continue;
        };
        let Some(ir_op) = find_ir_op(ir_units, owner_name, &op_ref.name) else {
            continue;
        };
        let _ = writeln!(closure, "{q} {ir_op:?}");
        collect_ir_op_types(ir_op, owner_name, &mut type_refs);
    }
    let mut seen_types = BTreeSet::new();
    let mut pending = type_refs;
    while let Some((ctx_name, tname)) = pending.pop_first() {
        let Some(ctx) = prog.units.iter().find(|u| u.name == ctx_name) else {
            continue;
        };
        let Ok(rt) = prog.resolve_type(ctx, &TypeRef::Named(tname)) else {
            continue;
        };
        let (owner, name) = match &rt {
            ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => {
                (unit.clone(), name.clone())
            }
            _ => continue,
        };
        if !seen_types.insert((owner.clone(), name.clone())) {
            continue;
        }
        match &rt {
            ResolvedType::Enum { .. } => {
                if let Some(vs) = prog.enums.get(&(owner.clone(), name.clone())) {
                    let _ = writeln!(closure, "enum {owner}.{name} {vs:?}");
                }
            }
            ResolvedType::Struct { .. } => {
                if let Some(fs) = prog.structs.get(&(owner.clone(), name.clone())) {
                    let desc: Vec<(&str, String)> = fs
                        .iter()
                        .map(|f| (f.name.as_str(), type_ref_name(&f.ty)))
                        .collect();
                    let _ = writeln!(closure, "struct {owner}.{name} {desc:?}");
                    for f in fs {
                        if let TypeRef::Named(n) = &f.ty {
                            pending.insert((owner.clone(), n.clone()));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut buf = String::from("cairn-eval-cache-v1\0");
    buf.push_str(&closure);
    sha256_hex(buf.as_bytes())
}

fn eval_cache_dir() -> Option<PathBuf> {
    let disabled = |k: &str| {
        std::env::var(k)
            .ok()
            .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "false" | "no"))
    };
    if disabled("CAIRN_EVAL_CACHE") || disabled("CAIRN_SMT_CACHE") {
        return None;
    }
    let env_dir = |k: &str| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    if let Some(d) = env_dir("CAIRN_EVAL_CACHE_DIR") {
        return Some(d);
    }
    if let Some(d) = env_dir("CAIRN_SMT_CACHE_DIR") {
        return Some(d.parent().unwrap_or(&d).join("eval-v1"));
    }
    if let Some(d) = env_dir("XDG_CACHE_HOME") {
        return Some(d.join("cairn/eval-v1"));
    }
    Some(env_dir("HOME")?.join(".cache/cairn/eval-v1"))
}

fn eval_cache_path(key: &str) -> Option<PathBuf> {
    Some(eval_cache_dir()?.join(format!("{key}.txt")))
}

fn ensure_eval_cache_dir(dir: &Path) -> std::io::Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700));
    }
    Ok(())
}

fn eval_cache_put(path: &Path, cases: u64) {
    let Some(dir) = path.parent() else {
        return;
    };
    if ensure_eval_cache_dir(dir).is_err() {
        return;
    }
    let seq = EVAL_CACHE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".tmp-{}-{seq}", std::process::id()));
    let ok = std::fs::write(&tmp, format!("ok\n{cases}\n")).is_ok()
        && std::fs::rename(&tmp, path).is_ok();
    if !ok {
        let _ = std::fs::remove_file(&tmp);
    }
}

fn eval_op_work(prog: &ResolvedProgram, w: &OpWork<'_>) -> Result<u64, String> {
    let cache_path = eval_cache_path(&w.key);
    if let Some(path) = &cache_path
        && let Ok(text) = std::fs::read_to_string(path)
        && let Some(n) = text
            .strip_prefix("ok\n")
            .and_then(|b| b.trim().parse::<u64>().ok())
        && n == w.count
    {
        return Ok(n);
    }
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(MAX_EVAL_WORKERS);
    if w.count >= PARALLEL_EVAL_MIN_CASES && workers > 1 {
        let chunk = w.count.div_ceil(workers as u64);
        let results: Vec<Result<(), String>> = std::thread::scope(|scope| {
            let mut handles = Vec::new();
            let mut start = 0u64;
            while start < w.count {
                let end = (start + chunk).min(w.count);
                handles.push(scope.spawn(move || -> Result<(), String> {
                    let sem = Semantics::new(prog, &[]);
                    let stubs = BTreeSet::new();
                    for idx in start..end {
                        let args = decode_args(prog, w, idx)?;
                        eval_case(&sem, &stubs, w.unit, w.op, &args)?;
                    }
                    Ok(())
                }));
                start = end;
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("eval worker thread panicked"))
                .collect()
        });
        for r in results {
            r?;
        }
    } else {
        let sem = Semantics::new(prog, &[]);
        let stubs = BTreeSet::new();
        for idx in 0..w.count {
            let args = decode_args(prog, w, idx)?;
            eval_case(&sem, &stubs, w.unit, w.op, &args)?;
        }
    }
    if let Some(path) = cache_path {
        eval_cache_put(&path, w.count);
    }
    Ok(w.count)
}

fn make_work<'a>(
    prog: &ResolvedProgram,
    ir_units: &[IrUnit],
    unit: &'a Unit,
    op: &'a OpDecl,
) -> Result<OpWork<'a>, String> {
    if !matches!(op.body, OpBody::Native(_)) {
        return Err(format!(
            "--fast/--no-native-lib is fail-closed: op `{}.{}` is not a pure native op (extern \"c\"/\"exec\" declarations are unsupported)",
            unit.name, op.name
        ));
    }
    let domains = op_param_domains(prog, unit, op);
    let count = domains.iter().try_fold(1u64, |acc, pd| {
        let n = domain_cardinality(&pd.domain)
            .ok_or_else(|| "domain cardinality overflowed u64".to_string())?;
        acc.checked_mul(n)
            .ok_or_else(|| "expected verifier case count overflowed u64".to_string())
    })?;
    let key = op_closure_key(prog, ir_units, unit, op);
    Ok(OpWork {
        unit,
        op,
        domains,
        count,
        key,
    })
}

fn eval_works(prog: &ResolvedProgram, work: &[OpWork<'_>]) -> Vec<Result<u64, String>> {
    if work.len() <= 1 {
        return work.iter().map(|w| eval_op_work(prog, w)).collect();
    }
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(MAX_EVAL_WORKERS)
        .min(work.len());
    if workers <= 1 {
        return work.iter().map(|w| eval_op_work(prog, w)).collect();
    }
    let next = AtomicUsize::new(0);
    let completed: Mutex<Vec<(usize, Result<u64, String>)>> =
        Mutex::new(Vec::with_capacity(work.len()));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    if idx >= work.len() {
                        return;
                    }
                    let res = eval_op_work(prog, &work[idx]);
                    completed
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .push((idx, res));
                }
            });
        }
    });
    let mut completed = completed.into_inner().unwrap_or_else(|p| p.into_inner());
    completed.sort_by_key(|(idx, _)| *idx);
    completed.into_iter().map(|(_, r)| r).collect()
}

fn run_work(prog: &ResolvedProgram, work: &[OpWork<'_>]) -> Result<u64, String> {
    let mut total = 0u64;
    for r in eval_works(prog, work) {
        total = total
            .checked_add(r?)
            .ok_or_else(|| "expected verifier case count overflowed u64".to_string())?;
    }
    Ok(total)
}

/// Evaluate every pure native op in `prog` over its deterministic concrete
/// verification domain, enforcing step budgets, traces, and `rule` contracts.
/// Returns the total verified case count (matching the native verifier).
pub fn verify_program_inproc(prog: &ResolvedProgram) -> Result<u64, String> {
    let ir_units = canonicalize_program(prog);
    let mut work = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
            work.push(make_work(prog, &ir_units, unit, op)?);
        }
    }
    run_work(prog, &work)
}

/// Evaluate one pure native op in `prog` (used by `cairnc verify --only-op`).
pub fn verify_op_inproc(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> Result<u64, String> {
    let ir_units = canonicalize_program(prog);
    let work = make_work(prog, &ir_units, unit, op)?;
    run_work(prog, std::slice::from_ref(&work))
}
