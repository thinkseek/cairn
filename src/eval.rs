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

use crate::ast::{OpBody, OpDecl, TypeRef, Unit, type_ref_name};
use crate::check::{ResolvedProgram, ResolvedType};
use crate::proof_semantics::{Fuel, Interp, SEMANTIC_FUEL_OVERALL, Semantics, Value};
use crate::verify::{Domain, ParamDomain, domain_cardinality, op_param_domains};

const MAX_EVAL_WORKERS: usize = 192;
const CASES_PER_EVAL_WORKER: u64 = 128;

struct OpWork<'a> {
    unit: &'a Unit,
    op: &'a OpDecl,
    domains: Vec<ParamDomain>,
    count: u64,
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
        interp.check_traces(unit, op, args, &out)?;
    }
    interp.check_rules(unit, op, args, &out)
}

fn run_op_work(prog: &ResolvedProgram, work: &[OpWork<'_>]) -> Result<u64, String> {
    let mut total = 0u64;
    let mut ends = Vec::with_capacity(work.len());
    for w in work {
        total = total
            .checked_add(w.count)
            .ok_or_else(|| "expected verifier case count overflowed u64".to_string())?;
        ends.push(total);
    }
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(MAX_EVAL_WORKERS)
        .min(total.div_ceil(CASES_PER_EVAL_WORKER) as usize)
        .max(1);
    if workers <= 1 {
        let sem = Semantics::new(prog, &[]);
        let stubs = BTreeSet::new();
        for w in work {
            for idx in 0..w.count {
                let args = decode_args(prog, w, idx)?;
                eval_case(&sem, &stubs, w.unit, w.op, &args)?;
            }
        }
        return Ok(total);
    }
    let chunk = total.div_ceil(workers as u64);
    let results: Vec<Result<(), String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers as u64)
            .map(|slot| {
                let start = slot * chunk;
                let end = (start + chunk).min(total);
                let ends = &ends;
                scope.spawn(move || -> Result<(), String> {
                    if start >= end {
                        return Ok(());
                    }
                    let sem = Semantics::new(prog, &[]);
                    let stubs = BTreeSet::new();
                    for idx in start..end {
                        let k = ends.partition_point(|&e| e <= idx);
                        let w = &work[k];
                        let args = decode_args(prog, w, idx - (ends[k] - w.count))?;
                        eval_case(&sem, &stubs, w.unit, w.op, &args)?;
                    }
                    Ok(())
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("in-process eval worker panicked"))
            .collect()
    });
    for res in results {
        res?;
    }
    Ok(total)
}

/// Evaluate every pure native op in `prog` over its deterministic concrete
/// verification domain, enforcing step budgets, traces, and `rule` contracts.
/// Returns the total verified case count (matching the native verifier).
pub fn verify_program_inproc(prog: &ResolvedProgram) -> Result<u64, String> {
    let mut work = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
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
            work.push(OpWork {
                unit,
                op,
                domains,
                count,
            });
        }
    }
    run_op_work(prog, &work)
}
