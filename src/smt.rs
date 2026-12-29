//! Pure std-only `QF_BV` SMT-LIB2 verifier backend (`z3` / `bitwuzla`).
//!
//! Translates pure native Cairn ops (including helper `op` calls, bounded
//! `repeat N`, `if`/`else`, local reassignment, closed enums, flat structs,
//! and exact 32-bit wrapping/total arithmetic) into linear-size SSA `QF_BV`
//! SMT-LIB2 queries. Proves every `rule when <cond> => <assert>` over the
//! entire `2^32` signed bit-vector domain (UNSAT) or extracts a concrete
//! counterexample witness (SAT).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::sha256::sha256_hex;

/// Available external SMT-LIB2 solver binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtSolver {
    pub name: &'static str,
    pub path: PathBuf,
}

/// Locate an installed SMT solver (`z3` or `bitwuzla`), respecting
/// `CAIRN_DISABLE_SMT=1` and `CAIRN_SMT_BIN`.
pub fn find_smt_solver() -> Option<SmtSolver> {
    if std::env::var("CAIRN_DISABLE_SMT")
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"))
    {
        return None;
    }
    if let Ok(explicit) = std::env::var("CAIRN_SMT_BIN") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            let name = if p
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|s| s.contains("bitwuzla"))
            {
                "bitwuzla"
            } else {
                "z3"
            };
            return Some(SmtSolver { name, path: p });
        }
    }
    for (name, candidates) in [
        (
            "z3",
            vec![
                PathBuf::from("z3"),
                PathBuf::from("/opt/homebrew/bin/z3"),
                PathBuf::from("/usr/local/bin/z3"),
                PathBuf::from("/usr/bin/z3"),
            ],
        ),
        (
            "bitwuzla",
            vec![
                PathBuf::from("bitwuzla"),
                PathBuf::from("/opt/homebrew/bin/bitwuzla"),
                PathBuf::from("/usr/local/bin/bitwuzla"),
                PathBuf::from("/usr/bin/bitwuzla"),
            ],
        ),
    ] {
        for cand in candidates {
            if let Some(found) = resolve_executable(&cand) {
                return Some(SmtSolver { name, path: found });
            }
        }
        if let Ok(home) = std::env::var("HOME") {
            let local = PathBuf::from(home).join(".local/bin").join(name);
            if local.is_file() {
                return Some(SmtSolver { name, path: local });
            }
        }
    }
    None
}

fn resolve_executable(cmd: &Path) -> Option<PathBuf> {
    if cmd.components().count() > 1 {
        return cmd.is_file().then(|| cmd.to_path_buf());
    }
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let full = dir.join(cmd);
        if full.is_file() {
            return Some(full);
        }
    }
    None
}

/// True when `op` and all its transitive callees are pure native ops (making
/// `op`'s return value and `rule`s 100% SMT-verifiable).
///
/// Runtime `trace` clauses (`require` / `order` / conditional `forbid`) are
/// effect-ordering contracts verified by the native trace verifier. They do
/// not change the pure return-value semantics encoded by SMT, so they never
/// disable SMT rule/vacuity/tautology proving for the op.
pub fn op_is_smt_eligible(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    op_eligible(prog, unit, op, &mut BTreeMap::new(), always_local_ok)
}

fn always_local_ok(_op: &OpDecl, _stmts: &[Stmt]) -> bool {
    true
}

struct EligibleFrame<'a> {
    q: String,
    ok: bool,
    callees: Vec<(&'a Unit, &'a OpDecl)>,
    next: usize,
}

fn eligible_frame<'a>(
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op: &'a OpDecl,
    local_ok: fn(&OpDecl, &[Stmt]) -> bool,
) -> EligibleFrame<'a> {
    let q = format!("{}.{}", unit.name, op.name);
    let OpBody::Native(stmts) = &op.body else {
        return EligibleFrame {
            q,
            ok: false,
            callees: Vec::new(),
            next: 0,
        };
    };
    let mut ok = local_ok(op, stmts);
    let mut callees = Vec::new();
    if ok {
        let mut names = Vec::new();
        let mut push = |c: &str| names.push(c.to_string());
        crate::check::visit_stmt_callees(stmts, &mut push);
        for r in &op.rules {
            crate::check::visit_expr_callees(&r.when, &mut push);
            crate::check::visit_expr_callees(&r.assert, &mut push);
        }
        for name in names {
            let resolved = prog.resolve_callee(unit, &name).and_then(|tq| {
                let target = prog.find_op(&tq)?;
                let (owner_name, _) = prog.op_index.get(&tq)?;
                let owner = prog.units.iter().find(|u| &u.name == owner_name)?;
                Some((owner, target))
            });
            match resolved {
                Some(callee) => callees.push(callee),
                None => {
                    ok = false;
                    break;
                }
            }
        }
    }
    EligibleFrame {
        q,
        ok,
        callees,
        next: 0,
    }
}

fn op_eligible<'a>(
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op: &'a OpDecl,
    memo: &mut BTreeMap<String, bool>,
    local_ok: fn(&OpDecl, &[Stmt]) -> bool,
) -> bool {
    let root_q = format!("{}.{}", unit.name, op.name);
    if let Some(&v) = memo.get(&root_q) {
        return v;
    }
    let mut on_stack: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<EligibleFrame<'a>> = vec![eligible_frame(prog, unit, op, local_ok)];
    on_stack.insert(root_q.clone());
    while let Some(top) = stack.last() {
        if !top.ok || top.next >= top.callees.len() {
            let done = stack.pop().expect("non-empty eligibility stack");
            memo.insert(done.q.clone(), done.ok);
            on_stack.remove(&done.q);
            if !done.ok
                && let Some(parent) = stack.last_mut()
            {
                parent.ok = false;
            }
            continue;
        }
        let (cu, cop) = top.callees[top.next];
        let cq = format!("{}.{}", cu.name, cop.name);
        if let Some(&v) = memo.get(&cq) {
            let parent = stack.last_mut().expect("non-empty eligibility stack");
            if v {
                parent.next += 1;
            } else {
                parent.ok = false;
            }
            continue;
        }
        if on_stack.contains(&cq) {
            stack.last_mut().expect("non-empty eligibility stack").next += 1;
            continue;
        }
        stack.last_mut().expect("non-empty eligibility stack").next += 1;
        on_stack.insert(cq);
        stack.push(eligible_frame(prog, cu, cop, local_ok));
    }
    memo.get(&root_q).copied().unwrap_or(false)
}

/// Default per-query Z3 timeout in milliseconds (equivalent to legacy `-T:15`).
pub const DEFAULT_SMT_TIMEOUT_MS: u64 = 15_000;

/// Resolve per-query SMT timeout in milliseconds from `CAIRN_SMT_TIMEOUT_MS`,
/// defaulting to [`DEFAULT_SMT_TIMEOUT_MS`].
pub fn smt_timeout_ms() -> u64 {
    std::env::var("CAIRN_SMT_TIMEOUT_MS")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&ms| ms > 0)
        .unwrap_or(DEFAULT_SMT_TIMEOUT_MS)
}

fn emit_check_sat(buf: &mut String, solver: &SmtSolver, timeout_ms: u64) {
    if solver.name == "z3" {
        let _ = writeln!(buf, "(set-option :timeout {timeout_ms})");
    }
    buf.push_str("(check-sat)\n");
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolInvariantProof {
    pub name: String,
    pub bmc: String,
    pub inductive: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolProofRecord {
    pub unit: String,
    pub name: String,
    pub bound: u32,
    pub solver: String,
    pub logic: String,
    pub inductive: bool,
    pub invariants: Vec<ProtocolInvariantProof>,
}

/// Summary of an SMT verification pass across a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtReport {
    pub proved_protocols: usize,
    pub proved_protocol_invariants: usize,
    pub inductive_protocols: usize,
    pub protocols: Vec<ProtocolProofRecord>,
}

enum JobKind<'a> {
    Error(String),
    Op {
        unit: &'a Unit,
        op: &'a OpDecl,
        logic: SmtLogic,
    },
    Proto {
        unit: &'a Unit,
        proto: &'a ProtocolDecl,
        logic: SmtLogic,
    },
}

type JobResult = Result<Option<ProtocolProofRecord>, String>;

enum JobPlan {
    Op(OpSmtPlan),
    Proto(ProtoSmtPlan),
}

impl JobPlan {
    fn script(&self) -> &SmtScript {
        match self {
            JobPlan::Op(p) => &p.script,
            JobPlan::Proto(p) => &p.script,
        }
    }
}

fn op_preferred_logic(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    lia_memo: &mut BTreeMap<String, bool>,
) -> SmtLogic {
    if solver.name != "z3" {
        SmtLogic::Bv
    } else if op_is_lia_eligible(prog, unit, op, lia_memo) {
        SmtLogic::Lia
    } else {
        SmtLogic::Nia
    }
}

fn is_fatal_op_err(e: &str) -> bool {
    e.contains("COUNTEREXAMPLE:")
        || e.contains("VACUOUS RULE:")
        || e.contains("TAUTOLOGICAL RULE:")
        || e.contains("SMT ENCODING ERROR:")
        || e.contains("DEAD BRANCH:")
}

fn is_fatal_proto_err(e: &str) -> bool {
    e.contains("PROTOCOL COUNTEREXAMPLE:")
        || e.contains("SMT ENCODING ERROR:")
        || e.contains("TAUTOLOGICAL INVARIANT:")
        || e.contains("VACUOUS PROTOCOL:")
}

fn preferred_proto_logic(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    lia_memo: &mut BTreeMap<String, bool>,
) -> Result<SmtLogic, String> {
    let ((init_unit, init_op), steps) = resolve_protocol_parts(prog, unit, proto)?;
    if solver.name != "z3" {
        return Ok(SmtLogic::Bv);
    }
    let lia_ok = op_is_lia_eligible(prog, init_unit, init_op, lia_memo)
        && steps
            .iter()
            .all(|(su, so)| op_is_lia_eligible(prog, su, so, lia_memo))
        && proto.invariants.iter().all(|inv| expr_is_lia(&inv.expr));
    Ok(if lia_ok { SmtLogic::Lia } else { SmtLogic::Nia })
}

static CACHE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn solver_version(solver: &SmtSolver) -> String {
    static VERSIONS: OnceLock<Mutex<BTreeMap<PathBuf, String>>> = OnceLock::new();
    let versions = VERSIONS.get_or_init(|| Mutex::new(BTreeMap::new()));
    let mut guard = versions.lock().unwrap_or_else(|p| p.into_inner());
    if let Some(v) = guard.get(&solver.path) {
        return v.clone();
    }
    let version = Command::new(&solver.path)
        .arg("--version")
        .stdin(Stdio::null())
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    guard.insert(solver.path.clone(), version.clone());
    version
}

fn smt_cache_dir() -> Option<PathBuf> {
    if std::env::var("CAIRN_SMT_CACHE")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "false"))
    {
        return None;
    }
    let env_dir = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    if let Some(d) = env_dir("CAIRN_SMT_CACHE_DIR") {
        return Some(d);
    }
    if let Some(d) = env_dir("XDG_CACHE_HOME") {
        return Some(d.join("cairn/smt-v1"));
    }
    Some(env_dir("HOME")?.join(".cache/cairn/smt-v1"))
}

fn smt_cache_path(solver: &SmtSolver, script: &str) -> Option<PathBuf> {
    let dir = smt_cache_dir()?;
    let mut buf = format!(
        "cairn-smt-cache-v1\0{}\0{}\0",
        solver.name,
        solver_version(solver)
    );
    buf.push_str(script);
    Some(dir.join(format!("{}.txt", sha256_hex(buf.as_bytes()))))
}

fn ensure_cache_dir(dir: &Path) -> std::io::Result<()> {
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

fn smt_cache_get(solver: &SmtSolver, script: &str) -> Option<String> {
    let path = smt_cache_path(solver, script)?;
    let text = std::fs::read_to_string(path).ok()?;
    text.strip_prefix("ok\n").map(str::to_owned)
}

fn smt_cache_put(solver: &SmtSolver, script: &str, body: &str) {
    let Some(path) = smt_cache_path(solver, script) else {
        return;
    };
    let Some(dir) = path.parent() else {
        return;
    };
    if ensure_cache_dir(dir).is_err() {
        return;
    }
    let seq = CACHE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".tmp-{}-{seq}", std::process::id()));
    let ok =
        std::fs::write(&tmp, format!("ok\n{body}")).is_ok() && std::fs::rename(&tmp, &path).is_ok();
    if !ok {
        let _ = std::fs::remove_file(&tmp);
    }
}

fn proto_record_cache(rec: &ProtocolProofRecord) -> String {
    let mut s = format!(
        "{}\t{}\t{}\t{}\t{}\t{}\n",
        rec.unit,
        rec.name,
        rec.bound,
        rec.solver,
        rec.logic,
        u8::from(rec.inductive)
    );
    for inv in &rec.invariants {
        let _ = writeln!(s, "{}\t{}\t{}", inv.name, inv.bmc, inv.inductive);
    }
    s
}

fn parse_proto_record_cache(
    body: &str,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
) -> Option<ProtocolProofRecord> {
    let mut lines = body.lines();
    let head: Vec<&str> = lines.next()?.split('\t').collect();
    if head.len() != 6 {
        return None;
    }
    let bound = head[2].parse::<u32>().ok()?;
    let inductive = match head[5] {
        "0" => false,
        "1" => true,
        _ => return None,
    };
    if head[0] != unit.name
        || head[1] != proto.name
        || bound != proto.bound
        || head[3] != solver.name
        || head[4] != logic.label()
    {
        return None;
    }
    let mut invariants = Vec::new();
    for line in lines {
        let p: Vec<&str> = line.split('\t').collect();
        if p.len() != 3 || p[1] != "unsat" || !matches!(p[2], "unsat" | "sat" | "unknown") {
            return None;
        }
        invariants.push(ProtocolInvariantProof {
            name: p[0].into(),
            bmc: p[1].into(),
            inductive: p[2].into(),
        });
    }
    if invariants.len() != proto.invariants.len()
        || !invariants
            .iter()
            .zip(&proto.invariants)
            .all(|(a, b)| a.name == b.name)
    {
        return None;
    }
    Some(ProtocolProofRecord {
        unit: unit.name.clone(),
        name: proto.name.clone(),
        bound,
        solver: head[3].into(),
        logic: head[4].into(),
        inductive,
        invariants,
    })
}

fn cache_store_ok(solver: &SmtSolver, timeout_ms: u64, plan: &JobPlan, result: &JobResult) {
    let body = match (plan, result) {
        (JobPlan::Op(_), Ok(None)) => String::new(),
        (JobPlan::Proto(_), Ok(Some(rec))) => proto_record_cache(rec),
        _ => return,
    };
    let (text, _) = build_plan_script(solver, timeout_ms, &[plan.script()]);
    smt_cache_put(solver, &text, &body);
}

fn run_smt_shard(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    jobs: &[JobKind<'_>],
    shard: &[usize],
) -> Vec<(usize, JobResult)> {
    let mut out = Vec::new();
    let mut plans: Vec<(usize, JobPlan)> = Vec::new();
    for &ji in shard {
        let encoded = match &jobs[ji] {
            JobKind::Error(msg) => Err(msg.clone()),
            JobKind::Op { unit, op, logic } => {
                encode_op_smt(prog, unit, op, *logic, true).map(JobPlan::Op)
            }
            JobKind::Proto { unit, proto, logic } => {
                encode_proto_smt(prog, unit, proto, *logic).map(JobPlan::Proto)
            }
        };
        match encoded {
            Ok(plan) => plans.push((ji, plan)),
            Err(e) => out.push((ji, Err(e))),
        }
    }
    if plans.is_empty() {
        return out;
    }
    let timeout_ms = smt_timeout_ms();
    let mut misses: Vec<(usize, JobPlan)> = Vec::new();
    for (ji, plan) in plans {
        let (single, _) = build_plan_script(solver, timeout_ms, &[plan.script()]);
        let cached = smt_cache_get(solver, &single);
        let hit = match (&jobs[ji], &plan, cached) {
            (JobKind::Op { .. }, JobPlan::Op(_), Some(body)) if body.is_empty() => Some(Ok(None)),
            (
                JobKind::Proto {
                    unit, proto, logic, ..
                },
                JobPlan::Proto(_),
                Some(body),
            ) => parse_proto_record_cache(&body, unit, proto, solver, *logic)
                .map(|rec| Ok(Some(rec))),
            _ => None,
        };
        match hit {
            Some(res) => out.push((ji, res)),
            None => misses.push((ji, plan)),
        }
    }
    if misses.is_empty() {
        return out;
    }
    let scripts: Vec<&SmtScript> = misses.iter().map(|(_, p)| p.script()).collect();
    let (text, total_queries) = build_plan_script(solver, timeout_ms, &scripts);
    let statuses = run_smt_solver_raw(solver, &text, timeout_ms)
        .ok()
        .map(|raw| smt_statuses(&raw));
    if let Some(statuses) = statuses.as_ref().filter(|s| s.len() == total_queries) {
        let mut cursor = 0usize;
        for (ji, plan) in &misses {
            let count = plan.script().query_count();
            let slice = &statuses[cursor..cursor + count];
            cursor += count;
            let res = match (&jobs[*ji], plan) {
                (JobKind::Op { unit, op, logic }, JobPlan::Op(p)) => {
                    finish_op_smt(prog, unit, op, solver, *logic, p, slice).map(|()| None)
                }
                (JobKind::Proto { unit, proto, logic }, JobPlan::Proto(p)) => {
                    finish_proto_smt(prog, unit, proto, solver, *logic, p, slice).map(Some)
                }
                _ => continue,
            };
            if res.is_ok() {
                cache_store_ok(solver, timeout_ms, plan, &res);
            }
            out.push((*ji, res));
        }
        return out;
    }
    for (ji, _) in misses {
        let res = match &jobs[ji] {
            JobKind::Op { unit, op, logic } => {
                verify_op_smt_with_logic(prog, unit, op, solver, *logic).map(|()| None)
            }
            JobKind::Proto { unit, proto, logic } => {
                verify_protocol_smt_with_logic(prog, unit, proto, solver, *logic).map(Some)
            }
            JobKind::Error(_) => continue,
        };
        out.push((ji, res));
    }
    out
}

/// Verify every SMT-eligible op's rules and every `protocol` block in `prog`.
pub fn verify_program_smt(prog: &ResolvedProgram, solver: &SmtSolver) -> Result<SmtReport, String> {
    let require_smt = std::env::var("CAIRN_REQUIRE_SMT")
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"));
    let mut smt_memo: BTreeMap<String, bool> = BTreeMap::new();
    let mut lia_memo: BTreeMap<String, bool> = BTreeMap::new();
    let mut jobs: Vec<JobKind<'_>> = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
            if !op_eligible(prog, unit, op, &mut smt_memo, always_local_ok) {
                if require_smt && !op.rules.is_empty() {
                    jobs.push(JobKind::Error(format!(
                        "CAIRN_REQUIRE_SMT=1: op `{}.{}` declares `rule`s that cannot be verified via SMT (non-native body or extern/impure callee); fail closed instead of falling back to the representative grid",
                        unit.name, op.name
                    )));
                }
                continue;
            }
            if op.rules.is_empty() {
                continue;
            }
            let logic = op_preferred_logic(prog, unit, op, solver, &mut lia_memo);
            jobs.push(JobKind::Op { unit, op, logic });
        }
        for proto in &unit.protocols {
            match preferred_proto_logic(prog, unit, proto, solver, &mut lia_memo) {
                Ok(logic) => jobs.push(JobKind::Proto { unit, proto, logic }),
                Err(msg) => jobs.push(JobKind::Error(msg)),
            }
        }
    }
    if jobs.is_empty() {
        return Ok(SmtReport {
            proved_protocols: 0,
            proved_protocol_invariants: 0,
            inductive_protocols: 0,
            protocols: Vec::new(),
        });
    }
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
    let shard_count = if solver.name == "z3" {
        workers.min(jobs.len())
    } else {
        jobs.len()
    };
    let mut shards: Vec<Vec<usize>> = vec![Vec::new(); shard_count.max(1)];
    let n_shards = shards.len();
    for ji in 0..jobs.len() {
        shards[ji % n_shards].push(ji);
    }
    let shard_results: Vec<Vec<(usize, JobResult)>> = std::thread::scope(|scope| {
        let handles: Vec<_> = shards
            .iter()
            .map(|shard| {
                let jobs = &jobs;
                scope.spawn(move || run_smt_shard(prog, solver, jobs, shard))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("SMT worker thread panicked"))
            .collect()
    });
    let mut outcomes: Vec<Option<JobResult>> = (0..jobs.len()).map(|_| None).collect();
    for resc in shard_results {
        for (ji, res) in resc {
            outcomes[ji] = Some(res);
        }
    }
    let mut protocols = Vec::new();
    for (ji, job) in jobs.iter().enumerate() {
        let mut res = outcomes[ji]
            .take()
            .unwrap_or_else(|| Err("SMT worker returned no result".to_string()));
        if let Err(e) = &res {
            match job {
                JobKind::Op { unit, op, logic }
                    if *logic == SmtLogic::Nia && !is_fatal_op_err(e) =>
                {
                    res = verify_op_smt_with_logic(prog, unit, op, solver, SmtLogic::Bv)
                        .map(|()| None);
                }
                JobKind::Proto { unit, proto, logic }
                    if *logic == SmtLogic::Nia && !is_fatal_proto_err(e) =>
                {
                    res = verify_protocol_smt_with_logic(prog, unit, proto, solver, SmtLogic::Bv)
                        .map(Some);
                }
                _ => {}
            }
        }
        match res {
            Ok(None) => {}
            Ok(Some(record)) => protocols.push(record),
            Err(e) => return Err(e),
        }
    }
    Ok(SmtReport {
        proved_protocols: protocols.len(),
        proved_protocol_invariants: protocols.iter().map(|p| p.invariants.len()).sum(),
        inductive_protocols: protocols.iter().filter(|p| p.inductive).count(),
        protocols,
    })
}

#[derive(Debug, Clone)]
enum SmtVal {
    Bool(String),
    I32(String),
    I64(String),
    Enum {
        unit: String,
        name: String,
        sym: String,
    },
    Struct {
        unit: String,
        name: String,
        fields: BTreeMap<String, SmtVal>,
    },
}

impl SmtVal {
    fn as_scalar(&self) -> &str {
        match self {
            SmtVal::Bool(s) | SmtVal::I32(s) | SmtVal::I64(s) | SmtVal::Enum { sym: s, .. } => s,
            SmtVal::Struct { .. } => panic!("expected scalar SMT value"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SmtLogic {
    Lia,
    Nia,
    Bv,
}

impl SmtLogic {
    const fn label(self) -> &'static str {
        match self {
            Self::Lia => "QF_LIA",
            Self::Nia => "QF_NIA",
            Self::Bv => "QF_BV",
        }
    }

    const fn is_int(self) -> bool {
        matches!(self, Self::Lia | Self::Nia)
    }
}

fn const_i32(expr: &Expr) -> Option<i32> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => const_i32(expr).map(i32::wrapping_neg),
        Expr::Cast {
            target: CastTarget::I32,
            expr,
        } => const_i32(expr).or_else(|| const_i64(expr).map(|n| n as i32)),
        _ => None,
    }
}

fn const_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int64(n) => Some(*n),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => const_i64(expr).map(i64::wrapping_neg),
        Expr::Cast {
            target: CastTarget::I64,
            expr,
        } => const_i64(expr).or_else(|| const_i32(expr).map(i64::from)),
        _ => None,
    }
}

fn expr_is_lia(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => true,
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_is_lia(expr)
        }
        Expr::Binary { op, lhs, rhs } => {
            if !expr_is_lia(lhs) || !expr_is_lia(rhs) {
                return false;
            }
            match op {
                BinOp::Mul => {
                    const_i32(lhs).is_some()
                        || const_i32(rhs).is_some()
                        || const_i64(lhs).is_some()
                        || const_i64(rhs).is_some()
                }
                BinOp::Div | BinOp::Rem => const_i32(rhs).is_some() || const_i64(rhs).is_some(),
                _ => true,
            }
        }
        Expr::Call { args, .. } => args.iter().all(expr_is_lia),
        Expr::StructLit { fields, .. } => fields.iter().all(|(_, e)| expr_is_lia(e)),
    }
}

fn stmts_are_lia(stmts: &[Stmt]) -> bool {
    stmts.iter().all(|s| match s {
        Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
            expr_is_lia(expr)
        }
        Stmt::Repeat { body, .. } => stmts_are_lia(body),
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => expr_is_lia(cond) && stmts_are_lia(then_body) && stmts_are_lia(else_body),
        Stmt::Match {
            scrutinee, arms, ..
        } => expr_is_lia(scrutinee) && arms.iter().all(|a| stmts_are_lia(&a.body)),
    })
}

fn lia_local_ok(op: &OpDecl, stmts: &[Stmt]) -> bool {
    stmts_are_lia(stmts)
        && op
            .rules
            .iter()
            .all(|r| expr_is_lia(&r.when) && expr_is_lia(&r.assert))
}

fn op_is_lia_eligible(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    memo: &mut BTreeMap<String, bool>,
) -> bool {
    op_eligible(prog, unit, op, memo, lia_local_ok)
}

/// Maximum `repeat N` count that the SMT encoder will unroll. Bounds
/// compile-time SMT script size and fails closed with a clean diagnostic for
/// pathological loop bounds instead of hanging.
pub const MAX_SMT_REPEAT_UNROLL: u32 = 1024;

/// Cumulative bound on total `Stmt::Repeat` iterations unrolled by one SMT
/// builder (across nested loops and recursive helper calls). Prevents
/// `repeat 256 { repeat 256 { ... } }` from hanging even though each loop is
/// individually under [`MAX_SMT_REPEAT_UNROLL`].
pub const MAX_SMT_TOTAL_UNROLL: u32 = 2048;

/// Hard cap on fresh SSA symbols emitted by one SMT encoder (fail-closed).
pub const MAX_SMT_FRESH_VARS: usize = 100_000;

/// Hard cap on generated SMT declaration bytes (fail-closed anti-OOM).
pub const MAX_SMT_DECLS_BYTES: usize = 8 * 1024 * 1024;

fn smt_val_key(val: &SmtVal) -> String {
    match val {
        SmtVal::Bool(s) => format!("b:{s}"),
        SmtVal::I32(s) => format!("i32:{s}"),
        SmtVal::I64(s) => format!("i64:{s}"),
        SmtVal::Enum { unit, name, sym } => format!("e:{unit}.{name}:{sym}"),
        SmtVal::Struct { unit, name, fields } => {
            let mut out = format!("s:{unit}.{name}{{");
            for (k, v) in fields {
                let _ = write!(out, "{k}={},", smt_val_key(v));
            }
            out.push('}');
            out
        }
    }
}

/// Prefix for alpha-renamed `let` bindings in the SMT encoder. `$` is legal in
/// SMT-LIB2 simple symbols but cannot appear in a Cairn identifier, so these
/// names never collide with user params/locals.
const SMT_ALPHA_PREFIX: &str = "$cairn$let$";

fn smt_rename_expr(expr: &Expr, scope: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Int(n) => Expr::Int(*n),
        Expr::Int64(n) => Expr::Int64(*n),
        Expr::Ident(name) => {
            if let Some(mapped) = scope.get(name) {
                Expr::Ident(mapped.clone())
            } else if let Some((root, rest)) = name.split_once('.') {
                if let Some(mapped) = scope.get(root) {
                    Expr::Ident(format!("{mapped}.{rest}"))
                } else {
                    Expr::Ident(name.clone())
                }
            } else {
                Expr::Ident(name.clone())
            }
        }
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(smt_rename_expr(expr, scope)),
        },
        Expr::Cast { target, expr } => Expr::Cast {
            target: *target,
            expr: Box::new(smt_rename_expr(expr, scope)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(smt_rename_expr(lhs, scope)),
            rhs: Box::new(smt_rename_expr(rhs, scope)),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| smt_rename_expr(a, scope)).collect(),
        },
        Expr::StructLit {
            name,
            fields,
            spread,
        } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), smt_rename_expr(v, scope)))
                .collect(),
            spread: spread.as_ref().map(|b| Box::new(smt_rename_expr(b, scope))),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(smt_rename_expr(base, scope)),
            field: field.clone(),
        },
    }
}

/// Alpha-rename every `let` binding in a statement block to a unique name while
/// resolving `Assign` targets to the nearest enclosing binding. Inner blocks
/// receive a cloned scope so block-local bindings never leak outward.
fn smt_rename_stmts(
    stmts: &[Stmt],
    scope: &mut BTreeMap<String, String>,
    next: &mut usize,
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
                let expr = smt_rename_expr(expr, scope);
                let fresh = format!("{SMT_ALPHA_PREFIX}{}", *next);
                *next += 1;
                scope.insert(name.clone(), fresh.clone());
                out.push(Stmt::Let {
                    name: fresh,
                    ty: ty.clone(),
                    expr,
                    span: *span,
                });
            }
            Stmt::Assign { name, expr, span } => {
                let target = scope.get(name).cloned().unwrap_or_else(|| name.clone());
                out.push(Stmt::Assign {
                    name: target,
                    expr: smt_rename_expr(expr, scope),
                    span: *span,
                });
            }
            Stmt::Repeat { count, body, span } => {
                let mut inner = scope.clone();
                let body = smt_rename_stmts(body, &mut inner, next);
                out.push(Stmt::Repeat {
                    count: *count,
                    body,
                    span: *span,
                });
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let cond = smt_rename_expr(cond, scope);
                let mut then_scope = scope.clone();
                let then_body = smt_rename_stmts(then_body, &mut then_scope, next);
                let mut else_scope = scope.clone();
                let else_body = smt_rename_stmts(else_body, &mut else_scope, next);
                out.push(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: *span,
                });
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                let scrutinee = smt_rename_expr(scrutinee, scope);
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let mut arm_scope = scope.clone();
                        MatchArm {
                            patterns: arm.patterns.clone(),
                            body: smt_rename_stmts(&arm.body, &mut arm_scope, next),
                            span: arm.span,
                        }
                    })
                    .collect();
                out.push(Stmt::Match {
                    scrutinee,
                    arms,
                    span: *span,
                });
            }
            Stmt::Return { expr, span } => out.push(Stmt::Return {
                expr: smt_rename_expr(expr, scope),
                span: *span,
            }),
        }
    }
    out
}

fn call_target<'b>(prog: &'b ResolvedProgram, unit: &Unit, callee: &str) -> (&'b Unit, &'b OpDecl) {
    let q = prog.resolve_callee(unit, callee).expect("callee");
    let op = prog.find_op(&q).expect("target op");
    let (owner_name, _) = &prog.op_index[&q];
    let owner = prog
        .units
        .iter()
        .find(|u| &u.name == owner_name)
        .expect("owner unit");
    (owner, op)
}

#[derive(Default)]
struct SmtCaps {
    decls: usize,
}

struct SmtWriter<'a> {
    buf: &'a mut String,
    caps: &'a mut SmtCaps,
}

impl<'a> SmtWriter<'a> {
    fn new(buf: &'a mut String, caps: &'a mut SmtCaps) -> Self {
        Self { buf, caps }
    }

    fn line(&mut self, text: &str) -> Result<(), String> {
        if text.starts_with("(declare-const") || text.starts_with("(define-fun") {
            self.caps.decls += 1;
        }
        if self.caps.decls > MAX_SMT_FRESH_VARS
            || self.buf.len() + text.len() + 1 > MAX_SMT_DECLS_BYTES
        {
            return Err(format!(
                "SMT encoding exceeded hard cap ({MAX_SMT_FRESH_VARS} fresh vars / {MAX_SMT_DECLS_BYTES} decl bytes)"
            ));
        }
        self.buf.push_str(text);
        self.buf.push('\n');
        Ok(())
    }
}

struct BranchCheck {
    line: usize,
    kind: &'static str,
    sym: String,
}

struct SmtBuilder<'a> {
    prog: &'a ResolvedProgram,
    logic: SmtLogic,
    decls: String,
    next_id: usize,
    caps: SmtCaps,
    repeat_budget: u32,
    call_cache: BTreeMap<(String, String), SmtVal>,
    error: Option<String>,
    branch_checks: Vec<BranchCheck>,
    collect_branches: bool,
    path_cond: String,
    record_branches: bool,
    path_param_ok: bool,
    ret_param_ok: bool,
}

fn expr_param_only(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) => true,
        Expr::Ident(n) => !n.starts_with(SMT_ALPHA_PREFIX),
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_param_only(expr)
        }
        Expr::Binary { lhs, rhs, .. } => expr_param_only(lhs) && expr_param_only(rhs),
        Expr::Call { .. } | Expr::StructLit { .. } => false,
    }
}

impl<'a> SmtBuilder<'a> {
    fn new(prog: &'a ResolvedProgram, logic: SmtLogic) -> Self {
        Self {
            prog,
            logic,
            decls: String::new(),
            next_id: 0,
            caps: SmtCaps::default(),
            repeat_budget: MAX_SMT_TOTAL_UNROLL,
            call_cache: BTreeMap::new(),
            error: None,
            branch_checks: Vec::new(),
            collect_branches: false,
            path_cond: "true".to_string(),
            record_branches: true,
            path_param_ok: true,
            ret_param_ok: true,
        }
    }

    fn set_error(&mut self, msg: String) {
        if self.error.is_none() {
            self.error = Some(msg);
        }
    }

    fn take_error(&mut self) -> Option<String> {
        self.error.take()
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        self.caps.decls += 1;
        if self.caps.decls > MAX_SMT_FRESH_VARS || self.decls.len() > MAX_SMT_DECLS_BYTES {
            self.set_error(format!(
                "SMT encoding exceeded hard cap ({MAX_SMT_FRESH_VARS} fresh vars / {MAX_SMT_DECLS_BYTES} decl bytes)"
            ));
            return format!("_cap_{id}");
        }
        format!("_{prefix}_{id}")
    }

    fn append_decl(&mut self, line: &str) {
        if self.decls.len().saturating_add(line.len()) > MAX_SMT_DECLS_BYTES {
            self.set_error(format!(
                "SMT encoding exceeded hard cap ({MAX_SMT_FRESH_VARS} fresh vars / {MAX_SMT_DECLS_BYTES} decl bytes)"
            ));
        } else {
            self.decls.push_str(line);
        }
    }

    fn def_bool(&mut self, expr: &str) -> String {
        if expr == "true" || expr == "false" {
            return expr.to_string();
        }
        let n = self.fresh("b");
        self.append_decl(&format!("(define-fun {n} () Bool {expr})\n"));
        n
    }

    fn def_i32(&mut self, expr: &str) -> String {
        let n = self.fresh("v");
        let sort = if self.logic.is_int() {
            "Int"
        } else {
            "(_ BitVec 32)"
        };
        self.append_decl(&format!("(define-fun {n} () {sort} {expr})\n"));
        n
    }

    fn def_i64(&mut self, expr: &str) -> String {
        let n = self.fresh("v64");
        let sort = if self.logic.is_int() {
            "Int"
        } else {
            "(_ BitVec 64)"
        };
        self.append_decl(&format!("(define-fun {n} () {sort} {expr})\n"));
        n
    }

    fn i32_const(&self, v: i32) -> String {
        if self.logic.is_int() {
            if v < 0 {
                format!("(- {})", -(v as i64))
            } else {
                v.to_string()
            }
        } else {
            format!("#x{:08x}", v as u32)
        }
    }

    fn i64_const(&self, v: i64) -> String {
        if self.logic.is_int() {
            if v < 0 {
                format!("(- {})", -(v as i128))
            } else {
                v.to_string()
            }
        } else {
            format!("#x{:016x}", v as u64)
        }
    }

    fn default_val(&mut self, ty: &ResolvedType) -> SmtVal {
        let zero = self.i32_const(0);
        match ty {
            ResolvedType::Bool => SmtVal::Bool("false".to_string()),
            ResolvedType::I32 => SmtVal::I32(zero),
            ResolvedType::I64 => SmtVal::I64(self.i64_const(0)),
            ResolvedType::Enum { unit, name } => SmtVal::Enum {
                unit: unit.clone(),
                name: name.clone(),
                sym: zero,
            },
            ResolvedType::Struct { unit, name } => {
                let u = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == unit)
                    .expect("unit");
                let fdecls = self.prog.struct_fields(u, name).expect("struct fields");
                let mut fields = BTreeMap::new();
                for fd in fdecls {
                    let fty = self.prog.resolve_type(u, &fd.ty).expect("field ty");
                    fields.insert(fd.name.clone(), self.default_val(&fty));
                }
                SmtVal::Struct {
                    unit: unit.clone(),
                    name: name.clone(),
                    fields,
                }
            }
        }
    }

    fn ite_val(&mut self, cond: &str, t: &SmtVal, e: &SmtVal) -> SmtVal {
        if cond == "true" {
            return t.clone();
        }
        if cond == "false" {
            return e.clone();
        }
        match (t, e) {
            (SmtVal::Bool(a), SmtVal::Bool(b)) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::Bool(self.def_bool(&format!("(ite {cond} {a} {b})")))
            }
            (SmtVal::I32(a), SmtVal::I32(b)) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::I32(self.def_i32(&format!("(ite {cond} {a} {b})")))
            }
            (SmtVal::I64(a), SmtVal::I64(b)) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::I64(self.def_i64(&format!("(ite {cond} {a} {b})")))
            }
            (SmtVal::Enum { unit, name, sym: a }, SmtVal::Enum { sym: b, .. }) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::Enum {
                    unit: unit.clone(),
                    name: name.clone(),
                    sym: self.def_i32(&format!("(ite {cond} {a} {b})")),
                }
            }
            (
                SmtVal::Struct {
                    unit,
                    name,
                    fields: fa,
                },
                SmtVal::Struct { fields: fb, .. },
            ) => {
                let mut merged = BTreeMap::new();
                for (k, va) in fa {
                    let vb = &fb[k];
                    merged.insert(k.clone(), self.ite_val(cond, va, vb));
                }
                SmtVal::Struct {
                    unit: unit.clone(),
                    name: name.clone(),
                    fields: merged,
                }
            }
            _ => panic!("mismatched SMT types in ite"),
        }
    }

    fn eq_val(&mut self, a: &SmtVal, b: &SmtVal) -> String {
        match (a, b) {
            (SmtVal::Struct { fields: fa, .. }, SmtVal::Struct { fields: fb, .. }) => {
                let mut parts = Vec::with_capacity(fa.len());
                for (k, va) in fa {
                    parts.push(self.eq_val(va, &fb[k]));
                }
                if parts.is_empty() {
                    "true".to_string()
                } else {
                    self.def_bool(&format!("(and {})", parts.join(" ")))
                }
            }
            _ => self.def_bool(&format!("(= {} {})", a.as_scalar(), b.as_scalar())),
        }
    }

    fn branch_cond(&mut self, reachable: &str, c: &str, negated: bool) -> String {
        let (t, f) = if negated {
            ("false", "true")
        } else {
            ("true", "false")
        };
        if c == t {
            reachable.to_string()
        } else if c == f {
            "false".to_string()
        } else if reachable == "true" {
            if negated {
                self.def_bool(&format!("(not {c})"))
            } else {
                c.to_string()
            }
        } else if negated {
            self.def_bool(&format!("(and {reachable} (not {c}))"))
        } else {
            self.def_bool(&format!("(and {reachable} {c})"))
        }
    }

    fn eval_expr(&mut self, unit: &Unit, env: &BTreeMap<String, SmtVal>, expr: &Expr) -> SmtVal {
        if self.error.is_some() {
            return SmtVal::Bool("false".to_string());
        }
        match expr {
            Expr::Bool(b) => SmtVal::Bool(if *b { "true" } else { "false" }.to_string()),
            Expr::Int(v) => SmtVal::I32(self.i32_const(*v)),
            Expr::Int64(v) => SmtVal::I64(self.i64_const(*v)),
            Expr::Ident(name) => {
                if let Some(v) = env.get(name) {
                    return v.clone();
                }
                if let Some((rty, disc)) = self.prog.resolve_variant_resolved(unit, name) {
                    let ResolvedType::Enum {
                        unit: owner,
                        name: tname,
                    } = rty
                    else {
                        panic!("variant `{name}` is not an enum in SMT encoder");
                    };
                    return SmtVal::Enum {
                        unit: owner,
                        name: tname,
                        sym: self.i32_const(disc),
                    };
                }
                panic!("unresolved ident `{name}` in SMT encoder")
            }
            Expr::Unary {
                op: UnOp::Not,
                expr,
            } => {
                let v = self.eval_expr(unit, env, expr);
                SmtVal::Bool(self.def_bool(&format!("(not {})", v.as_scalar())))
            }
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                let v = self.eval_expr(unit, env, expr);
                match v {
                    SmtVal::I64(s) => {
                        let op_str = if self.logic.is_int() {
                            format!("(_neg64 {s})")
                        } else {
                            format!("(bvneg {s})")
                        };
                        SmtVal::I64(self.def_i64(&op_str))
                    }
                    other => {
                        let op_str = if self.logic.is_int() {
                            format!("(_neg32 {})", other.as_scalar())
                        } else {
                            format!("(bvneg {})", other.as_scalar())
                        };
                        SmtVal::I32(self.def_i32(&op_str))
                    }
                }
            }
            Expr::Cast { target, expr } => {
                let v = self.eval_expr(unit, env, expr);
                match (target, v) {
                    (CastTarget::I64, SmtVal::I64(s)) => SmtVal::I64(s),
                    (CastTarget::I32, SmtVal::I32(s)) => SmtVal::I32(s),
                    (CastTarget::I64, SmtVal::I32(s)) => {
                        if self.logic.is_int() {
                            SmtVal::I64(s)
                        } else {
                            SmtVal::I64(self.def_i64(&format!("((_ sign_extend 32) {s})")))
                        }
                    }
                    (CastTarget::I32, SmtVal::I64(s)) => {
                        if self.logic.is_int() {
                            let m = self.def_i64(&format!("(mod {s} 4294967296)"));
                            SmtVal::I32(self.def_i32(&format!(
                                "(ite (>= {m} 2147483648) (- {m} 4294967296) {m})"
                            )))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("((_ extract 31 0) {s})")))
                        }
                    }
                    _ => panic!("checked cast expects i32 or i64 in SMT encoder"),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let lv = self.eval_expr(unit, env, lhs);
                let rv = self.eval_expr(unit, env, rhs);
                if matches!(op, BinOp::Eq) {
                    return SmtVal::Bool(self.eq_val(&lv, &rv));
                }
                if matches!(op, BinOp::Ne) {
                    let eq = self.eq_val(&lv, &rv);
                    return SmtVal::Bool(self.def_bool(&format!("(not {eq})")));
                }
                let is_i64 = matches!(lv, SmtVal::I64(_));
                let (l, r) = (lv.as_scalar(), rv.as_scalar());
                match (self.logic, op) {
                    (_, BinOp::Eq | BinOp::Ne) => unreachable!(),
                    (SmtLogic::Bv, BinOp::Lt) => {
                        SmtVal::Bool(self.def_bool(&format!("(bvslt {l} {r})")))
                    }
                    (SmtLogic::Bv, BinOp::Le) => {
                        SmtVal::Bool(self.def_bool(&format!("(bvsle {l} {r})")))
                    }
                    (SmtLogic::Bv, BinOp::Gt) => {
                        SmtVal::Bool(self.def_bool(&format!("(bvsgt {l} {r})")))
                    }
                    (SmtLogic::Bv, BinOp::Ge) => {
                        SmtVal::Bool(self.def_bool(&format!("(bvsge {l} {r})")))
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Lt) => {
                        SmtVal::Bool(self.def_bool(&format!("(< {l} {r})")))
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Le) => {
                        SmtVal::Bool(self.def_bool(&format!("(<= {l} {r})")))
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Gt) => {
                        SmtVal::Bool(self.def_bool(&format!("(> {l} {r})")))
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Ge) => {
                        SmtVal::Bool(self.def_bool(&format!("(>= {l} {r})")))
                    }
                    (_, BinOp::And) => SmtVal::Bool(self.def_bool(&format!("(and {l} {r})"))),
                    (_, BinOp::Or) => SmtVal::Bool(self.def_bool(&format!("(or {l} {r})"))),
                    (SmtLogic::Bv, BinOp::Add) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(bvadd {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(bvadd {l} {r})")))
                        }
                    }
                    (SmtLogic::Bv, BinOp::Sub) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(bvsub {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(bvsub {l} {r})")))
                        }
                    }
                    (SmtLogic::Bv, BinOp::Mul) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(bvmul {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(bvmul {l} {r})")))
                        }
                    }
                    (SmtLogic::Bv, BinOp::Div) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!(
                            "(ite (= {r} #x0000000000000000) #x0000000000000000 (ite (and (= {l} #x8000000000000000) (= {r} #xffffffffffffffff)) #x8000000000000000 (bvsdiv {l} {r})))"
                        )))
                        } else {
                            SmtVal::I32(self.def_i32(&format!(
                            "(ite (= {r} #x00000000) #x00000000 (ite (and (= {l} #x80000000) (= {r} #xffffffff)) #x80000000 (bvsdiv {l} {r})))"
                        )))
                        }
                    }
                    (SmtLogic::Bv, BinOp::Rem) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!(
                            "(ite (or (= {r} #x0000000000000000) (and (= {l} #x8000000000000000) (= {r} #xffffffffffffffff))) #x0000000000000000 (bvsrem {l} {r}))"
                        )))
                        } else {
                            SmtVal::I32(self.def_i32(&format!(
                            "(ite (or (= {r} #x00000000) (and (= {l} #x80000000) (= {r} #xffffffff))) #x00000000 (bvsrem {l} {r}))"
                        )))
                        }
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Add) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(_add64 {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(_add32 {l} {r})")))
                        }
                    }
                    (SmtLogic::Lia | SmtLogic::Nia, BinOp::Sub) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(_sub64 {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(_sub32 {l} {r})")))
                        }
                    }
                    (SmtLogic::Lia, BinOp::Mul) => {
                        if is_i64 {
                            let prod = if let Some(k) = const_i64(rhs) {
                                format!("(* {l} {})", self.i64_const(k))
                            } else if let Some(k) = const_i64(lhs) {
                                format!("(* {} {r})", self.i64_const(k))
                            } else {
                                unreachable!("non-constant mul uses Nia/Bv")
                            };
                            SmtVal::I64(self.def_i64(&format!(
                            "(- (mod (+ {prod} 9223372036854775808) 18446744073709551616) 9223372036854775808)"
                        )))
                        } else {
                            let prod = if let Some(k) = const_i32(rhs) {
                                format!("(* {l} {})", self.i32_const(k))
                            } else if let Some(k) = const_i32(lhs) {
                                format!("(* {} {r})", self.i32_const(k))
                            } else {
                                unreachable!("non-constant mul uses Nia/Bv")
                            };
                            SmtVal::I32(self.def_i32(&format!(
                                "(- (mod (+ {prod} 2147483648) 4294967296) 2147483648)"
                            )))
                        }
                    }
                    (SmtLogic::Lia, BinOp::Div) => {
                        if is_i64 {
                            let c = const_i64(rhs).expect("non-constant div uses Nia/Bv");
                            let expr = if c == 0 {
                                "0".to_string()
                            } else if c == -1 {
                                format!("(_neg64 {l})")
                            } else if c > 0 {
                                format!("(ite (>= {l} 0) (div {l} {c}) (- (div (- {l}) {c})))")
                            } else {
                                let ac = -(c as i128);
                                format!("(ite (>= {l} 0) (- (div {l} {ac})) (div (- {l}) {ac}))")
                            };
                            SmtVal::I64(self.def_i64(&expr))
                        } else {
                            let c = const_i32(rhs).expect("non-constant div uses Nia/Bv");
                            let expr = if c == 0 {
                                "0".to_string()
                            } else if c == -1 {
                                format!("(_neg32 {l})")
                            } else if c > 0 {
                                format!("(ite (>= {l} 0) (div {l} {c}) (- (div (- {l}) {c})))")
                            } else {
                                let ac = -(c as i64);
                                format!("(ite (>= {l} 0) (- (div {l} {ac})) (div (- {l}) {ac}))")
                            };
                            SmtVal::I32(self.def_i32(&expr))
                        }
                    }
                    (SmtLogic::Lia, BinOp::Rem) => {
                        if is_i64 {
                            let c = const_i64(rhs).expect("non-constant rem uses Nia/Bv");
                            let expr = if c == 0 || c == -1 {
                                "0".to_string()
                            } else {
                                let ac = (c as i128).abs();
                                format!("(ite (>= {l} 0) (mod {l} {ac}) (- (mod (- {l}) {ac})))")
                            };
                            SmtVal::I64(self.def_i64(&expr))
                        } else {
                            let c = const_i32(rhs).expect("non-constant rem uses Nia/Bv");
                            let expr = if c == 0 || c == -1 {
                                "0".to_string()
                            } else {
                                let ac = (c as i64).abs();
                                format!("(ite (>= {l} 0) (mod {l} {ac}) (- (mod (- {l}) {ac})))")
                            };
                            SmtVal::I32(self.def_i32(&expr))
                        }
                    }
                    (SmtLogic::Nia, BinOp::Mul) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(_mul64 {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(_mul32 {l} {r})")))
                        }
                    }
                    (SmtLogic::Nia, BinOp::Div) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(_sdiv64 {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(_sdiv32 {l} {r})")))
                        }
                    }
                    (SmtLogic::Nia, BinOp::Rem) => {
                        if is_i64 {
                            SmtVal::I64(self.def_i64(&format!("(_srem64 {l} {r})")))
                        } else {
                            SmtVal::I32(self.def_i32(&format!("(_srem32 {l} {r})")))
                        }
                    }
                }
            }
            Expr::Call { callee, args } => self.eval_call(unit, env, callee, args),
            Expr::StructLit { name, fields, .. } => {
                let owner = self
                    .prog
                    .struct_owner(unit, name)
                    .expect("struct owner")
                    .to_string();
                let mut fmap = BTreeMap::new();
                for (fname, fexpr) in fields {
                    fmap.insert(fname.clone(), self.eval_expr(unit, env, fexpr));
                }
                SmtVal::Struct {
                    unit: owner,
                    name: name.clone(),
                    fields: fmap,
                }
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && !env.contains_key(tname)
                    && let Some((rty, disc)) = self
                        .prog
                        .resolve_variant_resolved(unit, &format!("{tname}.{field}"))
                {
                    let ResolvedType::Enum {
                        unit: owner,
                        name: resolved_t,
                    } = rty
                    else {
                        panic!("variant `{tname}.{field}` is not an enum in SMT encoder");
                    };
                    return SmtVal::Enum {
                        unit: owner,
                        name: resolved_t,
                        sym: self.i32_const(disc),
                    };
                }
                let bv = self.eval_expr(unit, env, base);
                match bv {
                    SmtVal::Struct { fields, .. } => fields[field].clone(),
                    _ => panic!("field projection on non-struct in SMT encoder"),
                }
            }
        }
    }

    fn eval_call(
        &mut self,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        callee: &str,
        args: &[Expr],
    ) -> SmtVal {
        let saved = self.collect_branches;
        let saved_path = self.path_cond.clone();
        let saved_path_ok = self.path_param_ok;
        let saved_ret_ok = self.ret_param_ok;
        self.collect_branches = false;
        let result = self.eval_call_inner(unit, env, callee, args);
        self.collect_branches = saved;
        self.path_cond = saved_path;
        self.path_param_ok = saved_path_ok;
        self.ret_param_ok = saved_ret_ok;
        result
    }

    fn eval_call_inner(
        &mut self,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        callee: &str,
        args: &[Expr],
    ) -> SmtVal {
        if self.error.is_some() {
            let (target_unit, target_op) = call_target(self.prog, unit, callee);
            let ret_ty = self
                .prog
                .resolve_type(target_unit, &target_op.ret)
                .expect("ret ty");
            return self.default_val(&ret_ty);
        }
        let (mut cur_unit, mut cur_op) = call_target(self.prog, unit, callee);
        let mut call_env = BTreeMap::new();
        for (p, a) in cur_op.params.iter().zip(args) {
            let av = self.eval_expr(unit, env, a);
            call_env.insert(p.name.clone(), av);
        }
        let mut pending: Vec<(String, String)> = Vec::new();
        let v = loop {
            if self.error.is_some() {
                let ret_ty = self
                    .prog
                    .resolve_type(cur_unit, &cur_op.ret)
                    .expect("ret ty");
                break self.default_val(&ret_ty);
            }
            let mut arg_sig = String::new();
            for p in &cur_op.params {
                if let Some(v) = call_env.get(&p.name) {
                    let _ = write!(arg_sig, "{};", smt_val_key(v));
                }
            }
            let key = (format!("{}.{}", cur_unit.name, cur_op.name), arg_sig);
            if let Some(cached) = self.call_cache.get(&key) {
                break cached.clone();
            }
            pending.push(key);
            let tail = match &cur_op.body {
                OpBody::Native(stmts) if stmts.len() == 1 => match &stmts[0] {
                    Stmt::Return { expr, .. } => Some(expr),
                    _ => None,
                },
                _ => None,
            };
            if let Some(Expr::Call {
                callee: next_callee,
                args: next_args,
            }) = tail
            {
                let (next_unit, next_op) = call_target(self.prog, cur_unit, next_callee);
                let mut next_env = BTreeMap::new();
                for (p, a) in next_op.params.iter().zip(next_args) {
                    let av = self.eval_expr(cur_unit, &call_env, a);
                    next_env.insert(p.name.clone(), av);
                }
                cur_unit = next_unit;
                cur_op = next_op;
                call_env = next_env;
                continue;
            }
            break self.eval_op_body(cur_unit, cur_op, call_env);
        };
        if self.error.is_none() {
            for key in pending {
                self.call_cache.insert(key, v.clone());
            }
        }
        v
    }

    fn eval_op_body(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        mut env: BTreeMap<String, SmtVal>,
    ) -> SmtVal {
        let ret_ty = self.prog.resolve_type(unit, &op.ret).expect("ret ty");
        if self.error.is_some() {
            return self.default_val(&ret_ty);
        }
        let mut ret_val = self.default_val(&ret_ty);
        let mut returned = "false".to_string();
        let OpBody::Native(stmts) = &op.body else {
            panic!("non-native op in SMT encoder");
        };
        let mut scope: BTreeMap<String, String> = op
            .params
            .iter()
            .map(|p| (p.name.clone(), p.name.clone()))
            .collect();
        let mut next_let = 0usize;
        let renamed = smt_rename_stmts(stmts, &mut scope, &mut next_let);
        let mut assigned = BTreeSet::new();
        self.exec_stmts(
            unit,
            &renamed,
            &mut env,
            &mut returned,
            &mut ret_val,
            &mut assigned,
        );
        ret_val
    }

    fn exec_stmts(
        &mut self,
        unit: &Unit,
        stmts: &[Stmt],
        env: &mut BTreeMap<String, SmtVal>,
        returned: &mut String,
        ret_val: &mut SmtVal,
        assigned: &mut BTreeSet<String>,
    ) {
        for stmt in stmts {
            if self.error.is_some() || returned == "true" {
                break;
            }
            match stmt {
                Stmt::Let { name, expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { name, expr, .. } => {
                    let new_v = self.eval_expr(unit, env, expr);
                    let active = if returned == "false" {
                        "true".to_string()
                    } else {
                        self.def_bool(&format!("(not {returned})"))
                    };
                    let old_v = env[name].clone();
                    let merged = self.ite_val(&active, &new_v, &old_v);
                    env.insert(name.clone(), merged);
                    assigned.insert(name.clone());
                }
                Stmt::Return { expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    let active = if returned == "false" {
                        "true".to_string()
                    } else {
                        self.def_bool(&format!("(not {returned})"))
                    };
                    *ret_val = self.ite_val(&active, &v, ret_val);
                    *returned = "true".to_string();
                    self.ret_param_ok = true;
                }
                Stmt::Repeat { count, body, .. } => {
                    if *count > MAX_SMT_REPEAT_UNROLL {
                        self.set_error(format!(
                            "repeat count {count} exceeds maximum SMT unroll bound ({MAX_SMT_REPEAT_UNROLL})"
                        ));
                        break;
                    }
                    if *count > self.repeat_budget {
                        self.set_error(format!(
                            "cumulative repeat unroll budget exhausted: loop count {count} exceeds remaining {remaining} of {MAX_SMT_TOTAL_UNROLL} total iterations",
                            remaining = self.repeat_budget
                        ));
                        break;
                    }
                    self.repeat_budget -= *count;
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    let saved_record = self.record_branches;
                    let saved_path_ok = self.path_param_ok;
                    self.record_branches = false;
                    let mut loop_assigned = BTreeSet::new();
                    for _ in 0..*count {
                        let mut loop_env = env.clone();
                        let mut iter_assigned = BTreeSet::new();
                        self.exec_stmts(
                            unit,
                            body,
                            &mut loop_env,
                            returned,
                            ret_val,
                            &mut iter_assigned,
                        );
                        for k in &outer_keys {
                            if iter_assigned.contains(k)
                                && let Some(v) = loop_env.get(k)
                            {
                                env.insert(k.clone(), v.clone());
                            }
                        }
                        for k in iter_assigned {
                            if outer_keys.contains(&k) {
                                loop_assigned.insert(k);
                            }
                        }
                        if self.error.is_some() {
                            break;
                        }
                    }
                    self.record_branches = saved_record;
                    self.path_param_ok = saved_path_ok;
                    self.ret_param_ok = matches!(returned.as_str(), "true" | "false");
                    assigned.extend(loop_assigned);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                } => {
                    let c = self.eval_expr(unit, env, cond).as_scalar().to_string();
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    let outer_path = self.path_cond.clone();
                    let outer_record = self.record_branches;
                    let outer_path_ok = self.path_param_ok;
                    let outer_ret_ok = self.ret_param_ok;
                    let cond_param = expr_param_only(cond);
                    let reachable_ok = outer_path_ok && outer_ret_ok && cond_param;
                    let mut then_path = outer_path.clone();
                    let mut else_path = outer_path.clone();
                    if self.collect_branches && outer_record && reachable_ok {
                        let reachable = if outer_path == "true" {
                            if returned == "false" {
                                "true".to_string()
                            } else {
                                self.def_bool(&format!("(not {returned})"))
                            }
                        } else if returned == "false" {
                            outer_path.clone()
                        } else {
                            self.def_bool(&format!("(and {outer_path} (not {returned}))"))
                        };
                        if !then_body.is_empty() {
                            let q = self.branch_cond(&reachable, &c, false);
                            self.branch_checks.push(BranchCheck {
                                line: span.line,
                                kind: "then",
                                sym: q.clone(),
                            });
                            then_path = q;
                        }
                        if !else_body.is_empty() {
                            let q = self.branch_cond(&reachable, &c, true);
                            self.branch_checks.push(BranchCheck {
                                line: span.line,
                                kind: "else",
                                sym: q.clone(),
                            });
                            else_path = q;
                        }
                    }

                    let mut t_env = env.clone();
                    let mut t_ret = returned.clone();
                    let mut t_val = ret_val.clone();
                    let mut t_assigned = BTreeSet::new();
                    self.path_cond = then_path;
                    self.path_param_ok = reachable_ok;
                    self.ret_param_ok = outer_ret_ok;
                    self.exec_stmts(
                        unit,
                        then_body,
                        &mut t_env,
                        &mut t_ret,
                        &mut t_val,
                        &mut t_assigned,
                    );
                    let t_ret_param = self.ret_param_ok;

                    let mut e_env = env.clone();
                    let mut e_ret = returned.clone();
                    let mut e_val = ret_val.clone();
                    let mut e_assigned = BTreeSet::new();
                    self.path_cond = else_path;
                    self.path_param_ok = reachable_ok;
                    self.ret_param_ok = outer_ret_ok;
                    self.exec_stmts(
                        unit,
                        else_body,
                        &mut e_env,
                        &mut e_ret,
                        &mut e_val,
                        &mut e_assigned,
                    );
                    let e_ret_param = self.ret_param_ok;
                    self.path_cond = outer_path;
                    self.path_param_ok = outer_path_ok;
                    self.record_branches = outer_record;

                    for k in &outer_keys {
                        if t_assigned.contains(k) || e_assigned.contains(k) {
                            let tv = &t_env[k];
                            let ev = &e_env[k];
                            let merged = self.ite_val(&c, tv, ev);
                            env.insert(k.clone(), merged);
                        }
                        if t_assigned.contains(k) || e_assigned.contains(k) {
                            assigned.insert(k.clone());
                        }
                    }
                    *ret_val = self.ite_val(&c, &t_val, &e_val);
                    let ret_constant = (t_ret == "true" && e_ret == "true")
                        || (t_ret == "false" && e_ret == "false");
                    *returned = if t_ret == "true" && e_ret == "true" {
                        "true".to_string()
                    } else if t_ret == "false" && e_ret == "false" {
                        "false".to_string()
                    } else {
                        self.def_bool(&format!("(ite {c} {t_ret} {e_ret})"))
                    };
                    self.ret_param_ok = ret_constant || (cond_param && t_ret_param && e_ret_param);
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let sv = self.eval_expr(unit, env, scrutinee);
                    let (enum_unit, enum_name, scrut_sym) = match sv {
                        SmtVal::Enum {
                            unit: eu,
                            name: en,
                            sym,
                        } => (eu, en, sym),
                        _ => panic!("checked match scrutinee is enum in SMT encoder"),
                    };
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    let outer_path_ok = self.path_param_ok;
                    let outer_ret_ok = self.ret_param_ok;
                    let mut arm_results = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let cond = if arm
                            .patterns
                            .iter()
                            .any(|p| matches!(p, MatchPat::Wildcard { .. }))
                        {
                            None
                        } else {
                            let mut eqs = Vec::new();
                            for pat in &arm.patterns {
                                if let Ok(Some((disc, _))) = self
                                    .prog
                                    .resolve_match_pattern(unit, &enum_unit, &enum_name, pat)
                                {
                                    let d = self.i32_const(disc as i32);
                                    eqs.push(self.def_bool(&format!("(= {scrut_sym} {d})")));
                                }
                            }
                            if eqs.len() == 1 {
                                Some(eqs.remove(0))
                            } else {
                                Some(self.def_bool(&format!("(or {})", eqs.join(" "))))
                            }
                        };
                        self.path_param_ok = outer_path_ok;
                        self.ret_param_ok = outer_ret_ok;
                        let mut a_env = env.clone();
                        let mut a_ret = returned.clone();
                        let mut a_val = ret_val.clone();
                        let mut a_assigned = BTreeSet::new();
                        self.exec_stmts(
                            unit,
                            &arm.body,
                            &mut a_env,
                            &mut a_ret,
                            &mut a_val,
                            &mut a_assigned,
                        );
                        arm_results.push((cond, a_env, a_ret, a_val, a_assigned));
                    }
                    // Fold right-to-left: the last arm (wildcard or final exhaustive variant) is the fallback.
                    let (_, mut acc_env, mut acc_ret, mut acc_val, mut acc_assigned) =
                        arm_results.pop().expect("match has at least one arm");
                    for (cond_opt, a_env, a_ret, a_val, a_assigned) in arm_results.into_iter().rev()
                    {
                        let c = cond_opt.expect("non-final match arm has condition");
                        for k in &outer_keys {
                            if a_assigned.contains(k) || acc_assigned.contains(k) {
                                let merged = self.ite_val(&c, &a_env[k], &acc_env[k]);
                                acc_env.insert(k.clone(), merged);
                            }
                        }
                        for k in &outer_keys {
                            if a_assigned.contains(k) {
                                acc_assigned.insert(k.clone());
                            }
                        }
                        acc_val = self.ite_val(&c, &a_val, &acc_val);
                        acc_ret = if a_ret == "true" && acc_ret == "true" {
                            "true".to_string()
                        } else if a_ret == "false" && acc_ret == "false" {
                            "false".to_string()
                        } else {
                            self.def_bool(&format!("(ite {c} {a_ret} {acc_ret})"))
                        };
                    }
                    for k in &outer_keys {
                        if acc_assigned.contains(k) {
                            env.insert(k.clone(), acc_env[k].clone());
                            assigned.insert(k.clone());
                        }
                    }
                    *ret_val = acc_val;
                    *returned = acc_ret;
                    self.path_param_ok = outer_path_ok;
                    self.ret_param_ok = false;
                }
            }
        }
    }
}

/// Injectively encode a leaf path into an SMT-LIB simple symbol. Components
/// are separated by `$` (illegal in Cairn identifiers) and every non-alnum
/// byte is `_xx`-escaped, so a scalar parameter `s__x` can never collide with
/// struct parameter `s`'s flattened field `x`.
fn smt_symbol_for_path(path: &[String]) -> String {
    let mut out = String::from("p_");
    for (i, comp) in path.iter().enumerate() {
        if i > 0 {
            out.push('$');
        }
        for b in comp.bytes() {
            if b.is_ascii_alphanumeric() {
                out.push(b as char);
            } else {
                let _ = write!(out, "_{b:02x}");
            }
        }
    }
    out
}

type ParamLeaf = (String, String, ResolvedType);

fn push_param_leaf(
    leaves: &mut Option<&mut Vec<ParamLeaf>>,
    label: &str,
    sym: &str,
    ty: &ResolvedType,
) {
    if let Some(out) = leaves.as_deref_mut() {
        out.push((label.to_string(), sym.to_string(), ty.clone()));
    }
}

fn count_smt_leaves(prog: &ResolvedProgram, unit: &Unit, ty: &ResolvedType) -> usize {
    match ty {
        ResolvedType::Struct { unit: su, name } => {
            let u = prog.units.iter().find(|u| &u.name == su).unwrap_or(unit);
            prog.struct_fields(u, name)
                .map(|fds| {
                    fds.iter()
                        .map(|fd| {
                            let fty = prog.resolve_type(u, &fd.ty).expect("field ty");
                            count_smt_leaves(prog, u, &fty)
                        })
                        .sum()
                })
                .unwrap_or(1)
        }
        _ => 1,
    }
}

#[allow(clippy::too_many_arguments)]
fn declare_param(
    prog: &ResolvedProgram,
    unit: &Unit,
    label_prefix: &str,
    sym_path: &[String],
    ty: &ResolvedType,
    logic: SmtLogic,
    w: &mut SmtWriter<'_>,
    mut leaves: Option<&mut Vec<ParamLeaf>>,
) -> Result<SmtVal, String> {
    let sym = smt_symbol_for_path(sym_path);
    match ty {
        ResolvedType::Bool => {
            w.line(&format!("(declare-const {sym} Bool)"))?;
            push_param_leaf(&mut leaves, label_prefix, &sym, &ResolvedType::Bool);
            Ok(SmtVal::Bool(sym))
        }
        ResolvedType::I32 => {
            if logic.is_int() {
                w.line(&format!("(declare-const {sym} Int)"))?;
                w.line(&format!("(assert (_in32 {sym}))"))?;
            } else {
                w.line(&format!("(declare-const {sym} (_ BitVec 32))"))?;
            }
            push_param_leaf(&mut leaves, label_prefix, &sym, &ResolvedType::I32);
            Ok(SmtVal::I32(sym))
        }
        ResolvedType::I64 => {
            if logic.is_int() {
                w.line(&format!("(declare-const {sym} Int)"))?;
                w.line(&format!("(assert (_in64 {sym}))"))?;
            } else {
                w.line(&format!("(declare-const {sym} (_ BitVec 64))"))?;
            }
            push_param_leaf(&mut leaves, label_prefix, &sym, &ResolvedType::I64);
            Ok(SmtVal::I64(sym))
        }
        ResolvedType::Enum {
            unit: eunit,
            name: ename,
        } => {
            let u = prog.units.iter().find(|u| &u.name == eunit).unwrap_or(unit);
            let vs = prog.enum_variants(u, ename).expect("enum variants");
            if logic.is_int() {
                w.line(&format!("(declare-const {sym} Int)"))?;
                w.line(&format!(
                    "(assert (and (>= {sym} 0) (< {sym} {})))",
                    vs.len()
                ))?;
            } else {
                w.line(&format!("(declare-const {sym} (_ BitVec 32))"))?;
                w.line(&format!(
                    "(assert (and (bvsge {sym} #x00000000) (bvslt {sym} #x{:08x})))",
                    vs.len() as u32
                ))?;
            }
            push_param_leaf(&mut leaves, label_prefix, &sym, ty);
            Ok(SmtVal::Enum {
                unit: eunit.clone(),
                name: ename.clone(),
                sym,
            })
        }
        ResolvedType::Struct {
            unit: sunit,
            name: sname,
        } => {
            let u = prog.units.iter().find(|u| &u.name == sunit).unwrap_or(unit);
            let fdecls = prog.struct_fields(u, sname).expect("struct fields");
            let mut fields = BTreeMap::new();
            for fd in fdecls {
                let fty = prog.resolve_type(u, &fd.ty).expect("field ty");
                let fp = if label_prefix.is_empty() {
                    fd.name.clone()
                } else {
                    format!("{label_prefix}.{}", fd.name)
                };
                let mut child_path = sym_path.to_vec();
                child_path.push(fd.name.clone());
                let fv = declare_param(
                    prog,
                    u,
                    &fp,
                    &child_path,
                    &fty,
                    logic,
                    w,
                    leaves.as_deref_mut(),
                )?;
                fields.insert(fd.name.clone(), fv);
            }
            Ok(SmtVal::Struct {
                unit: sunit.clone(),
                name: sname.clone(),
                fields,
            })
        }
    }
}

fn smt_header_for_logic(logic: SmtLogic) -> String {
    match logic {
        SmtLogic::Bv => String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n"),
        SmtLogic::Lia => String::from(
            "(set-logic QF_LIA)\n\
             (set-option :produce-models true)\n\
             (define-fun _in32 ((x Int)) Bool (and (>= x (- 2147483648)) (<= x 2147483647)))\n\
             (define-fun _wrap32 ((x Int)) Int (ite (>= x 2147483648) (- x 4294967296) (ite (< x (- 2147483648)) (+ x 4294967296) x)))\n\
             (define-fun _add32 ((a Int) (b Int)) Int (_wrap32 (+ a b)))\n\
             (define-fun _sub32 ((a Int) (b Int)) Int (_wrap32 (- a b)))\n\
             (define-fun _neg32 ((a Int)) Int (ite (= a (- 2147483648)) (- 2147483648) (- a)))\n\
             (define-fun _in64 ((x Int)) Bool (and (>= x (- 9223372036854775808)) (<= x 9223372036854775807)))\n\
             (define-fun _wrap64 ((x Int)) Int (ite (>= x 9223372036854775808) (- x 18446744073709551616) (ite (< x (- 9223372036854775808)) (+ x 18446744073709551616) x)))\n\
             (define-fun _add64 ((a Int) (b Int)) Int (_wrap64 (+ a b)))\n\
             (define-fun _sub64 ((a Int) (b Int)) Int (_wrap64 (- a b)))\n\
             (define-fun _neg64 ((a Int)) Int (ite (= a (- 9223372036854775808)) (- 9223372036854775808) (- a)))\n",
        ),
        SmtLogic::Nia => String::from(
            "(set-logic QF_NIA)\n\
             (set-option :produce-models true)\n\
             (define-fun _in32 ((x Int)) Bool (and (>= x (- 2147483648)) (<= x 2147483647)))\n\
             (define-fun _wrap32 ((x Int)) Int (ite (>= x 2147483648) (- x 4294967296) (ite (< x (- 2147483648)) (+ x 4294967296) x)))\n\
             (define-fun _add32 ((a Int) (b Int)) Int (_wrap32 (+ a b)))\n\
             (define-fun _sub32 ((a Int) (b Int)) Int (_wrap32 (- a b)))\n\
             (define-fun _neg32 ((a Int)) Int (ite (= a (- 2147483648)) (- 2147483648) (- a)))\n\
             (define-fun _mul32 ((a Int) (b Int)) Int (- (mod (+ (* a b) 2147483648) 4294967296) 2147483648))\n\
             (define-fun _sdiv32 ((a Int) (b Int)) Int (ite (= b 0) 0 (ite (and (= a (- 2147483648)) (= b (- 1))) (- 2147483648) (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))))\n\
             (define-fun _srem32 ((a Int) (b Int)) Int (ite (or (= b 0) (and (= a (- 2147483648)) (= b (- 1)))) 0 (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab))))))\n\
             (define-fun _in64 ((x Int)) Bool (and (>= x (- 9223372036854775808)) (<= x 9223372036854775807)))\n\
             (define-fun _wrap64 ((x Int)) Int (ite (>= x 9223372036854775808) (- x 18446744073709551616) (ite (< x (- 9223372036854775808)) (+ x 18446744073709551616) x)))\n\
             (define-fun _add64 ((a Int) (b Int)) Int (_wrap64 (+ a b)))\n\
             (define-fun _sub64 ((a Int) (b Int)) Int (_wrap64 (- a b)))\n\
             (define-fun _neg64 ((a Int)) Int (ite (= a (- 9223372036854775808)) (- 9223372036854775808) (- a)))\n\
             (define-fun _mul64 ((a Int) (b Int)) Int (- (mod (+ (* a b) 9223372036854775808) 18446744073709551616) 9223372036854775808))\n\
             (define-fun _sdiv64 ((a Int) (b Int)) Int (ite (= b 0) 0 (ite (and (= a (- 9223372036854775808)) (= b (- 1))) (- 9223372036854775808) (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))))\n\
             (define-fun _srem64 ((a Int) (b Int)) Int (ite (or (= b 0) (and (= a (- 9223372036854775808)) (= b (- 1)))) 0 (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab))))))\n",
        ),
    }
}

struct SmtScript {
    header: String,
    decls: String,
    groups: Vec<Vec<String>>,
}

impl SmtScript {
    fn query_count(&self) -> usize {
        self.groups.iter().map(Vec::len).sum()
    }
}

struct OpSmtPlan {
    script: SmtScript,
    rules: Vec<(usize, String, String)>,
    branches: Vec<(usize, &'static str)>,
    param_leaves: Vec<ParamLeaf>,
    out_leaves: Vec<TypedLeaf>,
}

fn smt_statuses(raw: &str) -> Vec<String> {
    raw.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect()
}

fn push_query(out: &mut String, solver: &SmtSolver, timeout_ms: u64, q: &str) {
    out.push_str("(push 1)\n");
    if !q.is_empty() {
        out.push_str(q);
        out.push('\n');
    }
    emit_check_sat(out, solver, timeout_ms);
    out.push_str("(pop 1)\n");
}

fn build_plan_script(
    solver: &SmtSolver,
    timeout_ms: u64,
    scripts: &[&SmtScript],
) -> (String, usize) {
    let mut out = String::new();
    let mut queries = 0usize;
    let reset = solver.name == "z3";
    let mut first = true;
    for script in scripts {
        if !reset && !first {
            break;
        }
        if !reset {
            out.push_str(&script.header);
            out.push_str(&script.decls);
            first = false;
        }
        for group in &script.groups {
            if group.is_empty() {
                continue;
            }
            if reset {
                if !first {
                    out.push_str("(reset)\n");
                }
                out.push_str(&script.header);
                out.push_str(&script.decls);
                first = false;
            }
            for q in group {
                push_query(&mut out, solver, timeout_ms, q);
                queries += 1;
            }
        }
    }
    (out, queries)
}

fn encode_op_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    logic: SmtLogic,
    record_branches: bool,
) -> Result<OpSmtPlan, String> {
    let mut header = smt_header_for_logic(logic);
    let mut param_leaves = Vec::new();
    let mut env = BTreeMap::new();
    let mut builder = SmtBuilder::new(prog, logic);
    builder.collect_branches = record_branches;
    let op_label = format!("`{}.{}`", unit.name, op.name);
    let op_err = |e: String| {
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
             SMT ENCODING ERROR: {e} (while verifying {op_label})"
        )
    };
    {
        let mut w = SmtWriter::new(&mut header, &mut builder.caps);
        for p in &op.params {
            let pty = prog.resolve_type(unit, &p.ty).expect("param ty");
            let pval = declare_param(
                prog,
                unit,
                &p.name,
                std::slice::from_ref(&p.name),
                &pty,
                logic,
                &mut w,
                Some(&mut param_leaves),
            )
            .map_err(&op_err)?;
            env.insert(p.name.clone(), pval);
        }
    }
    let out_val = builder.eval_op_body(unit, op, env.clone());
    if let Some(err) = builder.take_error() {
        return Err(op_err(err));
    }
    env.insert("out".to_string(), out_val.clone());

    let out_ty = prog.resolve_type(unit, &op.ret).expect("ret ty");
    let mut rule_checks = Vec::with_capacity(op.rules.len());
    for (idx, r) in op.rules.iter().enumerate() {
        let when_sym = builder
            .eval_expr(unit, &env, &r.when)
            .as_scalar()
            .to_string();
        let assert_sym = builder
            .eval_expr(unit, &env, &r.assert)
            .as_scalar()
            .to_string();
        // Tautology probe: evaluate the assertion with a fresh, unconstrained
        // `out` value so postconditions like `out == out + 0` are detected even
        // though the real output satisfies them.
        let fresh_out = {
            let mut w = SmtWriter::new(&mut builder.decls, &mut builder.caps);
            declare_param(
                prog,
                unit,
                &format!("taut{idx}_out"),
                &[format!("$taut{idx}$out")],
                &out_ty,
                logic,
                &mut w,
                None,
            )
            .map_err(&op_err)?
        };
        let mut fresh_env = env.clone();
        fresh_env.insert("out".to_string(), fresh_out);
        let fresh_when_sym = builder
            .eval_expr(unit, &fresh_env, &r.when)
            .as_scalar()
            .to_string();
        let fresh_assert_sym = builder
            .eval_expr(unit, &fresh_env, &r.assert)
            .as_scalar()
            .to_string();
        rule_checks.push((
            r.span.line,
            when_sym,
            assert_sym,
            fresh_when_sym,
            fresh_assert_sym,
        ));
    }
    if let Some(err) = builder.take_error() {
        return Err(op_err(err));
    }

    let mut out_leaves: Vec<TypedLeaf> = Vec::new();
    collect_typed_val_leaves("out", &out_val, &mut out_leaves);
    let mut groups = Vec::with_capacity(rule_checks.len() + 1);
    let mut rules = Vec::with_capacity(rule_checks.len());
    for (line, when_sym, assert_sym, fresh_when_sym, fresh_assert_sym) in &rule_checks {
        groups.push(vec![
            format!("(assert (and {when_sym} (not {assert_sym})))"),
            format!("(assert {when_sym})"),
            format!("(assert (and {fresh_when_sym} (not {fresh_assert_sym})))"),
        ]);
        rules.push((*line, when_sym.clone(), assert_sym.clone()));
    }
    let branch_group: Vec<String> = builder
        .branch_checks
        .iter()
        .map(|b| format!("(assert {})", b.sym))
        .collect();
    let branches: Vec<(usize, &'static str)> = builder
        .branch_checks
        .iter()
        .map(|b| (b.line, b.kind))
        .collect();
    if !branch_group.is_empty() {
        groups.push(branch_group);
    }
    Ok(OpSmtPlan {
        script: SmtScript {
            header,
            decls: builder.decls,
            groups,
        },
        rules,
        branches,
        param_leaves,
        out_leaves,
    })
}

fn finish_op_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    plan: &OpSmtPlan,
    statuses: &[String],
) -> Result<(), String> {
    let timeout_ms = smt_timeout_ms();
    let header = &plan.script.header;
    let decls = &plan.script.decls;
    let timeout_err = |phase: &str, idx: usize, line: usize, other: &str| {
        format!(
            "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for `{}.{}` rule #{idx} {phase} check (line {line}); override via CAIRN_SMT_TIMEOUT_MS",
            solver.name,
            logic.label(),
            unit.name,
            op.name
        )
    };
    let mut cursor = 0usize;
    for (idx, (line, when_sym, assert_sym)) in plan.rules.iter().enumerate() {
        let sound_st = statuses.get(cursor).map_or("timeout", |s| s.as_str());
        cursor += 1;
        match sound_st {
            "unsat" => {}
            "sat" => {
                // Re-query ONLY the failing rule with `(get-value ...)` for exact witness.
                let mut q = String::with_capacity(header.len() + decls.len() + 256);
                q.push_str(header);
                q.push_str(decls);
                let _ = writeln!(q, "(assert (and {when_sym} (not {assert_sym})))");
                emit_check_sat(&mut q, solver, timeout_ms);
                let mut get_syms: Vec<String> = plan
                    .param_leaves
                    .iter()
                    .map(|(_, s, _)| s.clone())
                    .collect();
                for (_, s, _) in &plan.out_leaves {
                    get_syms.push(s.clone());
                }
                if !get_syms.is_empty() {
                    let _ = writeln!(q, "(get-value ({}))", get_syms.join(" "));
                }
                let witness_out = run_smt_solver(solver, &q, timeout_ms).unwrap_or_default();
                let witness =
                    format_witness(prog, &witness_out, &plan.param_leaves, &plan.out_leaves);
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     COUNTEREXAMPLE: rule #{idx} violated (line {line}, SMT {} / {})\n  \
                     op: {}.{}\n  \
                     domain: smt_{} (full integer domain)\n{witness}",
                    logic.label(),
                    solver.name,
                    unit.name,
                    op.name,
                    logic.label().to_ascii_lowercase()
                ));
            }
            other => return Err(timeout_err("soundness", idx, *line, other)),
        }
        let vacuity_st = statuses.get(cursor).map_or("timeout", |s| s.as_str());
        cursor += 1;
        match vacuity_st {
            "sat" => {}
            "unsat" => {
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     VACUOUS RULE: rule #{idx} precondition is unsatisfiable (line {line}, SMT {} / {})\n  \
                     op: {}.{}\n  \
                     reason: `when` predicate can never hold for any input, so this rule proved nothing",
                    logic.label(),
                    solver.name,
                    unit.name,
                    op.name
                ));
            }
            other => return Err(timeout_err("vacuity", idx, *line, other)),
        }
        let taut_st = statuses.get(cursor).map_or("timeout", |s| s.as_str());
        cursor += 1;
        match taut_st {
            "sat" => {}
            "unsat" => {
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     TAUTOLOGICAL RULE: rule #{idx} assertion is unconditionally true (line {line}, SMT {} / {})\n  \
                     op: {}.{}\n  \
                     reason: `assert` holds for all inputs independent of `out`, so this rule proved nothing\n  \
                     hint: the assertion must constrain the returned `out` (e.g. `out >= 0` or `out == f(x)`), not hold for arbitrary unconstrained `out`",
                    logic.label(),
                    solver.name,
                    unit.name,
                    op.name
                ));
            }
            other => return Err(timeout_err("tautology", idx, *line, other)),
        }
    }
    for (line, kind) in &plan.branches {
        let st = statuses.get(cursor).map_or("timeout", |s| s.as_str());
        cursor += 1;
        if st == "unsat" {
            return Err(format!(
                "VERIFICATION FAILED (no artifact or proof emitted):\n\nDEAD BRANCH: unreachable `{kind}` branch of `if` at line {line} in op `{}.{}` is unsatisfiable (SMT {} / {})\n  reason: path condition (prior returns && branch guard) can never hold for any input",
                unit.name,
                op.name,
                logic.label(),
                solver.name
            ));
        }
    }
    Ok(())
}

fn verify_op_smt_with_logic(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
) -> Result<(), String> {
    let plan = encode_op_smt(prog, unit, op, logic, true)?;
    let timeout_ms = smt_timeout_ms();
    let (text, _) = build_plan_script(solver, timeout_ms, &[&plan.script]);
    if smt_cache_get(solver, &text).is_some_and(|body| body.is_empty()) {
        return Ok(());
    }
    let raw = run_smt_solver_raw(solver, &text, timeout_ms)
        .map_err(|e| format!("{e} (while verifying `{}.{}`)", unit.name, op.name))?;
    let statuses = smt_statuses(&raw);
    finish_op_smt(prog, unit, op, solver, logic, &plan, &statuses)?;
    smt_cache_put(solver, &text, "");
    Ok(())
}

fn solver_command(solver: &SmtSolver, timeout_ms: u64) -> Command {
    let mut cmd = Command::new(&solver.path);
    if solver.name == "bitwuzla" {
        // Bitwuzla's CLI supports `--time-limit <ms>` (alias `-t`) as a
        // process-wide solver time limit (verified in bitwuzla
        // `src/main/options.cpp`); pass it alongside the SMT-LIB2 front end.
        cmd.args(["--smt2", "--produce-models"])
            .arg("--time-limit")
            .arg(timeout_ms.to_string());
    } else {
        // Z3 receives per-query `(set-option :timeout <ms>)` from
        // `emit_check_sat`.
        cmd.arg("-in");
    }
    cmd
}

const MAX_SMT_WALL_TIMEOUT_MS: u64 = 3_600_000;
const WATCHDOG_GRACE_MS: u64 = 2_000;

fn batch_timeout_budgets(script: &str, per_query_timeout_ms: u64) -> (u64, Duration) {
    let queries = script.matches("(check-sat)").count().max(1) as u64;
    let solver_budget_ms = per_query_timeout_ms
        .saturating_mul(queries)
        .min(MAX_SMT_WALL_TIMEOUT_MS);
    let watchdog = Duration::from_millis(solver_budget_ms.saturating_add(WATCHDOG_GRACE_MS));
    (solver_budget_ms, watchdog)
}

fn terminate_child(child: &mut Child) -> std::io::Result<ExitStatus> {
    #[cfg(unix)]
    {
        let pgid = child.id();
        if pgid > 0 {
            let kill_bin = if Path::new("/usr/bin/kill").exists() {
                "/usr/bin/kill"
            } else {
                "/bin/kill"
            };
            let _ = Command::new(kill_bin)
                .args(["-KILL", "--", &format!("-{pgid}")])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }
    let _ = child.kill();
    child.wait()
}

fn spawn_pipe_reader<R: std::io::Read + Send + 'static>(pipe: R) -> Receiver<Vec<u8>> {
    let (tx, rx) = mpsc::sync_channel(1);
    std::thread::spawn(move || {
        let mut pipe = pipe;
        let mut buf = Vec::new();
        let _ = pipe.read_to_end(&mut buf);
        let _ = tx.send(buf);
    });
    rx
}

fn recv_pipe_by_deadline(
    rx: Receiver<Vec<u8>>,
    deadline: Instant,
    child: &mut Child,
    program: &str,
) -> Result<Option<Vec<u8>>, String> {
    let wait_for = deadline.saturating_duration_since(Instant::now());
    match rx.recv_timeout(wait_for) {
        Ok(buf) => Ok(Some(buf)),
        Err(RecvTimeoutError::Timeout) => Ok(None),
        Err(RecvTimeoutError::Disconnected) => {
            let _ = terminate_child(child);
            Err(format!("`{program}` pipe reader panicked"))
        }
    }
}

struct WatchedOutput {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    status: ExitStatus,
    timed_out: bool,
}

/// Run `cmd` in its own Unix process group with a wall-clock deadline while
/// concurrently draining stdin, stdout, and stderr on detached threads.
/// Pipes are drained before reaping the leader so `pgid == child.id()` stays
/// reserved until any timeout-triggered group kill completes.
fn run_command_with_watchdog(
    mut cmd: Command,
    stdin_data: Option<&[u8]>,
    timeout: Duration,
) -> Result<WatchedOutput, String> {
    let program = cmd.get_program().to_string_lossy().into_owned();
    cmd.stdin(if stdin_data.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let deadline = Instant::now()
        .checked_add(timeout)
        .unwrap_or_else(|| Instant::now() + Duration::from_millis(MAX_SMT_WALL_TIMEOUT_MS));
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to launch `{program}`: {e}"))?;

    let stdin_rx = match stdin_data {
        Some(data) => {
            let Some(mut stdin) = child.stdin.take() else {
                let _ = terminate_child(&mut child);
                return Err(format!("stdin pipe unavailable for `{program}`"));
            };
            let data = data.to_vec();
            let (tx, rx) = mpsc::sync_channel(1);
            std::thread::spawn(move || {
                let res = stdin.write_all(&data);
                drop(stdin);
                let _ = tx.send(res);
            });
            Some(rx)
        }
        None => None,
    };

    let Some(stdout) = child.stdout.take() else {
        let _ = terminate_child(&mut child);
        return Err(format!("stdout pipe unavailable for `{program}`"));
    };
    let stdout_rx = spawn_pipe_reader(stdout);

    let Some(stderr) = child.stderr.take() else {
        let _ = terminate_child(&mut child);
        return Err(format!("stderr pipe unavailable for `{program}`"));
    };
    let stderr_rx = spawn_pipe_reader(stderr);

    let timeout_output = |child: &mut Child| -> Result<WatchedOutput, String> {
        let status = terminate_child(child)
            .map_err(|e| format!("`{program}` wait failed after kill: {e}"))?;
        Ok(WatchedOutput {
            stdout: Vec::new(),
            stderr: Vec::new(),
            status,
            timed_out: true,
        })
    };

    let Some(stdout) = recv_pipe_by_deadline(stdout_rx, deadline, &mut child, &program)? else {
        return timeout_output(&mut child);
    };
    let Some(stderr) = recv_pipe_by_deadline(stderr_rx, deadline, &mut child, &program)? else {
        return timeout_output(&mut child);
    };
    // Keep the leader unreaped until stdin also reaches a terminal state so a
    // descendant holding stdin open cannot outlive the watchdog or risk PGID reuse.
    let stdin_err = if let Some(rx) = stdin_rx {
        let wait_for = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(wait_for) {
            Ok(Ok(())) => None,
            Ok(Err(e)) => Some(e),
            Err(RecvTimeoutError::Timeout) => return timeout_output(&mut child),
            Err(RecvTimeoutError::Disconnected) => {
                let _ = terminate_child(&mut child);
                return Err(format!("`{program}` stdin writer panicked"));
            }
        }
    } else {
        None
    };

    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {
                let now = Instant::now();
                if now >= deadline {
                    return timeout_output(&mut child);
                }
                std::thread::sleep((deadline - now).min(Duration::from_millis(5)));
            }
            Err(e) => {
                let _ = terminate_child(&mut child);
                return Err(format!("`{program}` wait failed: {e}"));
            }
        }
    };

    if let Some(e) = stdin_err
        && e.kind() != std::io::ErrorKind::BrokenPipe
    {
        return Err(format!("failed writing query to `{program}`: {e}"));
    }

    Ok(WatchedOutput {
        stdout,
        stderr,
        status,
        timed_out: false,
    })
}

fn run_smt_solver_raw(solver: &SmtSolver, script: &str, timeout_ms: u64) -> Result<String, String> {
    let (solver_budget_ms, watchdog) = batch_timeout_budgets(script, timeout_ms);
    let out = run_command_with_watchdog(
        solver_command(solver, solver_budget_ms),
        Some(script.as_bytes()),
        watchdog,
    )
    .map_err(|e| format!("SMT solver `{}`: {e}", solver.name))?;
    if out.timed_out {
        return Err(format!(
            "SMT solver `{}` exceeded wall-clock timeout of {}ms and was killed; override via CAIRN_SMT_TIMEOUT_MS",
            solver.name,
            watchdog.as_millis()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "SMT solver `{}` failed (status {:?}): {}{}",
            solver.name,
            out.status.code(),
            stderr,
            if stderr.trim().is_empty() && !stdout.trim().is_empty() {
                format!(" stdout={}", stdout.trim())
            } else {
                String::new()
            }
        ));
    }
    if !stderr.trim().is_empty() && stdout.trim().is_empty() {
        return Err(format!(
            "SMT solver `{}` failed (status {:?}): {stderr}",
            solver.name,
            out.status.code()
        ));
    }
    Ok(stdout)
}

fn run_smt_solver(solver: &SmtSolver, script: &str, timeout_ms: u64) -> Result<String, String> {
    let stdout = run_smt_solver_raw(solver, script, timeout_ms)?;
    let first = stdout.lines().next().unwrap_or("").trim();
    if first == "unsat" || first == "sat" {
        return Ok(stdout);
    }
    Err(format!("SMT solver `{}` failed: {stdout}", solver.name))
}

fn format_witness(
    prog: &ResolvedProgram,
    stdout: &str,
    params: &[ParamLeaf],
    outs: &[TypedLeaf],
) -> String {
    let vals = parse_smt_values(stdout);
    let mut s = String::new();
    for (label, sym, ty) in params {
        let v = vals.get(sym).map_or("?", String::as_str);
        let enum_info = match ty {
            ResolvedType::Enum { unit, name } => Some((unit.clone(), name.clone())),
            _ => None,
        };
        let pretty = format_typed_atom(prog, v, &enum_info);
        let _ = writeln!(s, "  param {label} = {pretty}");
    }
    for (label, sym, enum_info) in outs {
        let v = vals.get(sym).map_or("?", String::as_str);
        let pretty = format_typed_atom(prog, v, enum_info);
        let _ = writeln!(s, "  {label} = {pretty}");
    }
    s
}

fn decode_smt_atom(raw: &str) -> String {
    let clean = raw.trim_matches(|c| c == '(' || c == ')');
    if let Some(hex) = clean.strip_prefix("#x") {
        if hex.len() == 16
            && let Ok(u) = u64::from_str_radix(hex, 16)
        {
            return (u as i64).to_string();
        }
        if let Ok(u) = u32::from_str_radix(hex, 16) {
            return (u as i32).to_string();
        }
    }
    if let Some(bin) = clean.strip_prefix("#b") {
        if bin.len() == 64
            && let Ok(u) = u64::from_str_radix(bin, 2)
        {
            return (u as i64).to_string();
        }
        if let Ok(u) = u32::from_str_radix(bin, 2) {
            return (u as i32).to_string();
        }
    }
    clean.to_string()
}

fn parse_smt_values(stdout: &str) -> BTreeMap<String, String> {
    let mut vals: BTreeMap<String, String> = BTreeMap::new();
    for line in stdout.lines().skip(1) {
        let mut s = line.trim();
        while s.starts_with("((") {
            s = &s[1..];
        }
        if let Some(inner) = s.strip_prefix('(') {
            let inner = inner.trim_end_matches(')');
            if let Some((k, rest)) = inner.split_once(char::is_whitespace) {
                let raw_val = rest.trim();
                let decoded = if let Some(neg) = raw_val.strip_prefix("(- ") {
                    format!("-{}", neg.trim().trim_end_matches(')'))
                } else {
                    decode_smt_atom(raw_val)
                };
                vals.insert(k.to_string(), decoded);
            }
        }
    }
    vals
}

fn resolve_protocol_op<'a>(
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op_name: &str,
) -> Result<(&'a Unit, &'a OpDecl), String> {
    let q = prog
        .resolve_callee(unit, op_name)
        .ok_or_else(|| format!("protocol op `{op_name}` not found"))?;
    let op = prog
        .find_op(&q)
        .ok_or_else(|| format!("protocol op `{op_name}` missing"))?;
    let (owner_name, _) = &prog.op_index[&q];
    let owner = prog
        .units
        .iter()
        .find(|u| &u.name == owner_name)
        .ok_or_else(|| format!("unit `{owner_name}` missing"))?;
    if !op_is_smt_eligible(prog, owner, op) {
        return Err(format!(
            "protocol op `{}.{}` is not pure native SMT-eligible",
            owner.name, op.name
        ));
    }
    Ok((owner, op))
}

type TypedLeaf = (String, String, Option<(String, String)>);

fn collect_typed_val_leaves(prefix: &str, val: &SmtVal, out: &mut Vec<TypedLeaf>) {
    match val {
        SmtVal::Bool(s) | SmtVal::I32(s) | SmtVal::I64(s) => {
            out.push((prefix.to_string(), s.clone(), None));
        }
        SmtVal::Enum { unit, name, sym } => {
            out.push((
                prefix.to_string(),
                sym.clone(),
                Some((unit.clone(), name.clone())),
            ));
        }
        SmtVal::Struct { fields, .. } => {
            for (k, v) in fields {
                let next = if prefix.is_empty() {
                    k.clone()
                } else {
                    format!("{prefix}.{k}")
                };
                collect_typed_val_leaves(&next, v, out);
            }
        }
    }
}

fn format_typed_atom(
    prog: &ResolvedProgram,
    raw: &str,
    enum_info: &Option<(String, String)>,
) -> String {
    if let Some((eunit, ename)) = enum_info
        && let Ok(idx) = raw.parse::<usize>()
        && let Some(u) = prog.units.iter().find(|u| &u.name == eunit)
        && let Some(vs) = prog.enum_variants(u, ename)
        && let Some(vname) = vs.get(idx)
    {
        return format!("{ename}.{vname}");
    }
    raw.to_string()
}

fn declare_action_sym(
    name: &str,
    n_steps: usize,
    logic: SmtLogic,
    w: &mut SmtWriter<'_>,
) -> Result<String, String> {
    if logic.is_int() {
        w.line(&format!("(declare-const {name} Int)"))?;
        w.line(&format!(
            "(assert (and (>= {name} 0) (< {name} {n_steps})))"
        ))?;
    } else {
        w.line(&format!("(declare-const {name} (_ BitVec 32))"))?;
        w.line(&format!(
            "(assert (and (bvsge {name} #x00000000) (bvslt {name} #x{:08x})))",
            n_steps as u32
        ))?;
    }
    Ok(name.to_string())
}

fn conjoin_syms(syms: &[String]) -> String {
    if syms.len() == 1 {
        syms[0].clone()
    } else if syms.is_empty() {
        "true".to_string()
    } else {
        format!("(and {})", syms.join(" "))
    }
}

struct ProtoSmtPlan {
    script: SmtScript,
    checks: Vec<(usize, usize, String)>,
    pre_syms: Vec<String>,
    post_syms: Vec<String>,
    init_leaves: Vec<ParamLeaf>,
    states: Vec<SmtVal>,
    act_syms: Vec<String>,
    step_arg_leaves: Vec<Vec<Vec<(String, String, ResolvedType)>>>,
}

type ProtoOpRef<'a> = (&'a Unit, &'a OpDecl);

fn resolve_protocol_parts<'a>(
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    proto: &ProtocolDecl,
) -> Result<(ProtoOpRef<'a>, Vec<ProtoOpRef<'a>>), String> {
    let init = resolve_protocol_op(prog, unit, &proto.init_op)?;
    let mut steps = Vec::with_capacity(proto.step_ops.len());
    for sname in &proto.step_ops {
        steps.push(resolve_protocol_op(prog, unit, sname)?);
    }
    Ok((init, steps))
}

fn encode_proto_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    logic: SmtLogic,
) -> Result<ProtoSmtPlan, String> {
    let ((init_unit, init_op), steps) = resolve_protocol_parts(prog, unit, proto)?;
    let proto_label = format!("protocol `{}.{}`", unit.name, proto.name);
    let proto_err = |e: String| {
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
             SMT ENCODING ERROR: {e} (while verifying {proto_label})"
        )
    };
    let state_ty = prog.resolve_type(unit, &proto.state_ty).expect("state ty");
    let init_leaf_count: u128 = init_op
        .params
        .iter()
        .map(|p| {
            let pty = prog.resolve_type(init_unit, &p.ty).expect("init param ty");
            count_smt_leaves(prog, init_unit, &pty) as u128
        })
        .sum::<u128>()
        + count_smt_leaves(prog, unit, &state_ty) as u128;
    let step_leaves: u128 = steps
        .iter()
        .map(|(su, so)| {
            so.params
                .iter()
                .map(|p| {
                    let pty = prog.resolve_type(su, &p.ty).expect("step param ty");
                    count_smt_leaves(prog, su, &pty) as u128
                })
                .sum::<u128>()
        })
        .sum();
    let bound = proto.bound as u128;
    let n_steps = steps.len() as u128;
    let projected = init_leaf_count
        .saturating_add(
            bound
                .saturating_mul(n_steps)
                .saturating_mul(step_leaves.max(1)),
        )
        .saturating_add(bound.saturating_mul(n_steps))
        .saturating_add(step_leaves)
        .saturating_add(count_smt_leaves(prog, unit, &state_ty) as u128);
    if projected > MAX_SMT_FRESH_VARS as u128
        || projected.saturating_mul(32) > MAX_SMT_DECLS_BYTES as u128
    {
        return Err(proto_err(format!(
            "protocol unroll needs ~{projected} declarations (hard cap {MAX_SMT_FRESH_VARS} fresh vars / {MAX_SMT_DECLS_BYTES} decl bytes)"
        )));
    }
    let mut header = smt_header_for_logic(logic);
    let mut builder = SmtBuilder::new(prog, logic);

    // Step 0: s_0 = init(init_params...)
    let mut init_leaves = Vec::new();
    let mut init_env = BTreeMap::new();
    for p in &init_op.params {
        let pty = prog.resolve_type(init_unit, &p.ty).expect("init param ty");
        let pv = {
            let mut w = SmtWriter::new(&mut header, &mut builder.caps);
            declare_param(
                prog,
                init_unit,
                &format!("init_{}", p.name),
                &["$init".to_string(), p.name.clone()],
                &pty,
                logic,
                &mut w,
                Some(&mut init_leaves),
            )
            .map_err(&proto_err)?
        };
        init_env.insert(p.name.clone(), pv);
    }
    let mut states: Vec<SmtVal> = Vec::with_capacity(proto.bound as usize + 1);
    states.push(builder.eval_op_body(init_unit, init_op, init_env));
    if let Some(err) = builder.take_error() {
        return Err(proto_err(err));
    }

    // Unroll transitions t = 0..bound
    let mut act_syms: Vec<String> = Vec::with_capacity(proto.bound as usize);
    let mut step_arg_leaves: Vec<Vec<Vec<(String, String, ResolvedType)>>> =
        Vec::with_capacity(proto.bound as usize);

    for t in 0..proto.bound as usize {
        let act_sym = {
            let mut w = SmtWriter::new(&mut header, &mut builder.caps);
            declare_action_sym(&format!("_act_{t}"), steps.len(), logic, &mut w)
                .map_err(&proto_err)?
        };
        let mut cands: Vec<SmtVal> = Vec::with_capacity(steps.len());
        let mut per_step_leaves = Vec::with_capacity(steps.len());

        for (si, (su, so)) in steps.iter().enumerate() {
            let mut senv = BTreeMap::new();
            senv.insert(so.params[0].name.clone(), states[t].clone());
            let mut sleaves = Vec::new();
            for p in so.params.iter().skip(1) {
                let pty = prog.resolve_type(su, &p.ty).expect("step param ty");
                let pv = {
                    let mut w = SmtWriter::new(&mut header, &mut builder.caps);
                    declare_param(
                        prog,
                        su,
                        &format!("t{t}_s{si}_{}", p.name),
                        &[format!("$step$t{t}$s{si}"), p.name.clone()],
                        &pty,
                        logic,
                        &mut w,
                        Some(&mut sleaves),
                    )
                    .map_err(&proto_err)?
                };
                senv.insert(p.name.clone(), pv);
            }
            cands.push(builder.eval_op_body(su, so, senv));
            per_step_leaves.push(sleaves);
        }

        let mut next_s = cands[steps.len() - 1].clone();
        for si in (0..steps.len() - 1).rev() {
            let cond = builder.def_bool(&format!("(= {act_sym} {})", builder.i32_const(si as i32)));
            next_s = builder.ite_val(&cond, &cands[si], &next_s);
        }
        states.push(next_s);
        act_syms.push(act_sym);
        step_arg_leaves.push(per_step_leaves);
        if let Some(err) = builder.take_error() {
            return Err(proto_err(err));
        }
    }

    // Evaluate all invariants at every depth t = 0..=bound.
    let mut checks: Vec<(usize, usize, String)> =
        Vec::with_capacity((proto.bound as usize + 1) * proto.invariants.len());
    for (t, st) in states.iter().enumerate() {
        let mut env = BTreeMap::new();
        env.insert("state".to_string(), st.clone());
        for (ii, inv) in proto.invariants.iter().enumerate() {
            let ok_sym = builder
                .eval_expr(unit, &env, &inv.expr)
                .as_scalar()
                .to_string();
            checks.push((t, ii, ok_sym));
        }
    }

    // Optional 1-step induction check on an arbitrary state `s_ind`.
    let mut ind_leaves = Vec::new();
    let s_ind = {
        let mut w = SmtWriter::new(&mut header, &mut builder.caps);
        declare_param(
            prog,
            unit,
            "ind_state",
            &["$ind$state".to_string()],
            &state_ty,
            logic,
            &mut w,
            Some(&mut ind_leaves),
        )
        .map_err(&proto_err)?
    };
    let act_ind = {
        let mut w = SmtWriter::new(&mut header, &mut builder.caps);
        declare_action_sym("_act_ind", steps.len(), logic, &mut w).map_err(&proto_err)?
    };
    let mut ind_cands = Vec::with_capacity(steps.len());
    for (si, (su, so)) in steps.iter().enumerate() {
        let mut senv = BTreeMap::new();
        senv.insert(so.params[0].name.clone(), s_ind.clone());
        for p in so.params.iter().skip(1) {
            let pty = prog.resolve_type(su, &p.ty).expect("step param ty");
            let pv = {
                let mut w = SmtWriter::new(&mut header, &mut builder.caps);
                declare_param(
                    prog,
                    su,
                    &format!("ind_s{si}_{}", p.name),
                    &[format!("$ind$s{si}"), p.name.clone()],
                    &pty,
                    logic,
                    &mut w,
                    Some(&mut ind_leaves),
                )
                .map_err(&proto_err)?
            };
            senv.insert(p.name.clone(), pv);
        }
        ind_cands.push(builder.eval_op_body(su, so, senv));
    }
    let mut s_ind_next = ind_cands[steps.len() - 1].clone();
    for si in (0..steps.len() - 1).rev() {
        let cond = builder.def_bool(&format!("(= {act_ind} {})", builder.i32_const(si as i32)));
        s_ind_next = builder.ite_val(&cond, &ind_cands[si], &s_ind_next);
    }
    if let Some(err) = builder.take_error() {
        return Err(proto_err(err));
    }
    let mut ind_pre_env = BTreeMap::new();
    ind_pre_env.insert("state".to_string(), s_ind);
    let mut ind_post_env = BTreeMap::new();
    ind_post_env.insert("state".to_string(), s_ind_next);
    let mut pre_syms = Vec::with_capacity(proto.invariants.len());
    let mut post_syms = Vec::with_capacity(proto.invariants.len());
    for inv in &proto.invariants {
        pre_syms.push(
            builder
                .eval_expr(unit, &ind_pre_env, &inv.expr)
                .as_scalar()
                .to_string(),
        );
        post_syms.push(
            builder
                .eval_expr(unit, &ind_post_env, &inv.expr)
                .as_scalar()
                .to_string(),
        );
    }

    let mut groups = Vec::new();
    let inv_count = proto.invariants.len();
    for t in 0..=proto.bound as usize {
        let start = t * inv_count;
        if inv_count == 0 || start + inv_count > checks.len() {
            continue;
        }
        let group = checks[start..start + inv_count]
            .iter()
            .map(|(_, _, ok_sym)| format!("(assert (not {ok_sym}))"))
            .collect();
        groups.push(group);
    }
    let pre_all = conjoin_syms(&pre_syms);
    let post_all = conjoin_syms(&post_syms);
    let mut final_group = Vec::with_capacity(pre_syms.len() + 2);
    final_group.push(format!("(assert (and {pre_all} (not {post_all})))"));
    for pre_sym in &pre_syms {
        final_group.push(format!("(assert (not {pre_sym}))"));
    }
    final_group.push(String::new());
    groups.push(final_group);
    Ok(ProtoSmtPlan {
        script: SmtScript {
            header,
            decls: builder.decls,
            groups,
        },
        checks,
        pre_syms,
        post_syms,
        init_leaves,
        states,
        act_syms,
        step_arg_leaves,
    })
}

fn finish_proto_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    plan: &ProtoSmtPlan,
    statuses: &[String],
) -> Result<ProtocolProofRecord, String> {
    let timeout_ms = smt_timeout_ms();
    let header = &plan.script.header;
    let decls = &plan.script.decls;
    for (idx, (t, ii, ok_sym)) in plan.checks.iter().enumerate() {
        let st = statuses.get(idx).map_or("timeout", |s| s.as_str());
        match st {
            "unsat" => {}
            "sat" => {
                // Re-query minimal-depth violation for concrete step-by-step trace.
                let mut q = String::with_capacity(header.len() + decls.len() + 512);
                q.push_str(header);
                q.push_str(decls);
                let _ = writeln!(q, "(assert (not {ok_sym}))");
                emit_check_sat(&mut q, solver, timeout_ms);
                let mut get_syms: Vec<String> = Vec::new();
                for (_, s, _) in &plan.init_leaves {
                    get_syms.push(s.clone());
                }
                let mut state_leaves = Vec::with_capacity(*t + 1);
                for st_val in &plan.states[..=*t] {
                    let mut leaves = Vec::new();
                    collect_typed_val_leaves("state", st_val, &mut leaves);
                    for (_, s, _) in &leaves {
                        get_syms.push(s.clone());
                    }
                    state_leaves.push(leaves);
                }
                for act in &plan.act_syms[..*t] {
                    get_syms.push(act.clone());
                }
                for per_step in &plan.step_arg_leaves[..*t] {
                    for sleaves in per_step {
                        for (_, s, _) in sleaves {
                            get_syms.push(s.clone());
                        }
                    }
                }
                if !get_syms.is_empty() {
                    let _ = writeln!(q, "(get-value ({}))", get_syms.join(" "));
                }
                let witness_out = run_smt_solver(solver, &q, timeout_ms).unwrap_or_default();
                let vals = parse_smt_values(&witness_out);

                let mut trace = String::new();
                for (step_k, step_leaves) in state_leaves.iter().enumerate() {
                    let header_label = if step_k == 0 {
                        format!("step 0 [{}]", proto.init_op)
                    } else {
                        let act_idx = vals
                            .get(&plan.act_syms[step_k - 1])
                            .and_then(|v| v.parse::<usize>().ok())
                            .unwrap_or(0);
                        let sname = proto.step_ops.get(act_idx).map_or("?", String::as_str);
                        let mut arg_parts = Vec::new();
                        if let Some(sleaves) = plan.step_arg_leaves[step_k - 1].get(act_idx) {
                            let prefix = format!("t{}_s{act_idx}_", step_k - 1);
                            for (lbl, sym, ty) in sleaves {
                                let short = lbl.strip_prefix(&prefix).unwrap_or(lbl);
                                let raw_v = vals.get(sym).map_or("?", String::as_str);
                                let enum_info = match ty {
                                    ResolvedType::Enum { unit: eu, name: en } => {
                                        Some((eu.clone(), en.clone()))
                                    }
                                    _ => None,
                                };
                                let pretty = format_typed_atom(prog, raw_v, &enum_info);
                                arg_parts.push(format!("{short}={pretty}"));
                            }
                        }
                        if arg_parts.is_empty() {
                            format!("step {step_k} [{sname}]")
                        } else {
                            format!("step {step_k} [{sname}({})]", arg_parts.join(", "))
                        }
                    };
                    let mut fields_str = Vec::new();
                    for (lbl, sym, einfo) in step_leaves {
                        let raw_v = vals.get(sym).map_or("?", String::as_str);
                        let pretty = format_typed_atom(prog, raw_v, einfo);
                        fields_str.push(format!("{lbl}={pretty}"));
                    }
                    let _ = writeln!(trace, "  {header_label}: {}", fields_str.join(", "));
                }

                let inv = &proto.invariants[*ii];
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     PROTOCOL COUNTEREXAMPLE: {}.{}.{} violated at step {t} (line {}, bound={}, SMT {} / {})\n{trace}",
                    unit.name,
                    proto.name,
                    inv.name,
                    inv.span.line,
                    proto.bound,
                    logic.label(),
                    solver.name
                ));
            }
            other => {
                let inv = &proto.invariants[*ii];
                return Err(format!(
                    "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` invariant `{}` at BMC step {t}/{} (line {}); override via CAIRN_SMT_TIMEOUT_MS",
                    solver.name,
                    logic.label(),
                    unit.name,
                    proto.name,
                    inv.name,
                    proto.bound,
                    inv.span.line
                ));
            }
        }
    }

    let probe_base = plan.checks.len() + 1;
    for ii in 0..plan.pre_syms.len() {
        let st = statuses
            .get(probe_base + ii)
            .map_or("timeout", |s| s.as_str());
        match st {
            "sat" => {}
            "unsat" => {
                let inv = &proto.invariants[ii];
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     TAUTOLOGICAL INVARIANT: protocol `{}.{}` invariant `{}` is tautological (holds for all states independent of reachability; line {}, SMT {} / {})\n  \
                     reason: the invariant predicate is unconditionally true for every `state`, so it proves nothing",
                    unit.name,
                    proto.name,
                    inv.name,
                    inv.span.line,
                    logic.label(),
                    solver.name
                ));
            }
            other => {
                let inv = &proto.invariants[ii];
                return Err(format!(
                    "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` invariant `{}` tautology probe (line {}); override via CAIRN_SMT_TIMEOUT_MS",
                    solver.name,
                    logic.label(),
                    unit.name,
                    proto.name,
                    inv.name,
                    inv.span.line
                ));
            }
        }
    }

    let base_idx = plan.checks.len() + 1 + plan.pre_syms.len();
    let base_st = statuses.get(base_idx).map_or("timeout", |s| s.as_str());
    match base_st {
        "sat" => {}
        "unsat" => {
            return Err(format!(
                "VERIFICATION FAILED (no artifact or proof emitted):\n\nVACUOUS PROTOCOL: protocol `{}.{}` initial state and guard constraints are unsatisfiable (SMT {} / {})\n  reason: no initial state exists for the declared parameter domains and transition guards, so the bounded model check would pass trivially",
                unit.name,
                proto.name,
                logic.label(),
                solver.name
            ));
        }
        other => {
            return Err(format!(
                "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` initial-state satisfiability probe; override via CAIRN_SMT_TIMEOUT_MS",
                solver.name,
                logic.label(),
                unit.name,
                proto.name
            ));
        }
    }

    let inductive = statuses.get(plan.checks.len()).map_or("", |s| s.as_str()) == "unsat";
    // Joint induction proves every conjunct. Only split the postcondition
    // when the joint query did not close, retaining the full precondition.
    let mut invariants: Vec<_> = proto
        .invariants
        .iter()
        .map(|inv| ProtocolInvariantProof {
            name: inv.name.clone(),
            bmc: "unsat".into(),
            inductive: if inductive { "unsat" } else { "unknown" }.into(),
        })
        .collect();
    if !inductive {
        let pre_all = conjoin_syms(&plan.pre_syms);
        let mut split = String::with_capacity(header.len() + decls.len() + 160);
        split.push_str(header);
        split.push_str(decls);
        for post in &plan.post_syms {
            let _ = writeln!(split, "(push 1)");
            let _ = writeln!(split, "(assert (and {pre_all} (not {post})))");
            emit_check_sat(&mut split, solver, timeout_ms);
            let _ = writeln!(split, "(pop 1)");
        }
        let answers = run_smt_solver_raw(solver, &split, timeout_ms)?;
        for (inv, status) in invariants
            .iter_mut()
            .zip(answers.lines().map(str::trim).filter(|s| !s.is_empty()))
        {
            if matches!(status, "sat" | "unsat") {
                inv.inductive = status.into();
            }
        }
    }
    Ok(ProtocolProofRecord {
        unit: unit.name.clone(),
        name: proto.name.clone(),
        bound: proto.bound,
        solver: solver.name.into(),
        logic: logic.label().into(),
        inductive,
        invariants,
    })
}

fn verify_protocol_smt_with_logic(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
) -> Result<ProtocolProofRecord, String> {
    let plan = encode_proto_smt(prog, unit, proto, logic)?;
    let timeout_ms = smt_timeout_ms();
    let (text, _) = build_plan_script(solver, timeout_ms, &[&plan.script]);
    if let Some(body) = smt_cache_get(solver, &text)
        && let Some(rec) = parse_proto_record_cache(&body, unit, proto, solver, logic)
    {
        return Ok(rec);
    }
    let raw = run_smt_solver_raw(solver, &text, timeout_ms).map_err(|e| {
        format!(
            "{e} (while verifying protocol `{}.{}`)",
            unit.name, proto.name
        )
    })?;
    let statuses = smt_statuses(&raw);
    let rec = finish_proto_smt(prog, unit, proto, solver, logic, &plan, &statuses)?;
    smt_cache_put(solver, &text, &proto_record_cache(&rec));
    Ok(rec)
}

/// Check whether all conditional `rule when` preconditions of `op` cover the
/// full input domain (`>= 2` rules). Returns an uncovered counterexample
/// witness string when the disjunction of preconditions is not total.
pub fn check_op_rule_totality(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
) -> Result<Option<String>, String> {
    if op.rules.len() < 2 || !op_is_smt_eligible(prog, unit, op) {
        return Ok(None);
    }
    let mut memo = BTreeMap::new();
    let logic = op_preferred_logic(prog, unit, op, solver, &mut memo);
    match run_op_totality_once(prog, unit, op, solver, logic) {
        Err(e) if logic == SmtLogic::Nia && !is_fatal_op_err(&e) => {
            run_op_totality_once(prog, unit, op, solver, SmtLogic::Bv)
        }
        other => other,
    }
}

fn run_op_totality_once(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
) -> Result<Option<String>, String> {
    let plan = encode_op_smt(prog, unit, op, logic, false)?;
    let whens: Vec<&str> = plan.rules.iter().map(|(_, w, _)| w.as_str()).collect();
    let uncovered = format!("(not (or {}))", whens.join(" "));
    let timeout_ms = smt_timeout_ms();
    let mut q = String::with_capacity(plan.script.header.len() + plan.script.decls.len() + 256);
    q.push_str(&plan.script.header);
    q.push_str(&plan.script.decls);
    let _ = writeln!(q, "(assert {uncovered})");
    emit_check_sat(&mut q, solver, timeout_ms);
    let raw = run_smt_solver_raw(solver, &q, timeout_ms).map_err(|e| {
        format!(
            "{e} (while checking rule totality of `{}.{}`)",
            unit.name, op.name
        )
    })?;
    let first = smt_statuses(&raw).into_iter().next();
    match first.as_deref() {
        Some("unsat") => Ok(None),
        Some("sat") => {
            let syms: Vec<&str> = plan
                .param_leaves
                .iter()
                .map(|(_, s, _)| s.as_str())
                .collect();
            if syms.is_empty() {
                return Ok(Some(String::new()));
            }
            let _ = writeln!(q, "(get-value ({}))", syms.join(" "));
            let witness_out = run_smt_solver(solver, &q, timeout_ms).unwrap_or_default();
            Ok(Some(format_witness(
                prog,
                &witness_out,
                &plan.param_leaves,
                &[],
            )))
        }
        other => Err(format!(
            "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{}` for rule totality check of `{}.{}`; override via CAIRN_SMT_TIMEOUT_MS",
            solver.name,
            logic.label(),
            other.unwrap_or("no status"),
            unit.name,
            op.name
        )),
    }
}

#[cfg(test)]
mod watchdog_tests {
    use super::*;

    #[test]
    fn watchdog_times_out_promptly_and_kills_child() {
        let mut cmd = Command::new("sleep");
        cmd.arg("5");
        let start = Instant::now();
        let out = run_command_with_watchdog(cmd, None, Duration::from_millis(100))
            .expect("watchdog should return a status after timeout");
        let elapsed = start.elapsed();
        assert!(out.timed_out, "expected watchdog to flag timeout");
        assert!(
            elapsed < Duration::from_secs(1),
            "watchdog timeout took too long: {elapsed:?}"
        );
    }

    #[test]
    fn watchdog_drains_large_stdin_and_stdout_without_pipe_deadlock() {
        // 200 KiB exceeds the typical 64 KiB pipe buffer in both directions.
        let data = vec![b'x'; 200_000];
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "cat"]);
        let out = run_command_with_watchdog(cmd, Some(&data), Duration::from_secs(5))
            .expect("watchdog should complete");
        assert!(!out.timed_out, "cat must finish before deadline");
        assert_eq!(out.stdout, data);
    }

    #[test]
    fn bitwuzla_command_includes_verified_time_limit() {
        let solver = SmtSolver {
            name: "bitwuzla",
            path: PathBuf::from("bitwuzla"),
        };
        let args: Vec<String> = solver_command(&solver, 1234)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            args,
            vec!["--smt2", "--produce-models", "--time-limit", "1234"]
        );
        let z3 = SmtSolver {
            name: "z3",
            path: PathBuf::from("z3"),
        };
        let args: Vec<String> = solver_command(&z3, 1234)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(args, vec!["-in"]);
    }

    fn process_alive(pid: u32) -> bool {
        let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
            return false;
        };
        let Some(pos) = stat.rfind(')') else {
            return false;
        };
        !matches!(
            stat.as_bytes().get(pos + 2).copied(),
            Some(b'Z') | Some(b'X')
        )
    }

    #[test]
    fn batch_timeout_budgets_scale_add_grace_and_clamp() {
        let (solver_ms, watchdog) =
            batch_timeout_budgets("(check-sat)\n(check-sat)\n(check-sat)", 15_000);
        assert_eq!(solver_ms, 45_000);
        assert_eq!(watchdog, Duration::from_millis(45_000 + WATCHDOG_GRACE_MS));

        let (solver_ms, watchdog) = batch_timeout_budgets("(check-sat)\n(check-sat)", u64::MAX);
        assert_eq!(solver_ms, MAX_SMT_WALL_TIMEOUT_MS);
        assert_eq!(
            watchdog,
            Duration::from_millis(MAX_SMT_WALL_TIMEOUT_MS + WATCHDOG_GRACE_MS)
        );
    }

    #[test]
    fn watchdog_kills_grandchild_holding_pipe_after_parent_exit() {
        let dir = std::env::temp_dir().join(format!("cairn-smt-gc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let pid_file = dir.join("pid");
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "sleep 5 & echo $! > \"$1\"; exit 0", "sh"])
            .arg(&pid_file);
        let start = Instant::now();
        let out = run_command_with_watchdog(cmd, None, Duration::from_millis(150))
            .expect("watchdog should time out instead of hanging on grandchild pipe");
        assert!(out.timed_out, "expected watchdog timeout");
        assert!(
            start.elapsed() < Duration::from_secs(1),
            "watchdog took too long: {:?}",
            start.elapsed()
        );
        let gpid: u32 = std::fs::read_to_string(&pid_file)
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let deadline = Instant::now() + Duration::from_millis(500);
        while process_alive(gpid) && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(!process_alive(gpid), "grandchild {gpid} survived kill");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn watchdog_times_out_when_descendant_blocks_stdin_with_closed_outputs() {
        let dir = std::env::temp_dir().join(format!("cairn-smt-stdin-gc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let pid_file = dir.join("pid");
        let mut cmd = Command::new("sh");
        cmd.args([
            "-c",
            "exec 3<&0 >/dev/null 2>&1; sleep 5 <&3 & echo $! > \"$1\"; exit 0",
            "sh",
        ])
        .arg(&pid_file);
        let data = vec![b'x'; 200_000];
        let start = Instant::now();
        let out = run_command_with_watchdog(cmd, Some(&data), Duration::from_millis(150))
            .expect("watchdog should time out instead of leaving stdin writer blocked");
        assert!(out.timed_out, "expected watchdog timeout");
        assert!(
            start.elapsed() < Duration::from_secs(1),
            "watchdog took too long: {:?}",
            start.elapsed()
        );
        let gpid: u32 = std::fs::read_to_string(&pid_file)
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let deadline = Instant::now() + Duration::from_millis(500);
        while process_alive(gpid) && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(!process_alive(gpid), "grandchild {gpid} survived kill");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod decl_cap_tests {
    use super::*;

    #[test]
    fn decl_byte_cap_skips_overshoot_and_short_circuits_eval_expr() {
        let prog = crate::check::check_program(vec![
            crate::parser::parse_unit(
                "unit smtcap v1\nop f() -> i32\n  budget mem <= 0B, steps <= 4\n{\n  return 1;\n}\n",
            )
            .expect("parse"),
        ])
        .expect("check");
        let mut builder = SmtBuilder::new(&prog, SmtLogic::Bv);
        builder.decls.push_str(&"x".repeat(MAX_SMT_DECLS_BYTES - 8));
        let before = builder.decls.len();
        let _ = builder.def_bool("x");
        let _ = builder.def_i32("x");
        let _ = builder.def_i64("x");
        let err = builder.take_error().expect("decl byte cap must set error");
        assert!(
            err.contains("hard cap") && err.contains("decl bytes"),
            "unexpected cap error: {err}"
        );
        assert_eq!(
            builder.decls.len(),
            before,
            "overshooting declarations must not be appended"
        );

        builder.set_error("capped".to_string());
        let before = builder.decls.len();
        let unit = &prog.units[0];
        let env = BTreeMap::new();
        let expr = Expr::Ident("never_resolved_when_capped".to_string());
        let _ = builder.eval_expr(unit, &env, &expr);
        assert_eq!(
            builder.decls.len(),
            before,
            "eval_expr must short-circuit once an error is set"
        );
    }
}
