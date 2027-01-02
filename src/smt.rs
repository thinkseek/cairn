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
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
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
            let local_dir = PathBuf::from(home).join(".local/bin");
            if let Some(local) = find_in_dir(&local_dir, Path::new(name)) {
                return Some(SmtSolver { name, path: local });
            }
        }
    }
    None
}

/// Locate a secondary bit-vector solver for `QF_BV` fallback when the primary
/// solver is `z3`. Explicit `CAIRN_SMT_BIN` / `CAIRN_DISABLE_BITWUZLA` and
/// `CAIRN_BV_SMT_BIN` overrides are honored strictly.
pub fn find_bv_solver(primary: &SmtSolver) -> Option<SmtSolver> {
    if std::env::var_os("CAIRN_SMT_BIN").is_some() {
        return None;
    }
    if std::env::var("CAIRN_DISABLE_BITWUZLA")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
    {
        return None;
    }
    if let Some(explicit) = std::env::var_os("CAIRN_BV_SMT_BIN").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(explicit);
        if !p.is_file() {
            return None;
        }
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
    if primary.name != "z3" {
        return None;
    }
    let mut candidates = vec![PathBuf::from("bitwuzla")];
    if let Ok(home) = std::env::var("HOME")
        && let Some(local) = find_in_dir(
            &PathBuf::from(home).join(".local/bin"),
            Path::new("bitwuzla"),
        )
    {
        return Some(SmtSolver {
            name: "bitwuzla",
            path: local,
        });
    }
    candidates.extend([
        PathBuf::from("/opt/homebrew/bin/bitwuzla"),
        PathBuf::from("/usr/local/bin/bitwuzla"),
        PathBuf::from("/usr/bin/bitwuzla"),
    ]);
    for cand in candidates {
        if let Some(found) = resolve_executable(&cand) {
            return Some(SmtSolver {
                name: "bitwuzla",
                path: found,
            });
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
        if let Some(found) = find_in_dir(&dir, cmd) {
            return Some(found);
        }
    }
    None
}

/// Locate `cmd` inside `dir`, honoring the Windows `.exe` suffix.
fn find_in_dir(dir: &Path, cmd: &Path) -> Option<PathBuf> {
    let full = dir.join(cmd);
    if full.is_file() {
        return Some(full);
    }
    #[cfg(windows)]
    {
        let mut exe = full.into_os_string();
        exe.push(".exe");
        let exe = PathBuf::from(exe);
        if exe.is_file() {
            return Some(exe);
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
            if prog.resolve_callee(unit, &name).is_none()
                && crate::check::is_i64_mul_div_builtin(&name)
            {
                continue;
            }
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

fn emit_tactic_check_sat(buf: &mut String, solver: &SmtSolver, timeout_ms: u64) {
    if solver.name == "z3" {
        let _ = writeln!(buf, "(set-option :timeout {timeout_ms})");
        buf.push_str("(check-sat-using (then simplify solve-eqs smt))\n");
    } else {
        emit_check_sat(buf, solver, timeout_ms);
    }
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
        || e.contains(" failed (status")
}

fn is_fatal_proto_err(e: &str) -> bool {
    e.contains("PROTOCOL COUNTEREXAMPLE:")
        || e.contains("SMT ENCODING ERROR:")
        || e.contains("TAUTOLOGICAL INVARIANT:")
        || e.contains("VACUOUS PROTOCOL:")
        || e.contains(" failed (status")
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
    let path = &solver.path;
    let stamp = std::fs::metadata(path).map_or_else(
        |_| String::new(),
        |m| format!("{}:{:?}", m.len(), m.modified().ok()),
    );
    let dir = smt_cache_dir().map(|d| d.parent().unwrap_or(&d).join("solver-meta-v1"));
    let file = dir.as_ref().map(|d| {
        d.join(format!(
            "{}.txt",
            sha256_hex(format!("{}\0{stamp}", path.display()).as_bytes())
        ))
    });
    if let Some(f) = &file
        && let Ok(text) = std::fs::read_to_string(f)
    {
        return text;
    }
    let version = Command::new(path)
        .arg("--version")
        .stdin(Stdio::null())
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    if let (Some(d), Some(f)) = (&dir, &file)
        && ensure_cache_dir(d).is_ok()
    {
        let seq = CACHE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = d.join(format!(".tmp-{}-{seq}", std::process::id()));
        if std::fs::write(&tmp, &version).is_err() || std::fs::rename(&tmp, f).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
    }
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

fn proto_cache_key(script: &str) -> String {
    format!("kind-v4\0{script}")
}

fn plan_cache_key(solver: &SmtSolver, timeout_ms: u64, plan: &JobPlan) -> String {
    let (single, _) = build_plan_script(solver, timeout_ms, &[plan.script()]);
    match plan {
        JobPlan::Op(_) => single,
        JobPlan::Proto(_) => proto_cache_key(&single),
    }
}

fn cache_store_ok(solver: &SmtSolver, timeout_ms: u64, plan: &JobPlan, result: &JobResult) {
    let body = match (plan, result) {
        (JobPlan::Op(_), Ok(None)) => String::new(),
        (JobPlan::Proto(_), Ok(Some(rec))) => proto_record_cache(rec),
        _ => return,
    };
    let key = plan_cache_key(solver, timeout_ms, plan);
    smt_cache_put(solver, &key, &body);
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
                encode_op_smt(prog, unit, op, *logic, true, solver.name == "z3").map(JobPlan::Op)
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
        let key = plan_cache_key(solver, timeout_ms, &plan);
        let cached = smt_cache_get(solver, &key);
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
    if let Some(statuses) = statuses.as_ref().filter(|s| s.len() <= total_queries) {
        let mut cursor = 0usize;
        for (ji, plan) in &misses {
            let count = plan.script().query_count();
            let start = cursor.min(statuses.len());
            let end = (cursor + count).min(statuses.len());
            let slice = &statuses[start..end];
            cursor += count;
            let res = match (&jobs[*ji], plan) {
                (JobKind::Op { unit, op, logic }, JobPlan::Op(p)) => {
                    finish_op_smt(prog, unit, op, solver, *logic, p, slice).map(|()| None)
                }
                (JobKind::Proto { unit, proto, .. }, JobPlan::Proto(p)) => {
                    finish_proto_smt(prog, unit, proto, solver, p, slice).map(Some)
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

fn is_cancelled(cancel: Option<&AtomicBool>) -> bool {
    cancel.is_some_and(|c| c.load(Ordering::Relaxed))
}

fn race_nia_bv<T: Send>(
    z3: &SmtSolver,
    bv: &SmtSolver,
    is_fatal: fn(&str) -> bool,
    run: impl Fn(&SmtSolver, SmtLogic, &AtomicBool) -> Result<T, String> + Sync,
) -> Result<T, String> {
    let cancel = AtomicBool::new(false);
    let (tx, rx) = mpsc::channel();
    let mut out: [Option<Result<T, String>>; 2] = [None, None];
    std::thread::scope(|scope| {
        for (idx, (solver, logic)) in [(z3, SmtLogic::Nia), (bv, SmtLogic::Bv)]
            .into_iter()
            .enumerate()
        {
            let tx = tx.clone();
            let cancel = &cancel;
            let run = &run;
            scope.spawn(move || {
                let res = run(solver, logic, cancel);
                if res.is_ok() || res.as_ref().is_err_and(|e| is_fatal(e)) {
                    cancel.store(true, Ordering::Relaxed);
                }
                let _ = tx.send((idx, res));
            });
        }
        drop(tx);
        for _ in 0..2 {
            if let Ok((idx, res)) = rx.recv() {
                out[idx] = Some(res);
            }
        }
    });
    let [nia, bv_res] = out;
    let nia = nia.unwrap_or_else(|| Err("SMT race missing Z3 result".to_string()));
    let bv_res = bv_res.unwrap_or_else(|| Err("SMT race missing BV result".to_string()));
    match (nia, bv_res) {
        (Err(e), _) if is_fatal(&e) => Err(e),
        (_, Err(e)) if is_fatal(&e) => Err(e),
        (Ok(v), _) | (_, Ok(v)) => Ok(v),
        (Err(e), _) => Err(e),
    }
}

fn race_op_nia_bv(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    z3: &SmtSolver,
    bv: &SmtSolver,
) -> Result<(), String> {
    race_nia_bv(z3, bv, is_fatal_op_err, |solver, logic, cancel| {
        verify_op_smt_exact(prog, unit, op, solver, logic, Some(cancel))
    })
}

fn race_proto_nia_bv(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    z3: &SmtSolver,
    bv: &SmtSolver,
) -> Result<ProtocolProofRecord, String> {
    race_nia_bv(z3, bv, is_fatal_proto_err, |solver, logic, cancel| {
        verify_protocol_smt_with_logic_cancel(prog, unit, proto, solver, logic, Some(cancel))
    })
}

/// Verify one SMT fallback step; `QF_BV` steps route to the secondary
/// bit-vector solver when available.
fn run_smt_fallback(
    p: &ResolvedProgram,
    s: &SmtSolver,
    bv: Option<&SmtSolver>,
    job: &JobKind<'_>,
    m: u8,
) -> JobResult {
    let (prog, solver) = (p, s);
    let bv_solver = bv.unwrap_or(s);
    match (m, job) {
        (1, JobKind::Op { unit, op, .. }) => {
            if let Some(bv_solver) = bv {
                return race_op_nia_bv(prog, unit, op, solver, bv_solver).map(|()| None);
            }
            match verify_op_smt_exact(prog, unit, op, solver, SmtLogic::Nia, None) {
                Ok(()) => Ok(None),
                Err(e) if is_fatal_op_err(&e) => Err(e),
                Err(_) => {
                    verify_op_smt_with_logic(prog, unit, op, bv_solver, SmtLogic::Bv).map(|()| None)
                }
            }
        }
        (
            2,
            JobKind::Op {
                unit,
                op,
                logic: SmtLogic::Nia,
            },
        ) if bv.is_some() => race_op_nia_bv(prog, unit, op, solver, bv_solver).map(|()| None),
        (2, JobKind::Op { unit, op, .. }) => {
            verify_op_smt_with_logic(prog, unit, op, bv_solver, SmtLogic::Bv).map(|()| None)
        }
        (3, JobKind::Proto { unit, proto, .. }) => {
            verify_protocol_smt_with_logic(prog, unit, proto, bv_solver, SmtLogic::Bv).map(Some)
        }
        _ => Err("SMT fallback job mismatch".to_string()),
    }
}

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
    let outcomes = run_smt_jobs(prog, solver, &jobs)?;
    let protocols: Vec<ProtocolProofRecord> = outcomes.into_iter().flatten().collect();
    Ok(SmtReport {
        proved_protocols: protocols.len(),
        proved_protocol_invariants: protocols.iter().map(|p| p.invariants.len()).sum(),
        inductive_protocols: protocols.iter().filter(|p| p.inductive).count(),
        protocols,
    })
}

/// Verify a single op's SMT rules (used by `cairnc verify --only-op`).
pub fn verify_op_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
) -> Result<(), String> {
    if op.rules.is_empty() {
        return Ok(());
    }
    if !op_is_smt_eligible(prog, unit, op) {
        let require_smt = std::env::var("CAIRN_REQUIRE_SMT")
            .ok()
            .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"));
        if require_smt {
            return Err(format!(
                "CAIRN_REQUIRE_SMT=1: op `{}.{}` declares `rule`s that cannot be verified via SMT (non-native body or extern/impure callee); fail closed instead of falling back to the representative grid",
                unit.name, op.name
            ));
        }
        return Ok(());
    }
    let mut lia_memo = BTreeMap::new();
    let logic = op_preferred_logic(prog, unit, op, solver, &mut lia_memo);
    let jobs = [JobKind::Op { unit, op, logic }];
    run_smt_jobs(prog, solver, &jobs)?;
    Ok(())
}

fn run_smt_jobs(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    jobs: &[JobKind<'_>],
) -> Result<Vec<Option<ProtocolProofRecord>>, String> {
    if jobs.is_empty() {
        return Ok(Vec::new());
    }
    let bv_solver = find_bv_solver(solver);
    let mut proto_races: Vec<usize> = Vec::new();
    let mut op_races: Vec<usize> = Vec::new();
    let mut shard_jobs: Vec<usize> = Vec::new();
    for (ji, job) in jobs.iter().enumerate() {
        if bv_solver.is_some() {
            match job {
                JobKind::Proto {
                    logic: SmtLogic::Nia,
                    ..
                } => {
                    proto_races.push(ji);
                    continue;
                }
                JobKind::Op {
                    unit,
                    op,
                    logic: SmtLogic::Nia,
                } => {
                    let use_probe =
                        encode_op_smt(prog, unit, op, SmtLogic::Nia, true, solver.name == "z3")
                            .is_ok_and(|plan| plan.script.use_probe);
                    if !use_probe {
                        op_races.push(ji);
                        continue;
                    }
                }
                _ => {}
            }
        }
        shard_jobs.push(ji);
    }
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
    let shards: Vec<Vec<usize>> = if shard_jobs.is_empty() {
        Vec::new()
    } else {
        let shard_count = if solver.name == "z3" {
            workers.min(shard_jobs.len())
        } else {
            shard_jobs.len()
        };
        let mut s: Vec<Vec<usize>> = vec![Vec::new(); shard_count.max(1)];
        let n_shards = s.len();
        for (pos, ji) in shard_jobs.into_iter().enumerate() {
            s[pos % n_shards].push(ji);
        }
        s
    };
    let bv_ref = bv_solver.as_ref();
    let (shard_results, race_results, op_race_results) = std::thread::scope(|scope| {
        let mut shard_handles = Vec::with_capacity(shards.len());
        for shard in &shards {
            shard_handles.push(scope.spawn(move || run_smt_shard(prog, solver, jobs, shard)));
        }
        let mut race_handles = Vec::with_capacity(proto_races.len());
        for &ji in &proto_races {
            if let (JobKind::Proto { unit, proto, .. }, Some(bv)) = (&jobs[ji], bv_ref) {
                race_handles.push(scope.spawn(move || {
                    (
                        ji,
                        race_proto_nia_bv(prog, unit, proto, solver, bv).map(Some),
                    )
                }));
            }
        }
        let mut op_race_handles = Vec::with_capacity(op_races.len());
        for &ji in &op_races {
            if let (JobKind::Op { unit, op, .. }, Some(bv)) = (&jobs[ji], bv_ref) {
                op_race_handles.push(scope.spawn(move || {
                    (
                        ji,
                        race_op_nia_bv(prog, unit, op, solver, bv).map(|()| None),
                    )
                }));
            }
        }
        let sr: Vec<_> = shard_handles
            .into_iter()
            .map(|h| h.join().expect("SMT worker thread panicked"))
            .collect();
        let rr: Vec<_> = race_handles
            .into_iter()
            .map(|h| h.join().expect("SMT proto race thread panicked"))
            .collect();
        let orr: Vec<_> = op_race_handles
            .into_iter()
            .map(|h| h.join().expect("SMT op race thread panicked"))
            .collect();
        (sr, rr, orr)
    });
    let mut outcomes: Vec<Option<JobResult>> = (0..jobs.len()).map(|_| None).collect();
    for resc in shard_results {
        for (ji, res) in resc {
            outcomes[ji] = Some(res);
        }
    }
    for (ji, res) in race_results.into_iter().chain(op_race_results) {
        outcomes[ji] = Some(res);
    }
    let allow_lia = smt_timeout_ms() >= 5000;
    let mut fbs: Vec<(usize, u8)> = Vec::new();
    for (ji, job) in jobs.iter().enumerate() {
        if op_races.contains(&ji) {
            continue;
        }
        let Some(Err(e)) = outcomes[ji].as_ref() else {
            continue;
        };
        let m = match job {
            JobKind::Op { logic, .. } if !is_fatal_op_err(e) => match logic {
                SmtLogic::Nia if e.contains(RAW_FALLBACK_MARKER) => 1,
                SmtLogic::Nia | SmtLogic::Lia if allow_lia || *logic == SmtLogic::Nia => 2,
                _ => 0,
            },
            JobKind::Proto { logic, .. } if !is_fatal_proto_err(e) => match logic {
                SmtLogic::Nia if bv_solver.is_none() => 3,
                SmtLogic::Lia if allow_lia => 3,
                _ => 0,
            },
            _ => 0,
        };
        if m > 0 {
            fbs.push((ji, m));
        }
    }
    if !fbs.is_empty() {
        let bv_ref = bv_solver.as_ref();
        let fb_results: Vec<(usize, JobResult)> = std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for &(ji, m) in &fbs {
                let job = &jobs[ji];
                handles.push(
                    scope.spawn(move || (ji, run_smt_fallback(prog, solver, bv_ref, job, m))),
                );
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("SMT fallback thread panicked"))
                .collect()
        });
        for (ji, res) in fb_results {
            let orig = outcomes[ji]
                .take()
                .unwrap_or_else(|| Err("SMT worker returned no result".to_string()));
            outcomes[ji] = Some(match res {
                Ok(v) => Ok(v),
                Err(e)
                    if is_fatal_op_err(&e)
                        || is_fatal_proto_err(&e)
                        || orig
                            .as_ref()
                            .err()
                            .is_some_and(|m| m.contains(RAW_FALLBACK_MARKER)) =>
                {
                    Err(e)
                }
                Err(_) => orig,
            });
        }
    }
    let mut results = Vec::with_capacity(jobs.len());
    for (ji, _) in jobs.iter().enumerate() {
        let res = outcomes[ji]
            .take()
            .unwrap_or_else(|| Err("SMT worker returned no result".to_string()));
        results.push(res?);
    }
    Ok(results)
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

fn expr_references_ident(expr: &Expr, ident: &str) -> bool {
    match expr {
        Expr::Ident(n) => n == ident || n.starts_with(&format!("{ident}.")),
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } => expr_references_ident(expr, ident),
        Expr::Field { base, .. } => expr_references_ident(base, ident),
        Expr::Binary { lhs, rhs, .. } => {
            expr_references_ident(lhs, ident) || expr_references_ident(rhs, ident)
        }
        Expr::Call { args, .. } => args.iter().any(|a| expr_references_ident(a, ident)),
        Expr::StructLit { fields, spread, .. } => {
            fields.iter().any(|(_, e)| expr_references_ident(e, ident))
                || spread
                    .as_deref()
                    .is_some_and(|b| expr_references_ident(b, ident))
        }
        _ => false,
    }
}

const I32_RANGE: (i128, i128) = (i32::MIN as i128, i32::MAX as i128);
const I64_RANGE: (i128, i128) = (i64::MIN as i128, i64::MAX as i128);

fn smt_muldiv_bv_expr(is_ceil: bool, a: &str, b: &str, c: &str) -> String {
    let zero = "#x00000000000000000000000000000000";
    let one = "#x00000000000000000000000000000001";
    let max = "#x00000000000000007fffffffffffffff";
    let min = "#xffffffffffffffff8000000000000000";
    let qn = if is_ceil { "(bvneg n)" } else { "n" };
    let res = if is_ceil { "(bvneg fl)" } else { "fl" };
    format!(
        "(ite (= {c} #x0000000000000000) #x0000000000000000 \
         (let ((n0 (bvmul ((_ sign_extend 64) {a}) ((_ sign_extend 64) {b}))) \
                (c128 ((_ sign_extend 64) {c}))) \
           (let ((negc (bvslt c128 {zero}))) \
             (let ((n (ite negc (bvneg n0) n0)) \
                   (d (ite negc (bvneg c128) c128))) \
               (let ((qn {qn})) \
                 (let ((q (bvsdiv qn d)) \
                       (r (bvsrem qn d))) \
                   (let ((fl (ite (and (bvslt qn {zero}) (not (= r {zero}))) (bvsub q {one}) q))) \
                     (let ((res {res})) \
                       (let ((cl (ite (bvsgt res {max}) {max} (ite (bvslt res {min}) {min} res)))) \
                         ((_ extract 63 0) cl))))))))))"
    )
}

fn seed_iv(map: &mut BTreeMap<String, (i128, i128)>, key: &str, val: &SmtVal) {
    match val {
        SmtVal::I32(s) | SmtVal::I64(s) => {
            let r = [I32_RANGE, I64_RANGE][matches!(val, SmtVal::I64(_)) as usize];
            let norm = s.trim().replace("(- ", "-").replace(')', "");
            map.insert(key.to_string(), norm.parse::<i128>().map_or(r, |v| (v, v)));
        }
        SmtVal::Struct { fields, .. } => fields
            .iter()
            .for_each(|(k, v)| seed_iv(map, &format!("{key}.{k}"), v)),
        _ => {}
    }
}

fn iv_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(n) => Some(n.clone()),
        Expr::Field { base, field } => Some(format!("{}.{field}", iv_key(base)?)),
        _ => None,
    }
}

fn refine_cmp(
    cur: (i128, i128),
    op: BinOp,
    other: (i128, i128),
    truth: bool,
) -> Option<(i128, i128)> {
    let op = match (truth, op) {
        (true, x) => x,
        (false, BinOp::Lt) => BinOp::Ge,
        (false, BinOp::Le) => BinOp::Gt,
        (false, BinOp::Gt) => BinOp::Le,
        (false, BinOp::Ge) => BinOp::Lt,
        _ => BinOp::Ne,
    };
    let (mut lo, mut hi) = cur;
    match op {
        BinOp::Lt => hi = hi.min(other.1 - 1),
        BinOp::Le => hi = hi.min(other.1),
        BinOp::Gt => lo = lo.max(other.0 + 1),
        BinOp::Ge => lo = lo.max(other.0),
        BinOp::Eq => (lo, hi) = (lo.max(other.0), hi.min(other.1)),
        _ => {}
    }
    (lo <= hi).then_some((lo, hi))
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
        Expr::Call { callee, args } => {
            !crate::check::is_i64_mul_div_builtin(callee) && args.iter().all(expr_is_lia)
        }
        Expr::StructLit { fields, .. } => fields.iter().all(|(_, e)| expr_is_lia(e)),
    }
}

fn floor_div_pos(n: i128, d: i128) -> i128 {
    n.div_euclid(d)
}

fn ceil_div_pos(n: i128, d: i128) -> i128 {
    -((-n).div_euclid(d))
}

/// Unclamped `[lo, hi]` interval for `floor/ceil(a * b / c)` when `c` has a
/// known nonzero sign; `None` when operand bounds or divisor sign are unknown.
fn muldiv_quotient_iv(
    a: Option<(i128, i128)>,
    b: Option<(i128, i128)>,
    c: Option<(i128, i128)>,
    ceil: bool,
) -> Option<(i128, i128)> {
    let (alo, ahi) = a?;
    let (blo, bhi) = b?;
    let (clo, chi) = c?;
    let ps = [
        alo.checked_mul(blo)?,
        alo.checked_mul(bhi)?,
        ahi.checked_mul(blo)?,
        ahi.checked_mul(bhi)?,
    ];
    let mut nlo = *ps.iter().min()?;
    let mut nhi = *ps.iter().max()?;
    let (dlo, dhi);
    if clo >= 1 {
        dlo = clo;
        dhi = chi;
    } else if chi <= -1 {
        let old_lo = nlo;
        nlo = -nhi;
        nhi = -old_lo;
        dlo = -chi;
        dhi = -clo;
    } else {
        return None;
    }
    let q = |n: i128, d: i128| {
        if ceil {
            ceil_div_pos(n, d)
        } else {
            floor_div_pos(n, d)
        }
    };
    let qs = [q(nlo, dlo), q(nlo, dhi), q(nhi, dlo), q(nhi, dhi)];
    Some((*qs.iter().min()?, *qs.iter().max()?))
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
    call_cache: BTreeMap<(bool, String, String), (SmtVal, Vec<String>)>,
    last_op_obs: Option<Vec<String>>,
    error: Option<String>,
    branch_checks: Vec<BranchCheck>,
    collect_branches: bool,
    path_cond: String,
    record_branches: bool,
    path_param_ok: bool,
    ret_param_ok: bool,
    intervals: BTreeMap<String, (i128, i128)>,
    raw_body: bool,
    exec_path: String,
    nowrap_obligs: Vec<String>,
    branch_returned: String,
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
            last_op_obs: None,
            error: None,
            branch_checks: Vec::new(),
            collect_branches: false,
            path_cond: "true".to_string(),
            record_branches: true,
            path_param_ok: true,
            ret_param_ok: true,
            intervals: BTreeMap::new(),
            raw_body: false,
            exec_path: "true".to_string(),
            nowrap_obligs: Vec::new(),
            branch_returned: "false".to_string(),
        }
    }

    fn merge_ret_bool(&mut self, c: &str, t: &str, e: &str) -> String {
        match (c, t, e) {
            (_, x, y) if x == y => x.to_string(),
            ("true", x, _) => x.to_string(),
            ("false", _, y) => y.to_string(),
            (_, "true", "false") => c.to_string(),
            (_, "false", "true") => self.branch_cond("true", c, true),
            _ => self.def_bool(&format!("(ite {c} {t} {e})")),
        }
    }

    fn push_ob(&mut self, path: &str, body: &str) {
        match path {
            "false" => {}
            "true" => self.nowrap_obligs.push(body.to_string()),
            p => self.nowrap_obligs.push(format!("(=> {p} {body})")),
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

    fn finish_iv(&self, lo: i128, hi: i128, range: (i128, i128)) -> (i128, i128) {
        if lo >= range.0 && hi <= range.1 {
            (lo, hi)
        } else if self.raw_body && lo.max(range.0) <= hi.min(range.1) {
            (lo.max(range.0), hi.min(range.1))
        } else {
            range
        }
    }

    fn def_num(&mut self, is_i64: bool, expr: &str) -> SmtVal {
        if is_i64 {
            return SmtVal::I64(self.def_i64(expr));
        }
        SmtVal::I32(self.def_i32(expr))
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
                } else if parts.len() == 1 {
                    parts.remove(0)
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

    fn expr_i64(&self, unit: &Unit, env: &BTreeMap<String, SmtVal>, expr: &Expr) -> bool {
        match expr {
            Expr::Int64(_) => true,
            Expr::Ident(n) => matches!(env.get(n), Some(SmtVal::I64(_))),
            Expr::Field { base, field } => {
                matches!(base.as_ref(), Expr::Ident(n) if matches!(env.get(n), Some(SmtVal::Struct { fields, .. }) if matches!(fields.get(field), Some(SmtVal::I64(_)))))
            }
            Expr::Unary { expr, .. } => self.expr_i64(unit, env, expr),
            Expr::Cast { target, .. } => matches!(target, CastTarget::I64),
            Expr::Binary { lhs, .. } => self.expr_i64(unit, env, lhs),
            Expr::Call { callee, .. } => {
                if self.prog.resolve_callee(unit, callee).is_none()
                    && crate::check::is_i64_mul_div_builtin(callee)
                {
                    return true;
                }
                let (tu, to) = call_target(self.prog, unit, callee);
                matches!(self.prog.resolve_type(tu, &to.ret), Ok(ResolvedType::I64))
            }
            _ => false,
        }
    }

    fn iv_of_with(
        &self,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        ivs: &BTreeMap<String, (i128, i128)>,
        expr: &Expr,
    ) -> Option<(i128, i128)> {
        let range = |e: &Expr| [I32_RANGE, I64_RANGE][self.expr_i64(unit, env, e) as usize];
        match expr {
            Expr::Int(v) => Some((*v as i128, *v as i128)),
            Expr::Int64(v) => Some((*v as i128, *v as i128)),
            Expr::Ident(n) => ivs.get(n).copied(),
            Expr::Field { .. } => ivs.get(&iv_key(expr)?).copied(),
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                let (lo, hi) = self.iv_of_with(unit, env, ivs, expr)?;
                Some(self.finish_iv(hi.checked_neg()?, lo.checked_neg()?, range(expr)))
            }
            Expr::Cast { target, expr } => {
                let (lo, hi) = self.iv_of_with(unit, env, ivs, expr)?;
                let r = [I32_RANGE, I64_RANGE][matches!(target, CastTarget::I64) as usize];
                Some(self.finish_iv(lo, hi, r))
            }
            Expr::Binary { op, lhs, rhs }
                if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                ) =>
            {
                let r = range(lhs);
                let (lo_l, hi_l) = self.iv_of_with(unit, env, ivs, lhs)?;
                let (lo_r, hi_r) = self.iv_of_with(unit, env, ivs, rhs)?;
                let res = match op {
                    BinOp::Add => (lo_l.checked_add(lo_r)?, hi_l.checked_add(hi_r)?),
                    BinOp::Sub => (lo_l.checked_sub(hi_r)?, hi_l.checked_sub(lo_r)?),
                    BinOp::Mul => {
                        let ps = [
                            lo_l.checked_mul(lo_r)?,
                            lo_l.checked_mul(hi_r)?,
                            hi_l.checked_mul(lo_r)?,
                            hi_l.checked_mul(hi_r)?,
                        ];
                        (*ps.iter().min()?, *ps.iter().max()?)
                    }
                    BinOp::Div => {
                        let (rl, rh, neg) = if lo_r >= 1 {
                            (lo_r, hi_r, false)
                        } else if hi_r <= -1 {
                            (-hi_r, -lo_r, true)
                        } else {
                            return Some(r);
                        };
                        let (mut lo, mut hi) = if lo_l >= 0 {
                            (lo_l / rh, hi_l / rl)
                        } else if hi_l <= 0 {
                            (lo_l / rl, hi_l / rh)
                        } else {
                            (lo_l / rl, hi_l / rl)
                        };
                        if neg {
                            (lo, hi) = (-hi, -lo);
                        }
                        (lo, hi)
                    }
                    BinOp::Rem if lo_r >= 1 => {
                        let lim = hi_r - 1;
                        if lo_l >= 0 {
                            (0, hi_l.min(lim))
                        } else if hi_l <= 0 {
                            (lo_l.max(-lim), 0)
                        } else {
                            (-lim, lim)
                        }
                    }
                    _ => return Some(r),
                };
                Some(self.finish_iv(res.0, res.1, r))
            }
            Expr::Call { callee, args } => {
                if self.prog.resolve_callee(unit, callee).is_none()
                    && crate::check::is_i64_mul_div_builtin(callee)
                {
                    if args.len() != 3 {
                        return None;
                    }
                    let a = self.iv_of_with(unit, env, ivs, &args[0]);
                    let b = self.iv_of_with(unit, env, ivs, &args[1]);
                    let c = self.iv_of_with(unit, env, ivs, &args[2]);
                    return Some(
                        match muldiv_quotient_iv(a, b, c, callee == "i64_mul_div_ceil") {
                            Some((lo, hi)) => (
                                lo.clamp(I64_RANGE.0, I64_RANGE.1),
                                hi.clamp(I64_RANGE.0, I64_RANGE.1),
                            ),
                            None => I64_RANGE,
                        },
                    );
                }
                None
            }
            _ => None,
        }
    }

    fn refine_into(
        &self,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        ivs: &mut BTreeMap<String, (i128, i128)>,
        expr: &Expr,
        truth: bool,
    ) {
        match expr {
            Expr::Unary {
                op: UnOp::Not,
                expr,
            } => self.refine_into(unit, env, ivs, expr, !truth),
            Expr::Binary { op, lhs, rhs }
                if matches!((op, truth), (BinOp::And, true) | (BinOp::Or, false)) =>
            {
                let t = matches!(op, BinOp::And);
                self.refine_into(unit, env, ivs, lhs, t);
                self.refine_into(unit, env, ivs, rhs, t);
            }
            Expr::Binary { op, lhs, rhs }
                if matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                ) =>
            {
                if let Some(k) = iv_key(lhs)
                    && let Some(&cur) = ivs.get(&k)
                    && let Some(o) = self.iv_of_with(unit, env, ivs, rhs)
                    && let Some(nv) = refine_cmp(cur, *op, o, truth)
                {
                    ivs.insert(k, nv);
                }
            }
            _ => {}
        }
    }

    fn record_var_ivs(
        &mut self,
        base: &str,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        expr: &Expr,
        val: &SmtVal,
    ) {
        let new_iv = self.iv_of_with(unit, env, &self.intervals, expr);
        let prefix = format!("{base}.");
        self.intervals
            .retain(|k, _| k != base && !k.starts_with(&prefix));
        seed_iv(&mut self.intervals, base, val);
        if let Some(iv) = new_iv {
            self.intervals.insert(base.to_string(), iv);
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
                let is_i64 = matches!(v, SmtVal::I64(_));
                let s = v.as_scalar().to_string();
                if !self.logic.is_int() {
                    return self.def_num(is_i64, &format!("(bvneg {s})"));
                }
                let range = if is_i64 { I64_RANGE } else { I32_RANGE };
                let proven = self
                    .iv_of_with(unit, env, &self.intervals, expr)
                    .is_some_and(|(lo, hi)| -hi >= range.0 && -lo <= range.1);
                let bits = if is_i64 { 64 } else { 32 };
                let bound = if proven || self.raw_body {
                    format!("(- {s})")
                } else {
                    format!("(_neg{bits} {s})")
                };
                let r = self.def_num(is_i64, &bound);
                if self.raw_body && !proven {
                    let min_s = if is_i64 {
                        "(- 9223372036854775808)"
                    } else {
                        "(- 2147483648)"
                    };
                    self.push_ob(&self.exec_path.clone(), &format!("(not (= {s} {min_s}))"));
                }
                r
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
                            self.def_num(true, &format!("((_ sign_extend 32) {s})"))
                        }
                    }
                    (CastTarget::I32, SmtVal::I64(s)) => {
                        if !self.logic.is_int() {
                            return SmtVal::I32(self.def_i32(&format!("((_ extract 31 0) {s})")));
                        }
                        let proven = self
                            .iv_of_with(unit, env, &self.intervals, expr)
                            .is_some_and(|(lo, hi)| lo >= I32_RANGE.0 && hi <= I32_RANGE.1);
                        if proven || self.raw_body {
                            if self.raw_body && !proven {
                                self.push_ob(&self.exec_path.clone(), &format!("(_in32 {s})"));
                            }
                            SmtVal::I32(s)
                        } else {
                            let m = self.def_i64(&format!("(mod {s} 4294967296)"));
                            SmtVal::I32(self.def_i32(&format!(
                                "(ite (>= {m} 2147483648) (- {m} 4294967296) {m})"
                            )))
                        }
                    }
                    _ => panic!("checked cast expects i32 or i64 in SMT encoder"),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let is_and = matches!(op, BinOp::And);
                    let l = self.eval_expr(unit, env, lhs).as_scalar().to_string();
                    if (is_and && l == "false") || (!is_and && l == "true") {
                        return SmtVal::Bool(l);
                    }
                    let saved_ivs = self.intervals.clone();
                    let mut refined = saved_ivs.clone();
                    self.refine_into(unit, env, &mut refined, lhs, is_and);
                    self.intervals = refined;
                    let saved_path = self.exec_path.clone();
                    self.exec_path = self.branch_cond(&saved_path, &l, !is_and);
                    let r = self.eval_expr(unit, env, rhs).as_scalar().to_string();
                    self.exec_path = saved_path;
                    self.intervals = saved_ivs;
                    let res = match (is_and, l.as_str(), r.as_str()) {
                        (true, "true", r) => r.to_string(),
                        (true, _, "true") => l,
                        (true, _, "false") => "false".to_string(),
                        (false, "false", r) => r.to_string(),
                        (false, _, "false") => l,
                        (false, _, "true") => "true".to_string(),
                        _ => self
                            .def_bool(&format!("({} {l} {r})", if is_and { "and" } else { "or" })),
                    };
                    return SmtVal::Bool(res);
                }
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
                let (l, r) = (lv.as_scalar().to_string(), rv.as_scalar().to_string());
                if !self.logic.is_int() {
                    let (ls, rs) = (l.as_str(), r.as_str());
                    let res = match op {
                        BinOp::Lt => SmtVal::Bool(self.def_bool(&format!("(bvslt {ls} {rs})"))),
                        BinOp::Le => SmtVal::Bool(self.def_bool(&format!("(bvsle {ls} {rs})"))),
                        BinOp::Gt => SmtVal::Bool(self.def_bool(&format!("(bvsgt {ls} {rs})"))),
                        BinOp::Ge => SmtVal::Bool(self.def_bool(&format!("(bvsge {ls} {rs})"))),
                        BinOp::Add | BinOp::Sub | BinOp::Mul => {
                            let f = match op {
                                BinOp::Add => "bvadd",
                                BinOp::Sub => "bvsub",
                                _ => "bvmul",
                            };
                            self.def_num(is_i64, &format!("({f} {ls} {rs})"))
                        }
                        BinOp::Div => {
                            let e = if is_i64 {
                                format!(
                                    "(ite (= {rs} #x0000000000000000) #x0000000000000000 (ite (and (= {ls} #x8000000000000000) (= {rs} #xffffffffffffffff)) #x8000000000000000 (bvsdiv {ls} {rs})))"
                                )
                            } else {
                                format!(
                                    "(ite (= {rs} #x00000000) #x00000000 (ite (and (= {ls} #x80000000) (= {rs} #xffffffff)) #x80000000 (bvsdiv {ls} {rs})))"
                                )
                            };
                            self.def_num(is_i64, &e)
                        }
                        BinOp::Rem => {
                            let e = if is_i64 {
                                format!(
                                    "(ite (or (= {rs} #x0000000000000000) (and (= {ls} #x8000000000000000) (= {rs} #xffffffffffffffff))) #x0000000000000000 (bvsrem {ls} {rs}))"
                                )
                            } else {
                                format!(
                                    "(ite (or (= {rs} #x00000000) (and (= {ls} #x80000000) (= {rs} #xffffffff))) #x00000000 (bvsrem {ls} {rs}))"
                                )
                            };
                            self.def_num(is_i64, &e)
                        }
                        _ => unreachable!(),
                    };
                    return res;
                }
                let range = if is_i64 { I64_RANGE } else { I32_RANGE };
                let bits = if is_i64 { 64 } else { 32 };
                let (liv, riv) = (
                    self.iv_of_with(unit, env, &self.intervals, lhs),
                    self.iv_of_with(unit, env, &self.intervals, rhs),
                );
                match op {
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let cmp = match op {
                            BinOp::Lt => "<",
                            BinOp::Le => "<=",
                            BinOp::Gt => ">",
                            _ => ">=",
                        };
                        SmtVal::Bool(self.def_bool(&format!("({cmp} {l} {r})")))
                    }
                    BinOp::Add | BinOp::Sub => {
                        let sym = if matches!(op, BinOp::Add) {
                            "add"
                        } else {
                            "sub"
                        };
                        let iv = match (liv, riv) {
                            (Some((a, b)), Some((c, d))) if matches!(op, BinOp::Add) => {
                                (a.checked_add(c), b.checked_add(d))
                            }
                            (Some((a, b)), Some((c, d))) => (a.checked_sub(d), b.checked_sub(c)),
                            _ => (None, None),
                        };
                        let proven =
                            matches!(iv, (Some(lo), Some(hi)) if lo >= range.0 && hi <= range.1);
                        let e = if self.raw_body || (proven && self.logic == SmtLogic::Lia) {
                            format!("({} {l} {r})", if sym == "add" { "+" } else { "-" })
                        } else {
                            format!("(_{sym}{bits} {l} {r})")
                        };
                        let r = self.def_num(is_i64, &e);
                        if self.raw_body && !proven {
                            let b = if is_i64 { "64" } else { "32" };
                            self.push_ob(
                                &self.exec_path.clone(),
                                &format!("(_in{b} {})", r.as_scalar()),
                            );
                        }
                        r
                    }
                    BinOp::Mul => {
                        let proven = match (liv, riv) {
                            (Some((a, b)), Some((c, d))) => {
                                let ps = [
                                    a.checked_mul(c),
                                    a.checked_mul(d),
                                    b.checked_mul(c),
                                    b.checked_mul(d),
                                ];
                                ps.iter().all(Option::is_some)
                                    && ps.iter().flatten().min().unwrap() >= &range.0
                                    && ps.iter().flatten().max().unwrap() <= &range.1
                            }
                            _ => false,
                        };
                        let e = if self.logic == SmtLogic::Lia {
                            let prod = if is_i64 {
                                if let Some(k) = const_i64(rhs) {
                                    format!("(* {l} {})", self.i64_const(k))
                                } else {
                                    let k = const_i64(lhs).expect("const mul");
                                    format!("(* {} {r})", self.i64_const(k))
                                }
                            } else if let Some(k) = const_i32(rhs) {
                                format!("(* {l} {})", self.i32_const(k))
                            } else {
                                let k = const_i32(lhs).expect("const mul");
                                format!("(* {} {r})", self.i32_const(k))
                            };
                            if proven {
                                prod
                            } else if is_i64 {
                                format!(
                                    "(- (mod (+ {prod} 9223372036854775808) 18446744073709551616) 9223372036854775808)"
                                )
                            } else {
                                format!("(- (mod (+ {prod} 2147483648) 4294967296) 2147483648)")
                            }
                        } else if self.raw_body {
                            format!("(* {l} {r})")
                        } else {
                            format!("(_mul{bits} {l} {r})")
                        };
                        let r = self.def_num(is_i64, &e);
                        if self.raw_body && !proven {
                            let b = if is_i64 { "64" } else { "32" };
                            self.push_ob(
                                &self.exec_path.clone(),
                                &format!("(_in{b} {})", r.as_scalar()),
                            );
                        }
                        r
                    }
                    BinOp::Div | BinOp::Rem => {
                        let is_div = matches!(op, BinOp::Div);
                        let pos = matches!((liv, riv), (Some((l0, _)), Some((r0, _))) if l0 >= 0 && r0 >= 1);
                        let pos_r = matches!(riv, Some((r0, _)) if r0 >= 1);
                        let neg_r = matches!(riv, Some((_, rhi)) if rhi <= -1);
                        let safe_neg = matches!((liv, riv), (Some((l0, _)), Some((_, rhi))) if rhi <= -2 || l0 > range.0);
                        let f = if is_div { "div" } else { "mod" };
                        let e = if self.logic == SmtLogic::Nia && !self.raw_body {
                            let sf = if is_div { "sdiv" } else { "srem" };
                            let const_div = if is_i64 {
                                const_i64(rhs)
                            } else {
                                const_i32(rhs).map(i64::from)
                            };
                            if matches!(const_div, Some(c) if c != 0 && c != -1) {
                                format!("(_{sf}{bits}_nz {l} {r})")
                            } else {
                                format!("(_{sf}{bits} {l} {r})")
                            }
                        } else if pos {
                            format!("({f} {l} {r})")
                        } else if pos_r {
                            format!("(ite (>= {l} 0) ({f} {l} {r}) (- ({f} (- {l}) {r})))")
                        } else if neg_r && (self.raw_body || !is_div || safe_neg) {
                            if is_div {
                                format!(
                                    "(ite (>= {l} 0) (- (div {l} (- {r}))) (div (- {l}) (- {r})))"
                                )
                            } else {
                                format!(
                                    "(ite (>= {l} 0) (mod {l} (- {r})) (- (mod (- {l}) (- {r}))))"
                                )
                            }
                        } else if self.raw_body {
                            let f = if is_div { "sdiv" } else { "srem" };
                            format!("(_{f}{bits}_nz {l} {r})")
                        } else if self.logic == SmtLogic::Lia {
                            let c = if is_i64 {
                                const_i64(rhs).expect("non-constant div uses Nia/Bv")
                            } else {
                                const_i32(rhs).expect("non-constant div uses Nia/Bv") as i64
                            };
                            if is_div {
                                if c == 0 {
                                    "0".to_string()
                                } else if c == -1 {
                                    format!("(_neg{bits} {l})")
                                } else if c > 0 {
                                    format!("(ite (>= {l} 0) (div {l} {c}) (- (div (- {l}) {c})))")
                                } else {
                                    let ac = -(c as i128);
                                    format!(
                                        "(ite (>= {l} 0) (- (div {l} {ac})) (div (- {l}) {ac}))"
                                    )
                                }
                            } else if c == 0 || c == -1 {
                                "0".to_string()
                            } else {
                                let ac = (c as i128).abs();
                                format!("(ite (>= {l} 0) (mod {l} {ac}) (- (mod (- {l}) {ac})))")
                            }
                        } else {
                            let f = if is_div { "sdiv" } else { "srem" };
                            format!("(_{f}{bits} {l} {r})")
                        };
                        let res = self.def_num(is_i64, &e);
                        let safe_div = pos || pos_r || neg_r && (!is_div || safe_neg);
                        if self.raw_body && !safe_div {
                            let min_s = if is_i64 {
                                "(- 9223372036854775808)"
                            } else {
                                "(- 2147483648)"
                            };
                            self.push_ob(&self.exec_path.clone(), &format!("(and (not (= {r} 0)) (not (and (= {l} {min_s}) (= {r} (- 1)))))"));
                        }
                        res
                    }
                    _ => unreachable!(),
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
        if self.prog.resolve_callee(unit, callee).is_none()
            && crate::check::is_i64_mul_div_builtin(callee)
        {
            if self.error.is_some() {
                return SmtVal::I64(self.i64_const(0));
            }
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(self.eval_expr(unit, env, a).as_scalar().to_string());
            }
            if vals.len() != 3 {
                self.set_error(format!("cairn builtin `{callee}` expects 3 arguments"));
                return SmtVal::I64(self.i64_const(0));
            }
            let is_ceil = callee == "i64_mul_div_ceil";
            let expr = if self.logic.is_int() {
                let a_iv = self.iv_of_with(unit, env, &self.intervals, &args[0]);
                let b_iv = self.iv_of_with(unit, env, &self.intervals, &args[1]);
                let c_iv = self.iv_of_with(unit, env, &self.intervals, &args[2]);
                let (a, b, c) = (&vals[0], &vals[1], &vals[2]);
                if matches!(c_iv, Some((lo, _)) if lo >= 1) {
                    let body = if is_ceil {
                        format!("(div (+ (* {a} {b}) (- {c} 1)) {c})")
                    } else {
                        format!("(div (* {a} {b}) {c})")
                    };
                    match muldiv_quotient_iv(a_iv, b_iv, c_iv, is_ceil) {
                        Some((lo, hi)) if lo >= I64_RANGE.0 && hi <= I64_RANGE.1 => body,
                        _ => format!("(_clamp64 {body})"),
                    }
                } else {
                    let f = if is_ceil {
                        "_muldiv_ceil64"
                    } else {
                        "_muldiv_floor64"
                    };
                    format!("({f} {a} {b} {c})")
                }
            } else {
                smt_muldiv_bv_expr(is_ceil, &vals[0], &vals[1], &vals[2])
            };
            return SmtVal::I64(self.def_i64(&expr));
        }
        let saved = (
            self.collect_branches,
            self.path_cond.clone(),
            self.path_param_ok,
            self.ret_param_ok,
        );
        self.collect_branches = false;
        let result = self.eval_call_inner(unit, env, callee, args);
        (
            self.collect_branches,
            self.path_cond,
            self.path_param_ok,
            self.ret_param_ok,
        ) = saved;
        result
    }

    fn eval_stub(&mut self, unit: &Unit, op: &OpDecl, env: &BTreeMap<String, SmtVal>) -> SmtVal {
        let ret_ty = self.prog.resolve_type(unit, &op.ret).expect("ret ty");
        let id = self.next_id;
        self.next_id += 1;
        let sym = format!("$stub${id}");
        let mut w = SmtWriter::new(&mut self.decls, &mut self.caps);
        let res = declare_param(
            self.prog,
            unit,
            &op.name,
            &[sym],
            &ret_ty,
            self.logic,
            &mut w,
            None,
        );
        let v = match res {
            Ok(v) => v,
            Err(e) => {
                self.set_error(e);
                return self.default_val(&ret_ty);
            }
        };
        let mut renv = env.clone();
        renv.insert("out".to_string(), v.clone());
        for r in &op.rules {
            let w = self.eval_expr(unit, &renv, &r.when).as_scalar().to_string();
            let a = self
                .eval_expr(unit, &renv, &r.assert)
                .as_scalar()
                .to_string();
            self.append_decl(&format!("(assert (=> {w} {a}))\n"));
        }
        v
    }

    fn eval_call_inner(
        &mut self,
        unit: &Unit,
        env: &BTreeMap<String, SmtVal>,
        callee: &str,
        args: &[Expr],
    ) -> SmtVal {
        let (mut cur_unit, mut cur_op) = call_target(self.prog, unit, callee);
        if self.error.is_some() {
            let ret_ty = self
                .prog
                .resolve_type(cur_unit, &cur_op.ret)
                .expect("ret ty");
            return self.default_val(&ret_ty);
        }
        let mut call_env = BTreeMap::new();
        for (p, a) in cur_op.params.iter().zip(args) {
            call_env.insert(p.name.clone(), self.eval_expr(unit, env, a));
        }
        let mut pending: Vec<(bool, String, String)> = Vec::new();
        let mut hit = false;
        let (v, obs) = loop {
            if self.error.is_some() {
                let ret_ty = self
                    .prog
                    .resolve_type(cur_unit, &cur_op.ret)
                    .expect("ret ty");
                break (self.default_val(&ret_ty), Vec::new());
            }
            let mut arg_sig = String::new();
            for p in &cur_op.params {
                if let Some(v) = call_env.get(&p.name) {
                    let _ = write!(arg_sig, "{};", smt_val_key(v));
                }
            }
            let key = (
                self.raw_body,
                format!("{}.{}", cur_unit.name, cur_op.name),
                arg_sig,
            );
            if let Some((cached, obs)) = self.call_cache.get(&key).cloned() {
                hit = true;
                break (cached, obs);
            }
            pending.push(key);
            if cur_op.is_contract_stub {
                break (self.eval_stub(cur_unit, cur_op, &call_env), Vec::new());
            }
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
                && self.prog.resolve_callee(cur_unit, next_callee).is_some()
            {
                let (next_unit, next_op) = call_target(self.prog, cur_unit, next_callee);
                let mut next_env = BTreeMap::new();
                for (p, a) in next_op.params.iter().zip(next_args) {
                    next_env.insert(p.name.clone(), self.eval_expr(cur_unit, &call_env, a));
                }
                cur_unit = next_unit;
                cur_op = next_op;
                call_env = next_env;
                continue;
            }
            let v = self.eval_op_body(cur_unit, cur_op, call_env);
            let obs = self.last_op_obs.take().unwrap_or_default();
            break (v, obs);
        };
        if self.error.is_none() {
            for key in pending {
                self.call_cache.insert(key, (v.clone(), obs.clone()));
            }
            if hit {
                let path = self.exec_path.clone();
                for ob in &obs {
                    self.push_ob(&path, ob);
                }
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
        let saved_iv = std::mem::take(&mut self.intervals);
        let saved_path = std::mem::replace(&mut self.exec_path, "true".to_string());
        let saved_br = std::mem::replace(&mut self.branch_returned, "false".to_string());
        let saved_ob = std::mem::take(&mut self.nowrap_obligs);
        self.intervals.clear();
        for p in &op.params {
            seed_iv(&mut self.intervals, &p.name, &env[&p.name]);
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
        let local_obs = std::mem::take(&mut self.nowrap_obligs);
        self.nowrap_obligs = saved_ob;
        self.intervals = saved_iv;
        self.exec_path = saved_path;
        self.branch_returned = saved_br;
        self.last_op_obs = Some(local_obs.clone());
        let path = self.exec_path.clone();
        for ob in &local_obs {
            self.push_ob(&path, ob);
        }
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
            let stmt_path = self.exec_path.clone();
            let active = self.branch_cond(&stmt_path, returned, true);
            self.exec_path = active.clone();
            match stmt {
                Stmt::Let { name, expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    self.record_var_ivs(name, unit, env, expr, &v);
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { name, expr, .. } => {
                    let new_v = self.eval_expr(unit, env, expr);
                    self.record_var_ivs(name, unit, env, expr, &new_v);
                    env.insert(name.clone(), new_v);
                    assigned.insert(name.clone());
                }
                Stmt::Return { expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    let act = self.branch_cond("true", returned, true);
                    *ret_val = self.ite_val(&act, &v, ret_val);
                    *returned = "true".to_string();
                    self.branch_returned = "true".to_string();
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
                    let outer_record = self.record_branches;
                    let c_branch = if self.raw_body
                        && self.collect_branches
                        && outer_record
                        && expr_param_only(cond)
                    {
                        let saved_rb = self.raw_body;
                        self.raw_body = false;
                        let ce = self.eval_expr(unit, env, cond).as_scalar().to_string();
                        self.raw_body = saved_rb;
                        ce
                    } else {
                        c.clone()
                    };
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    let outer_path = self.path_cond.clone();
                    let outer_path_ok = self.path_param_ok;
                    let outer_ret_ok = self.ret_param_ok;
                    let cond_param = expr_param_only(cond);
                    let reachable_ok = outer_path_ok && outer_ret_ok && cond_param;
                    let mut then_path = outer_path.clone();
                    let mut else_path = outer_path.clone();
                    if self.collect_branches && outer_record && reachable_ok {
                        let reachable =
                            self.branch_cond(&outer_path, &self.branch_returned.clone(), true);
                        if !then_body.is_empty() {
                            let q = self.branch_cond(&reachable, &c_branch, false);
                            self.branch_checks.push(BranchCheck {
                                line: span.line,
                                kind: "then",
                                sym: q.clone(),
                            });
                            then_path = q;
                        }
                        if !else_body.is_empty() {
                            let q = self.branch_cond(&reachable, &c_branch, true);
                            self.branch_checks.push(BranchCheck {
                                line: span.line,
                                kind: "else",
                                sym: q.clone(),
                            });
                            else_path = q;
                        }
                    }
                    let outer_iv = self.intervals.clone();
                    let outer_br = self.branch_returned.clone();
                    let mut t_env = env.clone();
                    let mut t_ret = returned.clone();
                    let mut t_val = ret_val.clone();
                    let mut t_assigned = BTreeSet::new();
                    self.path_cond = then_path;
                    self.path_param_ok = reachable_ok;
                    self.ret_param_ok = outer_ret_ok;
                    let mut t_iv0 = outer_iv.clone();
                    self.refine_into(unit, env, &mut t_iv0, cond, true);
                    self.intervals = t_iv0;
                    self.branch_returned = outer_br.clone();
                    self.exec_path = self.branch_cond(&active, &c, false);
                    self.exec_stmts(
                        unit,
                        then_body,
                        &mut t_env,
                        &mut t_ret,
                        &mut t_val,
                        &mut t_assigned,
                    );
                    let t_ret_param = self.ret_param_ok;
                    let t_iv = self.intervals.clone();
                    let t_br = self.branch_returned.clone();
                    let mut e_env = env.clone();
                    let mut e_ret = returned.clone();
                    let mut e_val = ret_val.clone();
                    let mut e_assigned = BTreeSet::new();
                    self.path_cond = else_path;
                    self.path_param_ok = reachable_ok;
                    self.ret_param_ok = outer_ret_ok;
                    let mut e_iv0 = outer_iv.clone();
                    self.refine_into(unit, env, &mut e_iv0, cond, false);
                    self.intervals = e_iv0;
                    self.branch_returned = outer_br;
                    self.exec_path = self.branch_cond(&active, &c, true);
                    self.exec_stmts(
                        unit,
                        else_body,
                        &mut e_env,
                        &mut e_ret,
                        &mut e_val,
                        &mut e_assigned,
                    );
                    let e_ret_param = self.ret_param_ok;
                    let e_iv = self.intervals.clone();
                    let e_br = self.branch_returned.clone();
                    self.path_cond = outer_path;
                    self.path_param_ok = outer_path_ok;
                    self.record_branches = outer_record;
                    for k in &outer_keys {
                        if t_assigned.contains(k) || e_assigned.contains(k) {
                            let merged = if t_ret == "true" && e_ret != "true" {
                                e_env[k].clone()
                            } else if e_ret == "true" && t_ret != "true" {
                                t_env[k].clone()
                            } else {
                                self.ite_val(&c, &t_env[k], &e_env[k])
                            };
                            env.insert(k.clone(), merged);
                            assigned.insert(k.clone());
                        }
                    }
                    *ret_val = self.ite_val(&c, &t_val, &e_val);
                    let ret_constant = (t_ret == "true" && e_ret == "true")
                        || (t_ret == "false" && e_ret == "false");
                    *returned = self.merge_ret_bool(&c, &t_ret, &e_ret);
                    self.branch_returned = if self.raw_body && self.collect_branches {
                        self.merge_ret_bool(&c_branch, &t_br, &e_br)
                    } else {
                        returned.clone()
                    };
                    self.intervals.clear();
                    for k in outer_iv.keys() {
                        let (a, b) = (t_iv.get(k).copied(), e_iv.get(k).copied());
                        let pick = if t_ret == "true" && e_ret != "true" {
                            b
                        } else if e_ret == "true" && t_ret != "true" {
                            a
                        } else {
                            match (a, b) {
                                (Some(x), Some(y)) => Some((x.0.min(y.0), x.1.max(y.1))),
                                (x, y) => x.or(y),
                            }
                        };
                        if let Some(iv) = pick {
                            self.intervals.insert(k.clone(), iv);
                        }
                    }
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
                    let outer_iv = self.intervals.clone();
                    let outer_br = self.branch_returned.clone();
                    let mut arm_results = Vec::with_capacity(arms.len());
                    let mut prior_conds: Vec<String> = Vec::new();
                    for arm in arms {
                        let cond = if arm
                            .patterns
                            .iter()
                            .any(|p| matches!(p, MatchPat::Wildcard { .. }))
                        {
                            None
                        } else {
                            let mut eqs: Vec<String> = arm
                                .patterns
                                .iter()
                                .filter_map(|pat| {
                                    let (disc, _) = self
                                        .prog
                                        .resolve_match_pattern(unit, &enum_unit, &enum_name, pat)
                                        .ok()
                                        .flatten()?;
                                    let d = self.i32_const(disc as i32);
                                    Some(self.def_bool(&format!("(= {scrut_sym} {d})")))
                                })
                                .collect();
                            Some(if eqs.is_empty() {
                                "false".to_string()
                            } else if eqs.len() == 1 {
                                eqs.remove(0)
                            } else {
                                self.def_bool(&format!("(or {})", eqs.join(" ")))
                            })
                        };
                        let arm_path = match &cond {
                            Some(c) => self.branch_cond(&active, c, false),
                            None if prior_conds.is_empty() => active.clone(),
                            None => {
                                let prior = if prior_conds.len() == 1 {
                                    prior_conds[0].clone()
                                } else {
                                    self.def_bool(&format!("(or {})", prior_conds.join(" ")))
                                };
                                self.branch_cond(&active, &prior, true)
                            }
                        };
                        if let Some(c) = &cond {
                            prior_conds.push(c.clone());
                        }
                        self.path_param_ok = outer_path_ok;
                        self.ret_param_ok = outer_ret_ok;
                        self.intervals = outer_iv.clone();
                        self.branch_returned = outer_br.clone();
                        self.exec_path = arm_path;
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
                        arm_results.push((
                            cond,
                            a_env,
                            a_ret,
                            a_val,
                            a_assigned,
                            self.intervals.clone(),
                        ));
                    }
                    let non_ret: Vec<&BTreeMap<String, (i128, i128)>> = arm_results
                        .iter()
                        .filter(|a| a.2 != "true")
                        .map(|a| &a.5)
                        .collect();
                    let mut merged_iv = outer_iv.clone();
                    if let Some((first, rest)) = non_ret.split_first() {
                        for k in outer_iv.keys() {
                            let mut v = first.get(k).copied();
                            for arm in rest {
                                if let (Some(cur), Some(a)) = (v, arm.get(k)) {
                                    v = Some((cur.0.min(a.0), cur.1.max(a.1)));
                                }
                            }
                            if let Some(v) = v {
                                merged_iv.insert(k.clone(), v);
                            }
                        }
                    }
                    self.intervals = merged_iv;
                    let (_, mut acc_env, mut acc_ret, mut acc_val, mut acc_assigned, _) =
                        arm_results.pop().expect("match has at least one arm");
                    for (cond_opt, a_env, a_ret, a_val, a_assigned, _) in
                        arm_results.into_iter().rev()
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
                        acc_ret = self.merge_ret_bool(&c, &a_ret, &acc_ret);
                    }
                    for k in &outer_keys {
                        if acc_assigned.contains(k) {
                            env.insert(k.clone(), acc_env[k].clone());
                            assigned.insert(k.clone());
                        }
                    }
                    *ret_val = acc_val;
                    *returned = acc_ret;
                    self.branch_returned = returned.clone();
                    self.path_param_ok = outer_path_ok;
                    self.ret_param_ok = false;
                }
            }
            self.exec_path = stmt_path;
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
             (define-fun _mul32 ((a Int) (b Int)) Int (let ((p (* a b))) (ite (_in32 p) p (- (mod (+ p 2147483648) 4294967296) 2147483648))))\n\
             (define-fun _sdiv32 ((a Int) (b Int)) Int (ite (= b 0) 0 (ite (and (= a (- 2147483648)) (= b (- 1))) (- 2147483648) (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))))\n\
             (define-fun _srem32 ((a Int) (b Int)) Int (ite (or (= b 0) (and (= a (- 2147483648)) (= b (- 1)))) 0 (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab))))))\n\
             (define-fun _sdiv32_nz ((a Int) (b Int)) Int (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))\n\
             (define-fun _srem32_nz ((a Int) (b Int)) Int (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab)))))\n\
             (define-fun _in64 ((x Int)) Bool (and (>= x (- 9223372036854775808)) (<= x 9223372036854775807)))\n\
             (define-fun _wrap64 ((x Int)) Int (ite (>= x 9223372036854775808) (- x 18446744073709551616) (ite (< x (- 9223372036854775808)) (+ x 18446744073709551616) x)))\n\
             (define-fun _add64 ((a Int) (b Int)) Int (_wrap64 (+ a b)))\n\
             (define-fun _sub64 ((a Int) (b Int)) Int (_wrap64 (- a b)))\n\
             (define-fun _neg64 ((a Int)) Int (ite (= a (- 9223372036854775808)) (- 9223372036854775808) (- a)))\n\
             (define-fun _mul64 ((a Int) (b Int)) Int (- (mod (+ (* a b) 9223372036854775808) 18446744073709551616) 9223372036854775808))\n\
             (define-fun _sdiv64 ((a Int) (b Int)) Int (ite (= b 0) 0 (ite (and (= a (- 9223372036854775808)) (= b (- 1))) (- 9223372036854775808) (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))))\n\
             (define-fun _srem64 ((a Int) (b Int)) Int (ite (or (= b 0) (and (= a (- 9223372036854775808)) (= b (- 1)))) 0 (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab))))))\n\
             (define-fun _sdiv64_nz ((a Int) (b Int)) Int (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))\n\
             (define-fun _srem64_nz ((a Int) (b Int)) Int (let ((ab (ite (> b 0) b (- b)))) (ite (>= a 0) (mod a ab) (- (mod (- a) ab)))))\n\
             (define-fun _clamp64 ((x Int)) Int (ite (> x 9223372036854775807) 9223372036854775807 (ite (< x (- 9223372036854775808)) (- 9223372036854775808) x)))\n\
             (define-fun _muldiv_floor64 ((a Int) (b Int) (c Int)) Int (ite (= c 0) 0 (_clamp64 (ite (> c 0) (div (* a b) c) (div (- (* a b)) (- c))))))\n\
             (define-fun _muldiv_ceil64 ((a Int) (b Int) (c Int)) Int (ite (= c 0) 0 (_clamp64 (ite (> c 0) (div (+ (* a b) (- c 1)) c) (div (+ (- (* a b)) (- (- c) 1)) (- c))))))\n",
        ),
    }
}

struct SmtScript {
    header: String,
    decls: String,
    groups: Vec<Vec<String>>,
    use_probe: bool,
    bv_tactic: bool,
    top_level: bool,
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
    raw_has_obligs: Vec<bool>,
}

const RAW_FALLBACK_MARKER: &str = "RAW_BODY_INCONCLUSIVE";
const SMT_TIMEOUT_HINT: &str = "\n  hint: avoid long repeat loops over 64-bit arithmetic; prefer closed-form base-split (q = a / K; r = a % K) or explicit overflow/range guards";

fn probe_timeout_ms(timeout_ms: u64, solver: &SmtSolver) -> u64 {
    if timeout_ms >= 5000 {
        if solver.name == "z3" && find_bv_solver(solver).is_some() {
            500
        } else {
            (timeout_ms / 5).clamp(2000, 3000)
        }
    } else {
        timeout_ms
    }
}

fn smt_statuses(raw: &str) -> Vec<String> {
    raw.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect()
}

fn push_query(out: &mut String, solver: &SmtSolver, timeout_ms: u64, q: &str, bv_tactic: bool) {
    out.push_str("(push 1)\n");
    if !q.is_empty() {
        out.push_str(q);
        out.push('\n');
    }
    if solver.name == "z3" {
        let _ = writeln!(out, "(set-option :timeout {timeout_ms})");
    }
    let checks = [
        "(check-sat)\n",
        "(check-sat-using (then simplify solve-eqs smt))\n",
    ];
    out.push_str(checks[(solver.name == "z3" && bv_tactic) as usize]);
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
        let q_timeout = if script.use_probe {
            probe_timeout_ms(timeout_ms, solver)
        } else {
            timeout_ms
        };
        if reset && script.top_level && !script.use_probe && !script.bv_tactic {
            for group in &script.groups {
                for q in group {
                    if !first {
                        out.push_str("(reset)\n");
                    }
                    out.push_str(&script.header);
                    out.push_str(&script.decls);
                    first = false;
                    if !q.is_empty() {
                        out.push_str(q);
                        out.push('\n');
                    }
                    let _ = writeln!(out, "(set-option :timeout {q_timeout})");
                    out.push_str("(check-sat)\n");
                    queries += 1;
                }
            }
            continue;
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
                push_query(&mut out, solver, q_timeout, q, script.bv_tactic);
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
    raw_ok: bool,
) -> Result<OpSmtPlan, String> {
    let raw = raw_ok
        && logic == SmtLogic::Nia
        && record_branches
        && op
            .rules
            .iter()
            .all(|r| !expr_references_ident(&r.when, "out"));
    let mut header = smt_header_for_logic(logic);
    if raw {
        header = header.replacen(
            "(set-logic QF_NIA)\n",
            "(set-logic QF_NIA)\n(set-option :smt.arith.nl.grobner false)\n(set-option :smt.arith.nl.horner false)\n",
            1,
        );
    }
    let mut param_leaves = Vec::new();
    let mut env = BTreeMap::new();
    let mut builder = SmtBuilder::new(prog, logic);
    builder.collect_branches = record_branches;
    builder.raw_body = raw;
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
    let raw_obligs = std::mem::take(&mut builder.nowrap_obligs);
    builder.raw_body = false;
    builder.intervals.clear();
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
    let mut raw_has_obligs = Vec::with_capacity(rule_checks.len());
    for (line, when_sym, assert_sym, fresh_when_sym, fresh_assert_sym) in &rule_checks {
        let has_obs = raw && !raw_obligs.is_empty();
        let mut sound = format!("(assert (and {when_sym} (not {assert_sym})))");
        let mut nowrap = String::new();
        if has_obs {
            sound = format!("(assert {when_sym})\n(assert (not {assert_sym}))");
            for ob in &raw_obligs {
                let _ = write!(sound, "\n(assert {ob})");
            }
            let all_ob = conjoin_syms(&raw_obligs);
            nowrap = format!("(assert {when_sym})\n(assert (not {all_ob}))");
        }
        let mut g = vec![
            sound,
            format!("(assert {when_sym})"),
            format!("(assert (and {fresh_when_sym} (not {fresh_assert_sym})))"),
        ];
        if raw {
            if has_obs {
                g.push(nowrap);
            }
            raw_has_obligs.push(has_obs);
        }
        groups.push(g);
        rules.push((*line, when_sym.clone(), assert_sym.clone()));
    }
    let mut branch_group = Vec::new();
    let mut branches = Vec::new();
    for b in &builder.branch_checks {
        branch_group.push(format!("(assert {})", b.sym));
        branches.push((b.line, b.kind));
    }
    if !branch_group.is_empty() {
        groups.push(branch_group);
    }
    Ok(OpSmtPlan {
        script: SmtScript {
            header,
            decls: builder.decls,
            groups,
            use_probe: raw,
            bv_tactic: logic == SmtLogic::Bv,
            top_level: logic == SmtLogic::Nia && !raw,
        },
        rules,
        branches,
        param_leaves,
        out_leaves,
        raw_has_obligs,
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
    let (lab, sn, un, on) = (
        logic.label(),
        &solver.name,
        unit.name.as_str(),
        op.name.as_str(),
    );
    let counterexample = |idx: usize,
                          line: usize,
                          when_sym: &str,
                          assert_sym: &str,
                          timeout_ms: u64| {
        let mut q = format!(
            "{}{}\n(assert (and {when_sym} (not {assert_sym})))\n",
            plan.script.header, plan.script.decls
        );
        emit_check_sat(&mut q, solver, timeout_ms);
        let mut syms: Vec<String> = plan
            .param_leaves
            .iter()
            .map(|(_, s, _)| s.clone())
            .collect();
        syms.extend(plan.out_leaves.iter().map(|(_, s, _)| s.clone()));
        if !syms.is_empty() {
            let _ = writeln!(q, "(get-value ({}))", syms.join(" "));
        }
        let witness_out = run_smt_solver(solver, &q, timeout_ms).unwrap_or_default();
        let witness = format_witness(prog, &witness_out, &plan.param_leaves, &plan.out_leaves);
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\nCOUNTEREXAMPLE: rule #{idx} violated (line {line}, SMT {lab} / {sn})\n  op: {un}.{on}\n  domain: smt_{} (full integer domain)\n{witness}",
            lab.to_ascii_lowercase()
        )
    };
    let vacuous = |idx: usize, line: usize| {
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\nVACUOUS RULE: rule #{idx} precondition is unsatisfiable (line {line}, SMT {lab} / {sn})\n  op: {un}.{on}\n  reason: `when` predicate can never hold for any input, so this rule proved nothing"
        )
    };
    let tautological = |idx: usize, line: usize| {
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\nTAUTOLOGICAL RULE: rule #{idx} assertion is unconditionally true (line {line}, SMT {lab} / {sn})\n  op: {un}.{on}\n  reason: `assert` holds for all inputs independent of `out`, so this rule proved nothing\n  hint: the assertion must constrain the returned `out` (e.g. `out >= 0` or `out == f(x)`), not hold for arbitrary unconstrained `out`"
        )
    };
    let dead_branch = |line: usize, kind: &str| {
        format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n\nDEAD BRANCH: unreachable `{kind}` branch of `if` at line {line} in op `{un}.{on}` is unsatisfiable (SMT {lab} / {sn})\n  reason: path condition (prior returns && branch guard) can never hold for any input"
        )
    };
    let raw_inconcl = |timeout_ms: u64, reason: &str| {
        format!(
            "SMT solver `{sn}` ({lab}, timeout={timeout_ms}ms) {RAW_FALLBACK_MARKER}: raw-body probe inconclusive for `{un}.{on}` ({reason}); override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}"
        )
    };
    let base_timeout = smt_timeout_ms();
    let timeout_ms = if plan.script.use_probe {
        probe_timeout_ms(base_timeout, solver)
    } else {
        base_timeout
    };
    let timeout_err = |phase: &str, idx: usize, line: usize, other: &str| {
        format!(
            "SMT solver `{sn}` ({lab}, timeout={timeout_ms}ms) timed out or returned `{other}` for `{un}.{on}` rule #{idx} {phase} check (line {line}); override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}"
        )
    };
    let mut st_it = statuses.iter().map(String::as_str);
    let mut take = || st_it.next().unwrap_or("timeout");
    if !plan.raw_has_obligs.is_empty() {
        let mut inconcl: Option<String> = None;
        for (idx, &has_ob) in plan.raw_has_obligs.iter().enumerate() {
            let (line, when_sym, assert_sym) = &plan.rules[idx];
            let (sound_st, vac_st, taut_st) = (take(), take(), take());
            let nowrap_st = if has_ob { Some(take()) } else { None };
            if vac_st == "unsat" {
                return Err(vacuous(idx, *line));
            }
            if taut_st == "unsat" {
                return Err(tautological(idx, *line));
            }
            let nowrap_ok = matches!(nowrap_st, None | Some("unsat"));
            if nowrap_ok && sound_st == "sat" {
                return Err(counterexample(idx, *line, when_sym, assert_sym, timeout_ms));
            }
            if inconcl.is_none()
                && (sound_st != "unsat" || !nowrap_ok || vac_st != "sat" || taut_st != "sat")
            {
                inconcl = Some(format!(
                    "rule #{idx}: sound={sound_st}, vacuity={vac_st}, tautology={taut_st}, nowrap={}",
                    nowrap_st.unwrap_or("skipped")
                ));
            }
        }
        if let Some(reason) = inconcl {
            return Err(raw_inconcl(timeout_ms, &reason));
        }
        for (line, kind) in &plan.branches {
            match take() {
                "sat" => {}
                "unsat" => return Err(dead_branch(*line, kind)),
                other => {
                    return Err(raw_inconcl(
                        timeout_ms,
                        &format!("branch check line {line} returned {other}"),
                    ));
                }
            }
        }
        return Ok(());
    }
    for (idx, (line, when_sym, assert_sym)) in plan.rules.iter().enumerate() {
        match take() {
            "unsat" => {}
            "sat" => return Err(counterexample(idx, *line, when_sym, assert_sym, timeout_ms)),
            other => return Err(timeout_err("soundness", idx, *line, other)),
        }
        match take() {
            "sat" => {}
            "unsat" => return Err(vacuous(idx, *line)),
            other => return Err(timeout_err("vacuity", idx, *line, other)),
        }
        match take() {
            "sat" => {}
            "unsat" => return Err(tautological(idx, *line)),
            other => return Err(timeout_err("tautology", idx, *line, other)),
        }
    }
    for (line, kind) in &plan.branches {
        match take() {
            "sat" => {}
            "unsat" => return Err(dead_branch(*line, kind)),
            other => {
                return Err(format!(
                    "SMT solver `{sn}` ({lab}, timeout={timeout_ms}ms) timed out or returned `{other}` for `{un}.{on}` dead-branch check (line {line}); override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}"
                ));
            }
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
    verify_op_smt_exact(prog, unit, op, solver, logic, None)
}

fn verify_op_smt_exact(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    cancel: Option<&AtomicBool>,
) -> Result<(), String> {
    let mut plan = encode_op_smt(prog, unit, op, logic, true, false)?;
    plan.script.top_level = false;
    let timeout_ms = smt_timeout_ms();
    let (text, _) = build_plan_script(solver, timeout_ms, &[&plan.script]);
    if smt_cache_get(solver, &text).is_some_and(|body| body.is_empty()) {
        return Ok(());
    }
    let raw = run_smt_solver_raw_cancel(solver, &text, timeout_ms, cancel)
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
        cmd.args(["--lang", "smt2", "--produce-models"])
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

fn batch_timeout_budgets(
    script: &str,
    per_query_timeout_ms: u64,
    solver_name: &str,
) -> (u64, Duration) {
    let queries = if solver_name == "bitwuzla" {
        1
    } else {
        script.matches("(check-sat").count().max(1) as u64
    };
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
    cancel: Option<&AtomicBool>,
) -> Result<Option<Vec<u8>>, String> {
    loop {
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            return Ok(None);
        }
        let now = Instant::now();
        if now >= deadline {
            return Ok(None);
        }
        let wait_for = (deadline - now).min(Duration::from_millis(5));
        match rx.recv_timeout(wait_for) {
            Ok(buf) => return Ok(Some(buf)),
            Err(RecvTimeoutError::Timeout) => continue,
            Err(RecvTimeoutError::Disconnected) => {
                let _ = terminate_child(child);
                return Err(format!("`{program}` pipe reader panicked"));
            }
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
#[cfg(test)]
fn run_command_with_watchdog(
    cmd: Command,
    stdin_data: Option<&[u8]>,
    timeout: Duration,
) -> Result<WatchedOutput, String> {
    run_command_with_watchdog_cancel(cmd, stdin_data, timeout, None)
}

fn run_command_with_watchdog_cancel(
    mut cmd: Command,
    stdin_data: Option<&[u8]>,
    timeout: Duration,
    cancel: Option<&AtomicBool>,
) -> Result<WatchedOutput, String> {
    let program = cmd.get_program().to_string_lossy().into_owned();
    if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
        return Err(format!("`{program}` cancelled"));
    }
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

    let Some(stdout) = recv_pipe_by_deadline(stdout_rx, deadline, &mut child, &program, cancel)?
    else {
        return timeout_output(&mut child);
    };
    let Some(stderr) = recv_pipe_by_deadline(stderr_rx, deadline, &mut child, &program, cancel)?
    else {
        return timeout_output(&mut child);
    };
    // Keep the leader unreaped until stdin also reaches a terminal state so a
    // descendant holding stdin open cannot outlive the watchdog or risk PGID reuse.
    let stdin_err = if let Some(rx) = stdin_rx {
        loop {
            if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
                return timeout_output(&mut child);
            }
            let now = Instant::now();
            if now >= deadline {
                return timeout_output(&mut child);
            }
            match rx.recv_timeout((deadline - now).min(Duration::from_millis(5))) {
                Ok(Ok(())) => break None,
                Ok(Err(e)) => break Some(e),
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => {
                    let _ = terminate_child(&mut child);
                    return Err(format!("`{program}` stdin writer panicked"));
                }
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
                if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) || now >= deadline {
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
    run_smt_solver_raw_cancel(solver, script, timeout_ms, None)
}

fn run_smt_solver_raw_cancel(
    solver: &SmtSolver,
    script: &str,
    timeout_ms: u64,
    cancel: Option<&AtomicBool>,
) -> Result<String, String> {
    let (solver_budget_ms, watchdog) = batch_timeout_budgets(script, timeout_ms, solver.name);
    let out = run_command_with_watchdog_cancel(
        solver_command(solver, solver_budget_ms),
        Some(script.as_bytes()),
        watchdog,
        cancel,
    )
    .map_err(|e| format!("SMT solver `{}`: {e}", solver.name))?;
    if out.timed_out {
        return Err(format!(
            "SMT solver `{}` exceeded wall-clock timeout of {}ms and was killed; override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}",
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
    logic: SmtLogic,
    checks: Vec<(usize, usize, String)>,
    pre_syms: Vec<String>,
    post_syms: Vec<String>,
    init_leaves: Vec<ParamLeaf>,
    states: Vec<SmtVal>,
    act_syms: Vec<String>,
    step_arg_leaves: Vec<Vec<Vec<(String, String, ResolvedType)>>>,
}

type ProtoOpRef<'a> = (&'a Unit, &'a OpDecl);

fn encode_proto_transition(
    builder: &mut SmtBuilder<'_>,
    header: &mut String,
    steps: &[ProtoOpRef<'_>],
    cur_state: &SmtVal,
    tags: (&str, &str, &str),
    mut arg_leaves: Option<&mut Vec<Vec<ParamLeaf>>>,
) -> Result<(String, SmtVal), String> {
    let (act_name, label_prefix, sym_prefix) = tags;
    let prog = builder.prog;
    let logic = builder.logic;
    let act_sym = {
        let mut w = SmtWriter::new(header, &mut builder.caps);
        declare_action_sym(act_name, steps.len(), logic, &mut w)?
    };
    let mut cands: Vec<SmtVal> = Vec::with_capacity(steps.len());
    for (si, (su, so)) in steps.iter().enumerate() {
        let mut senv = BTreeMap::new();
        senv.insert(so.params[0].name.clone(), cur_state.clone());
        let mut sleaves = Vec::new();
        for p in so.params.iter().skip(1) {
            let pty = prog.resolve_type(su, &p.ty).expect("step param ty");
            let mut w = SmtWriter::new(header, &mut builder.caps);
            let pv = declare_param(
                prog,
                su,
                &format!("{label_prefix}s{si}_{}", p.name),
                &[format!("{sym_prefix}$s{si}"), p.name.clone()],
                &pty,
                logic,
                &mut w,
                arg_leaves.is_some().then_some(&mut sleaves),
            )?;
            senv.insert(p.name.clone(), pv);
        }
        cands.push(builder.eval_op_body(su, so, senv));
        if let Some(out) = arg_leaves.as_deref_mut() {
            out.push(sleaves);
        }
    }
    let mut next_s = cands[steps.len() - 1].clone();
    for si in (0..steps.len() - 1).rev() {
        let cond = builder.def_bool(&format!("(= {act_sym} {})", builder.i32_const(si as i32)));
        next_s = builder.ite_val(&cond, &cands[si], &next_s);
    }
    if let Some(err) = builder.take_error() {
        return Err(err);
    }
    Ok((act_sym, next_s))
}

fn encode_proto_k_induction(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    timeout_ms: u64,
    depth: (usize, Option<usize>, &[usize]),
) -> Result<String, String> {
    let (k, target_inv, lemmas) = depth;
    let (_, steps) = resolve_protocol_parts(prog, unit, proto)?;
    let state_ty = prog.resolve_type(unit, &proto.state_ty).expect("state ty");
    let state_leaves = count_smt_leaves(prog, unit, &state_ty) as u128;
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
    let n_steps = steps.len() as u128;
    let projected = state_leaves
        .saturating_add(
            (k as u128)
                .saturating_mul(n_steps)
                .saturating_mul(step_leaves.max(1)),
        )
        .saturating_add((k as u128).saturating_mul(n_steps))
        .saturating_add(step_leaves);
    if projected > MAX_SMT_FRESH_VARS as u128
        || projected.saturating_mul(32) > MAX_SMT_DECLS_BYTES as u128
    {
        return Err(format!(
            "k-induction unroll (k={k}) needs ~{projected} declarations (hard cap {MAX_SMT_FRESH_VARS} fresh vars / {MAX_SMT_DECLS_BYTES} decl bytes)"
        ));
    }
    let mut header = smt_header_for_logic(logic);
    let mut builder = SmtBuilder::new(prog, logic);
    let u0 = {
        let mut w = SmtWriter::new(&mut header, &mut builder.caps);
        declare_param(
            prog,
            unit,
            &format!("kind{k}_u0"),
            &[format!("$kind{k}$u0")],
            &state_ty,
            logic,
            &mut w,
            None,
        )?
    };
    let mut u_states: Vec<SmtVal> = Vec::with_capacity(k + 1);
    u_states.push(u0);
    for j in 0..k {
        let act_name = format!("_act_kind{k}_{j}");
        let label_prefix = format!("kind{k}_j{j}_");
        let sym_prefix = format!("$kind{k}$j{j}");
        let (_, next_u) = encode_proto_transition(
            &mut builder,
            &mut header,
            &steps,
            &u_states[j],
            (&act_name, &label_prefix, &sym_prefix),
            None,
        )?;
        u_states.push(next_u);
    }
    // Premise states assume `lemmas + {target}` (all invariants when no
    // target); the final state only checks the target (or all).
    let mut all_syms: Vec<String> = Vec::with_capacity(k + 1);
    for (t, u) in u_states.iter().enumerate() {
        let mut env = BTreeMap::new();
        env.insert("state".to_string(), u.clone());
        let mut inv_syms = Vec::with_capacity(proto.invariants.len());
        for (j, inv) in proto.invariants.iter().enumerate() {
            let wanted = match target_inv {
                None => true,
                Some(ii) => j == ii || (t < k && lemmas.contains(&j)),
            };
            if wanted {
                inv_syms.push(
                    builder
                        .eval_expr(unit, &env, &inv.expr)
                        .as_scalar()
                        .to_string(),
                );
            }
        }
        let step_sym = conjoin_syms(&inv_syms);
        if let Some(err) = builder.take_error() {
            return Err(err);
        }
        all_syms.push(step_sym);
    }
    let mut script = String::with_capacity(header.len() + builder.decls.len() + 256);
    script.push_str(&header);
    script.push_str(&builder.decls);
    let mut conjuncts = all_syms[..k].to_vec();
    conjuncts.push(format!("(not {})", all_syms[k]));
    let _ = writeln!(script, "(assert (and {}))", conjuncts.join(" "));
    if logic == SmtLogic::Bv && solver.name == "z3" {
        emit_tactic_check_sat(&mut script, solver, timeout_ms);
    } else {
        emit_check_sat(&mut script, solver, timeout_ms);
    }
    Ok(script)
}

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
        let act_name = format!("_act_{t}");
        let label_prefix = format!("t{t}_");
        let sym_prefix = format!("$step$t{t}");
        let mut per_step_leaves = Vec::with_capacity(steps.len());
        let (act_sym, next_s) = encode_proto_transition(
            &mut builder,
            &mut header,
            &steps,
            &states[t],
            (&act_name, &label_prefix, &sym_prefix),
            Some(&mut per_step_leaves),
        )
        .map_err(&proto_err)?;
        states.push(next_s);
        act_syms.push(act_sym);
        step_arg_leaves.push(per_step_leaves);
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
    let (_, s_ind_next) = encode_proto_transition(
        &mut builder,
        &mut header,
        &steps,
        &s_ind,
        ("_act_ind", "ind_", "$ind"),
        None,
    )
    .map_err(&proto_err)?;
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
            use_probe: false,
            bv_tactic: logic == SmtLogic::Bv,
            top_level: false,
        },
        logic,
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
    plan: &ProtoSmtPlan,
    statuses: &[String],
) -> Result<ProtocolProofRecord, String> {
    finish_proto_smt_cancel(prog, unit, proto, solver, plan, statuses, None)
}

fn finish_proto_smt_cancel(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    plan: &ProtoSmtPlan,
    statuses: &[String],
    cancel: Option<&AtomicBool>,
) -> Result<ProtocolProofRecord, String> {
    let logic = plan.logic;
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
                    "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` invariant `{}` at BMC step {t}/{} (line {}); override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}",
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
                    "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` invariant `{}` tautology probe (line {}); override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}",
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
                "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for protocol `{}.{}` initial-state satisfiability probe; override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}",
                solver.name,
                logic.label(),
                unit.name,
                proto.name
            ));
        }
    }

    let cancelled = || "SMT protocol verification cancelled".to_string();
    // `Some(true)` = unsat (closed), `Some(false)` = sat, `None` = stop.
    let try_kind = |k: usize, target: Option<usize>, lemmas: &[usize]| {
        if is_cancelled(cancel) {
            return Err(cancelled());
        }
        let depth = (k, target, lemmas);
        let Ok(script) =
            encode_proto_k_induction(prog, unit, proto, solver, logic, timeout_ms, depth)
        else {
            return Ok(None);
        };
        match run_smt_solver_raw_cancel(solver, &script, timeout_ms, cancel) {
            _ if is_cancelled(cancel) => Err(cancelled()),
            Ok(raw) => Ok(match smt_statuses(&raw).first().map(String::as_str) {
                Some("unsat") => Some(true),
                Some("sat") => Some(false),
                _ => None,
            }),
            Err(_) => Ok(None),
        }
    };
    let max_k = (proto.bound as usize).min(6);
    let joint_st = statuses.get(plan.checks.len()).map_or("", String::as_str);
    let mut inductive = joint_st == "unsat";
    // Escalate to sound k-induction only when 1-step joint induction returned
    // `sat`; BMC already proved I_all on steps 0..=proto.bound >= 0..=k-1.
    if joint_st == "sat" {
        for k in 2..=max_k {
            match try_kind(k, None, &[])? {
                Some(true) => {
                    inductive = true;
                    break;
                }
                Some(false) => continue,
                None => break,
            }
        }
    }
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
        if is_cancelled(cancel) {
            return Err(cancelled());
        }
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
        let answers = run_smt_solver_raw_cancel(solver, &split, timeout_ms, cancel)?;
        for (inv, status) in invariants
            .iter_mut()
            .zip(answers.lines().map(str::trim).filter(|s| !s.is_empty()))
        {
            if matches!(status, "sat" | "unsat") {
                inv.inductive = status.into();
            }
        }
        // Sound fixpoint lemma-guided k-induction: `proved` only ever holds
        // invariants closed from `proved + {ii}` (never from the `split`
        // precondition over unproved siblings). Each lemma holds for every
        // reachable t by strong induction (BMC base 0..=bound >= 0..k-1), so
        // later invariants may soundly assume it on all k premise states.
        let mut proved: BTreeSet<usize> = BTreeSet::new();
        if proto.invariants.len() > 1 {
            let mut tried_with: Vec<Option<usize>> = vec![None; invariants.len()];
            for _ in 0..invariants.len() {
                let mut progressed = false;
                for ii in 0..invariants.len() {
                    if proved.contains(&ii) || tried_with[ii] == Some(proved.len()) {
                        continue;
                    }
                    tried_with[ii] = Some(proved.len());
                    let lemmas: Vec<usize> = proved.iter().copied().collect();
                    for k in 1..=max_k {
                        match try_kind(k, Some(ii), &lemmas)? {
                            Some(true) => {
                                proved.insert(ii);
                                invariants[ii].inductive = "unsat".into();
                                progressed = true;
                                break;
                            }
                            Some(false) => continue,
                            None => break,
                        }
                    }
                }
                if !progressed {
                    break;
                }
            }
        }
        // All lemmas hold unconditionally and every remaining invariant is
        // 1-step inductive under `pre_all`, so simultaneous induction closes.
        if invariants.iter().all(|inv| inv.inductive == "unsat") {
            inductive = true;
        } else {
            // Without closure a `split`-only result rests on unproved
            // siblings, so it must not be reported as an induction proof.
            for (ii, inv) in invariants.iter_mut().enumerate() {
                if inv.inductive == "unsat" && !proved.contains(&ii) {
                    inv.inductive = "unknown".into();
                }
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
    verify_protocol_smt_with_logic_cancel(prog, unit, proto, solver, logic, None)
}

fn verify_protocol_smt_with_logic_cancel(
    prog: &ResolvedProgram,
    unit: &Unit,
    proto: &ProtocolDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    cancel: Option<&AtomicBool>,
) -> Result<ProtocolProofRecord, String> {
    if is_cancelled(cancel) {
        return Err("SMT protocol verification cancelled".to_string());
    }
    let plan = encode_proto_smt(prog, unit, proto, logic)?;
    let timeout_ms = smt_timeout_ms();
    let (text, _) = build_plan_script(solver, timeout_ms, &[&plan.script]);
    let cache_key = proto_cache_key(&text);
    if let Some(body) = smt_cache_get(solver, &cache_key)
        && let Some(rec) = parse_proto_record_cache(&body, unit, proto, solver, logic)
    {
        return Ok(rec);
    }
    let raw = run_smt_solver_raw_cancel(solver, &text, timeout_ms, cancel).map_err(|e| {
        format!(
            "{e} (while verifying protocol `{}.{}`)",
            unit.name, proto.name
        )
    })?;
    let statuses = smt_statuses(&raw);
    let rec = finish_proto_smt_cancel(prog, unit, proto, solver, &plan, &statuses, cancel)?;
    smt_cache_put(solver, &cache_key, &proto_record_cache(&rec));
    Ok(rec)
}

fn op_body_is_lia(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    memo: &mut BTreeMap<String, bool>,
) -> bool {
    let q = format!("{}.{}", unit.name, op.name);
    if let Some(&v) = memo.get(&q) {
        return v;
    }
    memo.insert(q.clone(), false);
    let OpBody::Native(stmts) = &op.body else {
        return false;
    };
    if !stmts_are_lia(stmts) {
        return false;
    }
    let mut names = Vec::new();
    crate::check::visit_stmt_callees(stmts, &mut |c| names.push(c.to_string()));
    let mut ok = true;
    for name in names {
        let resolved = prog.resolve_callee(unit, &name).and_then(|cq| {
            let cop = prog.find_op(&cq)?;
            let (owner, _) = prog.op_index.get(&cq)?;
            let cu = prog.units.iter().find(|u| &u.name == owner)?;
            Some((cu, cop))
        });
        match resolved {
            Some((cu, cop)) if op_body_is_lia(prog, cu, cop, memo) => {}
            _ => {
                ok = false;
                break;
            }
        }
    }
    memo.insert(q, ok);
    ok
}

fn whens_are_lia(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    let mut memo = BTreeMap::new();
    for r in &op.rules {
        if !expr_is_lia(&r.when) {
            return false;
        }
        let mut names = Vec::new();
        crate::check::visit_expr_callees(&r.when, &mut |c| names.push(c.to_string()));
        for name in names {
            let resolved = prog.resolve_callee(unit, &name).and_then(|cq| {
                let cop = prog.find_op(&cq)?;
                let (owner, _) = prog.op_index.get(&cq)?;
                let cu = prog.units.iter().find(|u| &u.name == owner)?;
                Some((cu, cop))
            });
            match resolved {
                Some((cu, cop)) if op_body_is_lia(prog, cu, cop, &mut memo) => {}
                _ => return false,
            }
        }
    }
    true
}

fn totality_logic(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    lia_memo: &mut BTreeMap<String, bool>,
) -> SmtLogic {
    if op
        .rules
        .iter()
        .any(|r| expr_references_ident(&r.when, "out"))
    {
        return op_preferred_logic(prog, unit, op, solver, lia_memo);
    }
    if solver.name != "z3" {
        return SmtLogic::Bv;
    }
    if whens_are_lia(prog, unit, op) {
        SmtLogic::Lia
    } else {
        SmtLogic::Nia
    }
}

fn encode_op_totality_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    logic: SmtLogic,
) -> Result<OpSmtPlan, String> {
    if op
        .rules
        .iter()
        .any(|r| expr_references_ident(&r.when, "out"))
    {
        return encode_op_smt(prog, unit, op, logic, false, false);
    }
    let mut header = smt_header_for_logic(logic);
    let mut param_leaves = Vec::new();
    let mut env = BTreeMap::new();
    let mut builder = SmtBuilder::new(prog, logic);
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
    let mut rules = Vec::with_capacity(op.rules.len());
    for r in &op.rules {
        let when_sym = builder
            .eval_expr(unit, &env, &r.when)
            .as_scalar()
            .to_string();
        if let Some(err) = builder.take_error() {
            return Err(op_err(err));
        }
        rules.push((r.span.line, when_sym, String::new()));
    }
    Ok(OpSmtPlan {
        script: SmtScript {
            header,
            decls: builder.decls,
            groups: Vec::new(),
            use_probe: false,
            bv_tactic: logic == SmtLogic::Bv,
            top_level: false,
        },
        rules,
        branches: Vec::new(),
        param_leaves,
        out_leaves: Vec::new(),
        raw_has_obligs: Vec::new(),
    })
}

fn totality_query(solver: &SmtSolver, timeout_ms: u64, plan: &OpSmtPlan) -> String {
    let whens: Vec<&str> = plan.rules.iter().map(|(_, w, _)| w.as_str()).collect();
    let mut q = String::with_capacity(plan.script.header.len() + plan.script.decls.len() + 256);
    q.push_str(&plan.script.header);
    q.push_str(&plan.script.decls);
    let covered = if whens.is_empty() {
        "false".to_string()
    } else if whens.len() == 1 {
        whens[0].to_string()
    } else {
        format!("(or {})", whens.join(" "))
    };
    let _ = writeln!(q, "(assert (not {covered}))");
    emit_tactic_check_sat(&mut q, solver, timeout_ms);
    q
}

struct TotalityJob<'a> {
    unit: &'a Unit,
    op: &'a OpDecl,
    logic: SmtLogic,
    plan: OpSmtPlan,
    query: String,
}

type TotalityOutcome = (usize, Result<Option<String>, String>);

fn finish_totality_status(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    job: &TotalityJob<'_>,
    status: &str,
    timeout_ms: u64,
) -> Result<Option<String>, String> {
    match status {
        "unsat" => {
            smt_cache_put(solver, &job.query, "");
            Ok(None)
        }
        "sat" => {
            let syms: Vec<&str> = job
                .plan
                .param_leaves
                .iter()
                .map(|(_, s, _)| s.as_str())
                .collect();
            if syms.is_empty() {
                return Ok(Some(String::new()));
            }
            let mut wq = job.query.clone();
            let _ = writeln!(wq, "(get-value ({}))", syms.join(" "));
            let witness_out = run_smt_solver(solver, &wq, timeout_ms).unwrap_or_default();
            Ok(Some(format_witness(
                prog,
                &witness_out,
                &job.plan.param_leaves,
                &[],
            )))
        }
        other => Err(format!(
            "SMT solver `{}` ({}, timeout={timeout_ms}ms) timed out or returned `{other}` for rule totality check of `{}.{}`; override via CAIRN_SMT_TIMEOUT_MS{SMT_TIMEOUT_HINT}",
            solver.name,
            job.logic.label(),
            job.unit.name,
            job.op.name
        )),
    }
}

fn run_totality_plan_cancel(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    job: &TotalityJob<'_>,
    timeout_ms: u64,
    cancel: Option<&AtomicBool>,
) -> Result<Option<String>, String> {
    if is_cancelled(cancel) {
        return Err(format!(
            "SMT rule totality cancelled (`{}.{}`)",
            job.unit.name, job.op.name
        ));
    }
    let raw = run_smt_solver_raw_cancel(solver, &job.query, timeout_ms, cancel).map_err(|e| {
        format!(
            "{e} (while checking rule totality of `{}.{}`)",
            job.unit.name, job.op.name
        )
    })?;
    if is_cancelled(cancel) {
        return Err(format!(
            "SMT rule totality cancelled (`{}.{}`)",
            job.unit.name, job.op.name
        ));
    }
    let status = smt_statuses(&raw).into_iter().next();
    finish_totality_status(
        prog,
        solver,
        job,
        status.as_deref().unwrap_or("no status"),
        timeout_ms,
    )
}

fn run_totality_plan(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    job: &TotalityJob<'_>,
    timeout_ms: u64,
) -> Result<Option<String>, String> {
    run_totality_plan_cancel(prog, solver, job, timeout_ms, None)
}

fn run_op_totality_once_cancel(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    cancel: Option<&AtomicBool>,
) -> Result<Option<String>, String> {
    if is_cancelled(cancel) {
        return Err(format!(
            "SMT rule totality cancelled (`{}.{}`)",
            unit.name, op.name
        ));
    }
    let plan = encode_op_totality_smt(prog, unit, op, logic)?;
    let timeout_ms = smt_timeout_ms();
    let query = totality_query(solver, timeout_ms, &plan);
    if smt_cache_get(solver, &query).is_some_and(|b| b.is_empty()) {
        return Ok(None);
    }
    let job = TotalityJob {
        unit,
        op,
        logic,
        plan,
        query,
    };
    run_totality_plan_cancel(prog, solver, &job, timeout_ms, cancel)
}

fn run_op_totality_once(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
) -> Result<Option<String>, String> {
    run_op_totality_once_cancel(prog, unit, op, solver, logic, None)
}

fn race_op_totality_nia_bv(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    z3: &SmtSolver,
    bv: &SmtSolver,
) -> Result<Option<String>, String> {
    race_nia_bv(
        z3,
        bv,
        |_| false,
        |sol, log, cancel| run_op_totality_once_cancel(prog, unit, op, sol, log, Some(cancel)),
    )
}

/// Check whether all conditional `rule when` preconditions of `op` cover the
/// full input domain (`>= 1` rule). Returns an uncovered counterexample
/// witness string when the disjunction of preconditions is not total.
pub fn check_op_rule_totality(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
) -> Result<Option<String>, String> {
    if op.rules.is_empty() || !op_is_smt_eligible(prog, unit, op) {
        return Ok(None);
    }
    let mut memo = BTreeMap::new();
    let logic = totality_logic(prog, unit, op, solver, &mut memo);
    if logic == SmtLogic::Nia
        && let Some(bv) = find_bv_solver(solver)
    {
        return race_op_totality_nia_bv(prog, unit, op, solver, &bv);
    }
    match run_op_totality_once(prog, unit, op, solver, logic) {
        Err(e) if logic == SmtLogic::Nia && !is_fatal_op_err(&e) => {
            run_op_totality_once(prog, unit, op, solver, SmtLogic::Bv)
        }
        other => other,
    }
}

fn run_totality_shard(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    jobs: &[TotalityJob<'_>],
    shard: &[usize],
    timeout_ms: u64,
) -> Vec<TotalityOutcome> {
    if solver.name == "z3" && shard.len() > 1 {
        let mut combined = String::new();
        for (pos, &ji) in shard.iter().enumerate() {
            if pos > 0 {
                combined.push_str("(reset)\n");
            }
            combined.push_str(&jobs[ji].query);
        }
        if let Ok(raw) = run_smt_solver_raw(solver, &combined, timeout_ms) {
            let statuses = smt_statuses(&raw);
            if statuses.len() == shard.len() {
                return shard
                    .iter()
                    .zip(statuses)
                    .map(|(&ji, status)| {
                        (
                            ji,
                            finish_totality_status(prog, solver, &jobs[ji], &status, timeout_ms),
                        )
                    })
                    .collect();
            }
        }
    }
    shard
        .iter()
        .map(|&ji| (ji, run_totality_plan(prog, solver, &jobs[ji], timeout_ms)))
        .collect()
}

/// Check rule-clause totality for every eligible op in `prog` in parallel
/// (body-free `when`-only encoding, per-op SMT cache for proven-total ops,
/// Z3 `(reset)` batching per shard). Returns deterministic sorted
/// `(unit.op, uncovered_witness)` pairs.
pub fn check_program_rule_totality(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
) -> Result<Vec<(String, String)>, String> {
    let mut eligible: Vec<(&Unit, &OpDecl)> = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
            if !op.rules.is_empty() && op_is_smt_eligible(prog, unit, op) {
                eligible.push((unit, op));
            }
        }
    }
    eligible.sort_by(|a, b| (&a.0.name, &a.1.name).cmp(&(&b.0.name, &b.1.name)));
    let timeout_ms = smt_timeout_ms();
    let mut lia_memo = BTreeMap::new();
    let mut jobs: Vec<TotalityJob<'_>> = Vec::new();
    for (unit, op) in eligible {
        let logic = totality_logic(prog, unit, op, solver, &mut lia_memo);
        let plan = encode_op_totality_smt(prog, unit, op, logic)?;
        let query = totality_query(solver, timeout_ms, &plan);
        if smt_cache_get(solver, &query).is_some_and(|b| b.is_empty()) {
            continue;
        }
        jobs.push(TotalityJob {
            unit,
            op,
            logic,
            plan,
            query,
        });
    }
    if jobs.is_empty() {
        return Ok(Vec::new());
    }
    let bv_solver = find_bv_solver(solver);
    let mut shard_indices: Vec<usize> = Vec::new();
    let mut race_indices: Vec<usize> = Vec::new();
    for (ji, job) in jobs.iter().enumerate() {
        if job.logic == SmtLogic::Nia && bv_solver.is_some() {
            race_indices.push(ji);
        } else {
            shard_indices.push(ji);
        }
    }
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(shard_indices.len().max(1));
    let mut shards: Vec<Vec<usize>> = vec![Vec::new(); workers];
    let n_shards = shards.len();
    for (pos, &ji) in shard_indices.iter().enumerate() {
        shards[pos % n_shards].push(ji);
    }
    let results: Vec<Vec<TotalityOutcome>> = std::thread::scope(|scope| {
        let mut handles: Vec<_> = shards
            .iter()
            .filter(|s| !s.is_empty())
            .map(|shard| {
                let jobs = &jobs;
                scope.spawn(move || run_totality_shard(prog, solver, jobs, shard, timeout_ms))
            })
            .collect();
        if let Some(bv) = bv_solver.as_ref() {
            for &ji in &race_indices {
                let jobs = &jobs;
                handles.push(scope.spawn(move || {
                    let job = &jobs[ji];
                    vec![(
                        ji,
                        race_op_totality_nia_bv(prog, job.unit, job.op, solver, bv),
                    )]
                }));
            }
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("totality worker thread panicked"))
            .collect()
    });
    let mut ordered: Vec<TotalityOutcome> = results.into_iter().flatten().collect();
    ordered.sort_by_key(|(ji, _)| *ji);
    let mut uncovered = Vec::new();
    for (ji, res) in ordered {
        let job = &jobs[ji];
        let res = match res {
            Err(e) if job.logic == SmtLogic::Nia && bv_solver.is_none() && !is_fatal_op_err(&e) => {
                run_op_totality_once(prog, job.unit, job.op, solver, SmtLogic::Bv)
            }
            other => other,
        };
        if let Some(witness) = res? {
            uncovered.push((format!("{}.{}", job.unit.name, job.op.name), witness));
        }
    }
    uncovered.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(uncovered)
}

type ContractQuery = (String, Vec<ParamLeaf>, Vec<TypedLeaf>, Vec<TypedLeaf>);

fn encode_contract_query(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
    logic: SmtLogic,
    timeout_ms: u64,
) -> Result<ContractQuery, String> {
    let mut header = smt_header_for_logic(logic);
    let mut params = Vec::new();
    let mut env = BTreeMap::new();
    let mut b = SmtBuilder::new(prog, logic);
    let (out_a, out_b) = {
        let mut w = SmtWriter::new(&mut header, &mut b.caps);
        let mut decl =
            |label: &str, sym: &str, ty: &ResolvedType, leaves: Option<&mut Vec<ParamLeaf>>| {
                let s = [sym.to_string()];
                declare_param(prog, unit, label, &s, ty, logic, &mut w, leaves)
            };
        for p in &op.params {
            let pty = prog.resolve_type(unit, &p.ty).expect("param ty");
            let v = decl(&p.name, &p.name, &pty, Some(&mut params))?;
            env.insert(p.name.clone(), v);
        }
        let rty = prog.resolve_type(unit, &op.ret).expect("ret ty");
        let a = decl("out_a", "__out_a", &rty, None)?;
        let b = decl("out_b", "__out_b", &rty, None)?;
        (a, b)
    };
    let mut env_a = env.clone();
    env_a.insert("out".to_string(), out_a.clone());
    let mut env_b = env.clone();
    env_b.insert("out".to_string(), out_b.clone());
    let mut cover = Vec::new();
    for r in &op.rules {
        let mut pair = |e: &BTreeMap<String, SmtVal>| {
            let w = b.eval_expr(unit, e, &r.when);
            let a = b.eval_expr(unit, e, &r.assert);
            (w.as_scalar().to_string(), a.as_scalar().to_string())
        };
        let (wa, aa) = pair(&env_a);
        let (wb, ab) = pair(&env_b);
        let _ = writeln!(b.decls, "(assert (=> {wa} {aa}))");
        let _ = writeln!(b.decls, "(assert (=> {wb} {ab}))");
        cover.push(wa);
    }
    b.take_error()
        .map_or(Ok(()), |e| Err(format!("SMT ENCODING ERROR: {e}")))?;
    let mut query = format!("{header}{}", b.decls);
    let cover_expr = if cover.is_empty() {
        "false".to_string()
    } else {
        format!("(or false {})", cover.join(" "))
    };
    let _ = writeln!(query, "(assert {cover_expr})");
    let mut la = Vec::new();
    let mut lb = Vec::new();
    collect_typed_val_leaves("out_a", &out_a, &mut la);
    collect_typed_val_leaves("out_b", &out_b, &mut lb);
    let mut diffs = Vec::new();
    for ((_, x, _), (_, y, _)) in la.iter().zip(&lb) {
        diffs.push(format!("(not (= {x} {y}))"));
    }
    let diff_expr = if diffs.is_empty() {
        "false".to_string()
    } else {
        format!("(or false {})", diffs.join(" "))
    };
    let _ = writeln!(query, "(assert {diff_expr})");
    emit_tactic_check_sat(&mut query, solver, timeout_ms);
    Ok((query, params, la, lb))
}

fn contract_witness(
    prog: &ResolvedProgram,
    stdout: &str,
    params: &[ParamLeaf],
    out_a: &[TypedLeaf],
    out_b: &[TypedLeaf],
) -> String {
    let vals = parse_smt_values(stdout);
    let mut diffs = Vec::new();
    for ((la, sa, ea), (_, sb, eb)) in out_a.iter().zip(out_b) {
        let va = format_typed_atom(prog, vals.get(sa).map_or("?", String::as_str), ea);
        let vb = format_typed_atom(prog, vals.get(sb).map_or("?", String::as_str), eb);
        if va != vb {
            let la = la.trim_start_matches("out_a");
            diffs.push(format!("out{la} ({va} vs {vb})"));
        }
    }
    let pw = format_witness(prog, stdout, params, &[]);
    let oa = format_witness(prog, stdout, &[], out_a);
    let ob = format_witness(prog, stdout, &[], out_b);
    format!(
        "differing outputs: {}\ninput witness:\n{pw}out_a:\n{oa}out_b:\n{ob}",
        diffs.join(", ")
    )
}

struct ContractJob<'a> {
    unit: &'a Unit,
    op: &'a OpDecl,
    logic: SmtLogic,
    query: Result<ContractQuery, String>,
}

type ContractOutcome = (usize, Result<Option<String>, String>);

fn finish_contract_status(
    prog: &ResolvedProgram,
    sol: &SmtSolver,
    (query, params, la, lb): &ContractQuery,
    status: &str,
    timeout: u64,
) -> Result<Option<String>, String> {
    match status {
        "unsat" => {
            smt_cache_put(sol, query, "");
            Ok(None)
        }
        "sat" => {
            let mut syms: Vec<&str> = params.iter().map(|(_, s, _)| s.as_str()).collect();
            syms.extend(la.iter().chain(lb).map(|(_, s, _)| s.as_str()));
            let q = format!("{query}(get-value ({}))\n", syms.join(" "));
            let out = run_smt_solver(sol, &q, timeout).unwrap_or_default();
            Ok(Some(contract_witness(prog, &out, params, la, lb)))
        }
        _ => Err(format!(
            "SMT solver `{}` returned `{status}` (contract strength)",
            sol.name
        )),
    }
}

fn run_contract_strength_once_cancel(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    sol: &SmtSolver,
    logic: SmtLogic,
    cancel: Option<&AtomicBool>,
) -> Result<Option<String>, String> {
    if is_cancelled(cancel) {
        return Err(format!("SMT contract strength cancelled (`{}`)", op.name));
    }
    let timeout = smt_timeout_ms();
    let cq = encode_contract_query(prog, unit, op, sol, logic, timeout)?;
    if smt_cache_get(sol, &cq.0).is_some_and(|b| b.is_empty()) {
        return Ok(None);
    }
    let raw = run_smt_solver_raw_cancel(sol, &cq.0, timeout, cancel)
        .map_err(|e| format!("{e} (contract strength `{}`)", op.name))?;
    if is_cancelled(cancel) {
        return Err(format!("SMT contract strength cancelled (`{}`)", op.name));
    }
    let status = smt_statuses(&raw).into_iter().next().unwrap_or_default();
    finish_contract_status(prog, sol, &cq, &status, timeout)
}

fn race_contract_nia_bv(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    z3: &SmtSolver,
    bv: &SmtSolver,
) -> Result<Option<String>, String> {
    race_nia_bv(
        z3,
        bv,
        |_| false,
        |sol, log, cancel| {
            run_contract_strength_once_cancel(prog, unit, op, sol, log, Some(cancel))
        },
    )
}

fn run_contract_job(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    job: &ContractJob<'_>,
    timeout: u64,
) -> Result<Option<String>, String> {
    let cq = job.query.as_ref().map_err(String::clone)?;
    let raw = run_smt_solver_raw(solver, &cq.0, timeout)
        .map_err(|e| format!("{e} (contract strength `{}`)", job.op.name))?;
    let status = smt_statuses(&raw).into_iter().next().unwrap_or_default();
    finish_contract_status(prog, solver, cq, &status, timeout)
}

/// Run one worker shard: Z3 answers every encoded query in one `(reset)`
/// separated script; any status-count mismatch falls back per job.
fn run_contract_shard(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
    jobs: &[ContractJob<'_>],
    shard: &[usize],
    timeout: u64,
) -> Vec<ContractOutcome> {
    let batch: Vec<(usize, &ContractQuery)> = shard
        .iter()
        .filter_map(|&ji| jobs[ji].query.as_ref().ok().map(|q| (ji, q)))
        .collect();
    let mut out: Vec<ContractOutcome> = Vec::with_capacity(shard.len());
    if solver.name == "z3" && batch.len() > 1 {
        let mut combined = String::new();
        for (pos, (_, cq)) in batch.iter().enumerate() {
            if pos > 0 {
                combined.push_str("(reset)\n");
            }
            combined.push_str(&cq.0);
        }
        if let Ok(raw) = run_smt_solver_raw(solver, &combined, timeout) {
            let statuses = smt_statuses(&raw);
            if statuses.len() == batch.len() {
                for ((ji, cq), status) in batch.iter().zip(statuses) {
                    out.push((
                        *ji,
                        finish_contract_status(prog, solver, cq, &status, timeout),
                    ));
                }
            }
        }
    }
    for &ji in shard {
        if !out.iter().any(|(done, _)| *done == ji) {
            out.push((ji, run_contract_job(prog, solver, &jobs[ji], timeout)));
        }
    }
    out
}

/// Check whether `op`'s `rule` clauses uniquely determine every output field
/// over all inputs covered by its rules. Returns an under-constraint witness
/// when two distinct outputs satisfy the same rules for one input.
pub fn check_op_contract_strength(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
) -> Result<Option<String>, String> {
    if op.rules.is_empty() || !op_is_smt_eligible(prog, unit, op) {
        return Ok(None);
    }
    let logic = op_preferred_logic(prog, unit, op, solver, &mut BTreeMap::new());
    if logic == SmtLogic::Nia
        && let Some(bv) = find_bv_solver(solver)
    {
        return race_contract_nia_bv(prog, unit, op, solver, &bv);
    }
    match run_contract_strength_once_cancel(prog, unit, op, solver, logic, None) {
        Err(e) if logic == SmtLogic::Nia && !is_fatal_op_err(&e) => {
            run_contract_strength_once_cancel(prog, unit, op, solver, SmtLogic::Bv, None)
        }
        other => other,
    }
}

/// Check contract uniqueness for every eligible op in `prog`: SMT-cached
/// `unsat` ops are skipped up front, nonlinear `QF_NIA` ops race Z3 against
/// the BV solver, and the rest run on at most `available_parallelism()`
/// workers, each answering its shard in one Z3 `(reset)` batch. Returns
/// deterministic sorted `(unit.op, witness)` pairs.
pub fn check_program_contract_strength(
    prog: &ResolvedProgram,
    solver: &SmtSolver,
) -> Result<Vec<(String, String)>, String> {
    let mut eligible: Vec<(&Unit, &OpDecl)> = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
            if !op.rules.is_empty() && op_is_smt_eligible(prog, unit, op) {
                eligible.push((unit, op));
            }
        }
    }
    eligible.sort_by(|a, b| (&a.0.name, &a.1.name).cmp(&(&b.0.name, &b.1.name)));
    let timeout = smt_timeout_ms();
    let mut lia_memo = BTreeMap::new();
    let mut jobs: Vec<ContractJob<'_>> = Vec::new();
    for (unit, op) in eligible {
        let logic = op_preferred_logic(prog, unit, op, solver, &mut lia_memo);
        let query = match encode_contract_query(prog, unit, op, solver, logic, timeout) {
            Ok(cq) if smt_cache_get(solver, &cq.0).is_some_and(|b| b.is_empty()) => continue,
            Err(e) if logic != SmtLogic::Nia || is_fatal_op_err(&e) => return Err(e),
            other => other,
        };
        jobs.push(ContractJob {
            unit,
            op,
            logic,
            query,
        });
    }
    if jobs.is_empty() {
        return Ok(Vec::new());
    }
    let bv_solver = find_bv_solver(solver);
    let (race_indices, shard_indices): (Vec<usize>, Vec<usize>) =
        (0..jobs.len()).partition(|&ji| jobs[ji].logic == SmtLogic::Nia && bv_solver.is_some());
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(shard_indices.len().max(1));
    let mut shards: Vec<Vec<usize>> = vec![Vec::new(); workers];
    for (pos, &ji) in shard_indices.iter().enumerate() {
        shards[pos % workers].push(ji);
    }
    let results: Vec<Vec<ContractOutcome>> = std::thread::scope(|scope| {
        let jobs = &jobs;
        let mut handles: Vec<_> = shards
            .iter()
            .filter(|s| !s.is_empty())
            .map(|shard| {
                scope.spawn(move || run_contract_shard(prog, solver, jobs, shard, timeout))
            })
            .collect();
        if let Some(bv) = bv_solver.as_ref() {
            for &ji in &race_indices {
                handles.push(scope.spawn(move || {
                    let job = &jobs[ji];
                    vec![(ji, race_contract_nia_bv(prog, job.unit, job.op, solver, bv))]
                }));
            }
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("contract worker panicked"))
            .collect()
    });
    let mut ordered: Vec<ContractOutcome> = results.into_iter().flatten().collect();
    ordered.sort_by_key(|(ji, _)| *ji);
    let mut weak = Vec::new();
    for (ji, res) in ordered {
        let job = &jobs[ji];
        let res = match res {
            Err(e) if job.logic == SmtLogic::Nia && bv_solver.is_none() && !is_fatal_op_err(&e) => {
                run_contract_strength_once_cancel(
                    prog,
                    job.unit,
                    job.op,
                    solver,
                    SmtLogic::Bv,
                    None,
                )
            }
            other => other,
        };
        if let Some(witness) = res? {
            weak.push((format!("{}.{}", job.unit.name, job.op.name), witness));
        }
    }
    Ok(weak)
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
            vec!["--lang", "smt2", "--produce-models", "--time-limit", "1234"]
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
        let script = "(check-sat)\n(check-sat)\n(check-sat)";
        let (solver_ms, watchdog) = batch_timeout_budgets(script, 15_000, "z3");
        assert_eq!(solver_ms, 45_000);
        assert_eq!(watchdog, Duration::from_millis(45_000 + WATCHDOG_GRACE_MS));

        let (solver_ms, watchdog) = batch_timeout_budgets(script, 15_000, "bitwuzla");
        assert_eq!(solver_ms, 15_000);
        assert_eq!(watchdog, Duration::from_millis(15_000 + WATCHDOG_GRACE_MS));

        let (solver_ms, watchdog) =
            batch_timeout_budgets("(check-sat)\n(check-sat)", u64::MAX, "z3");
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
