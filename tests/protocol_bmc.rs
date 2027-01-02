//! Cairn v2.0 Multi-Step Stateful Protocol BMC & Induction verification tests.
//!
//! Proves two complementary properties on the real Spawn <-> spawn-node Lease
//! protocol (`examples/spawn-lease-protocol/lease_protocol.ca`):
//!   1. The fixed protocol passes Z3 BMC (bound=8) AND 1-step unbounded induction
//!      AND emits warning-free zero-FFI Rust/Go state-transition code.
//!   2. Injecting each of the 3 pre-fix bugs (Abandon pending leak, confirmed
//!      `grant_lost` attempt refund, completed-while-held blind spot) causes Z3
//!      BMC to reject the build with a concrete multi-step counterexample trace.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::parse_proof;
use cairn::sha256::sha256_hex;
use cairn::smt::{find_smt_solver, verify_program_smt};
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

fn tmp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir =
        std::env::temp_dir().join(format!("cairn-proto-{tag}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir tmp");
    dir
}

fn lease_protocol_src() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples/spawn-lease-protocol/lease_protocol.ca");
    fs::read_to_string(&path).expect("read lease_protocol.ca")
}

fn proof_command(dir: &Path, action: &str) -> Output {
    // Proofs containing rule-bearing ops/protocols require semantic SMT
    // re-verification; disabling SMT must fail closed instead of returning
    // VALID (F2), so protocol proof verification runs with the solver enabled.
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(dir)
        .env_remove("CAIRN_DISABLE_SMT")
        .args(["proof", action, "cairn.proof.json", "--out", ".", "--json"])
        .output()
        .unwrap()
}

fn assert_proof_commands(dir: &Path, proof: &str) {
    let json = parse_json(proof).unwrap();
    let protocols = json.get("protocols").unwrap();
    for action in ["verify", "summary"] {
        let out = proof_command(dir, action);
        assert!(out.status.success(), "proof {action}: {out:?}");
        let report = parse_json(std::str::from_utf8(&out.stdout).unwrap()).unwrap();
        assert_eq!(report.get("protocols"), Some(protocols));
    }
}

#[test]
fn fixed_spawn_lease_protocol_passes_bmc_and_unbounded_induction() {
    let solver = find_smt_solver().expect("z3 required for protocol BMC test");
    let src = lease_protocol_src();
    let unit = parse_unit(&src).expect("parse lease_protocol.ca");
    let prog = check_program(vec![unit]).expect("check lease_protocol.ca");

    let report = verify_program_smt(&prog, &solver).expect("fixed protocol must pass SMT BMC");
    assert_eq!(report.proved_protocols, 1);
    assert_eq!(report.proved_protocol_invariants, 8);
    assert_eq!(
        report.inductive_protocols, 1,
        "fixed protocol invariant set must be 1-step inductive (holds for all t >= 0)"
    );

    // Full end-to-end build emitting verified Rust & Go state-machine modules.
    let out_dir = tmp_dir("fixed");
    fs::write(out_dir.join("lease_protocol.ca"), &src).unwrap();
    let opts = BuildOptions {
        out_dir: out_dir.clone(),
        extern_inputs: Vec::new(),
        source_digests: vec![("lease_protocol.ca".into(), sha256_hex(src.as_bytes()))],
    };
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("leaseproto".to_string()),
        ts: false,
        py: false,
        verify_emitted: true,
    };
    let build = verify_and_build_with_targets(&prog, &opts, ExternPolicy::RequireReal, &targets)
        .expect("full build with protocol BMC + differential oracle must succeed");
    assert!(out_dir.join("cairn_verified.rs").is_file());
    assert!(out_dir.join("cairn_verified.go").is_file());
    assert!(out_dir.join("cairn.proof.json").is_file());
    assert!(build.verified_cases > 0);
    let proof = fs::read_to_string(&build.proof_path).unwrap();
    let chain = parse_proof(&proof).unwrap();
    assert_eq!(chain.protocols, build.protocols);
    assert_eq!(build.protocols, report.protocols);
    let [record] = &chain.protocols[..] else {
        panic!("expected one protocol")
    };
    assert_eq!(record.unit, "spawn.lease_protocol");
    assert_eq!(record.name, "SpawnLeaseProtocol");
    assert!(record.inductive);
    assert_eq!(record.bound, 8);
    assert_eq!(record.solver, solver.name);
    assert_eq!(
        record.logic,
        if solver.name == "z3" {
            "QF_LIA"
        } else {
            "QF_BV"
        }
    );
    let names = [
        "no_split_brain",
        "no_abandon_stall",
        "no_false_refund",
        "no_completed_held_blind",
        "abandoned_never_pending",
        "queued_never_running",
        "unconfirmed_has_attempt",
        "counters_non_negative",
    ];
    assert!(record.invariants.iter().map(|i| i.name.as_str()).eq(names));
    assert!(
        record
            .invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );
    assert_proof_commands(&out_dir, &proof);
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn bounded_protocol_reports_each_induction_result_and_rejects_tampering() {
    // `step_count` grows monotonically from 0 so BMC passes for 0..=4, `stable`
    // is 1-inductive (`unsat`), and `safe` fails for every k <= 4 because
    // 96 -> 97 -> 98 -> 99 -> 100 satisfies I(u_0)..I(u_3) and violates I(u_4).
    let src = r#"unit demo.partial v1
type State = { step_count: i32, ready: bool }
op start() -> State
  budget mem <= 16, steps <= 8
{
  return State { step_count: 0, ready: true };
}
op advance(s: State) -> State
  budget mem <= 16, steps <= 8
{
  return State { step_count: s.step_count + 1, ready: s.ready };
}
protocol Partial {
  state: State
  init: start
  bound: 4
  step: advance
  invariant stable: state.ready
  invariant safe: state.step_count != 100
}
"#;
    let dir = tmp_dir("partial");
    fs::write(dir.join("partial.ca"), src).unwrap();
    for command in ["build", "verify"] {
        let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .current_dir(&dir)
            .args([command, "partial.ca", "--out", ".", "--json"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{command}: {out:?}");
        let json = parse_json(std::str::from_utf8(&out.stdout).unwrap()).unwrap();
        let proof = fs::read_to_string(dir.join("cairn.proof.json")).unwrap();
        assert_eq!(
            json.get("protocols"),
            parse_json(&proof).unwrap().get("protocols")
        );
        assert!(
            json.get("message")
                .unwrap()
                .as_str()
                .unwrap()
                .contains("protocols=1 (inductive=0/1)")
        );
    }
    let path = dir.join("cairn.proof.json");
    let proof = fs::read_to_string(&path).unwrap();
    let chain = parse_proof(&proof).unwrap();
    let [p] = &chain.protocols[..] else {
        panic!("expected one protocol")
    };
    assert!(!p.inductive);
    assert!(p.invariants.iter().all(|i| i.bmc == "unsat"));
    assert!(
        p.invariants
            .iter()
            .map(|i| (i.name.as_str(), i.inductive.as_str()))
            .eq([("stable", "unsat"), ("safe", "sat")])
    );
    assert_proof_commands(&dir, &proof);

    let Json::Object(mut fields) = parse_json(&proof).unwrap() else {
        unreachable!()
    };
    fields.retain(|(key, _)| key != "protocols");
    for tampered in [
        Json::Object(fields).to_json(),
        proof.replace("\"stable\"", "\"renamed\""),
        proof.replace("\"bound\":4", "\"bound\":5"),
        proof.replace("\"inductive\":false", "\"inductive\":true"),
    ] {
        assert_ne!(proof, tampered);
        fs::write(&path, tampered).unwrap();
        let out = proof_command(&dir, "verify");
        assert_eq!(out.status.code(), Some(5), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("malformed proof"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn bmc_catches_all_three_prefixed_spawn_hot_path_protocol_bugs() {
    let solver = find_smt_solver().expect("z3 required for protocol BMC test");
    let base = lease_protocol_src();

    // Bug #1 (spawn-node/result/submit.go): Abandon leaves lease in FinishedPending
    // so subsequent heartbeats extend PG grace_until_ms for 210s.
    let bug1 = base.replacen(
        "if abandon {\n        return LeaseProtoState { node: NodeState.Idle,",
        "if abandon {\n        return LeaseProtoState { node: NodeState.FinishedPending,",
        1,
    );
    assert_ne!(bug1, base, "bug1 patch must apply");
    let err1 = verify_program_smt(
        &check_program(vec![parse_unit(&bug1).unwrap()]).unwrap(),
        &solver,
    )
    .expect_err("BMC must catch Bug #1 (Abandon pending leak)");
    assert!(
        err1.contains("PROTOCOL COUNTEREXAMPLE:") && err1.contains("step_node_finish"),
        "expected step-by-step Bug #1 counterexample trace, got:\n{err1}"
    );
    eprintln!("=== CAIRN v2.0 BUG #1 TRACE ===\n{err1}");

    // Bug #2 (Spawn/schema.sql): `grant_lost` refunds `attempts - 1` even for a
    // previously confirmed lease (`grant_confirmed == true`) dropped after self-fence.
    let bug2 = base.replacen(
        "if !s.grant_confirmed { attempts = attempts - 1; }",
        "attempts = attempts - 1;",
        1,
    );
    assert_ne!(bug2, base, "bug2 patch must apply");
    let err2 = verify_program_smt(
        &check_program(vec![parse_unit(&bug2).unwrap()]).unwrap(),
        &solver,
    )
    .expect_err("BMC must catch Bug #2 (false attempt refund on confirmed lease drop)");
    assert!(
        err2.contains("PROTOCOL COUNTEREXAMPLE:") && err2.contains("no_false_refund"),
        "expected no_false_refund counterexample trace, got:\n{err2}"
    );
    eprintln!("=== CAIRN v2.0 BUG #2 TRACE ===\n{err2}");

    // Bug #3 (Spawn/schema.sql): `v_fenced` excludes `completed` for `v_held`,
    // leaving a running node blind until self-fence after job completes in PG.
    // Mutate only the `in_v_fenced` predicate — never touch ghost flags.
    let bug3 = base.replacen(
        "let in_v_fenced: bool = s.pg != PgState.Leased || !same_epoch;",
        "let in_v_fenced: bool = (s.pg != PgState.Leased || !same_epoch) && s.pg != PgState.Completed;",
        1,
    );
    assert_ne!(bug3, base, "bug3 patch must apply");
    let err3 = verify_program_smt(
        &check_program(vec![parse_unit(&bug3).unwrap()]).unwrap(),
        &solver,
    )
    .expect_err("BMC must catch Bug #3 (completed-while-held blind spot)");
    assert!(
        err3.contains("PROTOCOL COUNTEREXAMPLE:") && err3.contains("no_completed_held_blind"),
        "expected no_completed_held_blind counterexample trace, got:\n{err3}"
    );
    eprintln!("=== CAIRN v2.0 BUG #3 TRACE ===\n{err3}");
}

#[test]
fn smt_per_query_timeout_uses_set_option_and_pinpoints_step_and_rule() {
    let dir = tmp_dir("timeout");
    let log_path = dir.join("z3_query.smt2");
    let args_path = dir.join("z3_args.txt");
    let fake_z3 = dir.join("z3");
    // Fake z3 records CLI args and stdin, returning `unsat` except on query #2 (`unknown`).
    let script = format!(
        "#!/bin/sh\n\
         printf '%s\\n' \"$*\" > \"{}\"\n\
         cat > \"{}\"\n\
         n=$(grep -c '^(check-sat)$' \"{}\")\n\
         i=1\n\
         while [ \"$i\" -le \"$n\" ]; do\n\
           if [ \"$i\" -eq 2 ]; then echo unknown; else echo unsat; fi\n\
           i=$((i + 1))\n\
         done\n",
        args_path.display(),
        log_path.display(),
        log_path.display()
    );
    fs::write(&fake_z3, script).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&fake_z3, fs::Permissions::from_mode(0o755)).unwrap();
    }

    // 1. Protocol BMC timeout on query #2 => invariant `second_inv` at BMC step 0.
    let proto_src = r#"unit demo.to_proto v1
type S = { x: i32 }
op start() -> S
  budget mem <= 16, steps <= 4
{ return S { x: 0 }; }
op tick(s: S) -> S
  budget mem <= 16, steps <= 4
{ return s; }
protocol P {
  state: S
  init: start
  bound: 2
  step: tick
  invariant first_inv: state.x == 0
  invariant second_inv: state.x >= 0
}
"#;
    let proto_ca = dir.join("proto.ca");
    fs::write(&proto_ca, proto_src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .env("CAIRN_SMT_BIN", &fake_z3)
        .env("CAIRN_SMT_TIMEOUT_MS", "42")
        .args([
            "build",
            proto_ca.to_str().unwrap(),
            "--out",
            dir.join("out_p").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("timeout=42ms")
            && stderr.contains("invariant `second_inv`")
            && stderr.contains("BMC step 0/2")
            && stderr.contains("CAIRN_SMT_TIMEOUT_MS"),
        "expected per-invariant/step timeout diagnostic, got:\n{stderr}"
    );
    let cli_args = fs::read_to_string(&args_path).unwrap();
    assert!(
        !cli_args.contains("-T:"),
        "z3 must not receive global -T flag: {cli_args}"
    );
    let query = fs::read_to_string(&log_path).unwrap();
    let set_opts = query.matches("(set-option :timeout 42)").count();
    let check_sats = query.matches("(check-sat)").count();
    assert!(
        check_sats >= 3 && set_opts == check_sats,
        "set_opts={set_opts} check_sats={check_sats}"
    );

    // 2. Op rule timeout on query #2 => rule #0 vacuity check.
    let op_src = r#"unit demo.to_op v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when x >= 0 => out == x
{ return x; }
"#;
    let op_ca = dir.join("op.ca");
    fs::write(&op_ca, op_src).unwrap();
    let out_op = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .env("CAIRN_SMT_BIN", &fake_z3)
        .env("CAIRN_SMT_TIMEOUT_MS", "77")
        .args([
            "build",
            op_ca.to_str().unwrap(),
            "--out",
            dir.join("out_o").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_op.status.success());
    let stderr_op = String::from_utf8_lossy(&out_op.stderr);
    assert!(
        stderr_op.contains("timeout=77ms")
            && stderr_op.contains("rule #0 vacuity check")
            && stderr_op.contains("demo.to_op.id"),
        "expected per-rule/phase timeout diagnostic, got:\n{stderr_op}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_verify_rejects_forged_protocol_statuses_with_solver_recheck() {
    assert!(
        find_smt_solver().is_some(),
        "an SMT solver (z3/bitwuzla) is required for protocol proof re-verification"
    );
    let src = r#"unit demo.forged v1
type State = { step_count: i32, ready: bool }
op start() -> State
  budget mem <= 16, steps <= 8
{
  return State { step_count: 0, ready: true };
}
op advance(s: State) -> State
  budget mem <= 16, steps <= 8
{
  return State { step_count: s.step_count + 1, ready: s.ready };
}
protocol Partial {
  state: State
  init: start
  bound: 4
  step: advance
  invariant stable: state.ready
  invariant safe: state.step_count != 100
}
"#;
    let dir = tmp_dir("forged_status");
    fs::write(dir.join("forged.ca"), src).unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(&dir)
        .args(["build", "forged.ca", "--out", ".", "--json"])
        .output()
        .unwrap();
    assert!(build.status.success(), "{build:?}");

    let verify_with_solver = || {
        Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .current_dir(&dir)
            .env_remove("CAIRN_DISABLE_SMT")
            .args([
                "proof",
                "verify",
                "cairn.proof.json",
                "--out",
                ".",
                "--json",
            ])
            .output()
            .unwrap()
    };
    let ok = verify_with_solver();
    assert!(
        ok.status.success(),
        "valid proof with solver recheck: {ok:?}"
    );

    let path = dir.join("cairn.proof.json");
    let proof = fs::read_to_string(&path).unwrap();
    // Forge all invariant statuses to `unsat` and protocol inductive true so
    // the proof parses as internally consistent; only SMT re-verification can
    // detect that `safe` is not actually inductive.
    let forged = proof
        .replace("\"sat\"", "\"unsat\"")
        .replace("\"inductive\":false", "\"inductive\":true");
    assert_ne!(forged, proof);
    let _ = parse_proof(&forged).expect("forged statuses must still parse consistently");
    // Forged protocol statuses must also be flagged by `cairnc proof diff`.
    let forged_path = dir.join("forged.proof.json");
    fs::write(&forged_path, &forged).unwrap();
    let diff_out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(&dir)
        .args([
            "proof",
            "diff",
            "cairn.proof.json",
            "forged.proof.json",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(diff_out.status.code(), Some(5), "{diff_out:?}");
    let diff_json = parse_json(std::str::from_utf8(&diff_out.stdout).unwrap()).unwrap();
    assert_eq!(diff_json.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(diff_json.get("protocols_changed"), Some(&Json::Bool(true)));
    assert_eq!(diff_json.get("ir_changed"), Some(&Json::Bool(false)));

    fs::write(&path, forged).unwrap();
    let bad = verify_with_solver();
    assert_eq!(bad.status.code(), Some(5), "{bad:?}");
    let stdout = String::from_utf8_lossy(&bad.stdout);
    assert!(
        stdout.contains("protocol proof records do not match re-verified SMT results")
            || stdout.contains("SMT re-verification"),
        "expected solver mismatch diagnostic, got: {stdout}"
    );
    fs::write(&path, proof).unwrap();
    fs::remove_dir_all(dir).unwrap();
}

fn check_proto_src(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse protocol")]).expect("check protocol")
}

fn build_and_verify_proto(tag: &str, src: &str) -> cairn::smt::ProtocolProofRecord {
    let dir = tmp_dir(tag);
    fs::write(dir.join("proto.ca"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(&dir)
        .args(["build", "proto.ca", "--out", ".", "--json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{tag} build failed: {out:?}");
    let proof = fs::read_to_string(dir.join("cairn.proof.json")).unwrap();
    assert_proof_commands(&dir, &proof);
    let chain = parse_proof(&proof).unwrap();
    let [rec] = &chain.protocols[..] else {
        panic!("{tag}: expected one protocol record");
    };
    let rec = rec.clone();
    let _ = fs::remove_dir_all(&dir);
    rec
}

#[cfg(unix)]
fn write_exec_script(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(unix)]
fn pid_alive(pid: u32) -> bool {
    let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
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

#[cfg(unix)]
fn assert_pid_terminated(pid_file: &Path, label: &str) {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
    let raw = match fs::read_to_string(pid_file) {
        Ok(raw) => raw,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
        Err(e) => panic!("{label}: read pid file: {e}"),
    };
    let pid: u32 = raw.trim().parse().expect("parse pid");
    while pid_alive(pid) && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(
        !pid_alive(pid),
        "{label}: loser process {pid} survived cancellation"
    );
}

#[test]
fn k_induction_upgrades_delayed_arm_and_two_round_gc_fence_to_unbounded() {
    let solver = find_smt_solver().expect("SMT solver required for k-induction test");

    let delayed_arm = |bound: u32| {
        format!(
            r#"unit demo.delayed_arm v1
type Flags = {{ armed: bool, error: bool, ready: bool }}
op start() -> Flags
  budget auto
{{
  return Flags {{ armed: false, error: false, ready: true }};
}}
op advance(s: Flags) -> Flags
  budget auto
{{
  return Flags {{ error: s.armed, ..s }};
}}
protocol DelayedArm {{
  state: Flags
  init: start
  bound: {bound}
  step: advance
  invariant stable: state.ready
  invariant safe: !state.error
}}
"#
        )
    };
    let r1 = verify_program_smt(&check_proto_src(&delayed_arm(1)), &solver).unwrap();
    assert_eq!(
        r1.inductive_protocols, 0,
        "delayed-arm fails 1-step induction"
    );
    let rec_arm = build_and_verify_proto("kind_delayed_arm", &delayed_arm(4));
    assert!(rec_arm.inductive, "delayed-arm must upgrade at k=2");
    assert!(
        rec_arm
            .invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );

    let gc_fence = |bound: u32| {
        format!(
            r#"unit demo.gc_fence v1
type GcPhase = Live | Round1Fence | Round2Ready | Reclaimed
type GcState = {{ phase: GcPhase, reader_active: bool, uaf: bool }}
op init_gc() -> GcState
  budget auto
{{
  return GcState {{ phase: GcPhase.Live, reader_active: false, uaf: false }};
}}
op step_gc_tick(s: GcState, start_gc: bool, new_reader: bool) -> GcState
  budget auto
{{
  match s.phase {{
    GcPhase.Live => {{
      if start_gc {{
        return GcState {{ phase: GcPhase.Round1Fence, ..s }};
      }}
      return GcState {{ reader_active: new_reader, ..s }};
    }}
    GcPhase.Round1Fence => {{
      return GcState {{ phase: GcPhase.Round2Ready, reader_active: false, ..s }};
    }}
    GcPhase.Round2Ready => {{
      return GcState {{ phase: GcPhase.Reclaimed, uaf: s.uaf || s.reader_active, ..s }};
    }}
    GcPhase.Reclaimed => {{
      return GcState {{ phase: GcPhase.Live, reader_active: false, ..s }};
    }}
  }}
}}
protocol GcFence {{
  state: GcState
  init: init_gc
  bound: {bound}
  step: step_gc_tick
  invariant no_uaf: !state.uaf
}}
"#
        )
    };
    let g1 = verify_program_smt(&check_proto_src(&gc_fence(1)), &solver).unwrap();
    assert_eq!(
        g1.inductive_protocols, 0,
        "2-round GC fence fails 1-step induction"
    );
    let rec_gc = build_and_verify_proto("kind_gc_fence", &gc_fence(4));
    assert!(rec_gc.inductive, "2-round GC fence must upgrade at k=2");
    assert!(
        rec_gc
            .invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );
}

#[test]
fn k_induction_upgrades_three_stage_pipeline_at_k3() {
    let solver = find_smt_solver().expect("SMT solver required for 3-induction test");
    let pipe = |bound: u32| {
        format!(
            r#"unit demo.pipe3 v1
type Stage = Idle | Fetch | Validate | Commit
type Pipeline = {{ stage: Stage, token_valid: bool, corrupted: bool }}
op init_pipe() -> Pipeline
  budget auto
{{
  return Pipeline {{ stage: Stage.Idle, token_valid: false, corrupted: false }};
}}
op step_pipe(s: Pipeline, start: bool) -> Pipeline
  budget auto
{{
  match s.stage {{
    Stage.Idle => {{
      if start {{
        return Pipeline {{ stage: Stage.Fetch, token_valid: false, corrupted: s.corrupted }};
      }}
      return Pipeline {{ stage: Stage.Idle, token_valid: false, corrupted: s.corrupted }};
    }}
    Stage.Fetch => {{
      return Pipeline {{ stage: Stage.Validate, token_valid: true, corrupted: s.corrupted }};
    }}
    Stage.Validate => {{
      return Pipeline {{ stage: Stage.Commit, token_valid: s.token_valid, corrupted: s.corrupted }};
    }}
    Stage.Commit => {{
      return Pipeline {{ stage: Stage.Idle, token_valid: false, corrupted: s.corrupted || !s.token_valid }};
    }}
  }}
}}
protocol Pipe3 {{
  state: Pipeline
  init: init_pipe
  bound: {bound}
  step: step_pipe
  invariant no_corruption: !state.corrupted
}}
"#
        )
    };
    let r2 = verify_program_smt(&check_proto_src(&pipe(2)), &solver).unwrap();
    assert_eq!(
        r2.inductive_protocols, 0,
        "3-stage pipeline must fail k=1 and k=2"
    );
    let rec = build_and_verify_proto("kind_pipe3", &pipe(4));
    assert!(rec.inductive, "3-stage pipeline must upgrade at k=3");
    assert_eq!(rec.invariants[0].inductive, "unsat");
}

#[test]
fn k_induction_soundness_never_proves_step_3_violation_at_bound_2() {
    let solver = find_smt_solver().expect("SMT solver required for soundness boundary test");
    let src = |bound: u32| {
        format!(
            r#"unit demo.unsafe_step3 v1
type Phase = S0 | S1 | S2 | Bad
type StepState = {{ phase: Phase }}
op start() -> StepState
  budget auto
{{
  return StepState {{ phase: Phase.S0 }};
}}
op advance(s: StepState) -> StepState
  budget auto
{{
  match s.phase {{
    Phase.S0 => {{ return StepState {{ phase: Phase.S1 }}; }}
    Phase.S1 => {{ return StepState {{ phase: Phase.S2 }}; }}
    Phase.S2 => {{ return StepState {{ phase: Phase.Bad }}; }}
    Phase.Bad => {{ return StepState {{ phase: Phase.Bad }}; }}
  }}
}}
protocol Unsafe3 {{
  state: StepState
  init: start
  bound: {bound}
  step: advance
  invariant safe: state.phase != Phase.Bad
}}
"#
        )
    };
    let r2 = verify_program_smt(&check_proto_src(&src(2)), &solver).unwrap();
    assert_eq!(
        r2.inductive_protocols, 0,
        "bound=2 must never prove step-3 violation"
    );
    assert_eq!(r2.protocols[0].invariants[0].inductive, "sat");

    let err = verify_program_smt(&check_proto_src(&src(3)), &solver)
        .expect_err("bound=3 must catch reachable step-3 violation");
    assert!(
        err.contains("PROTOCOL COUNTEREXAMPLE:") && err.contains("violated at step 3"),
        "expected step-3 counterexample, got:\n{err}"
    );
}

#[cfg(unix)]
#[test]
fn k_induction_unknown_falls_back_gracefully_without_failing_bmc() {
    let dir = tmp_dir("kind_unknown");
    let cache = dir.join("cache");
    let log = dir.join("calls.log");
    let fake_z3 = dir.join("z3");
    let script = format!(
        "#!/bin/sh\n\
         if [ \"${{1:-}}\" = \"--version\" ]; then echo \"fake-z3 1.0\"; exit 0; fi\n\
         q=$(cat)\n\
         if printf '%s' \"$q\" | grep -q '_act_kind3_0'; then\n\
           echo k3 >> \"{log}\"\n\
           echo unsat\n\
         elif printf '%s' \"$q\" | grep -q '_act_kind2_0'; then\n\
           echo k2 >> \"{log}\"\n\
           echo unknown\n\
         else\n\
           n=$(printf '%s\\n' \"$q\" | grep -c '^(check-sat)$')\n\
           if [ \"$n\" -eq 7 ]; then\n\
             echo base >> \"{log}\"\n\
             printf 'unsat\\nunsat\\nunsat\\nunsat\\nsat\\nsat\\nsat\\n'\n\
           else\n\
             echo split >> \"{log}\"\n\
             echo sat\n\
           fi\n\
         fi\n",
        log = log.display()
    );
    write_exec_script(&fake_z3, &script);
    let src = r#"unit demo.kind_unknown v1
type State = { step_count: i32 }
op start() -> State
  budget auto
{ return State { step_count: 0 }; }
op advance(s: State) -> State
  budget auto
{ return State { step_count: s.step_count + 1 }; }
protocol UnknownK {
  state: State
  init: start
  bound: 3
  step: advance
  invariant safe: state.step_count != 100
}
"#;
    fs::write(dir.join("proto.ca"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(&dir)
        .env("CAIRN_SMT_BIN", &fake_z3)
        .env("CAIRN_SMT_CACHE_DIR", &cache)
        .args(["build", "proto.ca", "--out", ".", "--json"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "k=2 unknown must not fail valid BMC: {out:?}"
    );
    let proof = fs::read_to_string(dir.join("cairn.proof.json")).unwrap();
    let chain = parse_proof(&proof).unwrap();
    let [rec] = &chain.protocols[..] else {
        panic!("expected one protocol");
    };
    assert!(!rec.inductive);
    assert_eq!(rec.invariants[0].inductive, "sat");
    let calls = fs::read_to_string(&log).unwrap();
    assert!(
        calls.contains("k2") && calls.contains("split"),
        "calls: {calls}"
    );
    assert!(
        !calls.contains("k3"),
        "must stop escalating after unknown: {calls}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn nonlinear_qf_nia_protocol_verifies_and_passes_proof_verify() {
    let solver = find_smt_solver().expect("SMT solver required for nonlinear protocol test");
    let src = r#"unit demo.nonlinear_vault v1
type Vault = { balance: i64, fee_bps: i64, fees_collected: i64 }
op init_vault() -> Vault
  budget auto
{
  return Vault { balance: 0i64, fee_bps: 25i64, fees_collected: 0i64 };
}
op deposit(s: Vault, amount: i64) -> Vault
  budget auto
{
  if amount <= 0i64 || amount > 1000000000i64 { return s; }
  if s.balance > 1000000000000i64 || s.fees_collected > 1000000000000i64 { return s; }
  if s.fee_bps < 0i64 || s.fee_bps > 10000i64 { return s; }
  let fee: i64 = i64_mul_div_floor(amount, s.fee_bps, 10000i64);
  let net: i64 = amount - fee;
  return Vault {
    balance: s.balance + net,
    fee_bps: s.fee_bps,
    fees_collected: s.fees_collected + fee
  };
}
protocol NonlinearVault {
  state: Vault
  init: init_vault
  bound: 3
  step: deposit
  invariant fee_bps_bounded: state.fee_bps >= 0i64 && state.fee_bps <= 10000i64
  invariant nonneg_totals: state.balance >= 0i64 && state.fees_collected >= 0i64
}
"#;
    let report = verify_program_smt(&check_proto_src(src), &solver)
        .expect("nonlinear QF_NIA protocol must verify");
    assert_eq!(report.proved_protocols, 1);
    assert_eq!(report.inductive_protocols, 1);
    assert!(matches!(
        report.protocols[0].logic.as_str(),
        "QF_NIA" | "QF_BV"
    ));
    let rec = build_and_verify_proto("nonlinear_vault", src);
    assert!(rec.inductive);
    assert!(
        rec.invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );
}

#[cfg(unix)]
#[test]
fn nonlinear_proto_races_z3_and_bitwuzla_with_cancellation() {
    let src = r#"unit demo.nl_race v1
type Acc = { total: i64 }
op init_acc() -> Acc
  budget auto
{ return Acc { total: 0i64 }; }
op add_fee(s: Acc, amount: i64, bps: i64) -> Acc
  budget auto
{
  if amount <= 0i64 || amount > 1000000i64 || bps < 0i64 || bps > 10000i64 { return s; }
  if s.total > 1000000000i64 { return s; }
  let fee: i64 = i64_mul_div_floor(amount, bps, 10000i64);
  return Acc { total: s.total + fee };
}
protocol NlRace {
  state: Acc
  init: init_acc
  bound: 2
  step: add_fee
  invariant nonneg: state.total >= 0i64
}
"#;
    let run_case = |tag: &str, z3_body: &str, bv_body: &str, pin_z3: bool| -> (Output, PathBuf) {
        let dir = tmp_dir(tag);
        let bin = dir.join("bin");
        let cache = dir.join("cache");
        fs::create_dir_all(&bin).unwrap();
        let z3 = bin.join("z3");
        let bv = dir.join("bitwuzla");
        write_exec_script(&z3, z3_body);
        write_exec_script(&bv, bv_body);
        fs::write(dir.join("race.ca"), src).unwrap();
        let old_path = std::env::var("PATH").unwrap_or_default();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.current_dir(&dir)
            .env("PATH", format!("{}:{old_path}", bin.display()))
            .env("CAIRN_BV_SMT_BIN", &bv)
            .env("CAIRN_SMT_CACHE_DIR", &cache)
            .env_remove("CAIRN_DISABLE_BITWUZLA")
            .env_remove("CAIRN_DISABLE_SMT");
        if pin_z3 {
            cmd.env("CAIRN_SMT_BIN", &z3);
        } else {
            cmd.env_remove("CAIRN_SMT_BIN");
        }
        let out = cmd
            .args(["build", "race.ca", "--out", ".", "--json"])
            .output()
            .unwrap();
        (out, dir)
    };

    let slow_script = |name: &str, pid_file: &Path| {
        let p = pid_file.display();
        format!(
            "#!/bin/sh\n\
             if [ \"${{1:-}}\" = \"--version\" ]; then echo \"{name} 1.0\"; exit 0; fi\n\
             printf '%s\\n' \"$$\" > \"{p}.tmp\" && mv \"{p}.tmp\" \"{p}\"\n\
             cat > /dev/null\n\
             sleep 10\n\
             printf 'unknown\\n'\n"
        )
    };
    let fast_ok_script = |name: &str, stdin_log: Option<&Path>, wait_pid: Option<&Path>| {
        let save = stdin_log
            .map(|p| format!("cat > \"{}\"\n", p.display()))
            .unwrap_or_else(|| "cat > /dev/null\n".to_string());
        let wait = wait_pid
            .map(|p| {
                format!(
                    "i=0; while [ ! -f \"{}\" ] && [ \"$i\" -lt 50 ]; do i=$((i + 1)); sleep 0.01; done\n",
                    p.display()
                )
            })
            .unwrap_or_default();
        format!(
            "#!/bin/sh\n\
             if [ \"${{1:-}}\" = \"--version\" ]; then echo \"{name} 1.0\"; exit 0; fi\n\
             {save}\
             {wait}\
             printf 'unsat\\nunsat\\nunsat\\nunsat\\nsat\\nsat\\n'\n"
        )
    };

    // 1. Slow Z3 vs fast Bitwuzla: Bitwuzla wins with QF_BV and cancels Z3.
    let tmp1 = tmp_dir("race_bv_meta");
    let z3_pid = tmp1.join("z3.pid");
    let bv_stdin = tmp1.join("bv.smt2");
    let t0 = std::time::Instant::now();
    let (out1, dir1) = run_case(
        "race_bv_wins",
        &slow_script("slow-z3", &z3_pid),
        &fast_ok_script("fast-bv", Some(&bv_stdin), Some(&z3_pid)),
        false,
    );
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(3),
        "bv race took {:?}",
        t0.elapsed()
    );
    assert!(out1.status.success(), "bv win failed: {out1:?}");
    let rec1 = &parse_proof(&fs::read_to_string(dir1.join("cairn.proof.json")).unwrap())
        .unwrap()
        .protocols[0];
    assert_eq!(
        (rec1.solver.as_str(), rec1.logic.as_str(), rec1.inductive),
        ("bitwuzla", "QF_BV", true)
    );
    assert!(
        fs::read_to_string(&bv_stdin)
            .unwrap()
            .contains("(set-logic QF_BV)")
    );
    assert_pid_terminated(&z3_pid, "slow z3");
    let _ = fs::remove_dir_all(&dir1);
    let _ = fs::remove_dir_all(&tmp1);

    // 2. Fast Z3 vs slow Bitwuzla: Z3 wins with QF_NIA and cancels Bitwuzla.
    let tmp2 = tmp_dir("race_z3_meta");
    let bv_pid = tmp2.join("bv.pid");
    let t1 = std::time::Instant::now();
    let (out2, dir2) = run_case(
        "race_z3_wins",
        &fast_ok_script("fast-z3", None, Some(&bv_pid)),
        &slow_script("slow-bv", &bv_pid),
        false,
    );
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(3),
        "z3 race took {:?}",
        t1.elapsed()
    );
    assert!(out2.status.success(), "z3 win failed: {out2:?}");
    let rec2 = &parse_proof(&fs::read_to_string(dir2.join("cairn.proof.json")).unwrap())
        .unwrap()
        .protocols[0];
    assert_eq!(
        (rec2.solver.as_str(), rec2.logic.as_str(), rec2.inductive),
        ("z3", "QF_NIA", true)
    );
    assert_pid_terminated(&bv_pid, "slow bitwuzla");
    let _ = fs::remove_dir_all(&dir2);
    let _ = fs::remove_dir_all(&tmp2);

    // 3. Fatal counterexample from fast Bitwuzla cancels slow Z3 immediately.
    let tmp3 = tmp_dir("race_fatal_meta");
    let z3_pid3 = tmp3.join("z3.pid");
    let bv_sat = format!(
        "#!/bin/sh\n\
         if [ \"${{1:-}}\" = \"--version\" ]; then echo \"fast-bv 1.0\"; exit 0; fi\n\
         cat > /dev/null\n\
         i=0; while [ ! -f \"{}\" ] && [ \"$i\" -lt 50 ]; do i=$((i + 1)); sleep 0.01; done\n\
         printf 'sat\\n'\n",
        z3_pid3.display()
    );
    let t2 = std::time::Instant::now();
    let (out3, dir3) = run_case(
        "race_bv_fatal",
        &slow_script("slow-z3", &z3_pid3),
        &bv_sat,
        false,
    );
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(3),
        "fatal race took {:?}",
        t2.elapsed()
    );
    assert_eq!(
        out3.status.code(),
        Some(4),
        "fatal counterexample must exit 4: {out3:?}"
    );
    let out3_msg = format!(
        "{}{}",
        String::from_utf8_lossy(&out3.stdout),
        String::from_utf8_lossy(&out3.stderr)
    );
    assert!(
        out3_msg.contains("PROTOCOL COUNTEREXAMPLE:"),
        "got: {out3_msg}"
    );
    assert_pid_terminated(&z3_pid3, "slow z3 fatal");
    let _ = fs::remove_dir_all(&dir3);
    let _ = fs::remove_dir_all(&tmp3);

    // 4. CAIRN_SMT_BIN pinning single solver disables racing.
    let tmp4 = tmp_dir("race_pin_meta");
    let bv_marker = tmp4.join("bv.called");
    let z3_unknown = "#!/bin/sh\n\
        if [ \"${1:-}\" = \"--version\" ]; then echo \"pin-z3 1.0\"; exit 0; fi\n\
        cat > /dev/null\n\
        printf 'unknown\\n'\n";
    let bv_mark = format!(
        "#!/bin/sh\n\
         if [ \"${{1:-}}\" = \"--version\" ]; then echo \"bv 1.0\"; exit 0; fi\n\
         echo called > \"{}\"\n\
         cat > /dev/null\n\
         printf 'unsat\\nunsat\\nunsat\\nunsat\\nsat\\nsat\\n'\n",
        bv_marker.display()
    );
    let (out4, dir4) = run_case("race_pinned", z3_unknown, &bv_mark, true);
    assert!(
        !out4.status.success(),
        "pinned unknown z3 must fail: {out4:?}"
    );
    assert!(
        !bv_marker.exists(),
        "CAIRN_SMT_BIN must disable Bitwuzla racing"
    );
    let _ = fs::remove_dir_all(&dir4);
    let _ = fs::remove_dir_all(&tmp4);
}

#[test]
fn per_invariant_standalone_k_induction_closes_independent_k2_invariant_only() {
    let src = r#"unit demo.mixed_kind v1
type State = { armed: bool, fault: bool, step_count: i32 }

op init_mixed() -> State
  budget auto
{
  return State { armed: false, fault: false, step_count: 0 };
}

op advance_mixed(s: State) -> State
  budget auto
{
  return State {
    armed: false,
    fault: s.armed,
    step_count: s.step_count + 1
  };
}

protocol MixedKind {
  state: State
  init: init_mixed
  bound: 3
  step: advance_mixed
  invariant no_fault: !state.fault
  invariant below_limit: state.step_count != 50
}
"#;
    let rec = build_and_verify_proto("mixed_kind", src);
    assert!(
        !rec.inductive,
        "protocol with non-inductive sibling must stay inductive=false: {rec:?}"
    );
    let no_fault = rec
        .invariants
        .iter()
        .find(|i| i.name == "no_fault")
        .expect("no_fault invariant");
    let below_limit = rec
        .invariants
        .iter()
        .find(|i| i.name == "below_limit")
        .expect("below_limit invariant");
    assert_eq!(no_fault.bmc, "unsat");
    assert_eq!(
        no_fault.inductive, "unsat",
        "self-contained 2-inductive invariant must close via standalone k-induction: {rec:?}"
    );
    assert_eq!(below_limit.bmc, "unsat");
    assert_eq!(
        below_limit.inductive, "sat",
        "genuinely non-k-inductive invariant must remain sat: {rec:?}"
    );
}

#[test]
fn k_induction_cap_six_closes_five_stage_pipeline_at_k5() {
    let solver = find_smt_solver().expect("SMT solver required for k=5 pipeline test");
    let pipe = |bound: u32, name: &str| {
        format!(
            r#"unit demo.pipe5 v1
type Stage5 = Idle | P1 | P2 | P3 | P4 | Commit
type Pipe5 = {{ stage: Stage5, token_valid: bool, corrupted: bool }}
op init_pipe5() -> Pipe5
  budget auto
{{
  return Pipe5 {{ stage: Stage5.Idle, token_valid: false, corrupted: false }};
}}
op step_pipe5(s: Pipe5, start: bool) -> Pipe5
  budget auto
{{
  match s.stage {{
    Stage5.Idle => {{
      if start {{
        return Pipe5 {{ stage: Stage5.P1, token_valid: false, corrupted: s.corrupted }};
      }}
      return Pipe5 {{ stage: Stage5.Idle, token_valid: false, corrupted: s.corrupted }};
    }}
    Stage5.P1 => {{ return Pipe5 {{ stage: Stage5.P2, token_valid: true, corrupted: s.corrupted }}; }}
    Stage5.P2 => {{ return Pipe5 {{ stage: Stage5.P3, token_valid: s.token_valid, corrupted: s.corrupted }}; }}
    Stage5.P3 => {{ return Pipe5 {{ stage: Stage5.P4, token_valid: s.token_valid, corrupted: s.corrupted }}; }}
    Stage5.P4 => {{ return Pipe5 {{ stage: Stage5.Commit, token_valid: s.token_valid, corrupted: s.corrupted }}; }}
    Stage5.Commit => {{ return Pipe5 {{ stage: Stage5.Idle, token_valid: false, corrupted: s.corrupted || !s.token_valid }}; }}
  }}
}}
protocol {name} {{
  state: Pipe5
  init: init_pipe5
  bound: {bound}
  step: step_pipe5
  invariant no_corruption: !state.corrupted
}}
"#
        )
    };
    let r4 = verify_program_smt(&check_proto_src(&pipe(4, "Pipe5B4")), &solver).unwrap();
    assert_eq!(r4.inductive_protocols, 0, "5-stage pipeline must fail k<=4");
    assert_eq!(r4.protocols[0].invariants[0].inductive, "sat");
    let r5 = verify_program_smt(&check_proto_src(&pipe(5, "Pipe5B5")), &solver).unwrap();
    assert_eq!(
        r5.inductive_protocols, 1,
        "5-stage pipeline must close at k=5"
    );
    assert_eq!(r5.protocols[0].invariants[0].inductive, "unsat");
    let rec = build_and_verify_proto("kind_pipe5", &pipe(6, "Pipe5B6"));
    assert!(rec.inductive, "bound=6 must retain k=5 induction");
    assert_eq!(rec.invariants[0].inductive, "unsat");
}

#[test]
fn standalone_k_induction_all_unsat_promotes_protocol_inductive() {
    let solver = find_smt_solver().expect("SMT solver required for standalone promotion test");
    let src = |bound: u32, name: &str| {
        format!(
            r#"unit demo.kind2mix v1
type KState = {{ armed: bool, error: bool, flag: bool }}
op init_k() -> KState
  budget auto
{{
  return KState {{ armed: false, error: false, flag: false }};
}}
op step_k(s: KState) -> KState
  budget auto
{{
  return KState {{ armed: false, error: s.armed, flag: s.error }};
}}
protocol {name} {{
  state: KState
  init: init_k
  bound: {bound}
  step: step_k
  invariant no_flag: !state.flag
  invariant no_error: !state.error
}}
"#
        )
    };
    // no_flag is 1-step inductive assuming no_error; no_error needs k >= 2.
    let r1 = verify_program_smt(&check_proto_src(&src(1, "KindMix1")), &solver).unwrap();
    assert_eq!(
        r1.inductive_protocols, 0,
        "bound=1 cannot run k>=2 induction"
    );
    let r3 = verify_program_smt(&check_proto_src(&src(3, "KindMix3")), &solver).unwrap();
    assert_eq!(
        r3.inductive_protocols, 1,
        "all-unsat invariants must promote inductive=true"
    );
    assert!(r3.protocols[0].inductive);
    assert!(
        r3.protocols[0]
            .invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );
    let rec = build_and_verify_proto("kind2_mix", &src(3, "KindMixBuild"));
    assert!(rec.inductive);
    assert!(rec.invariants.iter().all(|i| i.inductive == "unsat"));
}

#[test]
fn k_induction_soundness_never_proves_step_6_violation_at_bound_5() {
    let solver = find_smt_solver().expect("SMT solver required for step-6 soundness test");
    let src = |bound: u32| {
        format!(
            r#"unit demo.unsafe_step6 v1
type Ph6 = S0 | S1 | S2 | S3 | S4 | S5 | Bad
type St6 = {{ phase: Ph6 }}
op start6() -> St6
  budget auto
{{
  return St6 {{ phase: Ph6.S0 }};
}}
op advance6(s: St6) -> St6
  budget auto
{{
  match s.phase {{
    Ph6.S0 => {{ return St6 {{ phase: Ph6.S1 }}; }}
    Ph6.S1 => {{ return St6 {{ phase: Ph6.S2 }}; }}
    Ph6.S2 => {{ return St6 {{ phase: Ph6.S3 }}; }}
    Ph6.S3 => {{ return St6 {{ phase: Ph6.S4 }}; }}
    Ph6.S4 => {{ return St6 {{ phase: Ph6.S5 }}; }}
    Ph6.S5 => {{ return St6 {{ phase: Ph6.Bad }}; }}
    Ph6.Bad => {{ return St6 {{ phase: Ph6.Bad }}; }}
  }}
}}
protocol Unsafe6 {{
  state: St6
  init: start6
  bound: {bound}
  step: advance6
  invariant safe: state.phase != Ph6.Bad
}}
"#
        )
    };
    let r5 = verify_program_smt(&check_proto_src(&src(5)), &solver).unwrap();
    assert_eq!(
        r5.inductive_protocols, 0,
        "bound=5 must never prove step-6 violation"
    );
    assert_eq!(r5.protocols[0].invariants[0].inductive, "sat");
    let err = verify_program_smt(&check_proto_src(&src(6)), &solver)
        .expect_err("bound=6 must catch reachable step-6 violation");
    assert!(
        err.contains("PROTOCOL COUNTEREXAMPLE:") && err.contains("violated at step 6"),
        "expected step-6 counterexample, got:\n{err}"
    );
}

fn inv_status<'a>(rec: &'a cairn::smt::ProtocolProofRecord, name: &str) -> &'a str {
    rec.invariants
        .iter()
        .find(|i| i.name == name)
        .map(|i| i.inductive.as_str())
        .unwrap_or_else(|| panic!("missing invariant `{name}`: {rec:?}"))
}

#[test]
fn lemma_guided_k_induction_closes_b_via_lemma_a_despite_non_inductive_c() {
    let solver = find_smt_solver().expect("SMT solver required for lemma k-induction test");
    // `guarded` is 1-step inductive on its own. `no_err` fails standalone
    // k-induction (with `guarded` false, `armed` follows the free input), and
    // fails k=1 even with lemma `guarded`, but closes at k=2 using it.
    // `below_cap` holds only up to the BMC bound (counter reaches 50 later).
    let src = |bound: u32, name: &str| {
        format!(
            r#"unit demo.lemma_abc v1
type LState = {{ guard: bool, armed: bool, err: bool, n: i32 }}
op init_l() -> LState
  budget auto
{{
  return LState {{ guard: true, armed: false, err: false, n: 0 }};
}}
op step_l(s: LState, x: bool) -> LState
  budget auto
{{
  return LState {{ guard: s.guard, armed: x && !s.guard, err: s.armed, n: s.n + 1 }};
}}
protocol {name} {{
  state: LState
  init: init_l
  bound: {bound}
  step: step_l
  invariant guarded: state.guard
  invariant no_err: !state.err
  invariant below_cap: state.n != 50
}}
"#
        )
    };
    let report = verify_program_smt(&check_proto_src(&src(3, "LemmaAbc")), &solver).unwrap();
    let [rec] = &report.protocols[..] else {
        panic!("expected one protocol");
    };
    assert!(
        !rec.inductive,
        "non-inductive `below_cap` blocks closure: {rec:?}"
    );
    assert_eq!(report.inductive_protocols, 0);
    assert!(rec.invariants.iter().all(|i| i.bmc == "unsat"));
    assert_eq!(inv_status(rec, "guarded"), "unsat", "{rec:?}");
    assert_eq!(
        inv_status(rec, "no_err"),
        "unsat",
        "lemma `guarded` + k=2 must close `no_err`: {rec:?}"
    );
    assert_eq!(inv_status(rec, "below_cap"), "sat", "{rec:?}");
    let built = build_and_verify_proto("lemma_abc", &src(3, "LemmaAbcBuild"));
    assert!(!built.inductive);
    assert!(
        built
            .invariants
            .iter()
            .map(|i| (i.name.as_str(), i.inductive.as_str()))
            .eq([
                ("guarded", "unsat"),
                ("no_err", "unsat"),
                ("below_cap", "sat")
            ]),
        "{built:?}"
    );
}

#[test]
fn lemma_guided_k2_chain_promotes_protocol_inductive() {
    let solver = find_smt_solver().expect("SMT solver required for lemma k=2 chain test");
    // `no_err` closes at standalone k=2 (`hot` is cleared every step);
    // `no_flag` closes at k=2 only with lemma `no_err` (standalone needs k=3).
    let src = |bound: u32, name: &str| {
        format!(
            r#"unit demo.lemma_chain v1
type CState = {{ armed: bool, hot: bool, err: bool, pend: bool, flag: bool }}
op init_c() -> CState
  budget auto
{{
  return CState {{ armed: false, hot: false, err: false, pend: false, flag: false }};
}}
op step_c(s: CState, x: bool) -> CState
  budget auto
{{
  return CState {{ armed: x, hot: false, err: s.armed && s.hot, pend: false, flag: s.err || s.pend }};
}}
protocol {name} {{
  state: CState
  init: init_c
  bound: {bound}
  step: step_c
  invariant no_err: !state.err
  invariant no_flag: !state.flag
}}
"#
        )
    };
    let r1 = verify_program_smt(&check_proto_src(&src(1, "LemmaChain1")), &solver).unwrap();
    assert_eq!(r1.inductive_protocols, 0, "bound=1 caps k at 1");
    let r2 = verify_program_smt(&check_proto_src(&src(2, "LemmaChain2")), &solver).unwrap();
    assert_eq!(r2.inductive_protocols, 1, "{:?}", r2.protocols);
    assert!(
        r2.protocols[0]
            .invariants
            .iter()
            .all(|i| i.bmc == "unsat" && i.inductive == "unsat")
    );
    let rec = build_and_verify_proto("lemma_chain", &src(2, "LemmaChainBuild"));
    assert!(rec.inductive);
    assert!(rec.invariants.iter().all(|i| i.inductive == "unsat"));
}

#[test]
fn lemma_guided_k_induction_never_promotes_bound_plus_one_violation() {
    let solver = find_smt_solver().expect("SMT solver required for lemma soundness test");
    // `not_bad` is BMC-valid to bound=2 but violated at step 3. If it were
    // (unsoundly) used as a lemma, `no_alarm` (violated at step 4) would close
    // at k=1; `steady` is a genuine lemma that must still be reported.
    let src = |bound: u32| {
        format!(
            r#"unit demo.lemma_unsound v1
type Ph = S0 | S1 | S2 | Bad
type UState = {{ phase: Ph, alarm: bool, ok: bool }}
op init_u() -> UState
  budget auto
{{
  return UState {{ phase: Ph.S0, alarm: false, ok: true }};
}}
op step_u(s: UState) -> UState
  budget auto
{{
  match s.phase {{
    Ph.S0 => {{ return UState {{ phase: Ph.S1, alarm: false, ok: s.ok }}; }}
    Ph.S1 => {{ return UState {{ phase: Ph.S2, alarm: false, ok: s.ok }}; }}
    Ph.S2 => {{ return UState {{ phase: Ph.Bad, alarm: false, ok: s.ok }}; }}
    Ph.Bad => {{ return UState {{ phase: Ph.Bad, alarm: true, ok: s.ok }}; }}
  }}
}}
protocol LemmaUnsound {{
  state: UState
  init: init_u
  bound: {bound}
  step: step_u
  invariant steady: state.ok
  invariant not_bad: state.phase != Ph.Bad
  invariant no_alarm: !state.alarm
}}
"#
        )
    };
    let report = verify_program_smt(&check_proto_src(&src(2)), &solver).unwrap();
    let [rec] = &report.protocols[..] else {
        panic!("expected one protocol");
    };
    assert!(!rec.inductive, "{rec:?}");
    assert_eq!(inv_status(rec, "steady"), "unsat", "{rec:?}");
    assert_ne!(
        inv_status(rec, "not_bad"),
        "unsat",
        "step-3 violation must never be promoted: {rec:?}"
    );
    assert_ne!(
        inv_status(rec, "no_alarm"),
        "unsat",
        "invariant provable only from unproved `not_bad` must not be promoted: {rec:?}"
    );
    let err = verify_program_smt(&check_proto_src(&src(3)), &solver)
        .expect_err("bound=3 must catch the reachable step-3 violation");
    assert!(
        err.contains("PROTOCOL COUNTEREXAMPLE:") && err.contains("violated at step 3"),
        "expected step-3 counterexample, got:\n{err}"
    );
}
