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
    // An armed state is unreachable from start, but allowed by both invariants.
    // The next transition from it breaks safe while preserving stable.
    let src = r#"unit demo.partial v1
type Flags = { armed: bool, error: bool, ready: bool }
op start() -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { armed: false, error: false, ready: true };
}
op advance(s: Flags) -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { error: s.armed, ..s };
}
protocol Partial {
  state: Flags
  init: start
  bound: 4
  step: advance
  invariant stable: state.ready
  invariant safe: !state.error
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
        "            node: NodeState.Idle,\n            pg_epoch: s.pg_epoch,\n            node_epoch: s.node_epoch,\n            grant_confirmed: s.grant_confirmed,\n            grace_expired: s.grace_expired,\n            attempts: s.attempts,\n            confirmed_runs: s.confirmed_runs,\n            split_brain: s.split_brain,\n            grace_extended_after_abandon: s.grace_extended_after_abandon,\n            blind_completed_held: s.blind_completed_held,\n            abandoned_local: true",
        "            node: NodeState.FinishedPending,\n            pg_epoch: s.pg_epoch,\n            node_epoch: s.node_epoch,\n            grant_confirmed: s.grant_confirmed,\n            grace_expired: s.grace_expired,\n            attempts: s.attempts,\n            confirmed_runs: s.confirmed_runs,\n            split_brain: s.split_brain,\n            grace_extended_after_abandon: s.grace_extended_after_abandon,\n            blind_completed_held: s.blind_completed_held,\n            abandoned_local: true",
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
        "        let next_attempts: i32 = s.attempts;\n        if !s.grant_confirmed {\n            next_attempts = s.attempts - 1;\n        }",
        "        let next_attempts: i32 = s.attempts - 1;",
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
type Flags = { armed: bool, error: bool, ready: bool }
op start() -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { armed: false, error: false, ready: true };
}
op advance(s: Flags) -> Flags
  budget mem <= 16, steps <= 8
{
  return Flags { error: s.armed, ..s };
}
protocol Partial {
  state: Flags
  init: start
  bound: 4
  step: advance
  invariant stable: state.ready
  invariant safe: !state.error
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
