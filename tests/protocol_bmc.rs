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
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::smt::{find_smt_solver, verify_program_smt};
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

fn tmp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("cairn-proto-{tag}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir tmp");
    dir
}

fn lease_protocol_src() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples/spawn-lease-protocol/lease_protocol.ca");
    fs::read_to_string(&path).expect("read lease_protocol.ca")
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
    let opts = BuildOptions {
        out_dir: out_dir.clone(),
        extern_inputs: Vec::new(),
        source_digests: Vec::new(),
    };
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("leaseproto".to_string()),
        ts: false,
        py: false,
        verify_emitted: false,
    };
    let build = verify_and_build_with_targets(&prog, &opts, ExternPolicy::RequireReal, &targets)
        .expect("full build with protocol BMC + differential oracle must succeed");
    assert!(out_dir.join("cairn_verified.rs").is_file());
    assert!(out_dir.join("cairn_verified.go").is_file());
    assert!(out_dir.join("cairn.proof.json").is_file());
    assert!(build.verified_cases > 0);
    let _ = fs::remove_dir_all(&out_dir);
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
    let err1 = verify_program_smt(&check_program(vec![parse_unit(&bug1).unwrap()]).unwrap(), &solver)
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
    let err2 = verify_program_smt(&check_program(vec![parse_unit(&bug2).unwrap()]).unwrap(), &solver)
        .expect_err("BMC must catch Bug #2 (false attempt refund on confirmed lease drop)");
    assert!(
        err2.contains("PROTOCOL COUNTEREXAMPLE:") && err2.contains("no_false_refund"),
        "expected no_false_refund counterexample trace, got:\n{err2}"
    );
    eprintln!("=== CAIRN v2.0 BUG #2 TRACE ===\n{err2}");

    // Bug #3 (Spawn/schema.sql): `v_fenced` excludes `completed` for `v_held`,
    // leaving a running node blind until self-fence after job completes in PG.
    let bug3 = base.replacen(
        "        // Fix #2a & #3: Any `v_held` lease whose PG state is NOT `Leased` at matching\n        // epoch (including `Completed` or past-grace `ResultPending`) is IMMEDIATELY\n        // returned in `v_fenced`, so the node stops it without running blind.\n        return LeaseProtoState {\n            pg: s.pg,\n            node: NodeState.Idle,",
        "        if s.pg == PgState.Completed && same_epoch {\n            return LeaseProtoState {\n                pg: s.pg,\n                node: NodeState.Running,\n                pg_epoch: s.pg_epoch,\n                node_epoch: s.node_epoch,\n                grant_confirmed: s.grant_confirmed,\n                grace_expired: s.grace_expired,\n                attempts: s.attempts,\n                confirmed_runs: s.confirmed_runs,\n                split_brain: s.split_brain,\n                grace_extended_after_abandon: s.grace_extended_after_abandon,\n                blind_completed_held: true,\n                abandoned_local: s.abandoned_local\n            };\n        }\n        return LeaseProtoState {\n            pg: s.pg,\n            node: NodeState.Idle,",
        1,
    );
    assert_ne!(bug3, base, "bug3 patch must apply");
    let err3 = verify_program_smt(&check_program(vec![parse_unit(&bug3).unwrap()]).unwrap(), &solver)
        .expect_err("BMC must catch Bug #3 (completed-while-held blind spot)");
    assert!(
        err3.contains("PROTOCOL COUNTEREXAMPLE:") && err3.contains("no_completed_held_blind"),
        "expected no_completed_held_blind counterexample trace, got:\n{err3}"
    );
    eprintln!("=== CAIRN v2.0 BUG #3 TRACE ===\n{err3}");
}
