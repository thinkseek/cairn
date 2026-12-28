//! End-to-end verification tests for Cairn (`cairnc`):
//! - Full PA production specs (`approval.ca` + `tools.ca` + `guard.ca`) via LLVM
//! - Adversarial negative checks: budget violation, pure/effect violation, trace violation,
//!   and buggy foreign `extern "c"` black-box violation caught at FFI boundary
//! - Real cross-language Swift 6 FFI call into Cairn's LLVM-compiled `libcairn.a`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, ExternPolicy, LockStatus, evaluate_lock, load_units_from_paths, read_lock_file,
    verify_and_build, verify_and_build_with_policy, write_lock_file,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fresh_tmp(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("cairn_test_{name}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn pa_specs_compile_verify_and_link_with_swift() {
    let pa_dir = repo_root().join("examples/pa");
    let paths = vec![
        pa_dir.join("approval.ca"),
        pa_dir.join("tools.ca"),
        pa_dir.join("guard.ca"),
    ];
    let (units, digests) = load_units_from_paths(&paths).expect("parse PA .ca units");
    let prog = check_program(units).expect("static + compositional check PA units");

    let out_dir = fresh_tmp("pa_ok");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![pa_dir.join("extern_impl.c")],
            source_digests: digests,
        },
    )
    .expect("Compile == Verify must pass for PA units");

    // 12 (evaluate) + 16 (decide) + 60 (dispatch) + 192 (guard.step) = 280 native cases,
    // plus 3 extern "c" ops in tools.ca (5 i32 reps each) = 15 -> 295 exhaustive cases
    assert_eq!(report.verified_cases, 295);
    assert!(report.archive_path.is_file());
    assert!(report.header_path.is_file());
    assert!(report.proof_path.is_file());

    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof.contains("\"schema\": \"cairn.proof.v1\""));
    assert!(proof.contains("\"verified_cases\": 295"));
    assert!(proof.contains("pa_ext_run_handler"));
    assert!(proof.contains("pa_ext_redact_output"));

    // Cross-language FFI proof: compile & run real Swift binary against libcairn.a + extern_impl.c!
    if Command::new("swiftc").arg("--version").output().is_ok() {
        let ext_obj = out_dir.join("extern_impl.o");
        let cc = Command::new("clang")
            .args([
                "-O2",
                "-c",
                pa_dir.join("extern_impl.c").to_str().unwrap(),
                "-o",
                ext_obj.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{}",
            String::from_utf8_lossy(&cc.stderr)
        );

        let swift_bin = out_dir.join("swift_pa_consumer");
        let sc = Command::new("swiftc")
            .args([
                pa_dir.join("swift_consumer.swift").to_str().unwrap(),
                report.archive_path.to_str().unwrap(),
                ext_obj.to_str().unwrap(),
                "-o",
                swift_bin.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            sc.status.success(),
            "swiftc link failed: {}",
            String::from_utf8_lossy(&sc.stderr)
        );

        let run = Command::new(&swift_bin).output().unwrap();
        assert!(
            run.status.success(),
            "swift consumer failed: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("SWIFT_CAIRN_FFI_OK"));
    }

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn rejects_compositional_budget_under_declaration_statically() {
    let base = parse_unit(
        r#"
unit a v1
op child(x: i32) -> i32
  budget mem <= 1KiB, steps <= 32
  trace forbid io
{
  return x;
}
"#,
    )
    .unwrap();
    let parent = parse_unit(
        r#"
unit b v1
uses a
op parent(x: i32) -> i32
  budget mem <= 512B, steps <= 64
  trace forbid io
{
  return a.child(x);
}
"#,
    )
    .unwrap();
    let err = check_program(vec![base, parent]).unwrap_err();
    assert!(err.contains("budget violation"), "got: {err}");
}

#[test]
fn rejects_pure_op_calling_effectful_extern() {
    let u = parse_unit(
        r#"
unit eff v1
op extern "c" ext_io(x: i32) -> i32
  budget mem <= 64B, steps <= 8
op pure_fn(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return ext_io(x);
}
"#,
    )
    .unwrap();
    let err = check_program(vec![u]).unwrap_err();
    assert!(err.contains("cannot call effectful op"), "got: {err}");
}

#[test]
fn catches_trace_forbidden_call_and_emits_no_proof() {
    let u = parse_unit(
        r#"
unit bad_trace v1
type Risk = Low | High
op extern "c" dangerous(x: i32) -> i32
  budget mem <= 64B, steps <= 8
op run(r: Risk, x: i32) -> i32
  budget mem <= 64B, steps <= 32
  trace when r == High => forbid dangerous
{
  // Bug: calls dangerous even on High risk!
  return dangerous(x);
}
"#,
    )
    .unwrap();
    let prog = check_program(vec![u]).unwrap();
    let out_dir = fresh_tmp("bad_trace");
    let err = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![],
            source_digests: vec![],
        },
        ExternPolicy::AllowStubs,
    )
    .unwrap_err();
    assert!(err.contains("forbid dangerous"), "got: {err}");
    assert!(!out_dir.join("cairn.proof.json").exists());
    assert!(!out_dir.join("libcairn.a").exists());
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn catches_buggy_foreign_black_box_at_ffi_boundary() {
    let pa_dir = repo_root().join("examples/pa");
    let paths = vec![pa_dir.join("approval.ca"), pa_dir.join("tools.ca")];
    let (units, digests) = load_units_from_paths(&paths).unwrap();
    let prog = check_program(units).unwrap();

    let out_dir = fresh_tmp("bad_extern");
    let buggy_c = out_dir.join("buggy_extern.c");
    fs::write(
        &buggy_c,
        r#"
#include <stdint.h>
int32_t pa_ext_run_handler(int32_t tool_id) { return tool_id; }
int32_t pa_ext_enqueue_approval(int32_t tool_id) { (void)tool_id; return 1; }
/* BUG: violates `rule when true => out >= 0`! */
int32_t pa_ext_redact_output(int32_t raw_code) { (void)raw_code; return -7; }
"#,
    )
    .unwrap();

    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![buggy_c],
            source_digests: digests,
        },
    )
    .unwrap_err();
    assert!(
        err.contains("extern black-box `pa.tools.redact_output` violated rule #0"),
        "got: {err}"
    );
    assert!(!out_dir.join("cairn.proof.json").exists());
    assert!(!out_dir.join("libcairn.a").exists());
    let _ = fs::remove_dir_all(&out_dir);
}

// ===================== Content-addressed lock (`--lock`) E2E =====================

/// A tiny always-passing native unit: 5 exhaustive i32 cases under a generous budget.
const LOCK_FIXTURE_CA: &str = r#"unit lockdemo v1
op add_one(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x + 1;
}
"#;

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

/// Run the built `cairnc` binary in `dir`. When `fake_bin` is set it is prepended to PATH
/// so a failing logging `clang` shim intercepts compiler invocations.
fn run_cairnc(
    dir: &Path,
    args: &[&str],
    fake_bin: Option<&Path>,
    fake_log: Option<&Path>,
) -> std::process::Output {
    let mut cmd = Command::new(cairnc_bin());
    cmd.current_dir(dir).args(args);
    if let Some(fake) = fake_bin {
        let old_path = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old_path}", fake.display()));
    }
    if let Some(log) = fake_log {
        cmd.env("CAIRN_FAKE_CLANG_LOG", log);
    }
    cmd.output().expect("spawn cairnc")
}

fn stdout_lossy(out: &std::process::Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_lossy(out: &std::process::Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// Install a `clang` shim that records every invocation and fails with status 97. A cache
/// hit must never reach it; a cache miss that tries to rebuild will.
fn install_failing_clang_shim(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    let clang = bin_dir.join("clang");
    fs::write(
        &clang,
        "#!/bin/sh\necho clang-invoked >> \"$CAIRN_FAKE_CLANG_LOG\"\nexit 97\n",
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&clang, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

#[test]
fn lock_cache_hit_skips_rebuild_and_verify_lock_passes() {
    let dir = fresh_tmp("lock_hit");
    let src = dir.join("demo.ca");
    fs::write(&src, LOCK_FIXTURE_CA).unwrap();
    let archive = dir.join("out/libcairn.a");
    let lock = "cairn.lock.json";

    // First build is a real verify+build and writes the lock.
    let first = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        first.status.success(),
        "initial build failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&first),
        stderr_lossy(&first)
    );
    assert!(archive.is_file());
    let lock_text = fs::read_to_string(dir.join(lock)).unwrap();
    assert!(lock_text.contains("\"schema\": \"cairn.lock.v1\""));
    assert!(lock_text.contains("canonical_ir_sha256"));
    assert!(lock_text.contains("archive_sha256"));
    assert!(lock_text.contains("demo.ca"));
    let archive_before = fs::read(&archive).unwrap();

    // Failing/logging clang shim: an exact hit must succeed without spawning it.
    let fake_bin = dir.join("fakebin");
    let fake_log = dir.join("clang-invocations.log");
    install_failing_clang_shim(&fake_bin);

    let hit = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(
        hit.status.success(),
        "cache-hit build must not need clang:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&hit),
        stderr_lossy(&hit)
    );
    assert!(stdout_lossy(&hit).contains("CACHE HIT"));
    assert!(
        !fake_log.exists(),
        "clang was invoked even though the lock matched"
    );
    assert_eq!(
        fs::read(&archive).unwrap(),
        archive_before,
        "archive bytes must be untouched on a cache hit"
    );

    // `verify --lock` is a pure zero-drift digest gate and also skips clang.
    let verified = run_cairnc(
        &dir,
        &["verify", "demo.ca", "--out", "out", "--lock", lock],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(
        verified.status.success(),
        "verify --lock failed on a clean lock:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&verified),
        stderr_lossy(&verified)
    );
    assert!(stdout_lossy(&verified).contains("LOCK OK"));
    assert!(!fake_log.exists(), "clang invoked during verify --lock");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_source_edit_triggers_reverification_and_updates_lock() {
    let dir = fresh_tmp("lock_edit");
    let src = dir.join("demo.ca");
    fs::write(&src, LOCK_FIXTURE_CA).unwrap();
    let lock = "cairn.lock.json";

    let first = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        first.status.success(),
        "initial build failed: {}",
        stderr_lossy(&first)
    );
    let lock_v1 = fs::read_to_string(dir.join(lock)).unwrap();

    // Semantic source edit changes the source SHA-256 (and the lowered code).
    let edited = LOCK_FIXTURE_CA.replace("return x + 1;", "return x + 2;");
    fs::write(&src, edited).unwrap();

    // With a failing clang shim, the edit must force a cache miss and an attempted rebuild.
    let fake_bin = dir.join("fakebin");
    let fake_log = dir.join("clang-invocations.log");
    install_failing_clang_shim(&fake_bin);
    let attempted = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(
        !attempted.status.success(),
        "edited source must invalidate the lock and attempt re-verification"
    );
    assert!(
        fake_log.exists(),
        "rebuild after source edit must invoke clang"
    );

    // A real rebuild succeeds and refreshes the lock to the new digests.
    let rebuilt = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        rebuilt.status.success(),
        "rebuild after edit failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&rebuilt),
        stderr_lossy(&rebuilt)
    );
    let lock_v2 = fs::read_to_string(dir.join(lock)).unwrap();
    assert_ne!(
        lock_v1, lock_v2,
        "lock file must be updated after a source edit"
    );

    let verified = run_cairnc(
        &dir,
        &["verify", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        verified.status.success(),
        "verify --lock after rebuild should pass: {}",
        stderr_lossy(&verified)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_tampered_archive_fails_closed() {
    let dir = fresh_tmp("lock_tamper");
    let archive = dir.join("out/libcairn.a");
    let lock = "cairn.lock.json";
    fs::write(dir.join("demo.ca"), LOCK_FIXTURE_CA).unwrap();

    let first = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        first.status.success(),
        "initial build failed: {}",
        stderr_lossy(&first)
    );
    assert!(archive.is_file());

    // Tamper with the locked static archive (append bytes).
    fs::OpenOptions::new()
        .append(true)
        .open(&archive)
        .and_then(|mut f| std::io::Write::write_all(&mut f, b"\nTAMPERED-BYTE\n"))
        .unwrap();

    // `verify --lock` must fail closed (non-zero) and name the drifted artifact.
    let verified = run_cairnc(
        &dir,
        &["verify", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        !verified.status.success(),
        "tampered libcairn.a must fail `cairnc verify --lock`"
    );
    let err = stderr_lossy(&verified);
    assert!(
        err.contains("libcairn.a"),
        "failure must name libcairn.a, got: {err}"
    );

    // `build --lock` must also notice the archive drift and attempt a rebuild.
    let fake_bin = dir.join("fakebin");
    let fake_log = dir.join("clang-invocations.log");
    install_failing_clang_shim(&fake_bin);
    let rebuild_attempt = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(
        !rebuild_attempt.status.success(),
        "tampered archive must be a cache miss for build --lock"
    );
    assert!(fake_log.exists(), "drifted archive must trigger a rebuild");

    // A genuine rebuild repairs the archive and the lock, restoring a clean gate.
    let repaired = run_cairnc(
        &dir,
        &["build", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        repaired.status.success(),
        "repair rebuild failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&repaired),
        stderr_lossy(&repaired)
    );
    let verified = run_cairnc(
        &dir,
        &["verify", "demo.ca", "--out", "out", "--lock", lock],
        None,
        None,
    );
    assert!(
        verified.status.success(),
        "verify --lock after repair should pass: {}",
        stderr_lossy(&verified)
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------- Focused lock classification / serialization tests (public API) ----------

fn lock_fixture(dir: &Path, archive_bytes: &[u8]) -> (PathBuf, PathBuf) {
    let lock = dir.join("cairn.lock.json");
    let archive = dir.join("libcairn.a");
    fs::write(&archive, archive_bytes).unwrap();
    (lock, archive)
}

#[test]
fn lock_api_round_trip_is_deterministic_and_classifies_hit() {
    let dir = fresh_tmp("lock_api_hit");
    let (lock, archive) = lock_fixture(&dir, b"archive-bytes");
    let sources = vec![
        ("zebra.ca".to_string(), "z-sha".to_string()),
        ("alpha.ca".to_string(), "a-sha".to_string()),
    ];
    let arc_sha = sha256_hex(b"archive-bytes");
    write_lock_file(&lock, &sources, "ir-sha", &arc_sha).unwrap();
    let first = fs::read_to_string(&lock).unwrap();

    // Re-writing in reversed source order must yield byte-identical, sorted output.
    let reversed: Vec<_> = sources.iter().rev().cloned().collect();
    write_lock_file(&lock, &reversed, "ir-sha", &arc_sha).unwrap();
    assert_eq!(first, fs::read_to_string(&lock).unwrap());
    assert!(first.contains("\"schema\": \"cairn.lock.v1\""));
    assert!(first.find("alpha.ca").unwrap() < first.find("zebra.ca").unwrap());

    let parsed = read_lock_file(&lock).unwrap();
    assert_eq!(parsed.schema, "cairn.lock.v1");
    assert_eq!(parsed.canonical_ir_sha256, "ir-sha");
    assert_eq!(parsed.archive_sha256, arc_sha);

    assert_eq!(
        evaluate_lock(&lock, &sources, "ir-sha", &archive),
        LockStatus::CacheHit {}
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_api_edited_source_is_tampered_named_path() {
    let dir = fresh_tmp("lock_api_src");
    let (lock, archive) = lock_fixture(&dir, b"arc");
    let sources = vec![("mod.ca".to_string(), "old-src".to_string())];
    write_lock_file(&lock, &sources, "ir", &sha256_hex(b"arc")).unwrap();
    let edited = vec![("mod.ca".to_string(), "new-src".to_string())];
    assert_eq!(
        evaluate_lock(&lock, &edited, "ir", &archive),
        LockStatus::Tampered {
            path: "mod.ca".to_string()
        }
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_api_tampered_archive_is_named_libcairn_a() {
    let dir = fresh_tmp("lock_api_arc");
    let (lock, archive) = lock_fixture(&dir, b"original");
    let sources = vec![("m.ca".to_string(), "s".to_string())];
    write_lock_file(&lock, &sources, "ir", &sha256_hex(b"original")).unwrap();
    fs::write(&archive, b"tampered").unwrap();
    assert_eq!(
        evaluate_lock(&lock, &sources, "ir", &archive),
        LockStatus::Tampered {
            path: "libcairn.a".to_string()
        }
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_api_ir_mismatch_is_named_canonical_ir() {
    let dir = fresh_tmp("lock_api_ir");
    let (lock, archive) = lock_fixture(&dir, b"arc");
    let sources = vec![("m.ca".to_string(), "s".to_string())];
    write_lock_file(&lock, &sources, "locked-ir", &sha256_hex(b"arc")).unwrap();
    assert_eq!(
        evaluate_lock(&lock, &sources, "different-ir", &archive),
        LockStatus::Tampered {
            path: "canonical_ir_sha256".to_string()
        }
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_api_missing_malformed_or_bad_schema_is_cache_miss() {
    let dir = fresh_tmp("lock_api_miss");
    let archive = dir.join("libcairn.a");
    fs::write(&archive, b"x").unwrap();
    let sources = vec![("m.ca".to_string(), "s".to_string())];

    let missing = dir.join("nope.json");
    assert!(matches!(
        evaluate_lock(&missing, &sources, "ir", &archive),
        LockStatus::CacheMiss { .. }
    ));

    let bad = dir.join("bad.json");
    fs::write(&bad, "{ not json").unwrap();
    assert!(matches!(
        evaluate_lock(&bad, &sources, "ir", &archive),
        LockStatus::CacheMiss { .. }
    ));

    let wrong_schema = dir.join("schema.json");
    fs::write(
        &wrong_schema,
        r#"{"schema":"other","canonical_ir_sha256":"i","archive_sha256":"a","sources":[]}"#,
    )
    .unwrap();
    assert!(matches!(
        evaluate_lock(&wrong_schema, &sources, "ir", &archive),
        LockStatus::CacheMiss { .. }
    ));

    // A source-set cardinality change is a miss (not a tamper).
    write_lock_file(&dir.join("set.json"), &sources, "ir", &sha256_hex(b"x")).unwrap();
    let changed = vec![
        ("m.ca".to_string(), "s".to_string()),
        ("n.ca".to_string(), "t".to_string()),
    ];
    assert!(matches!(
        evaluate_lock(&dir.join("set.json"), &changed, "ir", &archive),
        LockStatus::CacheMiss { .. }
    ));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lock_api_json_escapes_round_trip_through_public_reader() {
    let dir = fresh_tmp("lock_api_esc");
    let lock = dir.join("lock.json");
    // Path containing every escape `esc()` can emit: quote, backslash, newline.
    let tricky = "a\"b\\c\nd.ca";
    let sources = vec![(tricky.to_string(), "sha".to_string())];
    write_lock_file(&lock, &sources, "ir", "arc").unwrap();
    let parsed = read_lock_file(&lock).unwrap();
    assert_eq!(parsed.sources.len(), 1);
    assert_eq!(parsed.sources[0].path, tricky);
    assert_eq!(parsed.sources[0].sha256, "sha");
    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Objective 1: product structs (`type P = { ... }`) — parse/type-check/LLVM/
// deterministic C99 header/exhaustive verify, plus a real native C ABI link.
// ---------------------------------------------------------------------------

const STRUCT_POLICY_SRC: &str = r#"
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

/// C harness that drives the published C99 ABI through `libcairn.a`.
const STRUCT_C_HARNESS: &str = r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "cairn.h"

static int check_decision(cairn_structpolicy_PolicyDecision d, bool allow, int32_t code,
                          const char *tag) {
    if (d.allow != allow || d.code != code) {
        printf("FAIL %s: allow=%d code=%d (want allow=%d code=%d)\n",
               tag, (int)d.allow, (int)d.code, (int)allow, (int)code);
        return 1;
    }
    return 0;
}

int main(void) {
    cairn_structpolicy_PolicyInput in;

    in.risk = CAIRN_STRUCTPOLICY_RISKLEVEL_HIGH;
    in.denied = true;
    in.allowed = true;
    if (check_decision(cairn_structpolicy__decide(in), false, 0, "denied")) return 1;

    in.risk = CAIRN_STRUCTPOLICY_RISKLEVEL_LOW;
    in.denied = false;
    in.allowed = true;
    if (check_decision(cairn_structpolicy__decide(in), true, 1, "allowed-low")) return 2;

    in.risk = CAIRN_STRUCTPOLICY_RISKLEVEL_MEDIUM;
    in.denied = false;
    in.allowed = true;
    if (check_decision(cairn_structpolicy__decide(in), false, 2, "allowed-medium")) return 3;

    in.risk = CAIRN_STRUCTPOLICY_RISKLEVEL_LOW;
    in.denied = false;
    in.allowed = false;
    if (check_decision(cairn_structpolicy__decide(in), false, 3, "neither")) return 4;

    if (check_decision(cairn_structpolicy__code_of(42), true, 42, "code_of")) return 5;

    printf("STRUCT_C_HARNESS_OK\n");
    return 0;
}
"#;

/// Find a C driver for the optional native harness. Mirrors the discovery in
/// `cairn::verify`: a working `clang` first, then `zig cc`, then a plain
/// `cc`/`gcc` (the gate sandbox is gcc-only and the archive is produced by the
/// portable C99 fallback, whose natural ABI is consumed identically).
fn struct_c_driver() -> Option<(PathBuf, Vec<String>)> {
    let clang_ok = Command::new("clang")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if clang_ok {
        return Some((PathBuf::from("clang"), Vec::new()));
    }
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(path) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path) {
            candidates.push(dir.join("zig"));
        }
    }
    candidates.extend([
        PathBuf::from("/data00/spawn-toolchain/bin/zig"),
        PathBuf::from("/usr/local/bin/zig"),
        PathBuf::from("/usr/bin/zig"),
    ]);
    for zig in candidates {
        if zig.is_file() {
            return Some((zig, vec!["cc".to_string()]));
        }
    }
    // gcc/cc fallback: the generated C99 archive is a plain native static lib.
    for name in ["cc", "gcc"] {
        if let Some(path) = std::env::var_os("PATH").and_then(|p| {
            std::env::split_paths(&p)
                .map(|d| d.join(name))
                .find(|c| c.is_file())
        }) {
            return Some((path, Vec::new()));
        }
    }
    None
}

#[test]
fn struct_taking_and_returning_ops_compile_verify_and_link_native() {
    let dir = fresh_tmp("struct_e2e");
    let out = dir.join("out");

    let units = vec![parse_unit(STRUCT_POLICY_SRC).expect("parse struct fixture")];
    let prog = check_program(units).expect("struct fixture must type-check");

    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![(
                "structpolicy.ca".to_string(),
                sha256_hex(STRUCT_POLICY_SRC.as_bytes()),
            )],
        },
    )
    .expect("struct-taking/returning ops must pass Compile==Verify");

    // decide: 3 risk variants * 2 denied * 2 allowed = 12 leaves.
    // code_of: 5 scalar probe values = 5 leaves. Total 17 exhaustive cases.
    assert_eq!(report.verified_cases, 17);
    assert!(report.archive_path.is_file());
    assert!(report.header_path.is_file());
    assert!(report.proof_path.is_file());

    // Deterministic C99 typedef structs with declared field order + C types.
    let header = fs::read_to_string(&report.header_path).unwrap();
    assert!(
        header.contains("typedef struct cairn_structpolicy_PolicyInput {"),
        "header missing PolicyInput struct:\n{header}"
    );
    assert!(
        header.contains("} cairn_structpolicy_PolicyInput;"),
        "header missing PolicyInput tag close:\n{header}"
    );
    assert!(header.contains("    int32_t risk;"));
    assert!(header.contains("    bool denied;"));
    assert!(header.contains("    bool allowed;"));
    assert!(
        header.contains("typedef struct cairn_structpolicy_PolicyDecision {"),
        "header missing PolicyDecision struct:\n{header}"
    );
    assert!(header.contains("    bool allow;"));
    assert!(header.contains("    int32_t code;"));
    assert!(
        header.contains("cairn_structpolicy_PolicyDecision cairn_structpolicy__decide(cairn_structpolicy_PolicyInput in);"),
        "header decide signature wrong:\n{header}"
    );
    assert!(
        header.contains(
            "cairn_structpolicy_PolicyDecision cairn_structpolicy__code_of(int32_t code);"
        ),
        "header code_of signature wrong:\n{header}"
    );

    // Clean named aggregate LLVM types with insert/extract projection and the
    // clang-compatible 8-byte one-word legalized SysV signature (i64).
    let release_ll = fs::read_to_string(out.join("release.ll")).unwrap();
    assert!(release_ll.contains("%struct.cairn_structpolicy_PolicyInput = type { i32, i1, i1 }"));
    assert!(release_ll.contains("%struct.cairn_structpolicy_PolicyDecision = type { i1, i32 }"));
    assert!(release_ll.contains("define i64 @cairn_structpolicy__decide(i64"));
    assert!(release_ll.contains("insertvalue %struct.cairn_structpolicy_PolicyDecision"));
    assert!(release_ll.contains("extractvalue %struct.cairn_structpolicy_PolicyInput"));

    let verify_ll = fs::read_to_string(out.join("verify.ll")).unwrap();
    assert!(verify_ll.contains("%struct.cairn_structpolicy_PolicyInput = type { i32, i1, i1 }"));
    assert!(verify_ll.contains("extractvalue %struct.cairn_structpolicy_PolicyInput"));

    // The proof records the struct case count.
    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof.contains("\"verified_cases\": 17"));

    // Strong ABI check: compile a real C consumer against libcairn.a and run it.
    if let Some((driver, prefix)) = struct_c_driver() {
        let harness_c = dir.join("struct_harness.c");
        fs::write(&harness_c, STRUCT_C_HARNESS).unwrap();
        let harness_bin = dir.join("struct_harness");

        let mut compile = Command::new(&driver);
        compile.args(&prefix);
        compile.args([
            "-O2",
            "-I",
            out.to_str().unwrap(),
            harness_c.to_str().unwrap(),
            report.archive_path.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ]);
        let compiled = compile.output().expect("spawn C driver for struct harness");
        assert!(
            compiled.status.success(),
            "C struct harness failed to link:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );

        let run = Command::new(&harness_bin).output().unwrap();
        assert!(
            run.status.success(),
            "C struct harness exited nonzero:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(
            String::from_utf8_lossy(&run.stdout).contains("STRUCT_C_HARNESS_OK"),
            "harness did not report success: {}",
            String::from_utf8_lossy(&run.stdout)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn struct_field_type_mismatch_is_rejected_by_checker() {
    let src = r#"
unit struct_bad_e2e v1
type P = { denied: bool }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { denied: 1 };
}
"#;
    let units = vec![parse_unit(src).expect("parse mismatch fixture")];
    let err = check_program(units).expect_err("bool struct field fed an int must be rejected");
    assert!(err.contains("struct literal"), "got: {err}");
    assert!(err.contains("`denied`"), "got: {err}");
    assert!(err.contains("expected `Bool`"), "got: {err}");
}

#[test]
fn cairnc_check_rejects_struct_type_mismatch() {
    let dir = fresh_tmp("struct_cli_neg");
    let src = dir.join("bad.ca");
    fs::write(
        &src,
        r#"
unit struct_bad_cli v1
type P = { denied: bool }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { denied: 1 };
}
"#,
    )
    .unwrap();

    let out = run_cairnc(&dir, &["check", "bad.ca"], None, None);
    assert!(
        !out.status.success(),
        "mismatched struct must fail `cairnc check`"
    );
    let err = stderr_lossy(&out);
    assert!(err.contains("expected `Bool`"), "unexpected stderr: {err}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cross_unit_structs_resolve_owner_emit_shared_layout_and_verify() {
    let dir = fresh_tmp("struct_cross_unit");
    let out = dir.join("out");

    let base = parse_unit(
        r#"
unit cstruct.base v1
type Level = Low | High
type Box = { level: Level, n: i32, flag: bool }
op make_box(level: Level, n: i32, flag: bool) -> Box
  budget mem <= 64B, steps <= 64
{
  return Box { level: level, n: n, flag: flag };
}
"#,
    )
    .unwrap();
    let app = parse_unit(
        r#"
unit cstruct.app v1
uses cstruct.base
op inspect(b: Box) -> i32
  budget mem <= 64B, steps <= 128
{
  if b.flag {
    if b.level == Low {
      return b.n + 1;
    }
    return b.n + 2;
  }
  return b.n;
}
op build_low(n: i32) -> Box
  budget mem <= 128B, steps <= 128
{
  return cstruct.base.make_box(Low, n, true);
}
"#,
    )
    .unwrap();

    let prog = check_program(vec![base, app]).expect("cross-unit structs must check");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect("cross-unit struct ops must pass Compile==Verify");

    // make_box: 2 levels * 5 n * 2 flag = 20; inspect(Box): 2 * 7 n * 2 flag = 28
    // (literals 1, 2 yield {MIN, -1, 0, 1, 2, 3, MAX}); build_low: 5 n = 5. Total 53 cases.
    assert_eq!(report.verified_cases, 53);

    let header = fs::read_to_string(&report.header_path).unwrap();
    assert!(header.contains("typedef struct cairn_cstruct_base_Box {"));
    assert!(header.contains("} cairn_cstruct_base_Box;"));
    assert!(
        header.contains("int32_t cairn_cstruct_app__inspect(cairn_cstruct_base_Box b);"),
        "cross-unit struct param must use the owner's tag:\n{header}"
    );
    assert!(header.contains("cairn_cstruct_base_Box cairn_cstruct_app__build_low(int32_t n);"));

    let ll = fs::read_to_string(out.join("release.ll")).unwrap();
    assert!(ll.contains("%struct.cairn_cstruct_base_Box = type { i32, i32, i1 }"));
    if cfg!(target_arch = "aarch64") {
        // 12-byte Box crosses as [2 x i64] under AAPCS64.
        assert!(ll.contains("define i32 @cairn_cstruct_app__inspect([2 x i64] %p_b_c0)"));
        assert!(ll.contains("call [2 x i64] @cairn_cstruct_base__make_box("));
    } else {
        // 12-byte Box crosses as the { i64, i32 } two-chunk ABI on x86_64 SysV.
        assert!(ll.contains("define i32 @cairn_cstruct_app__inspect(i64 %p_b_c0, i32 %p_b_c1)"));
        assert!(ll.contains("call { i64, i32 } @cairn_cstruct_base__make_box("));
    }

    let _ = fs::remove_dir_all(&dir);
}

// ===================== Objective 2: bounded `repeat` loops =====================

/// Exact-step bounded accumulation source.
///
/// Static / runtime step accounting (identical convention):
/// `let acc` 1 + `repeat` header 1 + 10 * `acc = acc + 1` (1 each) + `return` 1
/// = 13. The declared `steps <= 13` is therefore the exact worst-case budget and
/// the exhaustive verifier must accept equality (no over-declaration slack).
const REPEAT_ACCUMULATE_SRC: &str = r#"
unit repeat_e2e v1
op accumulate(start: i32) -> i32
  budget mem <= 64B, steps <= 13
  trace forbid io
  rule when true => out == start + 10
{
  let acc: i32 = start;
  repeat 10 {
    acc = acc + 1;
  }
  return acc;
}
"#;

#[test]
fn bounded_repeat_accumulation_passes_compile_verify_at_exact_step_budget() {
    let dir = fresh_tmp("repeat_ok");
    let out = dir.join("out");

    let unit = parse_unit(REPEAT_ACCUMULATE_SRC).expect("parse repeat fixture");
    let prog = check_program(vec![unit]).expect("exact-budget repeat must type-check and pass");

    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![(
                "repeat_e2e.ca".to_string(),
                sha256_hex(REPEAT_ACCUMULATE_SRC.as_bytes()),
            )],
        },
    )
    .expect("bounded repeat must pass Compile==Verify at the exact step budget");

    // Literals 10 (rule) and 1 (body) yield {MIN, -1, 0, 1, 2, 9, 10, 11, MAX} (9 cases).
    assert_eq!(report.verified_cases, 9);
    assert!(report.archive_path.is_file());
    assert!(report.header_path.is_file());
    assert!(report.proof_path.is_file());

    // Release LLVM: a structured counted loop with no runtime step instrumentation.
    let release_ll = fs::read_to_string(out.join("release.ll")).unwrap();
    assert!(
        release_ll.contains("rep_cond_"),
        "release cond:\n{release_ll}"
    );
    assert!(
        release_ll.contains("rep_body_"),
        "release body:\n{release_ll}"
    );
    assert!(
        release_ll.contains("rep_exit_"),
        "release exit:\n{release_ll}"
    );
    assert!(
        release_ll.contains("icmp sge i64"),
        "release bound compare:\n{release_ll}"
    );
    assert!(
        !release_ll.contains("cairn_rt_step"),
        "release must be step-free:\n{release_ll}"
    );

    // Verify LLVM keeps the per-statement step call, including the one inside
    // the loop body that executes once per iteration.
    let verify_ll = fs::read_to_string(out.join("verify.ll")).unwrap();
    assert!(verify_ll.contains("rep_cond_"), "verify cond:\n{verify_ll}");
    assert!(verify_ll.contains("call void @cairn_rt_step(i64 1)"));

    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof.contains("\"verified_cases\": 9"));

    // Strong native check: link the release archive into a real C driver and
    // confirm the loop returns start + 10 for every probe value.
    if let Some((driver, prefix)) = struct_c_driver() {
        let harness_c = dir.join("repeat_harness.c");
        fs::write(
            &harness_c,
            r#"
#include <stdint.h>
#include <stdio.h>
#include "cairn.h"
int main(void) {
    int32_t starts[5] = { -1, 0, 1, 42, 1024 };
    for (int i = 0; i < 5; i++) {
        int32_t got = cairn_repeat_e2e__accumulate(starts[i]);
        int32_t want = starts[i] + 10;
        if (got != want) {
            printf("REPEAT_BAD start=%d got=%d want=%d\n", starts[i], got, want);
            return 1;
        }
    }
    printf("REPEAT_C_HARNESS_OK\n");
    return 0;
}
"#,
        )
        .unwrap();
        let harness_bin = dir.join("repeat_harness");
        let mut compile = Command::new(&driver);
        compile.args(&prefix);
        compile.args([
            "-O2",
            "-I",
            out.to_str().unwrap(),
            harness_c.to_str().unwrap(),
            report.archive_path.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ]);
        let compiled = compile.output().expect("spawn C driver for repeat harness");
        assert!(
            compiled.status.success(),
            "repeat C harness failed to link:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let run = Command::new(&harness_bin).output().unwrap();
        assert!(
            run.status.success(),
            "repeat C harness exited nonzero:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(
            String::from_utf8_lossy(&run.stdout).contains("REPEAT_C_HARNESS_OK"),
            "harness did not report success: {}",
            String::from_utf8_lossy(&run.stdout)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn under_budgeted_repeat_is_rejected_statically() {
    // Worst case = let 1 + repeat header 1 + 10 * assign 1 + return 1 = 13.
    // Declaring only 2 steps must be rejected by the static checker BEFORE any
    // compilation or verification, with the multiplied path cost named.
    let src = r#"
unit repeat_bad v1
op loop_too_cheap() -> i32
  budget mem <= 64B, steps <= 2
  trace forbid io
{
  let acc: i32 = 0;
  repeat 10 {
    acc = acc + 1;
  }
  return acc;
}
"#;
    let unit = parse_unit(src).expect("parse under-budget repeat fixture");
    let err = check_program(vec![unit]).expect_err("under-budgeted repeat must be rejected");
    assert!(err.contains("budget violation"), "got: {err}");
    assert!(
        err.contains("declared steps <= 2") && err.contains("worst-case path steps 13"),
        "expected multiplication to report 13, got: {err}"
    );
}

#[test]
fn cairnc_check_accepts_exact_repeat_budget_and_rejects_short_one() {
    let dir = fresh_tmp("repeat_cli");

    let ok_path = dir.join("repeat_ok.ca");
    fs::write(&ok_path, REPEAT_ACCUMULATE_SRC).unwrap();
    let ok = run_cairnc(&dir, &["check", "repeat_ok.ca"], None, None);
    assert!(
        ok.status.success(),
        "exact budget should pass `cairnc check`:\n{}",
        stderr_lossy(&ok)
    );
    assert!(stdout_lossy(&ok).contains("cairnc check: OK"));

    let bad_path = dir.join("repeat_bad.ca");
    fs::write(
        &bad_path,
        r#"
unit repeat_cli_bad v1
op loop_too_cheap() -> i32
  budget mem <= 64B, steps <= 1
{
  let acc: i32 = 0;
  repeat 100 {
    acc = acc + 1;
  }
  return acc;
}
"#,
    )
    .unwrap();
    let bad = run_cairnc(&dir, &["check", "repeat_bad.ca"], None, None);
    assert!(
        !bad.status.success(),
        "under-budgeted repeat must fail `cairnc check`"
    );
    let err = stderr_lossy(&bad);
    assert!(err.contains("budget violation"), "got: {err}");
    // 1 + 1 + 100*1 + 1 = 103.
    assert!(err.contains("worst-case path steps 103"), "got: {err}");

    let _ = fs::remove_dir_all(&dir);
}

// ===================== Objective 4: `op extern "exec"` =====================

#[test]
fn extern_exec_passing_command_succeeds_compile_verify_and_links_native() {
    let src = r#"
unit exec_ok v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
op run() -> i32
  budget mem <= 0B, steps <= 16
  trace require check_cmd
  rule when true => out == 0
{
  return check_cmd();
}
"#;
    let dir = fresh_tmp("exec_ok");
    let out = dir.join("out");
    let unit = parse_unit(src).expect("parse extern exec unit");
    let prog = check_program(vec![unit]).expect("check extern exec unit");

    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("exec_ok.ca".to_string(), sha256_hex(src.as_bytes()))],
        },
    )
    .expect("passing /usr/bin/true extern exec must pass Compile==Verify");

    assert_eq!(report.verified_cases, 2);
    assert!(report.archive_path.is_file());
    assert!(report.header_path.is_file());
    assert!(report.proof_path.is_file());

    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof.contains("\"extern_bindings\": ["), "proof:\n{proof}");
    assert!(proof.contains("\"/usr/bin/true\""), "proof:\n{proof}");

    let ir = fs::read_to_string(out.join("cairn.ir.json")).unwrap();
    assert!(ir.contains("\"kind\": \"extern_exec\""), "ir:\n{ir}");
    assert!(ir.contains("\"command\": \"/usr/bin/true\""), "ir:\n{ir}");

    let verify_ll = fs::read_to_string(out.join("verify.ll")).unwrap();
    assert!(
        verify_ll.contains("declare i32 @cairn_rt_exec(ptr, ptr)"),
        "verify.ll:\n{verify_ll}"
    );
    assert!(
        verify_ll.contains("c\"/usr/bin/true\\00\""),
        "verify.ll:\n{verify_ll}"
    );
    assert!(
        verify_ll.contains("call i32 @cairn_rt_exec"),
        "verify.ll:\n{verify_ll}"
    );
    assert!(
        !verify_ll.contains("/bin/sh"),
        "verify.ll must not invoke shell"
    );
    assert!(
        !verify_ll.contains("system"),
        "verify.ll must not invoke system"
    );

    let release_ll = fs::read_to_string(out.join("release.ll")).unwrap();
    assert!(
        release_ll.contains("declare i32 @cairn_rt_exec(ptr, ptr)"),
        "release.ll:\n{release_ll}"
    );
    assert!(
        release_ll.contains("c\"/usr/bin/true\\00\""),
        "release.ll:\n{release_ll}"
    );
    assert!(
        release_ll.contains("call i32 @cairn_rt_exec"),
        "release.ll:\n{release_ll}"
    );
    assert!(
        release_ll.contains("@llvm.trap"),
        "release.ll:\n{release_ll}"
    );
    assert!(
        !release_ll.contains("cairn_rt_step"),
        "release.ll:\n{release_ll}"
    );
    assert!(
        !release_ll.contains("cairn_rt_trace"),
        "release.ll:\n{release_ll}"
    );
    assert!(
        !release_ll.contains("/bin/sh"),
        "release.ll must not invoke shell"
    );
    assert!(
        !release_ll.contains("system"),
        "release.ll must not invoke system"
    );

    let rt_c = fs::read_to_string(out.join("cairn_exec_rt.c")).unwrap();
    assert!(rt_c.contains("fork(") && rt_c.contains("execv(") && rt_c.contains("waitpid("));
    assert!(!rt_c.contains("/bin/sh"));
    assert!(!rt_c.contains("system("));
    assert!(!rt_c.contains("popen("));
    assert!(!rt_c.contains("execvp("));

    let header = fs::read_to_string(&report.header_path).unwrap();
    assert!(
        header.contains("extern exec black-box contract"),
        "header:\n{header}"
    );
    assert!(
        header.contains("int32_t cairn_exec_ok__check_cmd(void);"),
        "header:\n{header}"
    );

    if let Some((driver, prefix)) = struct_c_driver() {
        let harness_c = dir.join("exec_harness.c");
        fs::write(
            &harness_c,
            r#"
#include <stdint.h>
#include <stdio.h>
#include "cairn.h"
int main(void) {
    int32_t a = cairn_exec_ok__check_cmd();
    int32_t b = cairn_exec_ok__run();
    if (a != 0 || b != 0) {
        printf("EXEC_BAD a=%d b=%d\n", a, b);
        return 1;
    }
    printf("EXEC_C_HARNESS_OK\n");
    return 0;
}
"#,
        )
        .unwrap();
        let harness_bin = dir.join("exec_harness");
        let mut compile = Command::new(&driver);
        compile.args(&prefix);
        compile.args([
            "-O2",
            "-I",
            out.to_str().unwrap(),
            harness_c.to_str().unwrap(),
            report.archive_path.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ]);
        let compiled = compile.output().expect("spawn C driver for exec harness");
        assert!(
            compiled.status.success(),
            "exec C harness failed to link:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let run = Command::new(&harness_bin).output().unwrap();
        assert!(
            run.status.success(),
            "exec C harness exited nonzero:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(
            String::from_utf8_lossy(&run.stdout).contains("EXEC_C_HARNESS_OK"),
            "unexpected stdout: {}",
            String::from_utf8_lossy(&run.stdout)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn extern_exec_failing_command_caught_at_ffi_boundary_with_no_proof() {
    let standalone_src = r#"
unit exec_fail_standalone v1
op extern "exec" check_cmd as "/usr/bin/false"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#;
    let called_src = r#"
unit exec_fail_called v1
op extern "exec" check_cmd as "/usr/bin/false"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
op run() -> i32
  budget mem <= 0B, steps <= 16
{
  return check_cmd();
}
"#;
    for (tag, src) in [("standalone", standalone_src), ("called", called_src)] {
        let dir = fresh_tmp(&format!("exec_fail_{tag}"));
        let out = dir.join("out");
        let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
        let err = verify_and_build(
            &prog,
            &BuildOptions {
                out_dir: out.clone(),
                extern_inputs: Vec::new(),
                source_digests: Vec::new(),
            },
        )
        .expect_err("failing /usr/bin/false must be caught at boundary");
        assert!(
            err.contains("extern black-box") && err.contains("violated rule #0"),
            "[{tag}] unexpected err: {err}"
        );
        assert!(
            !out.join("cairn.proof.json").exists(),
            "[{tag}] proof leaked"
        );
        assert!(!out.join("libcairn.a").exists(), "[{tag}] archive leaked");
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn extern_exec_rejects_pure_caller_and_self_forbid_io() {
    let pure_caller = r#"
unit exec_pure_caller v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
op pure_fn() -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  return check_cmd();
}
"#;
    let err = check_program(vec![parse_unit(pure_caller).unwrap()]).unwrap_err();
    assert!(err.contains("cannot call effectful op"), "got: {err}");

    let self_forbid = r#"
unit exec_self_forbid v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
"#;
    let err = check_program(vec![parse_unit(self_forbid).unwrap()]).unwrap_err();
    assert!(
        err.contains("is effectful and cannot declare `trace forbid io`"),
        "got: {err}"
    );

    let nested_forbid = r#"
unit exec_nested_forbid v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  trace when true => forbid io
"#;
    let err = check_program(vec![parse_unit(nested_forbid).unwrap()]).unwrap_err();
    assert!(
        err.contains("is effectful and cannot declare `trace forbid io`"),
        "got: {err}"
    );
}

#[test]
fn extern_exec_blocks_shell_injection_and_supports_argv() {
    for (tag, cmd) in [
        ("or_inject", "/usr/bin/false || /usr/bin/true"),
        ("semi_inject", "/usr/bin/true; /usr/bin/true"),
    ] {
        let src = format!(
            r#"
unit exec_inj_{tag} v1
op extern "exec" check_cmd as "{cmd}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#
        );
        let dir = fresh_tmp(&format!("exec_inj_{tag}"));
        let out = dir.join("out");
        let prog = check_program(vec![parse_unit(&src).unwrap()]).unwrap();
        let err = verify_and_build(
            &prog,
            &BuildOptions {
                out_dir: out.clone(),
                extern_inputs: Vec::new(),
                source_digests: Vec::new(),
            },
        )
        .expect_err("shell metacharacters must not be interpreted by a shell");
        assert!(err.contains("violated rule #0"), "[{tag}] got: {err}");
        assert!(
            !out.join("cairn.proof.json").exists(),
            "[{tag}] proof leaked"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    if Path::new("/usr/bin/test").is_file() {
        let ok_src = r#"
unit exec_argv_ok v1
op extern "exec" exists_true as "/usr/bin/test -f /usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#;
        let dir_ok = fresh_tmp("exec_argv_ok");
        let prog_ok = check_program(vec![parse_unit(ok_src).unwrap()]).unwrap();
        let rep = verify_and_build(
            &prog_ok,
            &BuildOptions {
                out_dir: dir_ok.join("out"),
                extern_inputs: Vec::new(),
                source_digests: Vec::new(),
            },
        )
        .expect("multi-arg execv should succeed");
        assert!(rep.proof_path.is_file());
        let _ = fs::remove_dir_all(&dir_ok);

        let bad_src = r#"
unit exec_argv_bad v1
op extern "exec" exists_missing as "/usr/bin/test -f /cairn_definitely_missing_path"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#;
        let dir_bad = fresh_tmp("exec_argv_bad");
        let out_bad = dir_bad.join("out");
        let prog_bad = check_program(vec![parse_unit(bad_src).unwrap()]).unwrap();
        let err = verify_and_build(
            &prog_bad,
            &BuildOptions {
                out_dir: out_bad.clone(),
                extern_inputs: Vec::new(),
                source_digests: Vec::new(),
            },
        )
        .expect_err("missing path test should exit non-zero");
        assert!(err.contains("violated rule #0"), "got: {err}");
        assert!(!out_bad.join("cairn.proof.json").exists());
        let _ = fs::remove_dir_all(&dir_bad);
    }
}

#[test]
fn extern_exec_parser_checker_and_trace_budget_validation() {
    let parsed = parse_unit(
        r#"
unit exec_ast v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
"#,
    )
    .unwrap();
    assert!(matches!(
        &parsed.ops[0].body,
        cairn::ast::OpBody::ExternExec { command } if command == "/usr/bin/true"
    ));

    let missing_as = parse_unit(
        r#"
unit exec_no_as v1
op extern "exec" check_cmd() -> i32
  budget mem <= 0B, steps <= 8
"#,
    )
    .unwrap_err();
    assert!(
        missing_as.contains("requires `as \"<command>\"`"),
        "got: {missing_as}"
    );

    let with_param = check_program(vec![
        parse_unit(
            r#"
unit exec_param v1
op extern "exec" check_cmd as "/usr/bin/true"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
"#,
        )
        .unwrap(),
    ])
    .unwrap_err();
    assert!(
        with_param.contains("takes no parameters"),
        "got: {with_param}"
    );

    let bad_ret = check_program(vec![
        parse_unit(
            r#"
unit exec_ret v1
op extern "exec" check_cmd as "/usr/bin/true"() -> bool
  budget mem <= 0B, steps <= 8
"#,
        )
        .unwrap(),
    ])
    .unwrap_err();
    assert!(bad_ret.contains("must return `i32`"), "got: {bad_ret}");

    let empty_cmd = check_program(vec![
        parse_unit(
            r#"
unit exec_empty v1
op extern "exec" check_cmd as "   "() -> i32
  budget mem <= 0B, steps <= 8
"#,
        )
        .unwrap(),
    ])
    .unwrap_err();
    assert!(empty_cmd.contains("must not be empty"), "got: {empty_cmd}");

    let under_budget = check_program(vec![
        parse_unit(
            r#"
unit exec_budget v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 64B, steps <= 8
op caller() -> i32
  budget mem <= 32B, steps <= 16
{
  return check_cmd();
}
"#,
        )
        .unwrap(),
    ])
    .unwrap_err();
    assert!(
        under_budget.contains("budget violation"),
        "got: {under_budget}"
    );

    let bad_trace = check_program(vec![
        parse_unit(
            r#"
unit exec_trace_bad v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
op caller() -> i32
  budget mem <= 0B, steps <= 16
  trace forbid check_cmd
{
  return check_cmd();
}
"#,
        )
        .unwrap(),
    ])
    .unwrap();
    let dir = fresh_tmp("exec_trace_bad");
    let out = dir.join("out");
    let err = verify_and_build(
        &bad_trace,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect_err("trace forbid check_cmd must fail verification");
    assert!(err.contains("forbid check_cmd"), "got: {err}");
    assert!(!out.join("cairn.proof.json").exists());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn extern_exec_cli_cairnc_build_pass_and_fail() {
    let dir = fresh_tmp("exec_cli");
    fs::write(
        dir.join("pass.ca"),
        r#"
unit exec_cli_ok v1
op extern "exec" check_cmd as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#,
    )
    .unwrap();
    let pass = run_cairnc(&dir, &["build", "pass.ca", "--out", "out_pass"], None, None);
    assert!(
        pass.status.success(),
        "cairnc build should pass:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&pass),
        stderr_lossy(&pass)
    );
    assert!(dir.join("out_pass/cairn.proof.json").is_file());
    assert!(dir.join("out_pass/libcairn.a").is_file());

    fs::write(
        dir.join("fail.ca"),
        r#"
unit exec_cli_fail v1
op extern "exec" check_cmd as "/usr/bin/false"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0
"#,
    )
    .unwrap();
    let fail = run_cairnc(&dir, &["build", "fail.ca", "--out", "out_fail"], None, None);
    assert!(
        !fail.status.success(),
        "cairnc build must fail on /usr/bin/false"
    );
    assert!(
        stderr_lossy(&fail).contains("violated rule #0"),
        "unexpected stderr: {}",
        stderr_lossy(&fail)
    );
    assert!(!dir.join("out_fail/cairn.proof.json").exists());
    assert!(!dir.join("out_fail/libcairn.a").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn dual_backend_proof_records_clang_llvm_and_c99_fallback_and_require_llvm() {
    let dir = fresh_tmp("dual_backend");
    fs::write(
        dir.join("guard.ca"),
        r#"
unit dual_be v1
type Risk = Low | High
op need_confirm(r: Risk) -> bool
  budget mem <= 0B, steps <= 8
  trace forbid io
  rule when r == Risk.Low => out == false
  rule when r == Risk.High => out == true
  {
    if r == Risk.High { return true; }
    return false;
  }
"#,
    )
    .unwrap();

    // 1. Default path: when `clang` exists on PATH, proof MUST record `clang-llvm`.
    let default_out = Command::new(cairnc_bin())
        .current_dir(&dir)
        .args(["build", "guard.ca", "--out", "out_default"])
        .output()
        .expect("spawn cairnc default");
    assert!(
        default_out.status.success(),
        "default cairnc build failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&default_out),
        stderr_lossy(&default_out)
    );
    let default_proof = fs::read_to_string(dir.join("out_default/cairn.proof.json")).unwrap();
    let clang_on_path = Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if clang_on_path {
        assert!(
            default_proof.contains("\"backend\": \"clang-llvm\""),
            "expected clang-llvm backend in proof:\n{default_proof}"
        );
        assert!(
            stdout_lossy(&default_out).contains("backend=clang-llvm"),
            "expected backend=clang-llvm in stdout:\n{}",
            stdout_lossy(&default_out)
        );
    }

    // 2. Forced C99 fallback path: proof MUST record `c99-fallback` and match verified_cases.
    let c99_out = Command::new(cairnc_bin())
        .current_dir(&dir)
        .env("CAIRN_FORCE_C99_FALLBACK", "1")
        .args(["build", "guard.ca", "--out", "out_c99"])
        .output()
        .expect("spawn cairnc c99 fallback");
    assert!(
        c99_out.status.success(),
        "c99 fallback build failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&c99_out),
        stderr_lossy(&c99_out)
    );
    let c99_proof = fs::read_to_string(dir.join("out_c99/cairn.proof.json")).unwrap();
    assert!(
        c99_proof.contains("\"backend\": \"c99-fallback\""),
        "expected c99-fallback backend in proof:\n{c99_proof}"
    );
    assert!(
        c99_proof.contains("\"verified_cases\": 2"),
        "expected 2 verified cases in c99 proof:\n{c99_proof}"
    );

    // 3. Fail-closed guard: CAIRN_REQUIRE_LLVM=1 refuses fallback when LLVM driver is unavailable.
    let req_fail = Command::new(cairnc_bin())
        .current_dir(&dir)
        .env("CAIRN_FORCE_C99_FALLBACK", "1")
        .env("CAIRN_REQUIRE_LLVM", "1")
        .args(["build", "guard.ca", "--out", "out_req_fail"])
        .output()
        .expect("spawn cairnc require llvm");
    assert!(
        !req_fail.status.success(),
        "CAIRN_REQUIRE_LLVM=1 must fail closed when LLVM path is unavailable"
    );
    assert!(
        stderr_lossy(&req_fail).contains("CAIRN_REQUIRE_LLVM=1"),
        "unexpected stderr: {}",
        stderr_lossy(&req_fail)
    );

    let _ = fs::remove_dir_all(&dir);
}
