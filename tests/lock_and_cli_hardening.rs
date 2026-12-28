//! Regression and integration tests for Objective 20:
//! - `cairn.proof.json` seals `header_sha256` and rejects tampered `cairn.h`
//! - `cairn.lock.json` tracks `header_sha256`, `extern_policy`, and `extern_inputs`
//! - Legacy `cairn.lock.v1` hits on native-only units and fails closed on `extern "c"` units
//! - Duplicate `.ca` and `--extern` basenames are rejected cleanly
//! - `cairnc proof verify --require-real-externs` enforces real extern policy
//! - `cairn.cli.v1` JSON output exposes non-null optional telemetry fields

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::proof::{ProofField, ProofStatus, parse_proof, verify_proof};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, ExternPolicy, LOCK_SCHEMA, LockSpec, LockStatus, evaluate_lock_spec,
    hash_extern_inputs, load_units_from_paths, read_lock_file, verify_and_build, write_lock_spec,
};

const CLI_SCHEMA: &str = "cairn.cli.v1";

const NATIVE_CA: &str = r#"unit nativedemo v1

op clamp_pos(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out >= 0
{
  if x < 0 {
    return 0;
  }
  return x;
}
"#;

const EXTERN_CA: &str = r#"unit extlock v1

op extern "c" ext_norm as "cairn_obj20_norm"(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0

op call_norm(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out >= 0
{
  return ext_norm(x);
}
"#;

const EXTERN_IMPL_C: &str = r#"#include <stdint.h>

int32_t cairn_obj20_norm(int32_t x) {
  return x >= 0 ? x : 0;
}
"#;

const EXTERN_IMPL_C_ALT: &str = r#"#include <stdint.h>

int32_t cairn_obj20_norm(int32_t x) {
  return x > 0 ? x : 1;
}
"#;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_obj20_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn run_cairnc(
    cwd: &Path,
    args: &[&str],
    fake_bin: Option<&Path>,
    fake_log: Option<&Path>,
) -> Output {
    let mut cmd = Command::new(cairnc_bin());
    cmd.current_dir(cwd).args(args);
    if let Some(bin) = fake_bin {
        let old = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old}", bin.display()));
    }
    if let Some(log) = fake_log {
        cmd.env("CAIRN_FAKE_CC_LOG", log);
    }
    cmd.output().expect("spawn cairnc")
}

fn install_failing_toolchain_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for tool in ["clang", "zig", "cc", "gcc", "ar"] {
        let shim = bin_dir.join(tool);
        fs::write(
            &shim,
            format!("#!/bin/sh\necho {tool}-invoked >> \"$CAIRN_FAKE_CC_LOG\"\nexit 97\n"),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn parse_single_json_line(out: &Output) -> Json {
    let err = stderr_str(out);
    assert!(
        err.is_empty(),
        "expected empty stderr in --json mode, got:\n{err}"
    );
    let raw = stdout_str(out);
    let lines: Vec<&str> = raw.lines().collect();
    assert_eq!(
        lines.len(),
        1,
        "expected single-line JSON on stdout, got {} lines:\n{raw:?}",
        lines.len()
    );
    let parsed = parse_json(lines[0]).expect("stdout must be valid JSON");
    let obj = parsed.as_object().expect("JSON root must be an object");
    assert_eq!(
        parsed.get("schema").and_then(Json::as_str),
        Some(CLI_SCHEMA)
    );
    for (k, v) in obj {
        assert_ne!(*v, Json::Null, "JSON field `{k}` must not be null: {raw}");
    }
    parsed
}

fn log_is_empty(log_path: &Path) -> bool {
    !log_path.exists() || fs::read_to_string(log_path).unwrap().is_empty()
}

fn canonical_ir_sha(ca_path: &Path) -> String {
    let (units, _) = load_units_from_paths(&[ca_path.to_path_buf()]).unwrap();
    let prog = check_program(units).unwrap();
    emit_canonical_ir(&prog).1
}

fn write_legacy_lock(lock_path: &Path, src_name: &str, src_sha: &str, ir_sha: &str, arc_sha: &str) {
    let body = format!(
        "{{\n  \"schema\": \"{LOCK_SCHEMA}\",\n  \"canonical_ir_sha256\": \"{ir_sha}\",\n  \"archive_sha256\": \"{arc_sha}\",\n  \"sources\": [\n    {{\"path\": \"{src_name}\", \"sha256\": \"{src_sha}\"}}\n  ]\n}}\n"
    );
    fs::write(lock_path, body).unwrap();
}

#[test]
fn proof_seals_header_sha256_and_detects_header_tamper() {
    let tmp = TempDir::new("proof_header");
    let src = tmp.path().join("native.ca");
    let out_dir = tmp.path().join("out");
    fs::write(&src, NATIVE_CA).unwrap();

    let (units, source_digests) = load_units_from_paths(std::slice::from_ref(&src)).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
    )
    .expect("native unit must verify and build");

    let header_path = out_dir.join("cairn.h");
    let orig_header = fs::read(&header_path).unwrap();
    let expected_header_sha = sha256_hex(&orig_header);

    let proof_text = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof_text.contains("\"header_sha256\""));
    let proof = parse_proof(&proof_text).expect("proof must parse");
    assert_eq!(
        proof.header_sha256.as_deref(),
        Some(expected_header_sha.as_str())
    );
    assert!(matches!(
        verify_proof(&report.proof_path, &out_dir, tmp.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Tampering out/cairn.h must fail both API verification and CLI proof verify.
    let mut bad_header = orig_header;
    bad_header.extend_from_slice(b"\n/* tampered header */\n");
    fs::write(&header_path, &bad_header).unwrap();
    assert!(matches!(
        verify_proof(&report.proof_path, &out_dir, tmp.path()).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::Header,
            ..
        }
    ));

    let cli_out = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--source-root",
            tmp.path().to_str().unwrap(),
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(cli_out.status.code(), Some(5));
    let j = parse_single_json_line(&cli_out);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(
        j.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("proof"));
    assert!(
        j.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("Header")
    );
}

#[test]
fn lock_tracks_extern_inputs_hits_without_compiler_and_catches_edits_and_set_changes() {
    let tmp = TempDir::new("lock_extern");
    let ca_path = tmp.path().join("ext.ca");
    let ext_path = tmp.path().join("extern_impl.c");
    let lock_path = tmp.path().join("cairn.lock.json");
    fs::write(&ca_path, EXTERN_CA).unwrap();
    fs::write(&ext_path, EXTERN_IMPL_C).unwrap();

    let first = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        first.status.code(),
        Some(0),
        "stdout={}",
        stdout_str(&first)
    );
    let lock = read_lock_file(&lock_path).expect("lock must parse");
    assert_eq!(
        lock.header_sha256.as_deref(),
        Some(sha256_hex(&fs::read(tmp.path().join("out/cairn.h")).unwrap()).as_str())
    );
    assert_eq!(lock.extern_policy, Some(ExternPolicy::RequireReal));
    assert_eq!(lock.extern_inputs.len(), 1);
    assert_eq!(lock.extern_inputs[0].path, "extern_impl.c");
    assert_eq!(
        lock.extern_inputs[0].sha256,
        sha256_hex(EXTERN_IMPL_C.as_bytes())
    );

    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("cc.log");
    install_failing_toolchain_shims(&fake_bin);

    // Cache hits on both build --lock and verify --lock must skip compiler/archiver.
    let hit_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(hit_build.status.code(), Some(0));
    let jb = parse_single_json_line(&hit_build);
    assert_eq!(jb.get("cache_hit"), Some(&Json::Bool(true)));
    assert!(log_is_empty(&fake_log), "cache hit must not spawn compiler");

    let hit_verify = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(hit_verify.status.code(), Some(0));
    assert!(
        log_is_empty(&fake_log),
        "verify --lock must not spawn compiler"
    );

    // Editing extern_impl.c causes verify --lock to exit 5 naming extern_impl.c.
    fs::write(&ext_path, EXTERN_IMPL_C_ALT).unwrap();
    let drift_verify = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(drift_verify.status.code(), Some(5));
    let jd = parse_single_json_line(&drift_verify);
    assert_eq!(jd.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(jd.get("kind").and_then(Json::as_str), Some("lock"));
    assert!(
        jd.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("extern_impl.c")
    );
    assert!(
        log_is_empty(&fake_log),
        "verify --lock must not spawn compiler"
    );

    // build --lock notices the edit and invokes the compiler to re-verify.
    let miss_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(!miss_build.status.success());
    assert!(
        !log_is_empty(&fake_log),
        "edited extern file must trigger compiler rebuild"
    );

    // Real rebuild updates the lock and restores verify --lock exit 0.
    let rebuilt = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(rebuilt.status.code(), Some(0));
    let updated_lock = read_lock_file(&lock_path).unwrap();
    assert_eq!(
        updated_lock.extern_inputs[0].sha256,
        sha256_hex(EXTERN_IMPL_C_ALT.as_bytes())
    );
    let ok_after = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(ok_after.status.code(), Some(0));

    // Switching the --extern filename invalidates the lock.
    let other_ext = tmp.path().join("other_impl.c");
    fs::write(&other_ext, EXTERN_IMPL_C_ALT).unwrap();
    let set_changed = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "other_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(set_changed.status.code(), Some(5));
    let js = parse_single_json_line(&set_changed);
    assert_eq!(js.get("kind").and_then(Json::as_str), Some("lock"));

    // Missing --extern file and duplicate --extern basenames exit 3 with kind "input".
    let dir_a = tmp.path().join("dir_a");
    let dir_b = tmp.path().join("dir_b");
    fs::create_dir_all(&dir_a).unwrap();
    fs::create_dir_all(&dir_b).unwrap();
    fs::write(dir_a.join("ext.c"), EXTERN_IMPL_C).unwrap();
    fs::write(dir_b.join("ext.c"), EXTERN_IMPL_C).unwrap();

    for args in [
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "missing.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "missing.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "dir_a/ext.c",
            "--extern",
            "dir_b/ext.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "dir_a/ext.c",
            "--extern",
            "dir_b/ext.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
    ] {
        let out = run_cairnc(tmp.path(), args, None, None);
        assert_eq!(
            out.status.code(),
            Some(3),
            "args={args:?} out={}",
            stdout_str(&out)
        );
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("input"));
    }
}

#[test]
fn lock_switching_extern_and_allow_stubs_invalidates_extern_policy() {
    let tmp = TempDir::new("lock_policy");
    fs::write(tmp.path().join("ext.ca"), EXTERN_CA).unwrap();
    fs::write(tmp.path().join("extern_impl.c"), EXTERN_IMPL_C).unwrap();

    // Build with real extern.
    let real_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(real_build.status.code(), Some(0));

    // Verify with --allow-extern-stubs must fail with extern_policy drift.
    let to_stubs = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--allow-extern-stubs",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(to_stubs.status.code(), Some(5));
    let j1 = parse_single_json_line(&to_stubs);
    assert_eq!(j1.get("kind").and_then(Json::as_str), Some("lock"));
    assert!(
        j1.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("extern_policy")
    );

    // Rebuild with --allow-extern-stubs.
    let stub_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out",
            "--allow-extern-stubs",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(stub_build.status.code(), Some(0));
    let lock = read_lock_file(&tmp.path().join("cairn.lock.json")).unwrap();
    assert_eq!(lock.extern_policy, Some(ExternPolicy::AllowStubs));
    assert!(lock.extern_inputs.is_empty());

    // Switching back to --extern or default RequireReal must fail with extern_policy drift.
    for args in [
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
        &[
            "verify",
            "ext.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ][..],
    ] {
        let out = run_cairnc(tmp.path(), args, None, None);
        assert_eq!(out.status.code(), Some(5), "args={args:?}");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("lock"));
        assert!(
            j.get("message")
                .and_then(Json::as_str)
                .unwrap()
                .contains("extern_policy")
        );
    }
}

#[test]
fn lock_tampered_or_missing_header_fails_closed() {
    let tmp = TempDir::new("lock_header");
    fs::write(tmp.path().join("native.ca"), NATIVE_CA).unwrap();
    let header_path = tmp.path().join("out/cairn.h");

    let initial = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(initial.status.code(), Some(0));

    // Tamper out/cairn.h.
    let mut bad = fs::read(&header_path).unwrap();
    bad.extend_from_slice(b"\n/* mutated */\n");
    fs::write(&header_path, &bad).unwrap();

    let tampered = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(tampered.status.code(), Some(5));
    let jt = parse_single_json_line(&tampered);
    assert_eq!(jt.get("kind").and_then(Json::as_str), Some("lock"));
    assert!(
        jt.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("cairn.h")
    );

    // build --lock must miss and invoke compiler when cairn.h is tampered.
    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("cc.log");
    install_failing_toolchain_shims(&fake_bin);
    let miss_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(!miss_build.status.success());
    assert!(!log_is_empty(&fake_log));

    // Real rebuild repairs cairn.h and restores verify --lock exit 0.
    let repaired = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(repaired.status.code(), Some(0));
    let ok = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(ok.status.code(), Some(0));

    // Missing out/cairn.h fails closed with exit 5.
    fs::remove_file(&header_path).unwrap();
    let missing = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "native.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(missing.status.code(), Some(5));
    let jm = parse_single_json_line(&missing);
    assert_eq!(jm.get("kind").and_then(Json::as_str), Some("lock"));
}

#[test]
fn legacy_lock_hits_native_and_fails_closed_for_extern_c() {
    let tmp = TempDir::new("legacy_lock");
    let native_ca = tmp.path().join("native.ca");
    let native_out = tmp.path().join("native_out");
    let native_lock = tmp.path().join("native.lock.json");
    fs::write(&native_ca, NATIVE_CA).unwrap();
    fs::create_dir_all(&native_out).unwrap();
    let native_archive = native_out.join("libcairn.a");
    fs::write(&native_archive, b"legacy-native-archive").unwrap();
    write_legacy_lock(
        &native_lock,
        "native.ca",
        &sha256_hex(NATIVE_CA.as_bytes()),
        &canonical_ir_sha(&native_ca),
        &sha256_hex(b"legacy-native-archive"),
    );

    let parsed = read_lock_file(&native_lock).unwrap();
    assert_eq!(parsed.header_sha256, None);
    assert_eq!(parsed.extern_policy, None);
    assert!(parsed.extern_inputs.is_empty());

    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("cc.log");
    install_failing_toolchain_shims(&fake_bin);

    let nv = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "native.ca",
            "--out",
            "native_out",
            "--lock",
            "native.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(nv.status.code(), Some(0));
    let nb = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "native_out",
            "--lock",
            "native.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(nb.status.code(), Some(0));
    let jnb = parse_single_json_line(&nb);
    assert_eq!(jnb.get("cache_hit"), Some(&Json::Bool(true)));
    assert!(log_is_empty(&fake_log), "legacy native lock must hit");

    // Legacy lock for an extern "c" unit must fail closed (CacheMiss).
    let ext_ca = tmp.path().join("ext.ca");
    let ext_c = tmp.path().join("extern_impl.c");
    let ext_out = tmp.path().join("ext_out");
    let ext_lock = tmp.path().join("ext.lock.json");
    fs::write(&ext_ca, EXTERN_CA).unwrap();
    fs::write(&ext_c, EXTERN_IMPL_C).unwrap();
    fs::create_dir_all(&ext_out).unwrap();
    let ext_archive = ext_out.join("libcairn.a");
    fs::write(&ext_archive, b"legacy-ext-archive").unwrap();
    let ext_ir = canonical_ir_sha(&ext_ca);
    write_legacy_lock(
        &ext_lock,
        "ext.ca",
        &sha256_hex(EXTERN_CA.as_bytes()),
        &ext_ir,
        &sha256_hex(b"legacy-ext-archive"),
    );

    let ext_sources = vec![("ext.ca".to_string(), sha256_hex(EXTERN_CA.as_bytes()))];
    let ext_digests = hash_extern_inputs(std::slice::from_ref(&ext_c)).unwrap();
    for (policy, inputs) in [
        (ExternPolicy::RequireReal, ext_digests.as_slice()),
        (ExternPolicy::AllowStubs, &[][..]),
    ] {
        let spec = LockSpec {
            sources: &ext_sources,
            ir_sha256: &ext_ir,
            archive_path: &ext_archive,
            header_path: &ext_out.join("cairn.h"),
            extern_policy: policy,
            extern_inputs: inputs,
            has_extern_c: true,
        };
        assert!(matches!(
            evaluate_lock_spec(&ext_lock, &spec),
            LockStatus::CacheMiss { .. }
        ));
    }

    for args in [
        &[
            "verify",
            "ext.ca",
            "--out",
            "ext_out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "ext.lock.json",
            "--json",
        ][..],
        &[
            "verify",
            "ext.ca",
            "--out",
            "ext_out",
            "--allow-extern-stubs",
            "--lock",
            "ext.lock.json",
            "--json",
        ][..],
    ] {
        let out = run_cairnc(tmp.path(), args, Some(&fake_bin), Some(&fake_log));
        assert_eq!(out.status.code(), Some(5), "args={args:?}");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("lock"));
    }

    // Real build upgrades the legacy lock to carry header_sha256, extern_policy, and extern_inputs.
    let upgraded = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "ext_out",
            "--extern",
            "extern_impl.c",
            "--lock",
            "ext.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(upgraded.status.code(), Some(0));
    let up_lock = read_lock_file(&ext_lock).unwrap();
    assert!(up_lock.header_sha256.is_some());
    assert_eq!(up_lock.extern_policy, Some(ExternPolicy::RequireReal));
    assert_eq!(up_lock.extern_inputs.len(), 1);

    // Lock with extern_policy + non-empty extern_inputs misses when workspace drops extern_inputs.
    let dropped_spec = LockSpec {
        sources: &ext_sources,
        ir_sha256: &ext_ir,
        archive_path: &ext_out.join("libcairn.a"),
        header_path: &ext_out.join("cairn.h"),
        extern_policy: ExternPolicy::RequireReal,
        extern_inputs: &[],
        has_extern_c: false,
    };
    assert!(matches!(
        evaluate_lock_spec(&ext_lock, &dropped_spec),
        LockStatus::CacheMiss { .. }
    ));
}

#[test]
fn duplicate_ca_basenames_rejected_with_input_error() {
    let tmp = TempDir::new("dup_ca");
    let dir_a = tmp.path().join("dir_a");
    let dir_b = tmp.path().join("dir_b");
    fs::create_dir_all(&dir_a).unwrap();
    fs::create_dir_all(&dir_b).unwrap();

    let path_a = dir_a.join("same.ca");
    let path_b = dir_b.join("same.ca");
    fs::write(
        &path_a,
        "unit alpha v1\nop id_a(x: i32) -> i32\n  budget mem <= 0B, steps <= 4\n{\n  return x;\n}\n",
    )
    .unwrap();
    fs::write(
        &path_b,
        "unit beta v1\nop id_b(x: i32) -> i32\n  budget mem <= 0B, steps <= 4\n{\n  return x;\n}\n",
    )
    .unwrap();

    let err = load_units_from_paths(&[path_a, path_b]).unwrap_err();
    assert!(err.contains("same.ca"), "got: {err}");

    let out = run_cairnc(
        tmp.path(),
        &["check", "dir_a/same.ca", "dir_b/same.ca", "--json"],
        None,
        None,
    );
    assert_eq!(out.status.code(), Some(3));
    let j = parse_single_json_line(&out);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("check"));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("input"));
    assert!(
        j.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("same.ca")
    );
}

#[test]
fn cli_proof_verify_require_real_externs_policy_enforcement() {
    let tmp = TempDir::new("proof_policy");
    fs::write(tmp.path().join("ext.ca"), EXTERN_CA).unwrap();
    fs::write(tmp.path().join("extern_impl.c"), EXTERN_IMPL_C).unwrap();

    let help = run_cairnc(tmp.path(), &["--help"], None, None);
    assert_eq!(help.status.code(), Some(0));
    assert!(stdout_str(&help).contains("--require-real-externs"));

    // Build stubbed and real proofs.
    let stub_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out_stub",
            "--allow-extern-stubs",
        ],
        None,
        None,
    );
    assert_eq!(stub_build.status.code(), Some(0));
    let real_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out_real",
            "--extern",
            "extern_impl.c",
        ],
        None,
        None,
    );
    assert_eq!(real_build.status.code(), Some(0));

    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("cc.log");
    install_failing_toolchain_shims(&fake_bin);
    let src_root = tmp.path().to_str().unwrap();

    // Stubbed proof rejected under --require-real-externs.
    let stub_strict = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            "out_stub/cairn.proof.json",
            "--out",
            "out_stub",
            "--source-root",
            src_root,
            "--require-real-externs",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(stub_strict.status.code(), Some(5));
    let js = parse_single_json_line(&stub_strict);
    assert_eq!(js.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(
        js.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(js.get("kind").and_then(Json::as_str), Some("proof"));
    assert!(
        js.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("ExternPolicy")
    );

    // Stubbed proof accepted without --require-real-externs.
    let stub_default = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            "out_stub/cairn.proof.json",
            "--out",
            "out_stub",
            "--source-root",
            src_root,
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(stub_default.status.code(), Some(0));
    let jdef = parse_single_json_line(&stub_default);
    assert_eq!(jdef.get("ok"), Some(&Json::Bool(true)));

    // Real-extern proof accepted under --require-real-externs.
    let real_strict = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            "out_real/cairn.proof.json",
            "--out",
            "out_real",
            "--source-root",
            src_root,
            "--require-real-externs",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(real_strict.status.code(), Some(0));
    let jr = parse_single_json_line(&real_strict);
    assert_eq!(jr.get("ok"), Some(&Json::Bool(true)));
    assert!(jr.get("verified_cases").and_then(Json::as_u64).unwrap() > 0);
    assert!(
        log_is_empty(&fake_log),
        "proof verify must not spawn compiler"
    );
}

#[test]
fn cli_json_telemetry_fields_and_zero_nulls() {
    let tmp = TempDir::new("telemetry");
    fs::write(tmp.path().join("native.ca"), NATIVE_CA).unwrap();
    fs::write(tmp.path().join("ext.ca"), EXTERN_CA).unwrap();

    // check --json omits telemetry fields.
    let chk = run_cairnc(tmp.path(), &["check", "native.ca", "--json"], None, None);
    assert_eq!(chk.status.code(), Some(0));
    let jc = parse_single_json_line(&chk);
    assert!(jc.get("backend").is_none());
    assert!(jc.get("extern_policy").is_none());
    assert!(jc.get("cache_hit").is_none());

    // Cold build --lock --json emits backend, extern_policy, cache_hit=false.
    let cold = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "out_nat",
            "--lock",
            "nat.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(cold.status.code(), Some(0));
    let jcold = parse_single_json_line(&cold);
    let backend = jcold.get("backend").and_then(Json::as_str).unwrap();
    assert!(
        ["clang-llvm", "zig-cc-llvm", "c99-fallback"].contains(&backend),
        "unexpected backend `{backend}`"
    );
    assert_eq!(
        jcold.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(jcold.get("cache_hit"), Some(&Json::Bool(false)));

    // Cache hit build --lock --json emits extern_policy, cache_hit=true, omits backend.
    let hit = run_cairnc(
        tmp.path(),
        &[
            "build",
            "native.ca",
            "--out",
            "out_nat",
            "--lock",
            "nat.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(hit.status.code(), Some(0));
    let jhit = parse_single_json_line(&hit);
    assert!(jhit.get("backend").is_none());
    assert_eq!(
        jhit.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(jhit.get("cache_hit"), Some(&Json::Bool(true)));

    // verify --json (no lock) emits backend, extern_policy, cache_hit=false.
    let v_cold = run_cairnc(
        tmp.path(),
        &["verify", "native.ca", "--out", "out_nat2", "--json"],
        None,
        None,
    );
    assert_eq!(v_cold.status.code(), Some(0));
    let jvc = parse_single_json_line(&v_cold);
    assert!(jvc.get("backend").and_then(Json::as_str).is_some());
    assert_eq!(
        jvc.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(jvc.get("cache_hit"), Some(&Json::Bool(false)));

    // verify --lock --json (hit) emits extern_policy, cache_hit=true, omits backend.
    let v_hit = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "native.ca",
            "--out",
            "out_nat",
            "--lock",
            "nat.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(v_hit.status.code(), Some(0));
    let jvh = parse_single_json_line(&v_hit);
    assert!(jvh.get("backend").is_none());
    assert_eq!(
        jvh.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(jvh.get("cache_hit"), Some(&Json::Bool(true)));

    // build --allow-extern-stubs --lock --json cold then cache hit.
    let stub_cold = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out_ext",
            "--allow-extern-stubs",
            "--lock",
            "ext.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(stub_cold.status.code(), Some(0));
    let jsc = parse_single_json_line(&stub_cold);
    assert!(jsc.get("backend").and_then(Json::as_str).is_some());
    assert_eq!(
        jsc.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert_eq!(jsc.get("cache_hit"), Some(&Json::Bool(false)));

    let stub_hit = run_cairnc(
        tmp.path(),
        &[
            "build",
            "ext.ca",
            "--out",
            "out_ext",
            "--allow-extern-stubs",
            "--lock",
            "ext.lock.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(stub_hit.status.code(), Some(0));
    let jsh = parse_single_json_line(&stub_hit);
    assert!(jsh.get("backend").is_none());
    assert_eq!(
        jsh.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert_eq!(jsh.get("cache_hit"), Some(&Json::Bool(true)));
}

#[test]
fn lock_spec_and_hash_extern_inputs_api_contracts() {
    let tmp = TempDir::new("api_contracts");
    let z_path = tmp.path().join("z.bin");
    let a_path = tmp.path().join("a.bin");
    let bin_bytes: [u8; 4] = [0xff, 0x00, 0x80, 0x01];
    fs::write(&z_path, bin_bytes).unwrap();
    fs::write(&a_path, b"alpha").unwrap();

    let h1 = hash_extern_inputs(&[z_path.clone(), a_path.clone()]).unwrap();
    let h2 = hash_extern_inputs(&[a_path.clone(), z_path.clone()]).unwrap();
    assert_eq!(h1, h2);
    assert_eq!(
        h1,
        vec![
            ("a.bin".to_string(), sha256_hex(b"alpha")),
            ("z.bin".to_string(), sha256_hex(&bin_bytes)),
        ]
    );

    // Duplicate basename and missing file fail cleanly.
    let sub = tmp.path().join("sub");
    fs::create_dir_all(&sub).unwrap();
    let dup = sub.join("a.bin");
    fs::write(&dup, b"dup").unwrap();
    let dup_err = hash_extern_inputs(&[a_path, dup]).unwrap_err();
    assert!(dup_err.contains("a.bin"), "got: {dup_err}");
    assert!(hash_extern_inputs(&[tmp.path().join("nope.c")]).is_err());

    // write_lock_spec is order-independent and escapes synthetic non-hex strings.
    let lock_path = tmp.path().join("spec.lock.json");
    let archive_path = tmp.path().join("libcairn.a");
    let header_path = tmp.path().join("cairn.h");
    fs::write(&archive_path, b"arc-data").unwrap();
    fs::write(&header_path, b"hdr-data").unwrap();
    let arc_sha = sha256_hex(b"arc-data");
    let hdr_sha = sha256_hex(b"hdr-data");

    let sources = vec![
        ("b.ca".to_string(), "sb".to_string()),
        ("a.ca".to_string(), "sa".to_string()),
    ];
    let sources_rev = vec![sources[1].clone(), sources[0].clone()];
    let exts_rev = vec![h1[1].clone(), h1[0].clone()];

    let spec1 = LockSpec {
        sources: &sources,
        ir_sha256: "ir\"val",
        archive_path: &archive_path,
        header_path: &header_path,
        extern_policy: ExternPolicy::RequireReal,
        extern_inputs: &h1,
        has_extern_c: true,
    };
    let spec2 = LockSpec {
        sources: &sources_rev,
        extern_inputs: &exts_rev,
        ..spec1
    };
    write_lock_spec(&lock_path, &spec1, &arc_sha, &hdr_sha).unwrap();
    let text1 = fs::read_to_string(&lock_path).unwrap();
    write_lock_spec(&lock_path, &spec2, &arc_sha, &hdr_sha).unwrap();
    assert_eq!(text1, fs::read_to_string(&lock_path).unwrap());

    let parsed = read_lock_file(&lock_path).unwrap();
    assert_eq!(parsed.canonical_ir_sha256, "ir\"val");
    assert_eq!(parsed.header_sha256.as_deref(), Some(hdr_sha.as_str()));
    assert_eq!(parsed.extern_policy, Some(ExternPolicy::RequireReal));
    assert_eq!(
        evaluate_lock_spec(&lock_path, &spec1),
        LockStatus::CacheHit {}
    );

    // Tampered extern_policy and extern digest vs missing extern entry.
    let policy_spec = LockSpec {
        extern_policy: ExternPolicy::AllowStubs,
        ..spec1
    };
    assert_eq!(
        evaluate_lock_spec(&lock_path, &policy_spec),
        LockStatus::Tampered {
            path: "extern_policy".to_string()
        }
    );
    let edited_ext = vec![h1[0].clone(), ("z.bin".to_string(), "0".repeat(64))];
    let ext_drift = LockSpec {
        extern_inputs: &edited_ext,
        ..spec1
    };
    assert_eq!(
        evaluate_lock_spec(&lock_path, &ext_drift),
        LockStatus::Tampered {
            path: "z.bin".to_string()
        }
    );
    let reduced_ext = vec![h1[0].clone()];
    let ext_missing = LockSpec {
        extern_inputs: &reduced_ext,
        ..spec1
    };
    assert!(matches!(
        evaluate_lock_spec(&lock_path, &ext_missing),
        LockStatus::CacheMiss { .. }
    ));
}
