//! CLI and live-kernel integration tests for `cairnc self-verify`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::proof::{ProofField, ProofStatus, verify_proof_with_policy};
use cairn::sha256::sha256_hex;
use cairn::verified_kernel::{
    EXPECTED_KERNEL_CASES, embedded_kernel_sha256, verify_kernel_invariants,
};
use cairn::verify::{
    BuildOptions, ExternPolicy, load_units_from_paths, verify_and_build_with_policy,
};

const CLI_SCHEMA: &str = "cairn.cli.v1";

const NATIVE_CA: &str = r#"unit native_prec v1

op clamp_pos(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0
{
  if x < 0 {
    return 0;
  }
  return x;
}
"#;

const EXTERN_CA: &str = r#"unit ext_prec v1

op extern "c" ext_norm as "cairn_sv_ext_norm"(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0

op call_norm(x: i32) -> i32
  budget mem <= 32B, steps <= 16
  rule when true => out >= 0
{
  return ext_norm(x);
}
"#;

const SPEC_FILES: [&str; 5] = [
    "kernel.ca",
    "cairn.h",
    "cairn.release.ll",
    "cairn_verified.rs",
    "cairn.proof.json",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_self_verify_cli_{label}_{}_{id}",
            std::process::id()
        ));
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn run_cairnc(cwd: &Path, args: &[&str], extra_path: Option<&Path>, log: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd).args(args);
    if let Some(bin) = extra_path {
        let old = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old}", bin.display()));
    }
    if let Some(log_path) = log {
        cmd.env("CAIRN_FAKE_TOOL_LOG", log_path);
    }
    cmd.output().expect("spawn cairnc")
}

fn parse_single_json_line(out: &Output) -> Json {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.is_empty(),
        "expected empty stderr in --json mode, got:\n{stderr}"
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 1, "expected 1 JSON line, got:\n{stdout:?}");
    let parsed = parse_json(lines[0]).expect("valid JSON");
    assert_eq!(
        parsed.get("schema").and_then(Json::as_str),
        Some(CLI_SCHEMA)
    );
    for (k, v) in parsed.as_object().expect("JSON object") {
        assert_ne!(*v, Json::Null, "JSON field `{k}` must not be null");
    }
    parsed
}

fn install_failing_toolchain_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for tool in ["clang", "zig", "cc", "gcc", "ar"] {
        let shim = bin_dir.join(tool);
        fs::write(
            &shim,
            format!("#!/bin/sh\necho {tool}-invoked >> \"$CAIRN_FAKE_TOOL_LOG\"\nexit 97\n"),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

fn copy_spec_intent(dst_root: &Path) -> PathBuf {
    let src_dir = repo_root().join("spec/intent");
    let dst_dir = dst_root.join("spec/intent");
    fs::create_dir_all(&dst_dir).expect("create temp spec/intent");
    for name in SPEC_FILES {
        fs::copy(src_dir.join(name), dst_dir.join(name)).expect("copy spec artifact");
    }
    dst_dir
}

fn with_json_field(text: &str, key: &str, val: Json) -> String {
    let mut entries = parse_json(text).unwrap().as_object().unwrap().to_vec();
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.to_owned(), val));
    }
    Json::Object(entries).to_json()
}

#[test]
fn self_verify_cli_passes_json_and_human_with_zero_tool_spawns() {
    let tmp = TempDir::new("pass");
    let fake_bin = tmp.path().join("fake_bin");
    let fake_log = tmp.path().join("tools.log");
    install_failing_toolchain_shims(&fake_bin);

    let root = repo_root();
    let proof_json = parse_json(
        &fs::read_to_string(root.join("spec/intent/cairn.proof.json")).expect("read proof"),
    )
    .expect("parse proof");
    let expected_ir = proof_json
        .get("canonical_ir_sha256")
        .and_then(Json::as_str)
        .unwrap();
    let expected_rust = proof_json
        .get("rust_sha256")
        .and_then(Json::as_str)
        .unwrap();

    for args in [
        &["self-verify", "--json"][..],
        &["--json", "self-verify"][..],
    ] {
        let out = run_cairnc(&root, args, Some(&fake_bin), Some(&fake_log));
        assert_eq!(
            out.status.code(),
            Some(0),
            "args={args:?}, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("self-verify"));
        assert_eq!(
            j.get("verified_cases").and_then(Json::as_u64),
            Some(EXPECTED_KERNEL_CASES)
        );
        assert_eq!(j.get("ir_sha256").and_then(Json::as_str), Some(expected_ir));
        assert_eq!(
            j.get("rust_sha256").and_then(Json::as_str),
            Some(expected_rust)
        );
        assert_eq!(
            j.get("extern_policy").and_then(Json::as_str),
            Some("require_real")
        );
        assert!(j.get("kind").is_none());
    }

    let human = run_cairnc(&root, &["self-verify"], Some(&fake_bin), Some(&fake_log));
    assert_eq!(human.status.code(), Some(0));
    assert!(human.stderr.is_empty());
    let stdout = String::from_utf8_lossy(&human.stdout);
    assert!(stdout.contains("VERIFIED"), "got: {stdout}");
    assert!(stdout.contains("697"), "got: {stdout}");

    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "self-verify must never spawn compiler or archiver tools"
    );

    let help = run_cairnc(&root, &["--help"], None, None);
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("self-verify"));

    let sub_help = run_cairnc(&root, &["self-verify", "--help"], None, None);
    assert_eq!(sub_help.status.code(), Some(0));

    for bad_args in [
        &["self-verify", "--bogus", "--json"][..],
        &["self-verify", "extra", "--json"][..],
    ] {
        let bad = run_cairnc(&root, bad_args, None, None);
        assert_eq!(bad.status.code(), Some(2), "args={bad_args:?}");
        let j = parse_single_json_line(&bad);
        assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("self-verify"));
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("usage"));
    }
}

#[test]
fn self_verify_cli_detects_tampered_and_missing_artifacts() {
    let tmp = TempDir::new("tamper");
    let spec_dir = copy_spec_intent(tmp.path());

    let clean = run_cairnc(tmp.path(), &["self-verify", "--json"], None, None);
    assert_eq!(
        clean.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&clean.stderr)
    );
    assert_eq!(
        parse_single_json_line(&clean).get("ok"),
        Some(&Json::Bool(true))
    );

    let orig_rust = fs::read(spec_dir.join("cairn_verified.rs")).unwrap();
    let orig_header = fs::read(spec_dir.join("cairn.h")).unwrap();
    let orig_ll = fs::read(spec_dir.join("cairn.release.ll")).unwrap();
    let orig_kernel = fs::read(spec_dir.join("kernel.ca")).unwrap();
    let orig_proof = fs::read_to_string(spec_dir.join("cairn.proof.json")).unwrap();

    let assert_fails = |expected_substrings: &[&str], label: &str| {
        let out = run_cairnc(tmp.path(), &["self-verify", "--json"], None, None);
        assert_eq!(out.status.code(), Some(5), "{label}: expected exit 5");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(false)), "{label}");
        assert_eq!(
            j.get("command").and_then(Json::as_str),
            Some("self-verify"),
            "{label}"
        );
        assert_eq!(
            j.get("kind").and_then(Json::as_str),
            Some("proof"),
            "{label}"
        );
        let msg = j.get("message").and_then(Json::as_str).unwrap();
        assert!(
            expected_substrings
                .iter()
                .any(|needle| msg.contains(needle)),
            "{label}: expected message containing one of {expected_substrings:?}, got `{msg}`"
        );
    };

    // Tampered cairn_verified.rs (JSON + human).
    let mut bad_rust = orig_rust.clone();
    bad_rust.extend_from_slice(b"\n// tampered\n");
    fs::write(spec_dir.join("cairn_verified.rs"), &bad_rust).unwrap();
    assert_fails(&["RustModule", "rust_sha256"], "tampered cairn_verified.rs");
    let human_bad = run_cairnc(tmp.path(), &["self-verify"], None, None);
    assert_eq!(human_bad.status.code(), Some(5));
    assert!(human_bad.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&human_bad.stderr);
    assert!(
        stderr.contains("RustModule") || stderr.contains("rust_sha256"),
        "got: {stderr}"
    );

    // Tampered cairn_verified.rs + forged rust_sha256 in cairn.proof.json.
    fs::write(
        spec_dir.join("cairn.proof.json"),
        with_json_field(
            &orig_proof,
            "rust_sha256",
            Json::String(sha256_hex(&bad_rust)),
        ),
    )
    .unwrap();
    assert_fails(&["RustModule", "rust_sha256"], "forged rust_sha256");
    fs::write(spec_dir.join("cairn_verified.rs"), &orig_rust).unwrap();
    fs::write(spec_dir.join("cairn.proof.json"), &orig_proof).unwrap();

    // Tampered cairn.h.
    let mut bad_header = orig_header.clone();
    bad_header.extend_from_slice(b"\n/* tampered */\n");
    fs::write(spec_dir.join("cairn.h"), &bad_header).unwrap();
    assert_fails(&["Header", "header_sha256"], "tampered cairn.h");
    fs::write(spec_dir.join("cairn.h"), &orig_header).unwrap();

    // Tampered cairn.release.ll.
    let mut bad_ll = orig_ll.clone();
    bad_ll.extend_from_slice(b"\n; tampered\n");
    fs::write(spec_dir.join("cairn.release.ll"), &bad_ll).unwrap();
    assert_fails(
        &["ReleaseLlvmIr", "release_llvm_ir_sha256"],
        "tampered cairn.release.ll",
    );
    fs::write(spec_dir.join("cairn.release.ll"), &orig_ll).unwrap();

    // Tampered kernel.ca.
    let mut bad_kernel = orig_kernel.clone();
    bad_kernel.extend_from_slice(b"\n// tampered\n");
    fs::write(spec_dir.join("kernel.ca"), &bad_kernel).unwrap();
    assert_fails(&["Sources", "sources"], "tampered kernel.ca");
    fs::write(spec_dir.join("kernel.ca"), &orig_kernel).unwrap();

    // Forged verified_cases.
    fs::write(
        spec_dir.join("cairn.proof.json"),
        with_json_field(&orig_proof, "verified_cases", Json::Number(999)),
    )
    .unwrap();
    assert_fails(
        &["VerifiedCases", "verified_cases"],
        "forged verified_cases",
    );

    // Forged extern_policy: allow_stubs.
    fs::write(
        spec_dir.join("cairn.proof.json"),
        with_json_field(
            &orig_proof,
            "extern_policy",
            Json::String("allow_stubs".into()),
        ),
    )
    .unwrap();
    assert_fails(&["ExternPolicy", "extern_policy"], "forged extern_policy");

    // Corrupt JSON.
    fs::write(spec_dir.join("cairn.proof.json"), "{not-valid-json").unwrap();
    assert_fails(&["malformed"], "corrupt proof JSON");
    fs::write(spec_dir.join("cairn.proof.json"), &orig_proof).unwrap();

    // Deleted cairn_verified.rs.
    fs::remove_file(spec_dir.join("cairn_verified.rs")).unwrap();
    assert_fails(&["cairn_verified.rs"], "missing cairn_verified.rs");
    fs::write(spec_dir.join("cairn_verified.rs"), &orig_rust).unwrap();

    // Deleted cairn.proof.json.
    fs::remove_file(spec_dir.join("cairn.proof.json")).unwrap();
    assert_fails(&["cairn.proof.json"], "missing cairn.proof.json");
}

#[test]
fn verified_kernel_live_invariants_and_proof_verdict_precedence() {
    assert_eq!(verify_kernel_invariants(), Ok(EXPECTED_KERNEL_CASES));
    let on_disk = fs::read(repo_root().join("spec/intent/cairn_verified.rs")).unwrap();
    assert_eq!(embedded_kernel_sha256(), sha256_hex(&on_disk));

    // Native fixture: TamperedHash takes precedence over CaseCountMismatch.
    let tmp = TempDir::new("precedence");
    let src_dir = tmp.path().join("src_native");
    let out_dir = tmp.path().join("out_native");
    fs::create_dir_all(&src_dir).unwrap();
    let native_path = src_dir.join("native_prec.ca");
    fs::write(&native_path, NATIVE_CA).unwrap();
    let (units, source_digests) = load_units_from_paths(&[native_path]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
        ExternPolicy::RequireReal,
    )
    .unwrap();
    let orig_proof = fs::read_to_string(&report.proof_path).unwrap();
    fs::write(
        &report.proof_path,
        with_json_field(&orig_proof, "verified_cases", Json::Number(999_999)),
    )
    .unwrap();
    fs::write(out_dir.join("libcairn.a"), b"corrupted").unwrap();
    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            &src_dir,
            ExternPolicy::RequireReal
        )
        .unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::NativeArchive,
            ..
        }
    ));

    // Stubbed extern fixture: ExternPolicyViolation takes precedence over CaseCountMismatch.
    let ext_src_dir = tmp.path().join("src_ext");
    let ext_out_dir = tmp.path().join("out_ext");
    fs::create_dir_all(&ext_src_dir).unwrap();
    let ext_path = ext_src_dir.join("ext_prec.ca");
    fs::write(&ext_path, EXTERN_CA).unwrap();
    let (ext_units, ext_digests) = load_units_from_paths(&[ext_path]).unwrap();
    let ext_prog = check_program(ext_units).unwrap();
    let ext_report = verify_and_build_with_policy(
        &ext_prog,
        &BuildOptions {
            out_dir: ext_out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests: ext_digests,
        },
        ExternPolicy::AllowStubs,
    )
    .unwrap();
    let ext_proof = fs::read_to_string(&ext_report.proof_path).unwrap();
    fs::write(
        &ext_report.proof_path,
        with_json_field(&ext_proof, "verified_cases", Json::Number(999_999)),
    )
    .unwrap();
    assert_eq!(
        verify_proof_with_policy(
            &ext_report.proof_path,
            &ext_out_dir,
            &ext_src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::ExternPolicy,
            expected: "require_real".to_owned(),
            actual: "allow_stubs".to_owned(),
        }
    );
}

#[test]
fn check_cairn_py_self_bootstrap_fails_closed_on_tamper() {
    let tmp = TempDir::new("py_gate");
    let spec_dir = copy_spec_intent(tmp.path());
    let script_path = repo_root().join("scripts/check-cairn.py");

    let run_gate = || {
        let py = r#"
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location("check_cairn", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
mod.check_self_bootstrap(pathlib.Path(sys.argv[2]))
"#;
        Command::new("python3")
            .args(["-I", "-B", "-c", py])
            .arg(&script_path)
            .arg(tmp.path())
            .output()
            .expect("spawn python3")
    };

    let clean = run_gate();
    assert!(
        clean.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&clean.stderr)
    );

    for name in ["cairn_verified.rs", "cairn.release.ll", "cairn.h"] {
        let target = spec_dir.join(name);
        let orig = fs::read(&target).unwrap();
        let mut tampered = orig.clone();
        tampered.extend_from_slice(b"\n/* tamper */\n");
        fs::write(&target, &tampered).unwrap();
        let out = run_gate();
        assert!(
            !out.status.success(),
            "expected gate failure for tampered {name}"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(name),
            "expected stderr naming {name}, got: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        fs::write(&target, &orig).unwrap();
    }
}
