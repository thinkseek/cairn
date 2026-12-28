use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::proof::{PROOF_SCHEMA, ProofField, ProofStatus, parse_proof, verify_proof};
use cairn::sha256::sha256_hex;
use cairn::verify::{BuildOptions, BuildReport, load_units_from_paths, verify_and_build};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const BASE_CA: &str = r#"unit base v1

type Mode = Safe | Strict

op clamp_pos(x: i32, mode: Mode) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out >= 0
{
  if mode == Safe {
    if x < 0 {
      return 0;
    }
    return x;
  }
  if x <= 0 {
    return 1;
  }
  return x;
}
"#;

const APP_CA: &str = r#"unit app v1
uses base

op run_app(x: i32, mode: Mode) -> i32
  budget mem <= 128B, steps <= 32
  rule when true => out >= 0
{
  let r: i32 = base.clamp_pos(x, mode);
  return r;
}
"#;

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn-proof-{label}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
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

struct Fixture {
    _tmp: TempDir,
    src_dir: PathBuf,
    out_dir: PathBuf,
    proof_path: PathBuf,
    proof_text: String,
    report: BuildReport,
}

fn build_fixture(label: &str) -> Fixture {
    let tmp = TempDir::new(label);
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let base_path = src_dir.join("base.ca");
    let app_path = src_dir.join("app.ca");
    fs::write(&base_path, BASE_CA).unwrap();
    fs::write(&app_path, APP_CA).unwrap();

    let (units, source_digests) = load_units_from_paths(&[base_path, app_path]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
    )
    .expect("two-unit fixture must pass Compile==Verify");
    let proof_path = report.proof_path.clone();
    let proof_text = fs::read_to_string(&proof_path).unwrap();
    Fixture {
        _tmp: tmp,
        src_dir,
        out_dir,
        proof_path,
        proof_text,
        report,
    }
}

fn with_proof_field(proof_text: &str, key: &str, val: Json) -> String {
    let mut entries = parse_json(proof_text)
        .unwrap()
        .as_object()
        .unwrap()
        .to_vec();
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.to_string(), val));
    }
    Json::Object(entries).to_json()
}

fn without_proof_field(proof_text: &str, key: &str) -> String {
    let entries: Vec<(String, Json)> = parse_json(proof_text)
        .unwrap()
        .as_object()
        .unwrap()
        .iter()
        .filter(|(k, _)| k != key)
        .cloned()
        .collect();
    Json::Object(entries).to_json()
}

fn replace_source_sha(proof_text: &str, name: &str, new_sha: &str) -> String {
    let mut entries = parse_json(proof_text)
        .unwrap()
        .as_object()
        .unwrap()
        .to_vec();
    for (k, v) in &mut entries {
        if k == "sources" {
            let arr = v.as_array().unwrap().to_vec();
            let updated = arr
                .into_iter()
                .map(|item| {
                    let mut fields = item.as_object().unwrap().to_vec();
                    let matches = fields
                        .iter()
                        .any(|(fk, fv)| fk == "path" && fv.as_str() == Some(name));
                    if matches
                        && let Some((_, sha_slot)) =
                            fields.iter_mut().find(|(fk, _)| fk == "sha256")
                    {
                        *sha_slot = Json::String(new_sha.to_string());
                    }
                    Json::Object(fields)
                })
                .collect();
            *v = Json::Array(updated);
        }
    }
    Json::Object(entries).to_json()
}

fn install_failing_compiler_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for name in ["clang", "ar"] {
        let shim = bin_dir.join(name);
        fs::write(
            &shim,
            format!("#!/bin/sh\necho {name}-invoked >> \"$CAIRN_FAKE_CLANG_LOG\"\nexit 97\n"),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

fn run_cairnc(
    cwd: &Path,
    args: &[&str],
    fake_bin: Option<&Path>,
    fake_log: Option<&Path>,
) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd).args(args);
    if let Some(bin) = fake_bin {
        let old = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old}", bin.display()));
    }
    if let Some(log) = fake_log {
        cmd.env("CAIRN_FAKE_CLANG_LOG", log);
    }
    cmd.output().expect("spawn cairnc")
}

#[test]
fn json_parser_serializer_strict_rules_and_accessors() {
    let parsed = parse_json(
        r#" { "z": [null, true, false, -7, 42], "a": "hi\n\"\\/\b\f\r\t\u0041\uD83D\uDE00" } "#,
    )
    .unwrap();
    assert_eq!(
        parsed.get("a").and_then(Json::as_str),
        Some("hi\n\"\\/\u{0008}\u{000c}\r\tA\u{1f600}")
    );
    let arr = parsed.get("z").and_then(Json::as_array).unwrap();
    assert_eq!(arr[0], Json::Null);
    assert_eq!(arr[1], Json::Bool(true));
    assert_eq!(arr[2], Json::Bool(false));
    assert_eq!(arr[3], Json::Number(-7));
    assert_eq!(arr[3].as_u64(), None);
    assert_eq!(arr[4].as_u64(), Some(42));
    assert_eq!(arr[4].get("x"), None);

    // Deterministic sorted key order.
    let reencoded = parsed.to_json();
    assert!(reencoded.starts_with(r#"{"a":"#));
    assert!(reencoded.contains(r#","z":[null,true,false,-7,42]}"#));
    let roundtrip = parse_json(&reencoded).unwrap();
    assert_eq!(roundtrip.as_object().unwrap()[0].0, "a");
    assert_eq!(roundtrip.as_object().unwrap()[1].0, "z");
    assert_eq!(roundtrip.get("a"), parsed.get("a"));
    assert_eq!(roundtrip.get("z"), parsed.get("z"));

    // Strict rejections.
    let invalid = [
        "{} trailing",
        "1 2",
        r#"{"a":1,"a":2}"#,
        r#"{"outer":{"k":1,"k":2}}"#,
        "[1,]",
        r#"{"a":1,}"#,
        "1.5",
        "1e2",
        "01",
        "-01",
        "\"raw\nnewline\"",
        r#""\uD800""#,
        r#""\uDC00""#,
        r#""\x41""#,
        "",
    ];
    for case in invalid {
        assert!(parse_json(case).is_err(), "expected error for `{case}`");
    }

    let deep = format!("{}{}", "[".repeat(140), "]".repeat(140));
    assert!(parse_json(&deep).is_err());
}

#[test]
fn proof_chain_valid_and_unknown_extra_field_ignored() {
    let fx = build_fixture("valid");
    assert_eq!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::Valid {
            verified_cases: fx.report.verified_cases,
            canonical_ir_sha256: fx.report.ir_sha256.clone(),
        }
    );

    let extended = with_proof_field(
        &fx.proof_text,
        "future_metadata",
        Json::Object(vec![("note".to_string(), Json::String("ok".to_string()))]),
    );
    fs::write(&fx.proof_path, extended).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    for backend in ["zig-cc-llvm", "c99-fallback"] {
        let updated = with_proof_field(&fx.proof_text, "backend", Json::String(backend.into()));
        fs::write(&fx.proof_path, updated).unwrap();
        assert!(
            matches!(
                verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
                ProofStatus::Valid { .. }
            ),
            "backend `{backend}` must be accepted"
        );
    }
}

#[test]
fn proof_chain_detects_tampered_and_missing_ll_files() {
    let fx = build_fixture("ll_tamper");

    // Flip one byte in release.ll.
    let release_path = fx.out_dir.join("release.ll");
    let orig_release = fs::read(&release_path).unwrap();
    let mut bad_release = orig_release.clone();
    bad_release[0] ^= 0x01;
    fs::write(&release_path, &bad_release).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::ReleaseLlvmIr,
            ..
        }
    ));

    // Even rewriting proof digest to match tampered release.ll fails regeneration check.
    let forged_sha = sha256_hex(&bad_release);
    fs::write(
        &fx.proof_path,
        with_proof_field(
            &fx.proof_text,
            "release_llvm_ir_sha256",
            Json::String(forged_sha),
        ),
    )
    .unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::ReleaseLlvmIr,
            ..
        }
    ));

    // Restore release.ll and proof; flip one byte in verify.ll.
    fs::write(&release_path, &orig_release).unwrap();
    fs::write(&fx.proof_path, &fx.proof_text).unwrap();
    let verify_path = fx.out_dir.join("verify.ll");
    let mut bad_verify = fs::read(&verify_path).unwrap();
    bad_verify[0] ^= 0x01;
    fs::write(&verify_path, &bad_verify).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::VerifyLlvmIr,
            ..
        }
    ));

    // Delete verify.ll => MissingArtifact.
    fs::remove_file(&verify_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => assert!(path.contains("verify.ll"), "{path}"),
        other => panic!("expected MissingArtifact for verify.ll, got {other:?}"),
    }
}

#[test]
fn proof_chain_detects_source_ir_and_archive_tampering() {
    let fx = build_fixture("src_archive");

    // Edit source without updating proof => DigestMismatch Sources.
    let edited_base = BASE_CA.replace("return 1;", "return 2;");
    let base_path = fx.src_dir.join("base.ca");
    fs::write(&base_path, &edited_base).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::Sources,
            ..
        }
    ));

    // Update source digest to match edited file => DigestMismatch CanonicalIr.
    let edited_sha = sha256_hex(edited_base.as_bytes());
    fs::write(
        &fx.proof_path,
        replace_source_sha(&fx.proof_text, "base.ca", &edited_sha),
    )
    .unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::CanonicalIr,
            ..
        }
    ));

    // Delete source => MissingArtifact.
    fs::write(&fx.proof_path, &fx.proof_text).unwrap();
    fs::remove_file(&base_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => assert!(path.contains("base.ca"), "{path}"),
        other => panic!("expected MissingArtifact for base.ca, got {other:?}"),
    }

    // Restore source; corrupt archive bytes => DigestMismatch NativeArchive.
    fs::write(&base_path, BASE_CA).unwrap();
    let archive_path = fx.out_dir.join("libcairn.a");
    fs::write(&archive_path, b"corrupted archive bytes").unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::NativeArchive,
            ..
        }
    ));

    // Delete libcairn.a => MissingArtifact.
    fs::remove_file(&archive_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => assert!(path.contains("libcairn.a"), "{path}"),
        other => panic!("expected MissingArtifact for libcairn.a, got {other:?}"),
    }

    // Missing proof file => MissingArtifact.
    let absent = fx.out_dir.join("does-not-exist.proof.json");
    match verify_proof(&absent, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => {
            assert!(path.contains("does-not-exist.proof.json"))
        }
        other => panic!("expected MissingArtifact for proof, got {other:?}"),
    }
}

#[test]
fn proof_chain_rejects_malformed_proofs() {
    let fx = build_fixture("malformed");
    let cases: Vec<(String, &str)> = vec![
        ("{not valid json".to_string(), ""),
        (format!("{} garbage", fx.proof_text), "trailing"),
        (
            with_proof_field(
                &fx.proof_text,
                "schema",
                Json::String("cairn.proof.v0".into()),
            ),
            "schema",
        ),
        (without_proof_field(&fx.proof_text, "schema"), "schema"),
        (
            format!("{{\"schema\":\"{PROOF_SCHEMA}\",\"schema\":\"{PROOF_SCHEMA}\"}}"),
            "duplicate",
        ),
        (
            with_proof_field(&fx.proof_text, "canonical_ir_sha256", Json::Number(42)),
            "canonical_ir_sha256",
        ),
        (
            with_proof_field(
                &fx.proof_text,
                "native_archive_sha256",
                Json::String(String::new()),
            ),
            "native_archive_sha256",
        ),
        (
            with_proof_field(&fx.proof_text, "verified_cases", Json::Number(0)),
            "verified_cases",
        ),
        (
            without_proof_field(&fx.proof_text, "verified_cases"),
            "verified_cases",
        ),
        (
            with_proof_field(&fx.proof_text, "backend", Json::String("gcc".into())),
            "Backend",
        ),
        (
            with_proof_field(&fx.proof_text, "compiler", Json::String("   ".into())),
            "Compiler",
        ),
    ];
    for (body, needle) in cases {
        fs::write(&fx.proof_path, &body).unwrap();
        match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
            ProofStatus::Malformed { reason } => {
                assert!(
                    reason.contains(needle),
                    "expected `{needle}` in malformed reason `{reason}`"
                );
            }
            other => panic!("expected Malformed for `{body}`, got {other:?}"),
        }
    }
}

#[test]
fn cli_proof_verify_never_spawns_clang_or_ar_and_reports_failures() {
    let fx = build_fixture("cli");
    let fake_bin = fx._tmp.path().join("fakebin");
    let fake_log = fx._tmp.path().join("compiler.log");
    install_failing_compiler_shims(&fake_bin);

    let ok = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    let stdout = String::from_utf8_lossy(&ok.stdout);
    let stderr = String::from_utf8_lossy(&ok.stderr);
    assert!(ok.status.success(), "stdout={stdout}\nstderr={stderr}");
    let expected_prefix = format!(
        "cairnc proof: VALID (schema={PROOF_SCHEMA}, cases={}, ir={})",
        fx.report.verified_cases, fx.report.ir_sha256
    );
    assert_eq!(stdout.trim(), expected_prefix);
    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "proof verify must never spawn clang or ar"
    );

    // Default --source-root resolves against current directory.
    let default_root = run_cairnc(
        &fx.src_dir,
        &[
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert!(
        default_root.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&default_root.stderr)
    );
    assert!(String::from_utf8_lossy(&default_root.stdout).contains("VALID"));

    // Flipped release.ll exits non-zero naming ReleaseLlvmIr.
    let release_path = fx.out_dir.join("release.ll");
    let orig_release = fs::read(&release_path).unwrap();
    let mut bad_release = orig_release.clone();
    bad_release[0] ^= 0x01;
    fs::write(&release_path, &bad_release).unwrap();
    let bad_ll = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
        ],
        None,
        None,
    );
    assert!(!bad_ll.status.success());
    assert!(String::from_utf8_lossy(&bad_ll.stderr).contains("ReleaseLlvmIr"));
    fs::write(&release_path, &orig_release).unwrap();

    // Missing libcairn.a exits non-zero naming libcairn.a.
    let archive_path = fx.out_dir.join("libcairn.a");
    let orig_archive = fs::read(&archive_path).unwrap();
    fs::remove_file(&archive_path).unwrap();
    let missing = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
        ],
        None,
        None,
    );
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("libcairn.a"));
    fs::write(&archive_path, &orig_archive).unwrap();

    // Invalid backend exits non-zero naming Backend.
    fs::write(
        &fx.proof_path,
        with_proof_field(&fx.proof_text, "backend", Json::String("bogus".into())),
    )
    .unwrap();
    let bad_backend = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
        ],
        None,
        None,
    );
    assert!(!bad_backend.status.success());
    assert!(String::from_utf8_lossy(&bad_backend.stderr).contains("Backend"));
}

#[test]
fn zero_op_type_only_program_builds_and_roundtrips_proof_verify() {
    let tmp = TempDir::new("zeroops");
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("types.ca");
    fs::write(&ca_path, "unit types_only v1\n\ntype Color = Red | Green\n").unwrap();

    let (units, source_digests) = load_units_from_paths(&[ca_path]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
    )
    .expect("type-only zero-op program must build");

    assert_eq!(report.verified_cases, 0);
    let proof_text = fs::read_to_string(&report.proof_path).unwrap();
    assert!(
        proof_text.contains("\"verified_cases\": 0"),
        "proof:\n{proof_text}"
    );
    let chain = parse_proof(&proof_text).expect("zero verified_cases must parse");
    assert_eq!(chain.verified_cases, 0);
    assert!(matches!(
        verify_proof(&report.proof_path, &out_dir, &src_dir).unwrap(),
        ProofStatus::Valid {
            verified_cases: 0,
            ..
        }
    ));
}
