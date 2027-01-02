use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::go_emit::emit_go_module;
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::proof::{
    PROOF_SCHEMA, ProofField, ProofStatus, TargetArtifactOverrides, parse_proof, verify_proof,
    verify_proof_with_targets,
};
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::sha256::sha256_hex;
use cairn::ts_emit::emit_ts_module;
use cairn::verify::{
    BuildOptions, BuildReport, ExternPolicy, load_units_from_paths, verify_and_build,
};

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

#[test]
fn in_tree_multi_dir_proof_verify_and_fail_closed_checks() {
    let tmp = TempDir::new("in_tree_multi");
    let root = tmp.path();
    let spec_dir = root.join("spec");
    let build_out = root.join("build_out");
    let crates_dir = root.join("crates");
    let go_dir = root.join("sibling-go");
    let ts_dir = root.join("web/generated");
    let py_dir = root.join("py");
    let inc_dir = root.join("inc");
    let ll_dir = root.join("ll");
    for d in [
        &spec_dir,
        &crates_dir,
        &go_dir,
        &ts_dir,
        &py_dir,
        &inc_dir,
        &ll_dir,
    ] {
        fs::create_dir_all(d).unwrap();
    }
    let foo_ca = spec_dir.join("foo.ca");
    fs::write(&foo_ca, BASE_CA).unwrap();

    let built = run_cairnc(
        &spec_dir,
        &[
            "build",
            "foo.ca",
            "--out",
            build_out.to_str().unwrap(),
            "--emit-all",
            "--go-package",
            "policy",
            "--json",
        ],
        None,
        None,
    );
    assert!(
        built.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );

    let proof_path = spec_dir.join("foo.proof.json");
    let rust_path = crates_dir.join("foo_verified.rs");
    let go_path = go_dir.join("foo_verified.go");
    let ts_path = ts_dir.join("foo.ts");
    let py_path = py_dir.join("foo.py");
    let header_path = inc_dir.join("foo.h");
    let release_ll_path = ll_dir.join("foo.release.ll");
    for (src, dst) in [
        ("cairn.proof.json", &proof_path),
        ("cairn_verified.rs", &rust_path),
        ("cairn_verified.go", &go_path),
        ("cairn_verified.ts", &ts_path),
        ("cairn_verified.py", &py_path),
        ("cairn.h", &header_path),
        ("release.ll", &release_ll_path),
    ] {
        fs::copy(build_out.join(src), dst).unwrap();
    }
    let orig_proof = fs::read_to_string(&proof_path).unwrap();
    fs::remove_dir_all(&build_out).unwrap();
    assert!(!build_out.exists());

    let fake_bin = root.join("fakebin");
    let fake_log = root.join("compiler.log");
    install_failing_compiler_shims(&fake_bin);

    let ok = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/foo_verified.rs",
            "--go",
            "sibling-go/foo_verified.go",
            "--ts",
            "web/generated/foo.ts",
            "--py",
            "py/foo.py",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    let ok_out = String::from_utf8_lossy(&ok.stdout);
    let ok_err = String::from_utf8_lossy(&ok.stderr);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "stdout={ok_out}\nstderr={ok_err}"
    );
    assert!(ok_err.is_empty(), "stderr={ok_err}");
    let j = parse_json(ok_out.trim()).unwrap();
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        j.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "in-tree proof verify must never spawn clang or ar"
    );

    let ok_all = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/foo_verified.rs",
            "--go",
            "sibling-go/foo_verified.go",
            "--ts",
            "web/generated/foo.ts",
            "--py",
            "py/foo.py",
            "--header",
            "inc/foo.h",
            "--release-ll",
            "ll/foo.release.ll",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(
        ok_all.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&ok_all.stdout),
        String::from_utf8_lossy(&ok_all.stderr)
    );

    let overrides = TargetArtifactOverrides {
        rust: Some(rust_path.clone()),
        go: Some(go_path.clone()),
        ts: Some(ts_path.clone()),
        py: Some(py_path.clone()),
        header: Some(header_path.clone()),
        release_ll: Some(release_ll_path.clone()),
    };
    assert!(matches!(
        verify_proof_with_targets(
            &proof_path,
            None,
            &spec_dir,
            ExternPolicy::RequireReal,
            None,
            Some(&overrides),
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof_with_targets(
            &proof_path,
            Some(&build_out),
            &spec_dir,
            ExternPolicy::RequireReal,
            None,
            Some(&overrides),
        )
        .unwrap(),
        ProofStatus::Malformed { .. }
    ));
    assert!(matches!(
        verify_proof_with_targets(
            &proof_path,
            None,
            &spec_dir,
            ExternPolicy::RequireReal,
            None,
            Some(&TargetArtifactOverrides::default()),
        )
        .unwrap(),
        ProofStatus::Malformed { .. }
    ));

    // Partial target subset passes when all sealed targets regenerate cleanly.
    let partial = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/foo_verified.rs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(partial.status.code(), Some(0));

    // Forged digest on an unpassed sealed target (go_sha256) still fails closed.
    fs::write(
        &proof_path,
        with_proof_field(&orig_proof, "go_sha256", Json::String("0".repeat(64))),
    )
    .unwrap();
    let forged_go = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/foo_verified.rs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(forged_go.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&forged_go.stdout).contains("GoModule"));
    fs::write(&proof_path, &orig_proof).unwrap();

    // (a) 1-byte edit to each explicit target fails closed with exit 5.
    for (flag, rel, path, needle) in [
        ("--rust", "crates/foo_verified.rs", &rust_path, "RustModule"),
        ("--go", "sibling-go/foo_verified.go", &go_path, "GoModule"),
        ("--ts", "web/generated/foo.ts", &ts_path, "TsModule"),
        ("--py", "py/foo.py", &py_path, "PyModule"),
        ("--header", "inc/foo.h", &header_path, "Header"),
        (
            "--release-ll",
            "ll/foo.release.ll",
            &release_ll_path,
            "ReleaseLlvmIr",
        ),
    ] {
        let orig = fs::read(path).unwrap();
        let mut mutated = orig.clone();
        mutated[0] ^= 0x01;
        fs::write(path, &mut mutated).unwrap();
        let out = run_cairnc(
            root,
            &[
                "proof",
                "verify",
                "spec/foo.proof.json",
                "--source-root",
                "spec",
                flag,
                rel,
                "--json",
            ],
            None,
            None,
        );
        fs::write(path, &orig).unwrap();
        let body = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(5), "flag={flag} body={body}");
        assert!(body.contains(needle), "flag={flag} body={body}");
    }

    // (b) Passing a target flag for an emitter not sealed in proof.json fails closed (exit 5).
    let rust_only_dir = root.join("rust_only");
    let rust_only_out = root.join("rust_only_out");
    fs::create_dir_all(&rust_only_dir).unwrap();
    fs::write(rust_only_dir.join("foo.ca"), BASE_CA).unwrap();
    let built_ro = run_cairnc(
        &rust_only_dir,
        &[
            "build",
            "foo.ca",
            "--out",
            rust_only_out.to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(built_ro.status.code(), Some(0));
    fs::copy(
        rust_only_out.join("cairn.proof.json"),
        rust_only_dir.join("foo.proof.json"),
    )
    .unwrap();
    fs::copy(
        rust_only_out.join("cairn_verified.rs"),
        rust_only_dir.join("foo_verified.rs"),
    )
    .unwrap();
    fs::remove_dir_all(&rust_only_out).unwrap();
    let unsealed = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "rust_only/foo.proof.json",
            "--source-root",
            "rust_only",
            "--rust",
            "rust_only/foo_verified.rs",
            "--go",
            "sibling-go/foo_verified.go",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(unsealed.status.code(), Some(5));
    assert!(
        String::from_utf8_lossy(&unsealed.stdout).contains("does not seal emitted target `go`")
    );

    // (c) Symlink, directory, and missing target paths fail closed (exit 5).
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let orig_rs = fs::read(&rust_path).unwrap();
        let outside = root.join("outside_verified.rs");
        fs::write(&outside, &orig_rs).unwrap();
        fs::remove_file(&rust_path).unwrap();
        symlink(&outside, &rust_path).unwrap();
        let sym_out = run_cairnc(
            root,
            &[
                "proof",
                "verify",
                "spec/foo.proof.json",
                "--source-root",
                "spec",
                "--rust",
                "crates/foo_verified.rs",
                "--json",
            ],
            None,
            None,
        );
        fs::remove_file(&rust_path).unwrap();
        fs::write(&rust_path, &orig_rs).unwrap();
        let sym_body = String::from_utf8_lossy(&sym_out.stdout);
        assert_eq!(sym_out.status.code(), Some(5), "body={sym_body}");
        assert!(sym_body.contains("symlink"), "body={sym_body}");
    }
    for bad_path in ["crates", "crates/missing.rs"] {
        let out = run_cairnc(
            root,
            &[
                "proof",
                "verify",
                "spec/foo.proof.json",
                "--source-root",
                "spec",
                "--rust",
                bad_path,
                "--json",
            ],
            None,
            None,
        );
        assert_eq!(out.status.code(), Some(5), "bad_path={bad_path}");
    }

    // (d) Forged proof with recomputed digests over a broken rule is caught by SMT.
    let broken_ca = BASE_CA.replace("return 1;", "return -1;");
    assert_ne!(broken_ca, BASE_CA);
    fs::write(&foo_ca, &broken_ca).unwrap();
    let (units, _) = load_units_from_paths(std::slice::from_ref(&foo_ca)).unwrap();
    let broken_prog = check_program(units).unwrap();
    let (_, broken_ir_sha) = emit_canonical_ir(&broken_prog);
    let broken_verify_ll = emit_llvm_ir(&broken_prog, EmitMode::Verify);
    let broken_release_ll = emit_llvm_ir(&broken_prog, EmitMode::Release);
    let broken_header = emit_c_header(&broken_prog);
    let broken_rust = emit_rust_module(&broken_prog).unwrap();
    let broken_go = emit_go_module(&broken_prog, "policy").unwrap();
    let broken_ts = emit_ts_module(&broken_prog).unwrap();
    let broken_py = emit_py_module(&broken_prog).unwrap();
    fs::write(&rust_path, &broken_rust).unwrap();
    fs::write(&go_path, &broken_go).unwrap();
    fs::write(&ts_path, &broken_ts).unwrap();
    fs::write(&py_path, &broken_py).unwrap();
    fs::write(&header_path, &broken_header).unwrap();
    fs::write(&release_ll_path, &broken_release_ll).unwrap();
    let mut forged = replace_source_sha(&orig_proof, "foo.ca", &sha256_hex(broken_ca.as_bytes()));
    for (k, v) in [
        ("canonical_ir_sha256", broken_ir_sha),
        (
            "verify_llvm_ir_sha256",
            sha256_hex(broken_verify_ll.as_bytes()),
        ),
        (
            "release_llvm_ir_sha256",
            sha256_hex(broken_release_ll.as_bytes()),
        ),
        ("header_sha256", sha256_hex(broken_header.as_bytes())),
        ("rust_sha256", sha256_hex(broken_rust.as_bytes())),
        ("go_sha256", sha256_hex(broken_go.as_bytes())),
        ("ts_sha256", sha256_hex(broken_ts.as_bytes())),
        ("py_sha256", sha256_hex(broken_py.as_bytes())),
    ] {
        forged = with_proof_field(&forged, k, Json::String(v));
    }
    fs::write(&proof_path, &forged).unwrap();
    let forged_out = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/foo_verified.rs",
            "--go",
            "sibling-go/foo_verified.go",
            "--ts",
            "web/generated/foo.ts",
            "--py",
            "py/foo.py",
            "--header",
            "inc/foo.h",
            "--release-ll",
            "ll/foo.release.ll",
            "--json",
        ],
        None,
        None,
    );
    let forged_body = String::from_utf8_lossy(&forged_out.stdout);
    assert_eq!(forged_out.status.code(), Some(5), "body={forged_body}");
    assert!(
        forged_body.contains("SMT re-verification"),
        "body={forged_body}"
    );

    // (e) Exit 2 usage errors.
    for args in [
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--out",
            "build_out",
            "--rust",
            "crates/foo_verified.rs",
        ][..],
        &["proof", "verify", "spec/foo.proof.json"][..],
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--rust",
            "crates/foo_verified.rs",
            "--rust",
            "crates/foo_verified.rs",
        ][..],
        &[
            "proof",
            "verify",
            "spec/foo.proof.json",
            "--rust",
            "-bad.rs",
        ][..],
    ] {
        let out = run_cairnc(root, args, None, None);
        assert_eq!(
            out.status.code(),
            Some(2),
            "args={args:?} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn in_tree_proof_verify_self_bootstrap_spec_intent() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let proof_json =
        parse_json(&fs::read_to_string(repo.join("spec/intent/cairn.proof.json")).unwrap())
            .unwrap();
    let expected_ir = proof_json
        .get("canonical_ir_sha256")
        .and_then(Json::as_str)
        .unwrap();

    let out = run_cairnc(
        repo,
        &[
            "proof",
            "verify",
            "spec/intent/cairn.proof.json",
            "--source-root",
            "spec/intent",
            "--rust",
            "spec/intent/cairn_verified.rs",
            "--header",
            "spec/intent/cairn.h",
            "--release-ll",
            "spec/intent/cairn.release.ll",
            "--require-real-externs",
            "--json",
        ],
        None,
        None,
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={stdout}\nstderr={stderr}"
    );
    assert!(stderr.is_empty(), "stderr={stderr}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 1, "stdout={stdout}");
    let j = parse_json(lines[0]).unwrap();
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        j.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(j.get("verified_cases").and_then(Json::as_u64), Some(697));
    assert_eq!(j.get("ir_sha256").and_then(Json::as_str), Some(expected_ir));
}

#[test]
fn in_tree_proof_verify_extern_c_resolves_proof_dir_fallback() {
    let tmp = TempDir::new("in_tree_extern");
    let root = tmp.path();
    let spec_dir = root.join("spec");
    let proofs_dir = root.join("proofs");
    let inc_dir = root.join("inc");
    let ll_dir = root.join("ll");
    let build_out = root.join("build_out");
    for d in [&spec_dir, &proofs_dir, &inc_dir, &ll_dir] {
        fs::create_dir_all(d).unwrap();
    }
    let ext_ca = r#"unit extintree v1

op extern "c" ext_pos as "ext_intree_pos"(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0

op call_pos(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out >= 0
{
  return ext_pos(x);
}
"#;
    let ext_c =
        "#include <stdint.h>\nint32_t ext_intree_pos(int32_t x) { return x >= 0 ? x : 0; }\n";
    fs::write(spec_dir.join("ext.ca"), ext_ca).unwrap();
    fs::write(proofs_dir.join("ext_impl.c"), ext_c).unwrap();

    let built = run_cairnc(
        &spec_dir,
        &[
            "build",
            "ext.ca",
            "--out",
            build_out.to_str().unwrap(),
            "--extern",
            proofs_dir.join("ext_impl.c").to_str().unwrap(),
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        built.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    for (src, dst) in [
        ("cairn.proof.json", proofs_dir.join("ext.proof.json")),
        ("cairn.h", inc_dir.join("cairn.h")),
        ("release.ll", ll_dir.join("cairn.release.ll")),
    ] {
        fs::copy(build_out.join(src), dst).unwrap();
    }
    fs::remove_dir_all(&build_out).unwrap();

    let ok = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "proofs/ext.proof.json",
            "--source-root",
            "spec",
            "--header",
            "inc/cairn.h",
            "--release-ll",
            "ll/cairn.release.ll",
            "--require-real-externs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );

    fs::remove_file(proofs_dir.join("ext_impl.c")).unwrap();
    let missing_ext = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "proofs/ext.proof.json",
            "--source-root",
            "spec",
            "--header",
            "inc/cairn.h",
            "--release-ll",
            "ll/cairn.release.ll",
            "--require-real-externs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(missing_ext.status.code(), Some(5));
}

#[test]
fn proof_verify_manifest_parallel_and_strict_targets_fail_closed() {
    let tmp = TempDir::new("manifest_strict");
    let root = tmp.path();
    let spec_dir = root.join("spec");
    let rust_dir = root.join("crates");
    let web_dir = root.join("web");
    let py_dir = root.join("py");
    for d in [&spec_dir, &rust_dir, &web_dir, &py_dir] {
        fs::create_dir_all(d).unwrap();
    }

    let dual_ca = r#"unit dual_k v1
op check_flag(x: bool) -> bool
  budget auto
  rule when x => out == true
  rule when !x => out == false
{
  return x;
}
"#;
    let py_ca = r#"unit py_k v1
op inc1(x: i32) -> i32
  budget auto
  rule when x == 0 => out == 1
{
  return x + 1;
}
"#;
    fs::write(spec_dir.join("dual.ca"), dual_ca).unwrap();
    fs::write(spec_dir.join("pyk.ca"), py_ca).unwrap();

    let out_dual = root.join("tmp_dual");
    let out_py = root.join("tmp_py");
    let b1 = run_cairnc(
        &spec_dir,
        &[
            "build",
            "dual.ca",
            "--out",
            out_dual.to_str().unwrap(),
            "--emit-rust",
            "--emit-ts",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(b1.status.code(), Some(0), "b1 failed: {:?}", b1);
    let b2 = run_cairnc(
        &spec_dir,
        &[
            "build",
            "pyk.ca",
            "--out",
            out_py.to_str().unwrap(),
            "--emit-py",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(b2.status.code(), Some(0), "b2 failed: {:?}", b2);

    fs::copy(
        out_dual.join("cairn.proof.json"),
        spec_dir.join("dual.proof.json"),
    )
    .unwrap();
    fs::copy(
        out_dual.join("cairn_verified.rs"),
        rust_dir.join("dual_verified.rs"),
    )
    .unwrap();
    fs::copy(
        out_dual.join("cairn_verified.ts"),
        web_dir.join("dual_verified.ts"),
    )
    .unwrap();
    fs::copy(
        out_py.join("cairn.proof.json"),
        spec_dir.join("pyk.proof.json"),
    )
    .unwrap();
    fs::copy(
        out_py.join("cairn_verified.py"),
        py_dir.join("pyk_verified.py"),
    )
    .unwrap();
    fs::remove_dir_all(&out_dual).unwrap();
    fs::remove_dir_all(&out_py).unwrap();

    // 1. Single proof --strict-targets rejects omitting --rust on a dual Rust+TS proof.
    let half_strict = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/dual.proof.json",
            "--source-root",
            "spec",
            "--ts",
            "web/dual_verified.ts",
            "--strict-targets",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(half_strict.status.code(), Some(5));
    let half_msg = String::from_utf8_lossy(&half_strict.stdout);
    assert!(
        half_msg.contains("strict target check failed") && half_msg.contains("--rust"),
        "expected strict-targets error naming --rust: {half_msg}"
    );

    // Passing both --rust and --ts passes --strict-targets.
    let both_strict = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "spec/dual.proof.json",
            "--source-root",
            "spec",
            "--rust",
            "crates/dual_verified.rs",
            "--ts",
            "web/dual_verified.ts",
            "--strict-targets",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        both_strict.status.code(),
        Some(0),
        "both_strict: {:?}",
        both_strict
    );

    // 2. Multi-entry manifest passes in parallel with deterministic name-sorted output.
    let manifest_json = r#"{
  "schema": "cairn.manifest.v1",
  "entries": [
    {
      "name": "z_py",
      "proof": "spec/pyk.proof.json",
      "source_root": "spec",
      "py": "py/pyk_verified.py",
      "strict_targets": true,
      "require_real_externs": true
    },
    {
      "name": "a_dual",
      "proof": "spec/dual.proof.json",
      "source_root": "spec",
      "rust": "crates/dual_verified.rs",
      "ts": "web/dual_verified.ts",
      "strict_targets": true,
      "require_real_externs": true
    }
  ]
}"#;
    fs::write(root.join("cairn.manifest.json"), manifest_json).unwrap();
    let ok_manifest = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "--manifest",
            "cairn.manifest.json",
            "--strict-targets",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        ok_manifest.status.code(),
        Some(0),
        "manifest ok failed: stdout={} stderr={}",
        String::from_utf8_lossy(&ok_manifest.stdout),
        String::from_utf8_lossy(&ok_manifest.stderr)
    );
    let rep = parse_json(String::from_utf8_lossy(&ok_manifest.stdout).trim()).unwrap();
    assert_eq!(
        rep.get("schema").and_then(Json::as_str),
        Some("cairn.manifest.v1")
    );
    assert_eq!(rep.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(rep.get("total").and_then(Json::as_u64), Some(2));
    assert_eq!(rep.get("verified").and_then(Json::as_u64), Some(2));
    assert_eq!(rep.get("failed").and_then(Json::as_u64), Some(0));
    let rows = rep.get("results").and_then(Json::as_array).unwrap();
    assert_eq!(rows[0].get("name").and_then(Json::as_str), Some("a_dual"));
    assert_eq!(rows[1].get("name").and_then(Json::as_str), Some("z_py"));

    // 3. Tampering one target fails closed while still reporting the healthy entry.
    let orig_py = fs::read(py_dir.join("pyk_verified.py")).unwrap();
    let mut bad_py = orig_py.clone();
    bad_py.extend_from_slice(b"\n# tamper\n");
    fs::write(py_dir.join("pyk_verified.py"), &bad_py).unwrap();
    let tamper_out = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "--manifest",
            "cairn.manifest.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(tamper_out.status.code(), Some(5));
    let trep = parse_json(String::from_utf8_lossy(&tamper_out.stdout).trim()).unwrap();
    assert_eq!(trep.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(trep.get("verified").and_then(Json::as_u64), Some(1));
    assert_eq!(trep.get("failed").and_then(Json::as_u64), Some(1));
    fs::write(py_dir.join("pyk_verified.py"), &orig_py).unwrap();

    // 4. Reject duplicate entry names, path traversal (`..`), and symlink escapes.
    let dup_manifest = r#"{"schema":"cairn.manifest.v1","entries":[{"name":"same","proof":"spec/pyk.proof.json","source_root":"spec","py":"py/pyk_verified.py"},{"name":"same","proof":"spec/pyk.proof.json","source_root":"spec","py":"py/pyk_verified.py"}]}"#;
    fs::write(root.join("dup.manifest.json"), dup_manifest).unwrap();
    let dup_res = run_cairnc(
        root,
        &["proof", "verify", "--manifest", "dup.manifest.json"],
        None,
        None,
    );
    assert_eq!(dup_res.status.code(), Some(5));

    let esc_manifest = r#"{"schema":"cairn.manifest.v1","entries":[{"name":"esc","proof":"../outside.proof.json","source_root":"spec","py":"py/pyk_verified.py"}]}"#;
    fs::write(root.join("esc.manifest.json"), esc_manifest).unwrap();
    let esc_res = run_cairnc(
        root,
        &["proof", "verify", "--manifest", "esc.manifest.json"],
        None,
        None,
    );
    assert_eq!(esc_res.status.code(), Some(5));

    #[cfg(unix)]
    {
        let link_py = py_dir.join("link.py");
        std::os::unix::fs::symlink(py_dir.join("pyk_verified.py"), &link_py).unwrap();
        let sym_manifest = r#"{"schema":"cairn.manifest.v1","entries":[{"name":"sym","proof":"spec/pyk.proof.json","source_root":"spec","py":"py/link.py"}]}"#;
        fs::write(root.join("sym.manifest.json"), sym_manifest).unwrap();
        let sym_res = run_cairnc(
            root,
            &["proof", "verify", "--manifest", "sym.manifest.json"],
            None,
            None,
        );
        assert_eq!(sym_res.status.code(), Some(5));
    }
}

#[test]
fn lint_manifest_parallel_total_rules_and_protocol_counts() {
    let tmp = TempDir::new("lint_manifest");
    let root = tmp.path();
    let spec = root.join("spec");
    let rust_out = root.join("rust");
    fs::create_dir_all(&spec).unwrap();
    fs::create_dir_all(&rust_out).unwrap();
    let clean_ca = r#"unit clean_k v1
op flip(x: bool) -> bool
  budget auto
  rule when x => out == true
  rule when !x => out == false
{
  return x;
}
"#;
    let proto_ca = r#"unit proto_k v1
type St = { n: i32 }
op init_st() -> St
  budget auto
{
  return St { n: 0 };
}
op step_st(s: St) -> St
  budget auto
{
  if s.n < 2 {
    return St { n: s.n + 1 };
  }
  return s;
}
protocol StProto {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant safe: state.n >= 0 && state.n <= 2
}
"#;
    let hole_ca = r#"unit hole_k v1
op hole(x: i32) -> i32
  budget auto
  rule when x >= 0 => out >= 0
{
  return x;
}
"#;
    fs::write(spec.join("clean.ca"), clean_ca).unwrap();
    fs::write(spec.join("proto.ca"), proto_ca).unwrap();
    fs::write(spec.join("hole.ca"), hole_ca).unwrap();
    for (name, out) in [
        ("clean", "out_clean"),
        ("proto", "out_proto"),
        ("hole", "out_hole"),
    ] {
        let build = run_cairnc(
            &spec,
            &[
                "build",
                &format!("{name}.ca"),
                "--out",
                out,
                "--emit-rust",
                "--fast",
                "--json",
            ],
            None,
            None,
        );
        assert_eq!(
            build.status.code(),
            Some(0),
            "build {name} failed: {}",
            String::from_utf8_lossy(&build.stdout)
        );
        fs::copy(
            spec.join(out).join("cairn.proof.json"),
            spec.join(format!("{name}.proof.json")),
        )
        .unwrap();
        fs::copy(
            spec.join(out).join("cairn_verified.rs"),
            rust_out.join(format!("{name}_verified.rs")),
        )
        .unwrap();
    }
    let clean_manifest = r#"{
  "schema": "cairn.manifest.v1",
  "entries": [
    {"name": "z_proto", "proof": "spec/proto.proof.json", "source_root": "spec", "rust": "rust/proto_verified.rs"},
    {"name": "a_clean", "proof": "spec/clean.proof.json", "source_root": "spec", "rust": "rust/clean_verified.rs"}
  ]
}"#;
    fs::write(root.join("clean.manifest.json"), clean_manifest).unwrap();
    let lint = run_cairnc(
        root,
        &[
            "lint",
            "--manifest",
            "clean.manifest.json",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        lint.status.code(),
        Some(0),
        "clean manifest lint failed: stdout={} stderr={}",
        String::from_utf8_lossy(&lint.stdout),
        String::from_utf8_lossy(&lint.stderr)
    );
    let lrep = parse_json(String::from_utf8_lossy(&lint.stdout).trim()).unwrap();
    assert_eq!(lrep.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        lrep.get("warnings")
            .and_then(Json::as_array)
            .map(|w| w.len()),
        Some(0)
    );

    // Protocol-bearing manifest entry surfaces induction counts.
    let verify = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "--manifest",
            "clean.manifest.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        verify.status.code(),
        Some(0),
        "proof verify manifest failed: stdout={} stderr={}",
        String::from_utf8_lossy(&verify.stdout),
        String::from_utf8_lossy(&verify.stderr)
    );
    let vrep = parse_json(String::from_utf8_lossy(&verify.stdout).trim()).unwrap();
    assert_eq!(vrep.get("protocols_total").and_then(Json::as_u64), Some(1));
    assert_eq!(
        vrep.get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );
    let rows = vrep.get("results").and_then(Json::as_array).unwrap();
    assert_eq!(rows[0].get("name").and_then(Json::as_str), Some("a_clean"));
    assert_eq!(
        rows[0].get("protocols_total").and_then(Json::as_u64),
        Some(0)
    );
    assert_eq!(rows[1].get("name").and_then(Json::as_str), Some("z_proto"));
    assert_eq!(
        rows[1].get("protocols_total").and_then(Json::as_u64),
        Some(1)
    );
    assert_eq!(
        rows[1].get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );

    // Uncovered rule caught through --manifest exits 3 like single-file lint.
    let hole_manifest = r#"{"schema":"cairn.manifest.v1","entries":[{"name":"hole_entry","proof":"spec/hole.proof.json","source_root":"spec","rust":"rust/hole_verified.rs"}]}"#;
    fs::write(root.join("hole.manifest.json"), hole_manifest).unwrap();
    let hole_lint = run_cairnc(
        root,
        &[
            "lint",
            "--manifest",
            "hole.manifest.json",
            "--require-total-rules",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        hole_lint.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&hole_lint.stdout)
    );
    let hrep = parse_json(String::from_utf8_lossy(&hole_lint.stdout).trim()).unwrap();
    assert_eq!(hrep.get("ok"), Some(&Json::Bool(false)));
    let warns = hrep.get("warnings").and_then(Json::as_array).unwrap();
    assert!(!warns.is_empty());
    assert!(
        warns.iter().any(
            |w| w.get("code").and_then(Json::as_str) == Some("uncovered_rule")
                && w.get("op")
                    .and_then(Json::as_str)
                    .is_some_and(|op| op.starts_with("hole_entry:"))
        ),
        "expected uncovered_rule prefixed by entry name: {}",
        hrep.to_json()
    );
    let single = run_cairnc(
        &spec,
        &["lint", "hole.ca", "--check-total-rules", "--json"],
        None,
        None,
    );
    assert_eq!(single.status.code(), Some(3));
    let srep = parse_json(String::from_utf8_lossy(&single.stdout).trim()).unwrap();
    let swarns = srep.get("warnings").and_then(Json::as_array).unwrap();
    assert_eq!(
        swarns[0].get("code").and_then(Json::as_str),
        Some("uncovered_rule")
    );

    // Mixing --manifest with positional files or --contract is a usage error (exit 2).
    for args in [
        vec!["lint", "--manifest", "clean.manifest.json", "spec/clean.ca"],
        vec![
            "lint",
            "--manifest",
            "clean.manifest.json",
            "--contract",
            "spec/clean.ca",
        ],
    ] {
        let bad = run_cairnc(root, &args, None, None);
        assert_eq!(bad.status.code(), Some(2), "args={args:?}");
        assert!(
            String::from_utf8_lossy(&bad.stderr).contains("--manifest cannot be combined"),
            "args={args:?}: {}",
            String::from_utf8_lossy(&bad.stderr)
        );
    }
}

#[test]
fn build_manifest_bootstrap_legacy_subset_and_atomicity() {
    let tmp = TempDir::new("build_manifest");
    let root = tmp.path();
    let spec_sub = root.join("spec/sub");
    fs::create_dir_all(&spec_sub).unwrap();

    fs::write(
        spec_sub.join("defs.ca"),
        "unit defs v1\ntype Mode = Ready | Hold\nconst LIMIT: i32 = 10;\n",
    )
    .unwrap();
    fs::write(
        spec_sub.join("logic.ca"),
        r#"unit logic v1
uses defs
op decide(x: i32) -> Mode
  budget auto
  rule when x >= LIMIT => out == Ready
  rule when x < LIMIT => out == Hold
{
  if x >= LIMIT { return Ready; }
  return Hold;
}
"#,
    )
    .unwrap();
    fs::write(
        spec_sub.join("logic_contract.ca"),
        r#"unit logic v1
uses defs
op decide(x: i32) -> Mode
  budget mem <= 256B, steps <= 64
  rule when x >= 10 => out == Ready
  rule when x < 10 => out == Hold;
"#,
    )
    .unwrap();
    fs::write(
        root.join("spec/proto.ca"),
        r#"unit proto_k v1
type St = { n: i32 }
op init_st() -> St
  budget auto
{ return St { n: 0 }; }
op step_st(s: St) -> St
  budget auto
{
  if s.n < 2 { return St { n: s.n + 1 }; }
  return s;
}
protocol StProto {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant safe: state.n >= 0 && state.n <= 2
}
"#,
    )
    .unwrap();

    let bootstrap_manifest = r#"{
  "schema": "cairn.manifest.v1",
  "entries": [
    {
      "name": "multi_poly",
      "proof": "spec/multi_poly.proof.json",
      "source_root": "spec",
      "sources": ["sub/defs.ca", "sub/logic.ca"],
      "contracts": ["sub/logic_contract.ca"],
      "go_package": "custompkg",
      "rust": "out/multi.rs",
      "go": "out/multi.go",
      "ts": "out/multi.ts",
      "py": "out/multi.py",
      "strict_targets": true,
      "require_real_externs": true
    },
    {
      "name": "proto_k",
      "proof": "spec/proto.proof.json",
      "source_root": "spec",
      "sources": ["proto.ca"],
      "rust": "out/proto.rs",
      "strict_targets": true
    }
  ]
}"#;
    fs::write(root.join("cairn.manifest.json"), bootstrap_manifest).unwrap();

    // 1. lint --manifest works before any .proof.json exists when `sources` is declared.
    let pre_lint = run_cairnc(
        root,
        &[
            "lint",
            "--manifest",
            "cairn.manifest.json",
            "--require-total-rules",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        pre_lint.status.code(),
        Some(0),
        "pre-build lint failed: stdout={} stderr={}",
        String::from_utf8_lossy(&pre_lint.stdout),
        String::from_utf8_lossy(&pre_lint.stderr)
    );

    // 2. Bootstrap build from scratch (--fast --verify-emitted) -> proof verify --strict-targets.
    let build = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "--fast",
            "--verify-emitted",
            "--require-total-rules",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        build.status.code(),
        Some(0),
        "bootstrap build failed: stdout={} stderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let brep = parse_json(String::from_utf8_lossy(&build.stdout).trim()).unwrap();
    assert_eq!(brep.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(brep.get("total").and_then(Json::as_u64), Some(2));
    assert_eq!(brep.get("built").and_then(Json::as_u64), Some(2));
    assert_eq!(brep.get("failed").and_then(Json::as_u64), Some(0));
    assert_eq!(brep.get("protocols_total").and_then(Json::as_u64), Some(1));
    assert_eq!(
        brep.get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );
    assert!(
        fs::read_to_string(root.join("out/multi.go"))
            .unwrap()
            .contains("package custompkg")
    );
    let multi_proof =
        parse_json(&fs::read_to_string(root.join("spec/multi_poly.proof.json")).unwrap()).unwrap();
    assert_eq!(
        multi_proof.get("go_package").and_then(Json::as_str),
        Some("custompkg")
    );
    let src_paths: Vec<&str> = multi_proof
        .get("sources")
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .filter_map(|s| s.get("path").and_then(Json::as_str))
        .collect();
    assert_eq!(src_paths, vec!["sub/defs.ca", "sub/logic.ca"]);
    let contract_paths: Vec<&str> = multi_proof
        .get("contracts")
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .filter_map(|c| c.get("path").and_then(Json::as_str))
        .collect();
    assert_eq!(contract_paths, vec!["sub/logic_contract.ca"]);

    let verify = run_cairnc(
        root,
        &[
            "proof",
            "verify",
            "--manifest",
            "cairn.manifest.json",
            "--strict-targets",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        verify.status.code(),
        Some(0),
        "verify after bootstrap failed: stdout={} stderr={}",
        String::from_utf8_lossy(&verify.stdout),
        String::from_utf8_lossy(&verify.stderr)
    );
    let vrep = parse_json(String::from_utf8_lossy(&verify.stdout).trim()).unwrap();
    assert_eq!(vrep.get("verified").and_then(Json::as_u64), Some(2));
    assert_eq!(
        vrep.get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );

    // 3. Legacy manifest (no `sources`/`contracts`/`go_package`) + `--entry` subset rebuild.
    let legacy_manifest = r#"{
  "schema": "cairn.manifest.v1",
  "entries": [
    {
      "name": "multi_poly",
      "proof": "spec/multi_poly.proof.json",
      "source_root": "spec",
      "rust": "out/multi.rs",
      "go": "out/multi.go",
      "ts": "out/multi.ts",
      "py": "out/multi.py",
      "strict_targets": true,
      "require_real_externs": true
    },
    {
      "name": "proto_k",
      "proof": "spec/proto.proof.json",
      "source_root": "spec",
      "rust": "out/proto.rs",
      "strict_targets": true
    }
  ]
}"#;
    fs::write(root.join("legacy.manifest.json"), legacy_manifest).unwrap();
    let subset = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "legacy.manifest.json",
            "--entry",
            "multi_poly",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        subset.status.code(),
        Some(0),
        "legacy subset build failed: stdout={} stderr={}",
        String::from_utf8_lossy(&subset.stdout),
        String::from_utf8_lossy(&subset.stderr)
    );
    let srep = parse_json(String::from_utf8_lossy(&subset.stdout).trim()).unwrap();
    assert_eq!(srep.get("total").and_then(Json::as_u64), Some(1));
    assert_eq!(srep.get("built").and_then(Json::as_u64), Some(1));
    assert!(
        fs::read_to_string(root.join("out/multi.go"))
            .unwrap()
            .contains("package custompkg")
    );

    // 4. All-or-nothing atomicity: failing entry #2 leaves entry #1 untouched on disk.
    let sentinel = b"// sentinel must survive failed manifest build\n";
    fs::write(root.join("out/proto.rs"), sentinel).unwrap();
    let orig_proto_proof = fs::read(root.join("spec/proto.proof.json")).unwrap();
    fs::write(
        root.join("spec/bad.ca"),
        "unit bad v1\nop broken(x: i32) -> i32\n  budget auto\n  rule when x > 0 => out == 0\n{\n  return x;\n}\n",
    )
    .unwrap();
    let atom_manifest = r#"{
  "schema": "cairn.manifest.v1",
  "entries": [
    {"name": "good", "proof": "spec/proto.proof.json", "source_root": "spec", "sources": ["proto.ca"], "rust": "out/proto.rs"},
    {"name": "bad", "proof": "spec/bad.proof.json", "source_root": "spec", "sources": ["bad.ca"], "rust": "out/bad.rs"}
  ]
}"#;
    fs::write(root.join("atom.manifest.json"), atom_manifest).unwrap();
    let atom = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "atom.manifest.json",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(atom.status.code(), Some(4));
    let arep = parse_json(String::from_utf8_lossy(&atom.stdout).trim()).unwrap();
    assert_eq!(arep.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(arep.get("built").and_then(Json::as_u64), Some(1));
    assert_eq!(arep.get("failed").and_then(Json::as_u64), Some(1));
    assert_eq!(fs::read(root.join("out/proto.rs")).unwrap(), sentinel);
    assert_eq!(
        fs::read(root.join("spec/proto.proof.json")).unwrap(),
        orig_proto_proof
    );
    assert!(!root.join("out/bad.rs").exists());
    assert!(!root.join("spec/bad.proof.json").exists());

    // 5. Reject --allow-extern-stubs on require_real_externs entry (exit 2) and contracts without sources (exit 3).
    let stubs_conflict = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "--allow-extern-stubs",
            "--fast",
        ],
        None,
        None,
    );
    assert_eq!(stubs_conflict.status.code(), Some(2));

    let bad_contracts = r#"{"schema":"cairn.manifest.v1","entries":[{"name":"badc","proof":"spec/proto.proof.json","source_root":"spec","contracts":["sub/logic_contract.ca"],"rust":"out/proto.rs"}]}"#;
    fs::write(root.join("bad_contracts.manifest.json"), bad_contracts).unwrap();
    let badc = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "bad_contracts.manifest.json",
            "--fast",
        ],
        None,
        None,
    );
    assert_eq!(badc.status.code(), Some(3));
}
