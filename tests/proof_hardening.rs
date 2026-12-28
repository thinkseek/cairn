use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof::{
    ProofField, ProofStatus, expected_verified_cases, parse_proof, verify_proof,
    verify_proof_with_policy,
};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, BuildReport, ExternPolicy, load_units_from_paths, verify_and_build,
    verify_and_build_with_policy,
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

const EXTERN_CA: &str = r#"unit extunit v1

op extern "c" ext_ok as "ext_ok_sym"(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0

op call_ext(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out >= 0
{
  return ext_ok(x);
}
"#;

const EXTERN_IMPL_C: &str = r#"#include <stdint.h>

int32_t ext_ok_sym(int32_t x) {
  return x >= 0 ? x : 0;
}
"#;

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn-proof-hardening-{label}-{}-{seq}",
            std::process::id()
        ));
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

fn build_native_fixture(label: &str) -> Fixture {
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
    .expect("two-unit fixture must verify");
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

fn build_extern_fixture(label: &str, policy: ExternPolicy, with_real_impl: bool) -> Fixture {
    let tmp = TempDir::new(label);
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("extunit.ca");
    fs::write(&ca_path, EXTERN_CA).unwrap();

    let mut extern_inputs = Vec::new();
    if with_real_impl {
        let c_path = src_dir.join("ext_impl.c");
        fs::write(&c_path, EXTERN_IMPL_C).unwrap();
        extern_inputs.push(c_path);
    }

    let (units, source_digests) = load_units_from_paths(&[ca_path]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs,
            source_digests,
        },
        policy,
    )
    .expect("extern fixture must verify");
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

fn run_cairnc(cwd: &Path, args: &[&str], fake_bin: &Path, fake_log: &Path) -> std::process::Output {
    let old_path = std::env::var("PATH").unwrap_or_default();
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd)
        .args(args)
        .env("PATH", format!("{}:{old_path}", fake_bin.display()))
        .env("CAIRN_FAKE_CLANG_LOG", fake_log)
        .output()
        .expect("spawn cairnc")
}

#[test]
fn header_verification_catches_tampered_missing_and_optional_digest() {
    assert_eq!(ProofField::Header.as_str(), "header_sha256");
    assert_eq!(ProofField::ExternPolicy.as_str(), "extern_policy");

    let fx = build_native_fixture("header");
    let header_path = fx.out_dir.join("cairn.h");
    let orig_header = fs::read(&header_path).unwrap();
    let header_sha = sha256_hex(&orig_header);

    // Tampered cairn.h without header_sha256 in proof => DigestMismatch Header.
    let mut bad_header = orig_header.clone();
    bad_header.extend_from_slice(b"\n/* tampered */\n");
    fs::write(&header_path, &bad_header).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::Header,
            ..
        }
    ));

    // Missing cairn.h => MissingArtifact naming cairn.h.
    fs::remove_file(&header_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => assert!(path.contains("cairn.h"), "{path}"),
        other => panic!("expected MissingArtifact for cairn.h, got {other:?}"),
    }

    // Optional header_sha256 matching => Valid and populated by parse_proof.
    fs::write(&header_path, &orig_header).unwrap();
    let sealed = with_proof_field(
        &fx.proof_text,
        "header_sha256",
        Json::String(header_sha.clone()),
    );
    let parsed = parse_proof(&sealed).unwrap();
    assert_eq!(parsed.header_sha256.as_deref(), Some(header_sha.as_str()));
    fs::write(&fx.proof_path, &sealed).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Optional header_sha256 mismatching (cairn.h untouched) => DigestMismatch Header.
    let bad_sha = sha256_hex(&bad_header);
    fs::write(
        &fx.proof_path,
        with_proof_field(
            &fx.proof_text,
            "header_sha256",
            Json::String(bad_sha.clone()),
        ),
    )
    .unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::Header,
            ..
        }
    ));

    // Forged header_sha256 matching tampered on-disk cairn.h still fails regen check.
    fs::write(&header_path, &bad_header).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::Header,
            ..
        }
    ));

    // Empty or non-string header_sha256 => Malformed.
    fs::write(&header_path, &orig_header).unwrap();
    for bad_val in [Json::String(String::new()), Json::Number(7)] {
        fs::write(
            &fx.proof_path,
            with_proof_field(&fx.proof_text, "header_sha256", bad_val),
        )
        .unwrap();
        assert!(matches!(
            verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
            ProofStatus::Malformed { .. }
        ));
    }
}

#[test]
fn proof_requires_well_formed_source_ir_and_archive_bindings() {
    let fx = build_native_fixture("required_bindings");
    for field in [
        "sources",
        "canonical_ir_sha256",
        "release_llvm_ir_sha256",
        "verify_llvm_ir_sha256",
        "native_archive_sha256",
    ] {
        let reason = parse_proof(&without_proof_field(&fx.proof_text, field)).unwrap_err();
        assert!(reason.contains(field), "{reason}");
        if field != "sources" {
            let bad = with_proof_field(&fx.proof_text, field, Json::String("not a digest".into()));
            assert!(parse_proof(&bad).unwrap_err().contains(field));
        }
    }
}

#[test]
fn pinned_proof_checks_the_manifest_and_all_downstream_bindings() {
    let fx = build_native_fixture("pinned");
    let pin = sha256_hex(fx.proof_text.as_bytes());
    let check = || {
        Command::new(env!("CARGO_BIN_EXE_cairnc"))
            .args(["proof", "verify"])
            .arg(&fx.proof_path)
            .arg("--out")
            .arg(&fx.out_dir)
            .arg("--source-root")
            .arg(&fx.src_dir)
            .arg("--proof-sha256")
            .arg(&pin)
            .output()
            .unwrap()
    };
    assert!(check().status.success());
    // A different, even semantically equivalent, manifest is not the pin.
    fs::write(&fx.proof_path, format!("{}\n", fx.proof_text)).unwrap();
    let changed = check();
    assert_eq!(changed.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&changed.stderr).contains("proof_sha256"));
    fs::write(&fx.proof_path, &fx.proof_text).unwrap();
    fs::remove_file(fx.out_dir.join("libcairn.a")).unwrap();
    let missing = check();
    assert_eq!(missing.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("libcairn.a"));
}

#[test]
fn emitted_target_inventory_requires_each_selected_digest() {
    let tmp = TempDir::new("inventory");
    fs::write(tmp.path().join("base.ca"), BASE_CA).unwrap();
    let out = tmp.path().join("out");
    let build = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(tmp.path())
        .args(["build", "base.ca", "--out", "out", "--emit-all"])
        .output()
        .unwrap();
    assert!(build.status.success(), "{build:?}");
    let path = out.join("cairn.proof.json");
    let original = fs::read_to_string(&path).unwrap();
    for (ext, field) in [
        ("rs", "rust_sha256"),
        ("go", "go_sha256"),
        ("ts", "ts_sha256"),
        ("py", "py_sha256"),
    ] {
        fs::remove_file(out.join(format!("cairn_verified.{ext}"))).unwrap();
        fs::write(&path, without_proof_field(&original, field)).unwrap();
        assert!(matches!(verify_proof(&path, &out, tmp.path()).unwrap(),
            ProofStatus::Malformed { reason } if reason.contains(field)));
    }
    fs::write(&path, without_proof_field(&original, "emitted_targets")).unwrap();
    assert!(matches!(verify_proof(&path, &out, tmp.path()).unwrap(),
        ProofStatus::Malformed { reason } if reason.contains("emitted_targets")));
    // A leftover output from another build is not part of a no-target proof.
    let fx = build_native_fixture("unlisted");
    fs::write(fx.out_dir.join("cairn_verified.rs"), "// stale").unwrap();
    assert!(
        matches!(verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::Malformed { reason } if reason.contains("undeclared"))
    );
}

#[test]
fn canonical_ir_on_disk_tampered_forged_and_missing_detected() {
    let fx = build_native_fixture("ir_disk");
    let ir_path = fx.out_dir.join("cairn.ir.json");
    let orig_ir = fs::read(&ir_path).unwrap();

    let mut bad_ir = orig_ir.clone();
    bad_ir.push(b' ');
    fs::write(&ir_path, &bad_ir).unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::CanonicalIr,
            ..
        }
    ));

    // Forging canonical_ir_sha256 to match tampered cairn.ir.json still fails regen check.
    let bad_sha = sha256_hex(&bad_ir);
    fs::write(
        &fx.proof_path,
        with_proof_field(&fx.proof_text, "canonical_ir_sha256", Json::String(bad_sha)),
    )
    .unwrap();
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::CanonicalIr,
            ..
        }
    ));

    // Missing cairn.ir.json => MissingArtifact naming cairn.ir.json.
    fs::write(&fx.proof_path, &fx.proof_text).unwrap();
    fs::remove_file(&ir_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::MissingArtifact { path } => assert!(path.contains("cairn.ir.json"), "{path}"),
        other => panic!("expected MissingArtifact for cairn.ir.json, got {other:?}"),
    }
}

#[test]
fn forged_verified_cases_detected() {
    let fx = build_native_fixture("cases");
    let actual_cases = fx.report.verified_cases;

    for forged in [actual_cases + 1, 999_999] {
        fs::write(
            &fx.proof_path,
            with_proof_field(
                &fx.proof_text,
                "verified_cases",
                Json::Number(forged as i64),
            ),
        )
        .unwrap();
        assert_eq!(
            verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
            ProofStatus::DigestMismatch {
                field: ProofField::VerifiedCases,
                expected: forged.to_string(),
                actual: actual_cases.to_string(),
            }
        );
    }
}

#[test]
fn expected_verified_cases_matches_domains_across_all_op_kinds() {
    let src = r#"unit cases_unit v1

type Color = Red | Green | Blue
type Sample = { ok: bool, color: Color, level: i32 }

op extern "c" ext_skip as "ext_skip_sym"(x: i32, b: bool) -> i32
  budget mem <= 16B, steps <= 4

op zero() -> i32
  budget mem <= 16B, steps <= 4
{
  return 1;
}

op bool_enum(flag: bool, c: Color) -> bool
  budget mem <= 16B, steps <= 8
{
  return flag && c == Red;
}

op rep_i32(x: i32) -> i32
  budget mem <= 16B, steps <= 8
{
  if x == 10 {
    return 1;
  }
  return 0;
}

op with_struct(s: Sample) -> bool
  budget mem <= 32B, steps <= 16
{
  if s.level == 42 {
    return s.ok;
  }
  return s.color == Green;
}

op extern "exec" run_true as "/usr/bin/true"() -> i32
  budget mem <= 16B, steps <= 8
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    // zero: 1
    // bool_enum: 2 * 3 = 6
    // rep_i32 (literals 0, 1, 10): {MIN, -1, 0, 1, 2, 9, 10, 11, MAX} = 9
    // with_struct (literal 42): 2 * 3 * {MIN, -1, 0, 1, 41, 42, 43, MAX} = 48
    // run_true (extern "exec"): 1
    // ext_skip (extern "c"): (x: i32 -> 5 reps) * (b: bool -> 2) = 10
    // total = 75
    assert_eq!(expected_verified_cases(&prog), 75);

    let fx = build_native_fixture("cases_match");
    let (units, _) =
        load_units_from_paths(&[fx.src_dir.join("base.ca"), fx.src_dir.join("app.ca")]).unwrap();
    let fx_prog = check_program(units).unwrap();
    assert_eq!(expected_verified_cases(&fx_prog), fx.report.verified_cases);
}

#[test]
fn extern_policy_verification_real_vs_stubbed_and_malformed_metadata() {
    let real_fx = build_extern_fixture("ext_real", ExternPolicy::RequireReal, true);
    let parsed_real = parse_proof(&real_fx.proof_text).unwrap();
    assert_eq!(parsed_real.extern_policy, Some(ExternPolicy::RequireReal));
    assert!(parsed_real.extern_stubbed.is_empty());
    assert!(matches!(
        verify_proof_with_policy(
            &real_fx.proof_path,
            &real_fx.out_dir,
            &real_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof(&real_fx.proof_path, &real_fx.out_dir, &real_fx.src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Stubbed proof: accepted by verify_proof and AllowStubs, rejected by RequireReal.
    let stub_fx = build_extern_fixture("ext_stub", ExternPolicy::AllowStubs, false);
    let parsed_stub = parse_proof(&stub_fx.proof_text).unwrap();
    assert_eq!(parsed_stub.extern_policy, Some(ExternPolicy::AllowStubs));
    assert_eq!(parsed_stub.extern_stubbed, vec!["ext_ok_sym".to_string()]);
    assert!(matches!(
        verify_proof(&stub_fx.proof_path, &stub_fx.out_dir, &stub_fx.src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof_with_policy(
            &stub_fx.proof_path,
            &stub_fx.out_dir,
            &stub_fx.src_dir,
            ExternPolicy::AllowStubs,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert_eq!(
        verify_proof_with_policy(
            &stub_fx.proof_path,
            &stub_fx.out_dir,
            &stub_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::ExternPolicy,
            expected: "require_real".to_owned(),
            actual: "allow_stubs".to_owned(),
        }
    );

    // Neither build mode can infer absent policy or stub coverage from the
    // remaining fields. Require each field independently, under either policy.
    for fx in [&real_fx, &stub_fx] {
        for incomplete in [
            without_proof_field(&fx.proof_text, "extern_policy"),
            without_proof_field(&fx.proof_text, "extern_stubbed"),
            without_proof_field(
                &without_proof_field(&fx.proof_text, "extern_policy"),
                "extern_stubbed",
            ),
        ] {
            fs::write(&fx.proof_path, incomplete).unwrap();
            for policy in [ExternPolicy::RequireReal, ExternPolicy::AllowStubs] {
                assert!(
                    matches!(verify_proof_with_policy(&fx.proof_path, &fx.out_dir, &fx.src_dir, policy).unwrap(),
                    ProofStatus::Malformed { reason } if reason.contains("extern_policy") && reason.contains("extern_stubbed"))
                );
            }
        }
    }

    // Contradictory require_real + non-empty extern_stubbed => Malformed.
    let contradictory = with_proof_field(
        &stub_fx.proof_text,
        "extern_policy",
        Json::String("require_real".into()),
    );
    assert!(parse_proof(&contradictory).is_err());
    fs::write(&stub_fx.proof_path, &contradictory).unwrap();
    assert!(matches!(
        verify_proof(&stub_fx.proof_path, &stub_fx.out_dir, &stub_fx.src_dir).unwrap(),
        ProofStatus::Malformed { .. }
    ));

    // Unknown symbol in extern_stubbed => Malformed under both policies.
    let unknown_sym = with_proof_field(
        &stub_fx.proof_text,
        "extern_stubbed",
        Json::Array(vec![Json::String("no_such_extern_sym".into())]),
    );
    fs::write(&stub_fx.proof_path, &unknown_sym).unwrap();
    for policy in [ExternPolicy::AllowStubs, ExternPolicy::RequireReal] {
        match verify_proof_with_policy(
            &stub_fx.proof_path,
            &stub_fx.out_dir,
            &stub_fx.src_dir,
            policy,
        )
        .unwrap()
        {
            ProofStatus::Malformed { reason } => {
                assert!(reason.contains("no_such_extern_sym"), "{reason}");
            }
            other => {
                panic!("expected Malformed for unknown symbol under {policy:?}, got {other:?}")
            }
        }
    }

    // Invalid extern_policy and extern_stubbed shapes => Malformed.
    let malformed_cases = [
        with_proof_field(
            &stub_fx.proof_text,
            "extern_policy",
            Json::String("bogus".into()),
        ),
        with_proof_field(&stub_fx.proof_text, "extern_policy", Json::Number(1)),
        with_proof_field(
            &stub_fx.proof_text,
            "extern_stubbed",
            Json::String("ext_ok_sym".into()),
        ),
        with_proof_field(
            &stub_fx.proof_text,
            "extern_stubbed",
            Json::Array(vec![Json::String(String::new())]),
        ),
        with_proof_field(
            &stub_fx.proof_text,
            "extern_stubbed",
            Json::Array(vec![Json::Number(1)]),
        ),
    ];
    for body in malformed_cases {
        assert!(
            parse_proof(&body).is_err(),
            "expected parse error for {body}"
        );
        fs::write(&stub_fx.proof_path, &body).unwrap();
        assert!(matches!(
            verify_proof(&stub_fx.proof_path, &stub_fx.out_dir, &stub_fx.src_dir).unwrap(),
            ProofStatus::Malformed { .. }
        ));
    }
}

#[test]
fn source_path_safety_rejects_duplicates_and_traversal() {
    let tmp = TempDir::new("paths");
    let src_dir = tmp.path().join("src");
    let sub_dir = src_dir.join("sub");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&sub_dir).unwrap();
    let sub_base = sub_dir.join("base.ca");
    fs::write(&sub_base, BASE_CA).unwrap();
    let base_sha = sha256_hex(BASE_CA.as_bytes());

    let (units, _) = load_units_from_paths(&[sub_base]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("sub/base.ca".to_string(), base_sha.clone())],
        },
    )
    .unwrap();
    let proof_text = fs::read_to_string(&report.proof_path).unwrap();

    // Valid relative subdirectory path is preserved and accepted.
    assert_eq!(
        parse_proof(&proof_text).unwrap().sources[0].0,
        "sub/base.ca"
    );
    assert!(matches!(
        verify_proof(&report.proof_path, &out_dir, &src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    let src_entry = |p: &str| {
        Json::Object(vec![
            ("path".to_string(), Json::String(p.to_string())),
            ("sha256".to_string(), Json::String(base_sha.clone())),
        ])
    };

    // Duplicates (exact and ./-normalized) => Malformed.
    for dup in [
        Json::Array(vec![src_entry("sub/base.ca"), src_entry("sub/base.ca")]),
        Json::Array(vec![src_entry("sub/base.ca"), src_entry("./sub/base.ca")]),
    ] {
        let body = with_proof_field(&proof_text, "sources", dup);
        let err = parse_proof(&body).expect_err("duplicate path must be rejected");
        assert!(err.contains("duplicate"), "got: {err}");
        fs::write(&report.proof_path, &body).unwrap();
        assert!(matches!(
            verify_proof(&report.proof_path, &out_dir, &src_dir).unwrap(),
            ProofStatus::Malformed { .. }
        ));
    }

    // Traversal, absolute, empty, and dot-only paths => Malformed.
    for bad in [
        "../escape.ca",
        "sub/../../escape.ca",
        "/abs/path.ca",
        "",
        ".",
    ] {
        let body = with_proof_field(&proof_text, "sources", Json::Array(vec![src_entry(bad)]));
        assert!(
            parse_proof(&body).is_err(),
            "expected rejection for `{bad}`"
        );
        fs::write(&report.proof_path, &body).unwrap();
        assert!(matches!(
            verify_proof(&report.proof_path, &out_dir, &src_dir).unwrap(),
            ProofStatus::Malformed { .. }
        ));
    }
}

#[test]
fn hardened_verification_spawns_zero_compiler_or_archiver_processes() {
    let fx = build_native_fixture("no_spawn");
    let fake_bin = fx._tmp.path().join("fakebin");
    let fake_log = fx._tmp.path().join("spawns.log");
    install_failing_compiler_shims(&fake_bin);

    let proof_arg = fx.proof_path.to_str().unwrap();
    let out_arg = fx.out_dir.to_str().unwrap();
    let src_arg = fx.src_dir.to_str().unwrap();

    // Valid proof.
    let ok = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            proof_arg,
            "--out",
            out_arg,
            "--source-root",
            src_arg,
        ],
        &fake_bin,
        &fake_log,
    );
    assert_eq!(
        ok.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains("VALID"));

    // Tampered cairn.h.
    let header_path = fx.out_dir.join("cairn.h");
    let orig_header = fs::read(&header_path).unwrap();
    fs::write(&header_path, b"/* tampered */").unwrap();
    let bad_h = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            proof_arg,
            "--out",
            out_arg,
            "--source-root",
            src_arg,
        ],
        &fake_bin,
        &fake_log,
    );
    assert_eq!(bad_h.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&bad_h.stderr).contains("Header"));
    fs::write(&header_path, &orig_header).unwrap();

    // Tampered cairn.ir.json.
    let ir_path = fx.out_dir.join("cairn.ir.json");
    let orig_ir = fs::read(&ir_path).unwrap();
    fs::write(&ir_path, b"{}").unwrap();
    let bad_ir = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            proof_arg,
            "--out",
            out_arg,
            "--source-root",
            src_arg,
        ],
        &fake_bin,
        &fake_log,
    );
    assert_eq!(bad_ir.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&bad_ir.stderr).contains("CanonicalIr"));
    fs::write(&ir_path, &orig_ir).unwrap();

    // Forged verified_cases.
    fs::write(
        &fx.proof_path,
        with_proof_field(&fx.proof_text, "verified_cases", Json::Number(999_999)),
    )
    .unwrap();
    let bad_cases = run_cairnc(
        fx._tmp.path(),
        &[
            "proof",
            "verify",
            proof_arg,
            "--out",
            out_arg,
            "--source-root",
            src_arg,
        ],
        &fake_bin,
        &fake_log,
    );
    assert_eq!(bad_cases.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&bad_cases.stderr).contains("VerifiedCases"));

    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "proof verify must never spawn clang or ar"
    );
}

#[test]
fn require_real_externs_binds_real_extern_inputs_and_rejects_forged_policy() {
    let real_fx = build_extern_fixture("ext_real_bind", ExternPolicy::RequireReal, true);
    let parsed = parse_proof(&real_fx.proof_text).unwrap();
    let ext_path = real_fx.src_dir.join("ext_impl.c");
    let ext_bytes = fs::read(&ext_path).unwrap();
    let ext_sha = sha256_hex(&ext_bytes);
    assert_eq!(
        parsed.extern_inputs,
        vec![("ext_impl.c".to_string(), ext_sha.clone())]
    );
    assert!(matches!(
        verify_proof_with_policy(
            &real_fx.proof_path,
            &real_fx.out_dir,
            &real_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Tampering the bound extern implementation on disk is caught.
    let mut bad_ext = ext_bytes.clone();
    bad_ext.extend_from_slice(b"\n/* tampered */\n");
    fs::write(&ext_path, &bad_ext).unwrap();
    assert_eq!(
        verify_proof_with_policy(
            &real_fx.proof_path,
            &real_fx.out_dir,
            &real_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::ExternInputs,
            expected: ext_sha.clone(),
            actual: sha256_hex(&bad_ext),
        }
    );
    fs::write(&ext_path, &ext_bytes).unwrap();

    // Removing extern_inputs from a require_real proof fails closed.
    let without_inputs = without_proof_field(&real_fx.proof_text, "extern_inputs");
    assert!(parse_proof(&without_inputs).is_ok());
    fs::write(&real_fx.proof_path, &without_inputs).unwrap();
    assert!(matches!(
        verify_proof_with_policy(
            &real_fx.proof_path,
            &real_fx.out_dir,
            &real_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Malformed { reason } if reason.contains("extern_inputs")
    ));
    fs::write(&real_fx.proof_path, &real_fx.proof_text).unwrap();

    // A stubbed proof cannot be relabeled require_real/[] to bypass the gate.
    let stub_fx = build_extern_fixture("ext_stub_forge", ExternPolicy::AllowStubs, false);
    let mut forged = with_proof_field(
        &stub_fx.proof_text,
        "extern_policy",
        Json::String("require_real".into()),
    );
    forged = with_proof_field(&forged, "extern_stubbed", Json::Array(vec![]));
    assert!(parse_proof(&forged).is_ok());
    fs::write(&stub_fx.proof_path, &forged).unwrap();
    assert!(matches!(
        verify_proof_with_policy(
            &stub_fx.proof_path,
            &stub_fx.out_dir,
            &stub_fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Malformed { reason } if reason.contains("extern_inputs")
    ));

    // Even forging extern_inputs with an unrelated digest does not bind the
    // declared extern symbol.
    let fake_c = stub_fx.src_dir.join("unrelated.c");
    fs::write(&fake_c, "int32_t not_the_symbol(int32_t x) { return x; }\n").unwrap();
    let fake_sha = sha256_hex(&fs::read(&fake_c).unwrap());
    let forged_with_input = with_proof_field(
        &forged,
        "extern_inputs",
        Json::Array(vec![Json::Object(vec![
            ("path".into(), Json::String("unrelated.c".into())),
            ("sha256".into(), Json::String(fake_sha)),
        ])]),
    );
    assert!(parse_proof(&forged_with_input).is_ok());
    fs::write(&stub_fx.proof_path, &forged_with_input).unwrap();
    match verify_proof_with_policy(
        &stub_fx.proof_path,
        &stub_fx.out_dir,
        &stub_fx.src_dir,
        ExternPolicy::RequireReal,
    )
    .unwrap()
    {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("does not bind declared extern symbol `ext_ok_sym`"),
                "{reason}"
            );
        }
        other => panic!("expected Malformed for unbound extern symbol, got {other:?}"),
    }
}

#[test]
fn proof_verify_rejects_forged_rule_implementation_with_recomputed_hashes() {
    assert!(
        cairn::smt::find_smt_solver().is_some(),
        "an SMT solver (z3/bitwuzla) is required for proof re-verification"
    );
    let tmp = TempDir::new("forged_rule");
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("ruleproof.ca");
    let src = r#"unit ruleproof v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out == x
{
  return x;
}
"#;
    fs::write(&ca_path, src).unwrap();
    let (units, source_digests) = load_units_from_paths(std::slice::from_ref(&ca_path)).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
    )
    .unwrap();
    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            &src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Forge the implementation (`return x;` -> `return 0;`) and recompute
    // every hash reachable without running the verifier (source, canonical IR,
    // both LLVM IR artifacts, and header), while keeping the proof's archive
    // digest and verified case count untouched.
    let tampered = src.replace("return x;", "return 0;");
    assert_ne!(tampered, src);
    fs::write(&ca_path, &tampered).unwrap();
    let tampered_unit = parse_unit(&tampered).unwrap();
    let tampered_prog = check_program(vec![tampered_unit]).unwrap();
    let (new_ir_json, new_ir_sha) = emit_canonical_ir(&tampered_prog);
    let new_verify_ll = emit_llvm_ir(&tampered_prog, EmitMode::Verify);
    let new_release_ll = emit_llvm_ir(&tampered_prog, EmitMode::Release);
    let new_header = emit_c_header(&tampered_prog);
    fs::write(out_dir.join("cairn.ir.json"), &new_ir_json).unwrap();
    fs::write(out_dir.join("verify.ll"), &new_verify_ll).unwrap();
    fs::write(out_dir.join("release.ll"), &new_release_ll).unwrap();
    fs::write(out_dir.join("cairn.h"), &new_header).unwrap();

    let mut proof_text = fs::read_to_string(&report.proof_path).unwrap();
    proof_text = with_proof_field(&proof_text, "canonical_ir_sha256", Json::String(new_ir_sha));
    proof_text = with_proof_field(
        &proof_text,
        "verify_llvm_ir_sha256",
        Json::String(sha256_hex(new_verify_ll.as_bytes())),
    );
    proof_text = with_proof_field(
        &proof_text,
        "release_llvm_ir_sha256",
        Json::String(sha256_hex(new_release_ll.as_bytes())),
    );
    proof_text = with_proof_field(
        &proof_text,
        "header_sha256",
        Json::String(sha256_hex(new_header.as_bytes())),
    );
    proof_text = replace_source_sha_in_proof(
        &proof_text,
        "ruleproof.ca",
        &sha256_hex(tampered.as_bytes()),
    );
    assert!(parse_proof(&proof_text).is_ok());
    fs::write(&report.proof_path, &proof_text).unwrap();
    match verify_proof_with_policy(
        &report.proof_path,
        &out_dir,
        &src_dir,
        ExternPolicy::RequireReal,
    )
    .unwrap()
    {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("SMT re-verification") || reason.contains("COUNTEREXAMPLE"),
                "expected SMT rule counterexample diagnostic, got: {reason}"
            );
        }
        other => panic!("forged rule implementation must be rejected, got {other:?}"),
    }
}

fn replace_source_sha_in_proof(proof_text: &str, name: &str, new_sha: &str) -> String {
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

#[test]
fn deleting_optional_target_digest_cannot_hide_tampered_emitted_files() {
    let tmp = TempDir::new("hide_emitted");
    let base_dir = tmp.path().join("src");
    fs::create_dir_all(&base_dir).unwrap();
    let base_path = base_dir.join("base.ca");
    let app_path = base_dir.join("app.ca");
    fs::write(&base_path, BASE_CA).unwrap();
    fs::write(&app_path, APP_CA).unwrap();
    let out_dir = tmp.path().join("out");
    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("fake.log");
    let build = run_cairnc(
        tmp.path(),
        &[
            "build",
            base_path.to_str().unwrap(),
            app_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-all",
            "--json",
        ],
        &fake_bin,
        &fake_log,
    );
    assert!(
        build.status.success(),
        "emit-all build failed: {}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let proof_path = out_dir.join("cairn.proof.json");
    let proof_text = fs::read_to_string(&proof_path).unwrap();
    assert!(parse_proof(&proof_text).is_ok());
    let targets = [
        ("cairn_verified.rs", "rust_sha256", "rust"),
        ("cairn_verified.go", "go_sha256", "go"),
        ("cairn_verified.ts", "ts_sha256", "ts"),
        ("cairn_verified.py", "py_sha256", "py"),
    ];
    for (file, field, target) in targets {
        let path = out_dir.join(file);
        let orig = fs::read(&path).unwrap();
        let mut tampered = orig.clone();
        tampered.extend_from_slice(b"\n/* tampered emitted source */\n");
        fs::write(&path, &tampered).unwrap();
        let mut forged = without_proof_field(&proof_text, field);
        if field == "go_sha256" {
            forged = without_proof_field(&forged, "go_package");
        }
        let remaining: Vec<Json> = targets
            .iter()
            .filter(|(_, _, t)| *t != target)
            .map(|(_, _, t)| Json::String((*t).to_string()))
            .collect();
        forged = with_proof_field(&forged, "emitted_targets", Json::Array(remaining));
        assert!(parse_proof(&forged).is_ok());
        fs::write(&proof_path, &forged).unwrap();
        match verify_proof(&proof_path, &out_dir, &base_dir).unwrap() {
            ProofStatus::Malformed { reason } => {
                assert!(
                    reason.contains(file),
                    "expected undeclared emitted file `{file}`, got `{reason}`"
                );
            }
            other => panic!("tampered `{file}` with deleted `{field}` must fail, got {other:?}"),
        }
        fs::write(&path, &orig).unwrap();
        fs::write(&proof_path, &proof_text).unwrap();
    }
}
