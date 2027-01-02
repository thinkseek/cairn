//! Contract tests for `cairnc proof summary` and `cairn::proof::summarize_proof`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::json::{Json, parse as parse_json};
use cairn::proof::{
    PROOF_SUMMARY_SCHEMA, ProofSummary, ProofSummaryOutcome, TargetArtifactOverrides,
    summarize_proof, summarize_proof_with_targets,
};
use cairn::sha256::sha256_hex;
use cairn::verify::ExternPolicy;

const DOMAIN_BASE_CA: &str = r#"unit zbase v1

type Mode = Safe | Strict
type FlagPair = { active: bool, mode: Mode }
type Metric = { ok: bool, value: i32 }

op check_flag(p: FlagPair) -> bool
  budget mem <= 32B, steps <= 16
  rule when p.active == false => out == false
{
  if p.active && p.mode == Safe {
    return true;
  }
  return false;
}

op clamp_metric(m: Metric) -> i32
  budget mem <= 32B, steps <= 16
  rule when true => out >= 0
{
  if !m.ok || m.value < 0 {
    return 0;
  }
  return m.value;
}
"#;

const DOMAIN_APP_CA: &str = r#"unit app v1
uses zbase

op is_safe(mode: Mode, flag: bool) -> bool
  budget mem <= 32B, steps <= 16
  rule when flag == false => out == false
{
  return flag && mode == Safe;
}

op bump(x: i32) -> i32
  budget mem <= 32B, steps <= 16
  rule when x < 10 => out == x + 1
{
  if x < 10 {
    return x + 1;
  }
  return x;
}
"#;

const EXTERN_CA: &str = r#"unit extdemo v1

op extern "c" ext_norm as "ext_summary_norm"(x: i32) -> i32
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

int32_t ext_summary_norm(int32_t x) {
  return x >= 0 ? x : 0;
}
"#;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn-proof-summary-{label}-{}-{seq}",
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

fn run_cairnc(
    cwd: &Path,
    args: &[&str],
    path_override: Option<&str>,
    fake_log: Option<&Path>,
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd).args(args);
    if let Some(p) = path_override {
        cmd.env("PATH", p);
    }
    if let Some(log) = fake_log {
        cmd.env("CAIRN_FAKE_TOOL_LOG", log);
    }
    cmd.output().expect("spawn cairnc")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn assert_no_nulls(val: &Json, raw: &str) {
    match val {
        Json::Null => panic!("unexpected null field in JSON: {raw}"),
        Json::Array(items) => {
            for item in items {
                assert_no_nulls(item, raw);
            }
        }
        Json::Object(entries) => {
            for (_, v) in entries {
                assert_no_nulls(v, raw);
            }
        }
        Json::Bool(_) | Json::Number(_) | Json::String(_) => {}
    }
}

fn parse_summary_json_line(out: &Output) -> Json {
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
        "expected exactly one JSON line on stdout, got {} lines:\n{raw:?}",
        lines.len()
    );
    assert!(!lines[0].is_empty(), "expected non-empty JSON line");
    let parsed = parse_json(lines[0]).expect("stdout must be valid JSON");
    assert_no_nulls(&parsed, &raw);
    assert_eq!(
        parsed.get("schema").and_then(Json::as_str),
        Some(PROOF_SUMMARY_SCHEMA)
    );
    parsed
}

fn json_str_vec(val: &Json, key: &str) -> Vec<String> {
    val.get(key)
        .and_then(Json::as_array)
        .unwrap_or_else(|| panic!("missing array field `{key}` in {}", val.to_json()))
        .iter()
        .map(|item| item.as_str().expect("expected string item").to_owned())
        .collect()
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

fn install_failing_toolchain_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for name in ["clang", "zig", "cc", "gcc", "ar"] {
        let shim = bin_dir.join(name);
        fs::write(
            &shim,
            format!("#!/bin/sh\necho {name}-invoked >> \"$CAIRN_FAKE_TOOL_LOG\"\nexit 97\n"),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

fn build_multi_unit_fixture(label: &str, emit_rust: bool) -> (TempDir, PathBuf) {
    let tmp = TempDir::new(label);
    fs::write(tmp.path().join("zbase.ca"), DOMAIN_BASE_CA).unwrap();
    fs::write(tmp.path().join("app.ca"), DOMAIN_APP_CA).unwrap();
    let mut args = vec!["build", "zbase.ca", "app.ca", "--out", "out", "--json"];
    if emit_rust {
        args.push("--emit-rust");
    }
    let out = run_cairnc(tmp.path(), &args, None, None);
    assert_eq!(
        out.status.code(),
        Some(0),
        "build failed: stdout={} stderr={}",
        stdout_str(&out),
        stderr_str(&out)
    );
    let out_dir = tmp.path().join("out");
    (tmp, out_dir)
}

#[test]
fn valid_proof_summary_reports_domains_digests_and_omits_nulls() {
    // With --emit-rust: rust_sha256 is present and matches cairn_verified.rs.
    let (tmp_rust, out_rust) = build_multi_unit_fixture("valid_rust", true);
    let proof_rust = out_rust.join("cairn.proof.json");
    let proof_rust_json = parse_json(&fs::read_to_string(&proof_rust).unwrap()).unwrap();
    let expected_ir = proof_rust_json
        .get("canonical_ir_sha256")
        .and_then(Json::as_str)
        .unwrap();
    let expected_header = proof_rust_json
        .get("header_sha256")
        .and_then(Json::as_str)
        .unwrap();
    let expected_cases = proof_rust_json
        .get("verified_cases")
        .and_then(Json::as_u64)
        .unwrap();
    let expected_rust_sha = sha256_hex(&fs::read(out_rust.join("cairn_verified.rs")).unwrap());

    let api_summary: ProofSummary = summarize_proof(
        &proof_rust,
        &out_rust,
        tmp_rust.path(),
        ExternPolicy::RequireReal,
    );
    assert_eq!(api_summary.outcome, ProofSummaryOutcome::Verified {});
    assert_eq!(api_summary.schema, PROOF_SUMMARY_SCHEMA);
    assert_eq!(
        api_summary.units,
        vec!["app".to_owned(), "zbase".to_owned()]
    );
    assert_eq!(api_summary.ops_count, 4);
    assert_eq!(api_summary.exhaustive_ops, 2);
    assert_eq!(api_summary.representative_ops, 2);
    assert_eq!(api_summary.verified_cases, Some(expected_cases));
    assert_eq!(api_summary.extern_policy.as_deref(), Some("require_real"));
    assert_eq!(api_summary.ir_sha256.as_deref(), Some(expected_ir));
    assert_eq!(api_summary.header_sha256.as_deref(), Some(expected_header));
    assert_eq!(
        api_summary.rust_sha256.as_deref(),
        Some(expected_rust_sha.as_str())
    );
    assert!(!api_summary.to_json().contains('\n'));
    assert_no_nulls(
        &parse_json(&api_summary.to_json()).unwrap(),
        &api_summary.to_json(),
    );

    // CLI with explicit --out and with omitted --out both emit identical JSON.
    let cli_explicit = run_cairnc(
        tmp_rust.path(),
        &[
            "proof",
            "summary",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--source-root",
            ".",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(cli_explicit.status.code(), Some(0));
    let je = parse_summary_json_line(&cli_explicit);
    assert_eq!(je.get("verified_ok"), Some(&Json::Bool(true)));
    assert_eq!(json_str_vec(&je, "units"), vec!["app", "zbase"]);
    assert_eq!(je.get("ops_count").and_then(Json::as_u64), Some(4));
    assert_eq!(je.get("exhaustive_ops").and_then(Json::as_u64), Some(2));
    assert_eq!(je.get("representative_ops").and_then(Json::as_u64), Some(2));
    assert_eq!(
        je.get("exhaustive_ops").and_then(Json::as_u64).unwrap()
            + je.get("representative_ops").and_then(Json::as_u64).unwrap(),
        je.get("ops_count").and_then(Json::as_u64).unwrap()
    );
    assert_eq!(
        je.get("verified_cases").and_then(Json::as_u64),
        Some(expected_cases)
    );
    assert_eq!(
        je.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(
        je.get("ir_sha256").and_then(Json::as_str),
        Some(expected_ir)
    );
    assert_eq!(
        je.get("header_sha256").and_then(Json::as_str),
        Some(expected_header)
    );
    assert_eq!(
        je.get("rust_sha256").and_then(Json::as_str),
        Some(expected_rust_sha.as_str())
    );
    assert!(je.get("extern_stubbed").is_none());
    assert!(je.get("error_kind").is_none());
    assert!(je.get("error_field").is_none());
    assert!(je.get("error_message").is_none());

    let cli_inferred = run_cairnc(
        tmp_rust.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(cli_inferred.status.code(), Some(0));
    assert_eq!(stdout_str(&cli_inferred), stdout_str(&cli_explicit));

    // Human mode exits 0 with empty stderr and readable summary line.
    let cli_human = run_cairnc(
        tmp_rust.path(),
        &["proof", "summary", "out/cairn.proof.json"],
        None,
        None,
    );
    assert_eq!(cli_human.status.code(), Some(0));
    assert!(stderr_str(&cli_human).is_empty());
    let human_line = stdout_str(&cli_human);
    assert!(human_line.contains("VERIFIED"), "got: {human_line}");
    assert!(
        human_line.contains(PROOF_SUMMARY_SCHEMA),
        "got: {human_line}"
    );

    // Without --emit-rust: rust_sha256 is omitted (not null).
    let (tmp_no_rust, _out_no_rust) = build_multi_unit_fixture("valid_no_rust", false);
    let cli_no_rust = run_cairnc(
        tmp_no_rust.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(cli_no_rust.status.code(), Some(0));
    let jn = parse_summary_json_line(&cli_no_rust);
    assert_eq!(jn.get("verified_ok"), Some(&Json::Bool(true)));
    assert!(jn.get("header_sha256").and_then(Json::as_str).is_some());
    assert!(jn.get("rust_sha256").is_none());
    assert!(jn.get("error_kind").is_none());
}

#[test]
fn proof_and_proof_manifest_filenames_produce_identical_summaries() {
    let (tmp, out_dir) = build_multi_unit_fixture("manifest_parity", true);
    let manifest_path = out_dir.join("cairn.proof-manifest.json");
    fs::copy(out_dir.join("cairn.proof.json"), &manifest_path).unwrap();

    let proof_out = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    let manifest_out = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "summary",
            "out/cairn.proof-manifest.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(proof_out.status.code(), Some(0));
    assert_eq!(manifest_out.status.code(), Some(0));
    assert_eq!(stdout_str(&proof_out), stdout_str(&manifest_out));
    parse_summary_json_line(&manifest_out);
}

#[test]
fn tampered_malformed_and_missing_proofs_exit_5_with_structured_json() {
    let (tmp, out_dir) = build_multi_unit_fixture("tampered", true);
    let proof_path = out_dir.join("cairn.proof.json");
    let orig_proof = fs::read_to_string(&proof_path).unwrap();
    let orig_archive = fs::read(out_dir.join("libcairn.a")).unwrap();
    let orig_rust = fs::read(out_dir.join("cairn_verified.rs")).unwrap();

    // 1. Tampered libcairn.a => exit 5, digest_mismatch on native_archive_sha256.
    let mut bad_archive = orig_archive.clone();
    bad_archive[0] ^= 0xff;
    fs::write(out_dir.join("libcairn.a"), &bad_archive).unwrap();

    let out_arc_json = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(out_arc_json.status.code(), Some(5));
    let ja = parse_summary_json_line(&out_arc_json);
    assert_eq!(ja.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        ja.get("error_kind").and_then(Json::as_str),
        Some("digest_mismatch")
    );
    assert_eq!(
        ja.get("error_field").and_then(Json::as_str),
        Some("native_archive_sha256")
    );
    assert!(
        !ja.get("error_message")
            .and_then(Json::as_str)
            .unwrap()
            .is_empty()
    );
    assert_eq!(json_str_vec(&ja, "units"), vec!["app", "zbase"]);
    assert_eq!(ja.get("ops_count").and_then(Json::as_u64), Some(4));
    assert!(ja.get("ir_sha256").and_then(Json::as_str).is_some());

    let out_arc_human = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json"],
        None,
        None,
    );
    assert_eq!(out_arc_human.status.code(), Some(5));
    assert!(stdout_str(&out_arc_human).is_empty());
    assert!(stderr_str(&out_arc_human).contains("FAILED"));
    fs::write(out_dir.join("libcairn.a"), &orig_archive).unwrap();

    // 2. Tampered cairn_verified.rs => exit 5, digest_mismatch on rust_sha256.
    let mut bad_rust = orig_rust.clone();
    bad_rust.extend_from_slice(b"\n// tampered\n");
    fs::write(out_dir.join("cairn_verified.rs"), &bad_rust).unwrap();

    let out_rust = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(out_rust.status.code(), Some(5));
    let jr = parse_summary_json_line(&out_rust);
    assert_eq!(jr.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jr.get("error_kind").and_then(Json::as_str),
        Some("digest_mismatch")
    );
    assert_eq!(
        jr.get("error_field").and_then(Json::as_str),
        Some("rust_sha256")
    );
    fs::write(out_dir.join("cairn_verified.rs"), &orig_rust).unwrap();

    // 3. Tampered canonical_ir_sha256 => exit 5, digest_mismatch on canonical_ir_sha256.
    let forged_ir = "0".repeat(64);
    fs::write(
        &proof_path,
        with_json_field(&orig_proof, "canonical_ir_sha256", Json::String(forged_ir)),
    )
    .unwrap();
    let out_ir = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(out_ir.status.code(), Some(5));
    let ji = parse_summary_json_line(&out_ir);
    assert_eq!(ji.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        ji.get("error_kind").and_then(Json::as_str),
        Some("digest_mismatch")
    );
    assert_eq!(
        ji.get("error_field").and_then(Json::as_str),
        Some("canonical_ir_sha256")
    );

    // 4. Malformed proof JSON => exit 5, error_kind: malformed, zero nulls.
    let bad_proof = tmp.path().join("bad.proof.json");
    fs::write(&bad_proof, "{not-valid-json").unwrap();
    let out_mal = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "summary",
            "bad.proof.json",
            "--out",
            "out",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(out_mal.status.code(), Some(5));
    let jm = parse_summary_json_line(&out_mal);
    assert_eq!(jm.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jm.get("error_kind").and_then(Json::as_str),
        Some("malformed")
    );
    assert_eq!(jm.get("units").and_then(Json::as_array).unwrap().len(), 0);
    assert_eq!(jm.get("ops_count").and_then(Json::as_u64), Some(0));
    assert!(jm.get("ir_sha256").is_none());
    assert!(jm.get("error_field").is_none());

    // 5. Missing proof file => exit 5, error_kind: missing_artifact, zero nulls.
    let out_miss = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "summary",
            "does_not_exist.proof.json",
            "--out",
            "out",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(out_miss.status.code(), Some(5));
    let jmiss = parse_summary_json_line(&out_miss);
    assert_eq!(jmiss.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jmiss.get("error_kind").and_then(Json::as_str),
        Some("missing_artifact")
    );
    assert!(jmiss.get("ir_sha256").is_none());
}

#[test]
fn require_real_externs_rejects_stubbed_proof_and_accepts_real_extern() {
    let tmp = TempDir::new("extern_policy");
    fs::write(tmp.path().join("extdemo.ca"), EXTERN_CA).unwrap();
    fs::write(tmp.path().join("ext_impl.c"), EXTERN_IMPL_C).unwrap();

    // Stubbed build.
    let stub_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "extdemo.ca",
            "--out",
            "out_stub",
            "--allow-extern-stubs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        stub_build.status.code(),
        Some(0),
        "stderr={}",
        stderr_str(&stub_build)
    );

    // Default policy allows stubbed proof and reports ops_count = 1 (extern "c" decl excluded).
    let stub_ok = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out_stub/cairn.proof.json", "--json"],
        None,
        None,
    );
    assert_eq!(stub_ok.status.code(), Some(0));
    let js_ok = parse_summary_json_line(&stub_ok);
    assert_eq!(js_ok.get("verified_ok"), Some(&Json::Bool(true)));
    assert_eq!(
        js_ok.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert_eq!(
        json_str_vec(&js_ok, "extern_stubbed"),
        vec!["ext_summary_norm"]
    );
    assert_eq!(js_ok.get("ops_count").and_then(Json::as_u64), Some(1));
    assert_eq!(js_ok.get("exhaustive_ops").and_then(Json::as_u64), Some(0));
    assert_eq!(
        js_ok.get("representative_ops").and_then(Json::as_u64),
        Some(1)
    );

    // --require-real-externs rejects stubbed proof with exit 5 and structured JSON.
    let stub_refused = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "summary",
            "out_stub/cairn.proof.json",
            "--require-real-externs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(stub_refused.status.code(), Some(5));
    let js_ref = parse_summary_json_line(&stub_refused);
    assert_eq!(js_ref.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        js_ref.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert_eq!(
        json_str_vec(&js_ref, "extern_stubbed"),
        vec!["ext_summary_norm"]
    );
    assert_eq!(
        js_ref.get("error_kind").and_then(Json::as_str),
        Some("extern_policy")
    );
    assert_eq!(
        js_ref.get("error_field").and_then(Json::as_str),
        Some("extern_policy")
    );
    assert!(
        !js_ref
            .get("error_message")
            .and_then(Json::as_str)
            .unwrap()
            .is_empty()
    );

    // Real C extern build passes --require-real-externs.
    let real_build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "extdemo.ca",
            "--out",
            "out_real",
            "--extern",
            "ext_impl.c",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        real_build.status.code(),
        Some(0),
        "stderr={}",
        stderr_str(&real_build)
    );
    let real_ok = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "summary",
            "out_real/cairn.proof.json",
            "--require-real-externs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(real_ok.status.code(), Some(0));
    let jr_ok = parse_summary_json_line(&real_ok);
    assert_eq!(jr_ok.get("verified_ok"), Some(&Json::Bool(true)));
    assert_eq!(
        jr_ok.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert!(jr_ok.get("extern_stubbed").is_none());
}

#[test]
fn proof_summary_spawns_zero_compiler_or_archiver_processes() {
    let (tmp, out_dir) = build_multi_unit_fixture("no_spawn", false);
    let fake_bin = tmp.path().join("fakebin");
    let fake_log = tmp.path().join("tools.log");
    install_failing_toolchain_shims(&fake_bin);
    let path_env = format!(
        "{}:{}",
        fake_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );

    let ok = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        Some(&path_env),
        Some(&fake_log),
    );
    assert_eq!(ok.status.code(), Some(0));
    parse_summary_json_line(&ok);

    let archive = out_dir.join("libcairn.a");
    let mut bytes = fs::read(&archive).unwrap();
    bytes[0] ^= 0xaa;
    fs::write(&archive, bytes).unwrap();
    let bad = run_cairnc(
        tmp.path(),
        &["proof", "summary", "out/cairn.proof.json", "--json"],
        Some(&path_env),
        Some(&fake_log),
    );
    assert_eq!(bad.status.code(), Some(5));
    parse_summary_json_line(&bad);

    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "proof summary must never spawn compiler or archiver processes"
    );
}

#[test]
fn proof_summary_help_and_usage_errors() {
    let tmp = TempDir::new("usage");

    let help = run_cairnc(tmp.path(), &["--help"], None, None);
    assert_eq!(help.status.code(), Some(0));
    assert!(stdout_str(&help).contains("proof summary"));

    let missing_human = run_cairnc(tmp.path(), &["proof", "summary"], None, None);
    assert_eq!(missing_human.status.code(), Some(2));
    assert!(stdout_str(&missing_human).is_empty());
    assert!(stderr_str(&missing_human).contains("missing proof file path"));

    let missing_json = run_cairnc(tmp.path(), &["proof", "summary", "--json"], None, None);
    assert_eq!(missing_json.status.code(), Some(2));
    assert!(stderr_str(&missing_json).is_empty());
    let j = parse_json(stdout_str(&missing_json).trim()).unwrap();
    assert_no_nulls(&j, &stdout_str(&missing_json));
    assert_eq!(j.get("schema").and_then(Json::as_str), Some("cairn.cli.v1"));
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(
        j.get("command").and_then(Json::as_str),
        Some("proof summary")
    );
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("usage"));
}

#[test]
fn proof_diff_ignores_source_order_and_reports_signed_drift() {
    let (tmp, out_dir) = build_multi_unit_fixture("diff", false);
    let text = fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap();
    let proof = parse_json(&text).unwrap();
    let mut sources = proof.get("sources").unwrap().as_array().unwrap().to_vec();
    sources.reverse();
    let reordered = with_json_field(&text, "sources", Json::Array(sources));

    let diff = |new_text: String| {
        fs::write(tmp.path().join("new.json"), new_text).unwrap();
        let out = run_cairnc(
            tmp.path(),
            &[
                "proof",
                "diff",
                "out/cairn.proof.json",
                "new.json",
                "--json",
            ],
            None,
            None,
        );
        assert!(out.stderr.is_empty(), "stderr={}", stderr_str(&out));
        let j = parse_json(stdout_str(&out).trim()).unwrap();
        assert_no_nulls(&j, &stdout_str(&out));
        assert_eq!(j.get("schema").and_then(Json::as_str), Some("cairn.cli.v1"));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("proof diff"));
        (out.status.code(), j)
    };

    // Identical ignoring source order => exit 0 (JSON + human mode).
    let (code, same) = diff(reordered.clone());
    assert_eq!(code, Some(0));
    assert_eq!(same.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(same.get("identical"), Some(&Json::Bool(true)));
    assert_eq!(same.get("cases_delta"), Some(&Json::Number(0)));
    let same_human = run_cairnc(
        tmp.path(),
        &["proof", "diff", "out/cairn.proof.json", "new.json"],
        None,
        None,
    );
    assert_eq!(same_human.status.code(), Some(0));
    assert!(stderr_str(&same_human).is_empty());
    assert!(stdout_str(&same_human).contains("identical"));

    // Signed verified_cases delta => exit 5.
    let cases = proof.get("verified_cases").unwrap().as_u64().unwrap() as i64;
    let (code, changed) = diff(with_json_field(
        &reordered,
        "verified_cases",
        Json::Number(cases - 1),
    ));
    assert_eq!(code, Some(5));
    assert_eq!(changed.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(changed.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(changed.get("cases_delta"), Some(&Json::Number(-1)));
    for field in [
        "ir_changed",
        "backend_changed",
        "sources_changed",
        "artifacts_changed",
        "externs_changed",
        "protocols_changed",
    ] {
        assert_eq!(changed.get(field), Some(&Json::Bool(false)));
    }
    let drift_human = run_cairnc(
        tmp.path(),
        &["proof", "diff", "out/cairn.proof.json", "new.json"],
        None,
        None,
    );
    assert_eq!(drift_human.status.code(), Some(5));
    assert!(stdout_str(&drift_human).is_empty());
    assert!(stderr_str(&drift_human).contains("cases_delta=-1"));

    // Artifact digest drift alone (same IR/backend/cases/sources) must report drift.
    let (code, art_drift) = diff(with_json_field(
        &reordered,
        "native_archive_sha256",
        Json::String("e".repeat(64)),
    ));
    assert_eq!(code, Some(5));
    assert_eq!(art_drift.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(art_drift.get("artifacts_changed"), Some(&Json::Bool(true)));
    for field in [
        "ir_changed",
        "backend_changed",
        "sources_changed",
        "externs_changed",
        "protocols_changed",
    ] {
        assert_eq!(art_drift.get(field), Some(&Json::Bool(false)));
    }

    // Extern policy drift alone must never report identical=true.
    let (code, ext_drift) = diff(with_json_field(
        &reordered,
        "extern_policy",
        Json::String("allow_stubs".into()),
    ));
    assert_eq!(code, Some(5));
    assert_eq!(ext_drift.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(ext_drift.get("externs_changed"), Some(&Json::Bool(true)));
    for field in [
        "ir_changed",
        "backend_changed",
        "sources_changed",
        "artifacts_changed",
        "protocols_changed",
    ] {
        assert_eq!(ext_drift.get(field), Some(&Json::Bool(false)));
    }

    // Contract digest drift alone must report sources_changed=true (not identical).
    let contract_entry = |path: &str, ch: &str| {
        Json::Object(vec![
            ("path".into(), Json::String(path.into())),
            ("sha256".into(), Json::String(ch.repeat(64))),
        ])
    };
    let c_old = with_json_field(
        &reordered,
        "contracts",
        Json::Array(vec![
            contract_entry("a.contract.ca", "a"),
            contract_entry("b.contract.ca", "b"),
        ]),
    );
    let c_drifted = with_json_field(
        &reordered,
        "contracts",
        Json::Array(vec![
            contract_entry("a.contract.ca", "a"),
            contract_entry("b.contract.ca", "c"),
        ]),
    );
    fs::write(tmp.path().join("c_old.json"), &c_old).unwrap();
    fs::write(tmp.path().join("c_drift.json"), &c_drifted).unwrap();
    let diff_contracts = run_cairnc(
        tmp.path(),
        &["proof", "diff", "c_old.json", "c_drift.json", "--json"],
        None,
        None,
    );
    assert_eq!(diff_contracts.status.code(), Some(5));
    let j_diff_c = parse_json(stdout_str(&diff_contracts).trim()).unwrap();
    assert_eq!(j_diff_c.get("identical"), Some(&Json::Bool(false)));
    assert_eq!(j_diff_c.get("sources_changed"), Some(&Json::Bool(true)));
    for field in [
        "ir_changed",
        "backend_changed",
        "artifacts_changed",
        "externs_changed",
        "protocols_changed",
    ] {
        assert_eq!(j_diff_c.get(field), Some(&Json::Bool(false)));
    }

    // IR + backend drift => exit 5 with accurate flags.
    let mut drifted = with_json_field(
        &reordered,
        "canonical_ir_sha256",
        Json::String("f".repeat(64)),
    );
    let alt_backend = if proof.get("backend").and_then(Json::as_str) == Some("c99-fallback") {
        "clang-llvm"
    } else {
        "c99-fallback"
    };
    drifted = with_json_field(&drifted, "backend", Json::String(alt_backend.into()));
    let (code, both) = diff(drifted);
    assert_eq!(code, Some(5));
    assert_eq!(both.get("ir_changed"), Some(&Json::Bool(true)));
    assert_eq!(both.get("backend_changed"), Some(&Json::Bool(true)));
    assert_eq!(both.get("sources_changed"), Some(&Json::Bool(false)));

    // Missing or malformed proof => exit 3 (kind=input), distinct from drift (5).
    let missing = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "diff",
            "out/cairn.proof.json",
            "missing.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(missing.status.code(), Some(3));
    let jm = parse_json(stdout_str(&missing).trim()).unwrap();
    assert_eq!(jm.get("kind").and_then(Json::as_str), Some("input"));

    fs::write(tmp.path().join("bad.json"), "{not-json").unwrap();
    let bad = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "diff",
            "out/cairn.proof.json",
            "bad.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(bad.status.code(), Some(3));
    let jb = parse_json(stdout_str(&bad).trim()).unwrap();
    assert_eq!(jb.get("kind").and_then(Json::as_str), Some("input"));
}

#[test]
fn in_tree_proof_summary_multi_dir_and_fail_closed() {
    let tmp = TempDir::new("in_tree_summary");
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
    fs::write(spec_dir.join("zbase.ca"), DOMAIN_BASE_CA).unwrap();
    fs::write(spec_dir.join("app.ca"), DOMAIN_APP_CA).unwrap();

    let built = run_cairnc(
        &spec_dir,
        &[
            "build",
            "zbase.ca",
            "app.ca",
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
    assert_eq!(
        built.status.code(),
        Some(0),
        "stdout={} stderr={}",
        stdout_str(&built),
        stderr_str(&built)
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
    let proof_json = parse_json(&fs::read_to_string(&proof_path).unwrap()).unwrap();
    fs::remove_dir_all(&build_out).unwrap();
    assert!(!build_out.exists());

    let ok = run_cairnc(
        root,
        &[
            "proof",
            "summary",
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
    assert_eq!(ok.status.code(), Some(0), "stderr={}", stderr_str(&ok));
    let j = parse_summary_json_line(&ok);
    assert_eq!(j.get("verified_ok"), Some(&Json::Bool(true)));
    assert_eq!(json_str_vec(&j, "units"), vec!["app", "zbase"]);
    assert_eq!(j.get("ops_count").and_then(Json::as_u64), Some(4));
    assert_eq!(j.get("exhaustive_ops").and_then(Json::as_u64), Some(2));
    assert_eq!(j.get("representative_ops").and_then(Json::as_u64), Some(2));
    for (summary_key, proof_key) in [
        ("ir_sha256", "canonical_ir_sha256"),
        ("header_sha256", "header_sha256"),
        ("rust_sha256", "rust_sha256"),
        ("go_sha256", "go_sha256"),
        ("ts_sha256", "ts_sha256"),
        ("py_sha256", "py_sha256"),
    ] {
        assert_eq!(
            j.get(summary_key).and_then(Json::as_str),
            proof_json.get(proof_key).and_then(Json::as_str),
            "mismatch on {summary_key}"
        );
    }

    let api = summarize_proof_with_targets(
        &proof_path,
        None,
        &spec_dir,
        ExternPolicy::RequireReal,
        Some(&TargetArtifactOverrides {
            rust: Some(rust_path.clone()),
            go: Some(go_path),
            ts: Some(ts_path),
            py: Some(py_path),
            header: Some(header_path),
            release_ll: Some(release_ll_path.clone()),
        }),
    );
    assert_eq!(api.outcome, ProofSummaryOutcome::Verified {});
    assert_eq!(api.ops_count, 4);
    assert_eq!(
        api.rust_sha256.as_deref(),
        proof_json.get("rust_sha256").and_then(Json::as_str)
    );

    // 1-byte edit to rust target => exit 5 digest_mismatch rust_sha256.
    let orig_rs = fs::read(&rust_path).unwrap();
    let mut bad_rs = orig_rs.clone();
    bad_rs[0] ^= 0x01;
    fs::write(&rust_path, &bad_rs).unwrap();
    let tampered_rs = run_cairnc(
        root,
        &[
            "proof",
            "summary",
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
    fs::write(&rust_path, &orig_rs).unwrap();
    assert_eq!(tampered_rs.status.code(), Some(5));
    let jrs = parse_summary_json_line(&tampered_rs);
    assert_eq!(jrs.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jrs.get("error_kind").and_then(Json::as_str),
        Some("digest_mismatch")
    );
    assert_eq!(
        jrs.get("error_field").and_then(Json::as_str),
        Some("rust_sha256")
    );

    // 1-byte edit to release.ll => exit 5 digest_mismatch release_llvm_ir_sha256.
    let orig_ll = fs::read(&release_ll_path).unwrap();
    let mut bad_ll = orig_ll.clone();
    bad_ll[0] ^= 0x01;
    fs::write(&release_ll_path, &bad_ll).unwrap();
    let tampered_ll = run_cairnc(
        root,
        &[
            "proof",
            "summary",
            "spec/foo.proof.json",
            "--source-root",
            "spec",
            "--release-ll",
            "ll/foo.release.ll",
            "--json",
        ],
        None,
        None,
    );
    fs::write(&release_ll_path, &orig_ll).unwrap();
    assert_eq!(tampered_ll.status.code(), Some(5));
    let jll = parse_summary_json_line(&tampered_ll);
    assert_eq!(jll.get("verified_ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jll.get("error_kind").and_then(Json::as_str),
        Some("digest_mismatch")
    );
    assert_eq!(
        jll.get("error_field").and_then(Json::as_str),
        Some("release_llvm_ir_sha256")
    );

    // Exit 2 usage checks on proof summary.
    let mix = run_cairnc(
        root,
        &[
            "proof",
            "summary",
            "spec/foo.proof.json",
            "--out",
            "build_out",
            "--rust",
            "crates/foo_verified.rs",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(mix.status.code(), Some(2));
    assert!(stderr_str(&mix).is_empty());
    let jmix = parse_json(stdout_str(&mix).trim()).unwrap();
    assert_eq!(
        jmix.get("command").and_then(Json::as_str),
        Some("proof summary")
    );
    assert_eq!(jmix.get("kind").and_then(Json::as_str), Some("usage"));

    let dup = run_cairnc(
        root,
        &[
            "proof",
            "summary",
            "spec/foo.proof.json",
            "--ts",
            "web/generated/foo.ts",
            "--ts",
            "web/generated/foo.ts",
        ],
        None,
        None,
    );
    assert_eq!(dup.status.code(), Some(2));

    // Self-bootstrap committed artifacts summary in in-tree mode.
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let self_sum = run_cairnc(
        repo,
        &[
            "proof",
            "summary",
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
    assert_eq!(
        self_sum.status.code(),
        Some(0),
        "stderr={}",
        stderr_str(&self_sum)
    );
    let jself = parse_summary_json_line(&self_sum);
    assert_eq!(jself.get("verified_ok"), Some(&Json::Bool(true)));
    assert_eq!(json_str_vec(&jself, "units"), vec!["cairn.kernel"]);
    assert_eq!(jself.get("ops_count").and_then(Json::as_u64), Some(3));
}

#[test]
fn proof_summary_manifest_contract_and_mutually_exclusive_flags() {
    let tmp = TempDir::new("summary_manifest");
    let root = tmp.path();
    let spec_dir = root.join("spec");
    let out_tmp = root.join("tmp_out");
    fs::create_dir_all(&spec_dir).unwrap();
    fs::write(
        spec_dir.join("ok.ca"),
        "unit msum v1\nop id(x: bool) -> bool budget auto rule when true => out == x { return x; }\n",
    )
    .unwrap();
    let b = run_cairnc(
        &spec_dir,
        &[
            "build",
            "ok.ca",
            "--out",
            out_tmp.to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(b.status.code(), Some(0), "stderr={}", stderr_str(&b));
    fs::copy(
        out_tmp.join("cairn.proof.json"),
        spec_dir.join("ok.proof.json"),
    )
    .unwrap();
    fs::copy(
        out_tmp.join("cairn_verified.rs"),
        root.join("ok_verified.rs"),
    )
    .unwrap();
    fs::remove_dir_all(&out_tmp).unwrap();

    fs::write(
        root.join("cairn.manifest.json"),
        r#"{"schema":"cairn.manifest.v1","entries":[{"name":"ok","proof":"spec/ok.proof.json","source_root":"spec","rust":"ok_verified.rs","strict_targets":true}]}"#,
    )
    .unwrap();

    let sum_json = run_cairnc(
        root,
        &[
            "proof",
            "summary",
            "--manifest",
            "cairn.manifest.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(
        sum_json.status.code(),
        Some(0),
        "stderr={}",
        stderr_str(&sum_json)
    );
    let j = parse_json(stdout_str(&sum_json).trim()).unwrap();
    assert_eq!(
        j.get("schema").and_then(Json::as_str),
        Some("cairn.manifest.v1")
    );
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j.get("total").and_then(Json::as_u64), Some(1));
    assert_eq!(j.get("verified").and_then(Json::as_u64), Some(1));
    assert_eq!(j.get("verified_cases").and_then(Json::as_u64), Some(2));

    let sum_human = run_cairnc(
        root,
        &["proof", "summary", "--manifest", "cairn.manifest.json"],
        None,
        None,
    );
    assert_eq!(sum_human.status.code(), Some(0));
    let h = stdout_str(&sum_human);
    assert!(
        h.contains("cairnc proof summary: VALID") && h.contains("[OK] ok"),
        "{h}"
    );

    // Mutually exclusive flag combinations must fail with exit 2.
    for bad_args in [
        &[
            "proof",
            "summary",
            "--manifest",
            "cairn.manifest.json",
            "--out",
            "out",
        ][..],
        &[
            "proof",
            "verify",
            "--manifest",
            "cairn.manifest.json",
            "--rust",
            "ok_verified.rs",
        ][..],
        &[
            "proof",
            "verify",
            "spec/ok.proof.json",
            "--manifest",
            "cairn.manifest.json",
        ][..],
    ] {
        let res = run_cairnc(root, bad_args, None, None);
        assert_eq!(
            res.status.code(),
            Some(2),
            "args={bad_args:?} stderr={}",
            stderr_str(&res)
        );
    }
}

#[test]
fn proof_summary_manifest_reports_protocol_induction_counts() {
    let tmp = TempDir::new("summary_manifest_proto");
    let root = tmp.path();
    let spec = root.join("spec");
    fs::create_dir_all(&spec).unwrap();
    fs::write(
        spec.join("proto.ca"),
        r#"unit sum_proto v1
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
protocol SumProto {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant safe: state.n >= 0 && state.n <= 2
}
"#,
    )
    .unwrap();
    let build = run_cairnc(
        &spec,
        &[
            "build",
            "proto.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(build.status.code(), Some(0), "{}", stdout_str(&build));
    fs::copy(
        spec.join("out/cairn.proof.json"),
        spec.join("proto.proof.json"),
    )
    .unwrap();
    fs::create_dir_all(root.join("rust")).unwrap();
    fs::copy(
        spec.join("out/cairn_verified.rs"),
        root.join("rust/proto_verified.rs"),
    )
    .unwrap();
    fs::write(
        root.join("cairn.manifest.json"),
        r#"{"schema":"cairn.manifest.v1","entries":[{"name":"proto_entry","proof":"spec/proto.proof.json","source_root":"spec","rust":"rust/proto_verified.rs"}]}"#,
    )
    .unwrap();
    let json_out = run_cairnc(
        root,
        &[
            "proof",
            "summary",
            "--manifest",
            "cairn.manifest.json",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(json_out.status.code(), Some(0), "{}", stdout_str(&json_out));
    let rep = parse_json(stdout_str(&json_out).trim()).unwrap();
    assert_eq!(rep.get("protocols_total").and_then(Json::as_u64), Some(1));
    assert_eq!(
        rep.get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );
    let rows = rep.get("results").and_then(Json::as_array).unwrap();
    assert_eq!(
        rows[0].get("name").and_then(Json::as_str),
        Some("proto_entry")
    );
    assert_eq!(
        rows[0].get("protocols_total").and_then(Json::as_u64),
        Some(1)
    );
    assert_eq!(
        rows[0].get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );
    let human_out = run_cairnc(
        root,
        &["proof", "summary", "--manifest", "cairn.manifest.json"],
        None,
        None,
    );
    assert_eq!(
        human_out.status.code(),
        Some(0),
        "{}",
        stderr_str(&human_out)
    );
    let human = stdout_str(&human_out);
    assert!(
        human.contains("protocols=1 (inductive=1/1)") && human.contains("proto_entry"),
        "expected protocol counts in human summary: {human}"
    );
}

#[test]
fn build_manifest_json_and_human_contract_and_usage_errors() {
    let tmp = TempDir::new("build_manifest_contract");
    let root = tmp.path();
    let spec = root.join("spec");
    fs::create_dir_all(&spec).unwrap();
    fs::write(
        spec.join("proto.ca"),
        r#"unit bmc_proto v1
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
protocol BmcProto {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant safe: state.n >= 0 && state.n <= 2
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("cairn.manifest.json"),
        r#"{"schema":"cairn.manifest.v1","entries":[{"name":"proto_entry","proof":"spec/proto.proof.json","source_root":"spec","sources":["proto.ca"],"rust":"rust/proto_verified.rs"}]}"#,
    )
    .unwrap();

    let json_ok = run_cairnc(
        root,
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "--fast",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(json_ok.status.code(), Some(0), "{}", stderr_str(&json_ok));
    assert!(stderr_str(&json_ok).is_empty());
    let out = stdout_str(&json_ok);
    assert_eq!(out.lines().count(), 1, "expected 1 JSON line: {out}");
    let rep = parse_json(out.trim()).unwrap();
    assert_no_nulls(&rep, &out);
    assert_eq!(
        rep.get("schema").and_then(Json::as_str),
        Some("cairn.manifest.v1")
    );
    assert_eq!(rep.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(rep.get("built").and_then(Json::as_u64), Some(1));
    assert_eq!(rep.get("failed").and_then(Json::as_u64), Some(0));
    assert_eq!(rep.get("protocols_total").and_then(Json::as_u64), Some(1));
    assert_eq!(
        rep.get("protocols_inductive").and_then(Json::as_u64),
        Some(1)
    );

    let human_ok = run_cairnc(
        root,
        &["build", "--manifest", "cairn.manifest.json", "--fast"],
        None,
        None,
    );
    assert_eq!(human_ok.status.code(), Some(0));
    assert!(stderr_str(&human_ok).is_empty());
    let h = stdout_str(&human_ok);
    assert!(
        h.contains("BUILT")
            && h.contains("protocols=1 (inductive=1/1)")
            && h.contains("proto_entry"),
        "unexpected human build output: {h}"
    );

    // Human failure prints FAILED (no files written) to stderr.
    fs::write(
        spec.join("bad.ca"),
        "unit bad v1\nop f(x: i32) -> i32\n  budget auto\n  rule when x > 0 => out == 0\n{ return x; }\n",
    )
    .unwrap();
    fs::write(
        root.join("bad.manifest.json"),
        r#"{"schema":"cairn.manifest.v1","entries":[{"name":"bad_entry","proof":"spec/bad.proof.json","source_root":"spec","sources":["bad.ca"],"rust":"rust/bad.rs"}]}"#,
    )
    .unwrap();
    let human_fail = run_cairnc(
        root,
        &["build", "--manifest", "bad.manifest.json", "--fast"],
        None,
        None,
    );
    assert_eq!(human_fail.status.code(), Some(4));
    assert!(stdout_str(&human_fail).is_empty());
    assert!(stderr_str(&human_fail).contains("FAILED (no files written)"));

    // Usage errors return exit 2.
    for bad_args in [
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "spec/proto.ca",
        ][..],
        &["build", "--manifest", "cairn.manifest.json", "--out", "out"][..],
        &["build", "--manifest", "cairn.manifest.json", "--emit-rust"][..],
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "--go-package",
            "pkg",
        ][..],
        &[
            "build",
            "--manifest",
            "cairn.manifest.json",
            "--entry",
            "unknown_entry",
        ][..],
        &["build", "spec/proto.ca", "--entry", "proto_entry"][..],
    ] {
        let res = run_cairnc(root, bad_args, None, None);
        assert_eq!(
            res.status.code(),
            Some(2),
            "args={bad_args:?} stdout={} stderr={}",
            stdout_str(&res),
            stderr_str(&res)
        );
    }
}
