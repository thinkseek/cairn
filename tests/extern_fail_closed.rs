//! Fail-closed `extern "c"` verification tests (Objective 11).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, verify_proof};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, ExternPolicy, ExternRefusal, artifact_digests, evaluate_extern_coverage,
    load_units_from_paths, verify_and_build, verify_and_build_with_policy,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const EXTERN_SPEC_CA: &str = r#"unit extguard v1

op extern "c" sanitize as "ext_sanitize"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op extern "c" audit(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op check_val(x: i32) -> i32
  budget mem <= 192B, steps <= 64
  rule when true => out >= 0
{
  let s: i32 = sanitize(x);
  return audit(s);
}
"#;

const EXTERN_SPEC_IMPL_C: &str = r#"#include <stdint.h>

int32_t ext_sanitize(int32_t x) {
  return x < 0 ? 0 : x;
}

int32_t audit(int32_t x) {
  return x < 0 ? 0 : x;
}
"#;

const NATIVE_ONLY_CA: &str = r#"unit nativeonly v1

type Mode = Safe | Strict

op clamp(x: i32, m: Mode) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  if x < 0 {
    return 0;
  }
  if m == Strict && x == 0 {
    return 1;
  }
  return x;
}
"#;

const EXEC_ONLY_CA: &str = r#"unit execonly v1

op extern "exec" probe as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0

op run() -> i32
  budget mem <= 0B, steps <= 16
  trace require probe
  rule when true => out == 0
{
  return probe();
}
"#;

const MIXED_EXEC_AND_C_CA: &str = r#"unit mixedext v1

op extern "exec" probe as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0

op extern "c" seal as "mixed_ext_seal"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op run(x: i32) -> i32
  budget mem <= 128B, steps <= 32
  rule when true => out >= 0
{
  let rc: i32 = probe();
  if rc == 0 {
    return seal(x);
  }
  return 0;
}
"#;

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn-ext-fail-closed-{label}-{}-{seq}",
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn stdout_lossy(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_lossy(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn proof_json(path: &Path) -> Json {
    let text = fs::read_to_string(path).expect("read cairn.proof.json");
    parse_json(&text).expect("parse cairn.proof.json")
}

fn proof_stubbed_symbols(json: &Json) -> Vec<String> {
    json.get("extern_stubbed")
        .and_then(Json::as_array)
        .expect("proof must contain array field `extern_stubbed`")
        .iter()
        .map(|v| {
            v.as_str()
                .expect("extern_stubbed item must be string")
                .to_string()
        })
        .collect()
}

fn install_failing_compiler_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for name in ["clang", "ar", "cc", "gcc"] {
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
) -> Output {
    let mut cmd = Command::new(cairnc_bin());
    cmd.current_dir(cwd).args(args);
    if let Some(bin) = fake_bin {
        let old_path = env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old_path}", bin.display()));
    }
    if let Some(log) = fake_log {
        cmd.env("CAIRN_FAKE_CLANG_LOG", log);
    }
    cmd.output().expect("spawn cairnc")
}

#[test]
fn driver_parameters_are_disjoint_from_accounting_and_result_names() {
    let dir = TempDir::new("driver_names");
    let src = r#"unit names v1
        type Tag = Only
        type Pair = { n: i32, ok: bool }
        op identity(g_extern_failed: Tag, g_trace_overflow: bool, g_mem: Pair,
                    g_steps: i64, total_cases: i32, out: i32) -> i32
          budget mem <= 0B, steps <= 16
          rule when g_trace_overflow && g_mem.ok => out == total_cases
        { return total_cases; }"#;
    fs::write(dir.path().join("names.ca"), src).unwrap();
    let build = run_cairnc(
        dir.path(),
        &["build", "names.ca", "--out", "output"],
        None,
        None,
    );
    assert!(build.status.success(), "{}", stderr_lossy(&build));
    let driver = fs::read_to_string(dir.path().join("output/verify_driver.c")).unwrap();
    for name in [
        "g_extern_failed",
        "g_trace_overflow",
        "g_mem",
        "g_steps",
        "total_cases",
        "out",
    ] {
        assert!(
            driver.contains(&format!("drv_arg_{name}")),
            "{name} must be namespaced"
        );
    }
    let proof = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "output/cairn.proof.json",
            "--out",
            "output",
        ],
        None,
        None,
    );
    assert!(proof.status.success(), "{}", stderr_lossy(&proof));

    fs::write(
        dir.path().join("names.ca"),
        src.replace("out == total_cases", "out != total_cases"),
    )
    .unwrap();
    let rejected = run_cairnc(
        dir.path(),
        &["build", "names.ca", "--out", "output"],
        None,
        None,
    );
    assert_eq!(rejected.status.code(), Some(4));
    let diagnostic = stderr_lossy(&rejected);
    assert!(diagnostic.contains("rule #0 violated"), "{diagnostic}");
    assert!(
        diagnostic.contains("param g_trace_overflow = 1"),
        "{diagnostic}"
    );
    assert!(!dir.path().join("output/cairn.proof.json").exists());
}

#[test]
fn extern_c_without_inputs_fails_closed_names_symbols_and_removes_stale_artifacts() {
    let dir = TempDir::new("refuse");
    let out = dir.path().join("out");
    fs::create_dir_all(&out).unwrap();

    // Seed stale proof and archive that must be removed on refusal.
    let stale_proof = out.join("cairn.proof.json");
    let stale_archive = out.join("libcairn.a");
    fs::write(&stale_proof, "stale proof").unwrap();
    fs::write(&stale_archive, "stale archive").unwrap();

    let prog = check_program(vec![parse_unit(EXTERN_SPEC_CA).unwrap()]).unwrap();

    let refusals =
        evaluate_extern_coverage(&prog, &[], ExternPolicy::RequireReal).expect_err("must refuse");
    assert_eq!(
        refusals,
        vec![
            ExternRefusal::Uncovered {
                op: "extguard.sanitize".to_string(),
                symbol: "ext_sanitize".to_string(),
            },
            ExternRefusal::Uncovered {
                op: "extguard.audit".to_string(),
                symbol: "audit".to_string(),
            },
        ]
    );

    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![(
                "extguard.ca".to_string(),
                sha256_hex(EXTERN_SPEC_CA.as_bytes()),
            )],
        },
    )
    .expect_err("RequireReal must refuse uncovered extern \"c\" ops");

    for needle in [
        "extguard.sanitize",
        "ext_sanitize",
        "extguard.audit",
        "audit",
        "--extern <file.c|file.o>",
        "--allow-extern-stubs",
    ] {
        assert!(err.contains(needle), "missing `{needle}` in error: {err}");
    }

    for artifact in [
        "cairn.proof.json",
        "libcairn.a",
        "cairn.ir.json",
        "verify.ll",
        "cairn.h",
    ] {
        assert!(
            !out.join(artifact).exists(),
            "refused build must not leave `{artifact}` behind"
        );
    }
}

#[test]
fn allow_stubs_succeeds_records_policy_and_symbols_and_still_enforces_boundary_rules() {
    let dir = TempDir::new("allow_stubs");
    let src_dir = dir.path().join("src");
    let out = dir.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("extguard.ca");
    fs::write(&ca_path, EXTERN_SPEC_CA).unwrap();

    let (units, source_digests) = load_units_from_paths(&[ca_path]).unwrap();
    let prog = check_program(units).unwrap();

    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
        ExternPolicy::AllowStubs,
    )
    .expect("AllowStubs must succeed when stub satisfies boundary rules");

    assert!(report.verified_cases > 0);
    assert_eq!(report.extern_coverage.policy, ExternPolicy::AllowStubs);
    assert!(report.extern_coverage.linked_inputs.is_empty());
    assert_eq!(
        report.extern_coverage.stubbed_symbols,
        vec!["audit".to_string(), "ext_sanitize".to_string()]
    );

    let proof = proof_json(&report.proof_path);
    assert_eq!(
        proof.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert_eq!(
        proof_stubbed_symbols(&proof),
        vec!["audit".to_string(), "ext_sanitize".to_string()]
    );
    assert!(matches!(
        verify_proof(&report.proof_path, &out, &src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // A boundary rule violated by the 0-returning stub must still fail under AllowStubs.
    let failing_src = r#"unit stubfail v1
op extern "c" must_pos(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out > 0
op call_it(x: i32) -> i32
  budget mem <= 128B, steps <= 16
{
  return must_pos(x);
}
"#;
    let failing_prog = check_program(vec![parse_unit(failing_src).unwrap()]).unwrap();
    let fail_out = dir.path().join("fail_out");
    let err = verify_and_build_with_policy(
        &failing_prog,
        &BuildOptions {
            out_dir: fail_out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
        ExternPolicy::AllowStubs,
    )
    .expect_err("stub returning 0 must fail `out > 0` boundary rule");
    assert!(err.contains("violated rule #0"), "got: {err}");
    assert!(!fail_out.join("cairn.proof.json").exists());
    assert!(!fail_out.join("libcairn.a").exists());
}

#[test]
fn real_extern_impl_succeeds_with_require_real_and_empty_stub_list() {
    let dir = TempDir::new("real_impl");
    let src_dir = dir.path().join("src");
    let out = dir.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("extguard.ca");
    let ext_c = src_dir.join("extern_impl.c");
    fs::write(&ca_path, EXTERN_SPEC_CA).unwrap();
    fs::write(&ext_c, EXTERN_SPEC_IMPL_C).unwrap();

    let (units, source_digests) = load_units_from_paths(&[ca_path]).unwrap();
    let prog = check_program(units).unwrap();

    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: vec![ext_c.clone()],
            source_digests: source_digests.clone(),
        },
    )
    .expect("RequireReal must succeed with real extern_impl.c");

    assert!(report.verified_cases > 0);
    assert_eq!(report.extern_coverage.policy, ExternPolicy::RequireReal);
    assert_eq!(
        report.extern_coverage.linked_inputs,
        vec![ext_c.to_string_lossy().into_owned()]
    );
    assert!(report.extern_coverage.stubbed_symbols.is_empty());

    let proof = proof_json(&report.proof_path);
    assert_eq!(
        proof.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert!(proof_stubbed_symbols(&proof).is_empty());
    assert!(matches!(
        verify_proof(&report.proof_path, &out, &src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Passing real inputs under AllowStubs must also link them with zero stubs.
    let out_allow = dir.path().join("out_allow");
    let allow_report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_allow.clone(),
            extern_inputs: vec![ext_c.clone()],
            source_digests,
        },
        ExternPolicy::AllowStubs,
    )
    .expect("AllowStubs with real extern_impl.c must succeed");
    assert_eq!(
        allow_report.extern_coverage.policy,
        ExternPolicy::AllowStubs
    );
    assert_eq!(
        allow_report.extern_coverage.linked_inputs,
        vec![ext_c.to_string_lossy().into_owned()]
    );
    assert!(allow_report.extern_coverage.stubbed_symbols.is_empty());
    let allow_proof = proof_json(&allow_report.proof_path);
    assert_eq!(
        allow_proof.get("extern_policy").and_then(Json::as_str),
        Some("allow_stubs")
    );
    assert!(proof_stubbed_symbols(&allow_proof).is_empty());
}

#[test]
fn native_only_and_extern_exec_succeed_under_require_real_and_mixed_refuses_only_extern_c() {
    let dir = TempDir::new("native_and_exec");

    // Native-only builds identically under RequireReal and AllowStubs.
    let native_prog = check_program(vec![parse_unit(NATIVE_ONLY_CA).unwrap()]).unwrap();
    let out_req = dir.path().join("native_req");
    let out_allow = dir.path().join("native_allow");
    let digests = vec![(
        "nativeonly.ca".to_string(),
        sha256_hex(NATIVE_ONLY_CA.as_bytes()),
    )];

    let rep_req = verify_and_build_with_policy(
        &native_prog,
        &BuildOptions {
            out_dir: out_req.clone(),
            extern_inputs: Vec::new(),
            source_digests: digests.clone(),
        },
        ExternPolicy::RequireReal,
    )
    .expect("native-only must succeed under RequireReal");
    let rep_allow = verify_and_build_with_policy(
        &native_prog,
        &BuildOptions {
            out_dir: out_allow.clone(),
            extern_inputs: Vec::new(),
            source_digests: digests,
        },
        ExternPolicy::AllowStubs,
    )
    .expect("native-only must succeed under AllowStubs");

    assert_eq!(rep_req.verified_cases, rep_allow.verified_cases);
    assert_eq!(
        artifact_digests(&out_req).unwrap(),
        artifact_digests(&out_allow).unwrap()
    );
    assert!(rep_req.extern_coverage.stubbed_symbols.is_empty());
    assert!(rep_allow.extern_coverage.stubbed_symbols.is_empty());
    let req_proof = proof_json(&rep_req.proof_path);
    assert_eq!(
        req_proof.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert!(proof_stubbed_symbols(&req_proof).is_empty());

    // Process-backed `extern "exec"` is never refused for lack of `--extern` inputs.
    let exec_prog = check_program(vec![parse_unit(EXEC_ONLY_CA).unwrap()]).unwrap();
    let out_exec = dir.path().join("exec_req");
    let rep_exec = verify_and_build(
        &exec_prog,
        &BuildOptions {
            out_dir: out_exec,
            extern_inputs: Vec::new(),
            source_digests: vec![(
                "execonly.ca".to_string(),
                sha256_hex(EXEC_ONLY_CA.as_bytes()),
            )],
        },
    )
    .expect("extern \"exec\"-only spec must succeed under RequireReal");
    assert!(rep_exec.extern_coverage.stubbed_symbols.is_empty());
    assert!(proof_stubbed_symbols(&proof_json(&rep_exec.proof_path)).is_empty());

    // Mixed `extern "exec"` + `extern "c"` refuses only the `extern "c"` op and stubs only it.
    let mixed_prog = check_program(vec![parse_unit(MIXED_EXEC_AND_C_CA).unwrap()]).unwrap();
    let mixed_refusals = evaluate_extern_coverage(&mixed_prog, &[], ExternPolicy::RequireReal)
        .expect_err("mixed spec must refuse uncovered extern \"c\"");
    assert_eq!(
        mixed_refusals,
        vec![ExternRefusal::Uncovered {
            op: "mixedext.seal".to_string(),
            symbol: "mixed_ext_seal".to_string(),
        }]
    );

    let out_mixed_fail = dir.path().join("mixed_fail");
    let err = verify_and_build(
        &mixed_prog,
        &BuildOptions {
            out_dir: out_mixed_fail.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect_err("mixed spec must fail closed under RequireReal");
    assert!(err.contains("mixed_ext_seal"), "got: {err}");
    assert!(
        !err.contains("probe"),
        "extern \"exec\" op must not be refused: {err}"
    );
    assert!(!out_mixed_fail.join("cairn.proof.json").exists());
    assert!(!out_mixed_fail.join("libcairn.a").exists());

    let out_mixed_allow = dir.path().join("mixed_allow");
    let rep_mixed = verify_and_build_with_policy(
        &mixed_prog,
        &BuildOptions {
            out_dir: out_mixed_allow,
            extern_inputs: Vec::new(),
            source_digests: vec![(
                "mixedext.ca".to_string(),
                sha256_hex(MIXED_EXEC_AND_C_CA.as_bytes()),
            )],
        },
        ExternPolicy::AllowStubs,
    )
    .expect("mixed spec must pass under AllowStubs");
    assert_eq!(
        rep_mixed.extern_coverage.stubbed_symbols,
        vec!["mixed_ext_seal".to_string()]
    );
    assert_eq!(
        proof_stubbed_symbols(&proof_json(&rep_mixed.proof_path)),
        vec!["mixed_ext_seal".to_string()]
    );
}

#[test]
fn cli_defaults_to_require_real_without_spawning_compiler_and_supports_allow_stubs_flag() {
    let dir = TempDir::new("cli");
    fs::write(dir.path().join("extguard.ca"), EXTERN_SPEC_CA).unwrap();
    fs::write(dir.path().join("extern_impl.c"), EXTERN_SPEC_IMPL_C).unwrap();

    // Usage text lists --allow-extern-stubs.
    let no_args = run_cairnc(dir.path(), &[], None, None);
    assert!(!no_args.status.success());
    assert!(
        stderr_lossy(&no_args).contains("--allow-extern-stubs"),
        "usage must mention --allow-extern-stubs:\n{}",
        stderr_lossy(&no_args)
    );

    // Failing logging shims verify zero compiler/archiver invocations on refusal.
    let fake_bin = dir.path().join("fakebin");
    let fake_log = dir.path().join("compiler.log");
    install_failing_compiler_shims(&fake_bin);

    for subcmd in ["build", "verify"] {
        let out_name = format!("out_refused_{subcmd}");
        let refused = run_cairnc(
            dir.path(),
            &[subcmd, "extguard.ca", "--out", &out_name],
            Some(&fake_bin),
            Some(&fake_log),
        );
        assert!(
            !refused.status.success(),
            "`cairnc {subcmd}` without --extern must fail closed"
        );
        let err = stderr_lossy(&refused);
        assert!(err.contains("ext_sanitize"), "{subcmd} stderr: {err}");
        assert!(err.contains("audit"), "{subcmd} stderr: {err}");
        assert!(
            err.contains("--allow-extern-stubs"),
            "{subcmd} stderr: {err}"
        );
        let out_dir = dir.path().join(&out_name);
        assert!(!out_dir.join("cairn.proof.json").exists());
        assert!(!out_dir.join("libcairn.a").exists());
        assert!(
            !fake_log.exists(),
            "`cairnc {subcmd}` refusal must not spawn any compiler/archiver"
        );
    }

    // Explicit --allow-extern-stubs succeeds for both build and verify.
    for subcmd in ["build", "verify"] {
        let out_name = format!("out_stubbed_{subcmd}");
        let ok = run_cairnc(
            dir.path(),
            &[
                subcmd,
                "extguard.ca",
                "--out",
                &out_name,
                "--allow-extern-stubs",
            ],
            None,
            None,
        );
        assert!(
            ok.status.success(),
            "`cairnc {subcmd} --allow-extern-stubs` failed:\nSTDOUT:{}\nSTDERR:{}",
            stdout_lossy(&ok),
            stderr_lossy(&ok)
        );
        let proof = proof_json(&dir.path().join(&out_name).join("cairn.proof.json"));
        assert_eq!(
            proof.get("extern_policy").and_then(Json::as_str),
            Some("allow_stubs")
        );
        assert_eq!(
            proof_stubbed_symbols(&proof),
            vec!["audit".to_string(), "ext_sanitize".to_string()]
        );
    }

    // Linking real extern_impl.c via --extern succeeds with require_real and zero stubs.
    let real_ok = run_cairnc(
        dir.path(),
        &[
            "build",
            "extguard.ca",
            "--out",
            "out_real",
            "--extern",
            "extern_impl.c",
        ],
        None,
        None,
    );
    assert!(
        real_ok.status.success(),
        "`cairnc build --extern` failed:\nSTDOUT:{}\nSTDERR:{}",
        stdout_lossy(&real_ok),
        stderr_lossy(&real_ok)
    );
    let real_proof = proof_json(&dir.path().join("out_real/cairn.proof.json"));
    assert_eq!(
        real_proof.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert!(proof_stubbed_symbols(&real_proof).is_empty());
}

#[test]
fn pa_example_refuses_without_extern_impl_and_verifies_with_real_extern_impl() {
    let dir = TempDir::new("pa");
    let pa_dir = repo_root().join("examples/pa");
    let paths = vec![
        pa_dir.join("approval.ca"),
        pa_dir.join("tools.ca"),
        pa_dir.join("guard.ca"),
    ];
    let (units, source_digests) = load_units_from_paths(&paths).unwrap();
    let prog = check_program(units).unwrap();

    let out_missing = dir.path().join("pa_missing");
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_missing.clone(),
            extern_inputs: Vec::new(),
            source_digests: source_digests.clone(),
        },
    )
    .expect_err("PA build without extern_impl.c must fail closed");
    for sym in [
        "pa_ext_run_handler",
        "pa_ext_enqueue_approval",
        "pa_ext_redact_output",
    ] {
        assert!(err.contains(sym), "missing `{sym}` in error: {err}");
    }
    assert!(!out_missing.join("cairn.proof.json").exists());
    assert!(!out_missing.join("libcairn.a").exists());

    let out_real = dir.path().join("pa_real");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_real.clone(),
            extern_inputs: vec![pa_dir.join("extern_impl.c")],
            source_digests,
        },
    )
    .expect("PA build with examples/pa/extern_impl.c must verify");
    assert_eq!(report.verified_cases, 295);
    assert_eq!(report.extern_coverage.policy, ExternPolicy::RequireReal);
    assert!(report.extern_coverage.stubbed_symbols.is_empty());

    let proof = proof_json(&report.proof_path);
    assert_eq!(
        proof.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert!(proof_stubbed_symbols(&proof).is_empty());
    assert!(matches!(
        verify_proof(&report.proof_path, &out_real, &pa_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));
}

const GENERATED_ARTIFACTS: &[&str] = &[
    "cairn.proof.json",
    "libcairn.a",
    "cairn.h",
    "cairn_verified.rs",
    "cairn_verified.go",
    "cairn_verified.ts",
    "cairn_verified.py",
    "cairn.ir.json",
    "verify.ll",
    "release.ll",
    "cairn_exec_rt.c",
    "cairn_native_verify.c",
    "cairn_native_verify.o",
    "verify_driver.c",
    "verify_runner",
    "verify.o",
    "cairn_exec_rt_verify.o",
    "cairn_native_release.c",
    "release.o",
    "cairn_exec_rt_release.o",
];

#[test]
fn unreferenced_extern_c_op_is_verified_and_violating_impl_fails_closed() {
    let dir = TempDir::new("unreferenced_ext");
    let src = r#"unit unreferenced_ext v1

op extern "c" must_pos as "unreferenced_must_pos"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out > 0
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();

    // 1. --allow-extern-stubs synthesizes `return 0`, violating `out > 0`.
    let stub_out = dir.path().join("stub_out");
    let err = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: stub_out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
        ExternPolicy::AllowStubs,
    )
    .expect_err("unreferenced extern stub violating `out > 0` must fail verification");
    assert!(
        err.contains("violated rule #0"),
        "expected extern boundary rule violation, got:\n{err}"
    );
    for artifact in GENERATED_ARTIFACTS {
        assert!(
            !stub_out.join(artifact).exists(),
            "failed stub build must not leave `{artifact}` behind"
        );
    }

    // 2. Real C implementation returning 0 also violates the boundary rule.
    let bad_c = dir.path().join("bad_unreferenced.c");
    fs::write(
        &bad_c,
        "#include <stdint.h>\nint32_t unreferenced_must_pos(int32_t x) { (void)x; return 0; }\n",
    )
    .unwrap();
    let bad_out = dir.path().join("bad_out");
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: bad_out.clone(),
            extern_inputs: vec![bad_c],
            source_digests: Vec::new(),
        },
    )
    .expect_err("unreferenced extern C impl violating `out > 0` must fail verification");
    assert!(
        err.contains("violated rule #0"),
        "expected extern boundary rule violation, got:\n{err}"
    );
    for artifact in GENERATED_ARTIFACTS {
        assert!(
            !bad_out.join(artifact).exists(),
            "failed real build must not leave `{artifact}` behind"
        );
    }

    // 3. A conforming implementation verifies the unreferenced op's domain.
    let good_c = dir.path().join("good_unreferenced.c");
    fs::write(
        &good_c,
        "#include <stdint.h>\nint32_t unreferenced_must_pos(int32_t x) { (void)x; return 1; }\n",
    )
    .unwrap();
    let good_out = dir.path().join("good_out");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: good_out.clone(),
            extern_inputs: vec![good_c],
            source_digests: Vec::new(),
        },
    )
    .expect("unreferenced extern op with conforming impl must verify");
    assert!(
        report.verified_cases >= 5,
        "unreferenced extern op domain must be counted, got {}",
        report.verified_cases
    );
    assert!(good_out.join("cairn.proof.json").is_file());
}

#[test]
fn failed_build_removes_full_stale_artifact_set() {
    let dir = TempDir::new("stale_full");
    let out = dir.path().join("out");
    fs::create_dir_all(&out).unwrap();
    for artifact in GENERATED_ARTIFACTS {
        fs::write(out.join(artifact), "stale").unwrap();
    }

    let bad_src = r#"
unit bad_stale v1
op always_bad(x: bool) -> bool
  budget mem <= 0B, steps <= 4
  rule when x == true => out == false
{
  return x;
}
"#;
    let prog = check_program(vec![parse_unit(bad_src).unwrap()]).unwrap();
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect_err("violating native op must fail verification");
    assert!(err.contains("VERIFICATION FAILED"), "got: {err}");
    for artifact in GENERATED_ARTIFACTS {
        assert!(
            !out.join(artifact).exists(),
            "failed build must remove stale `{artifact}`"
        );
    }
}
