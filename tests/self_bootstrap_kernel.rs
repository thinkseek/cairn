//! Zero-drift self-bootstrap verification tests for `spec/intent/kernel.ca`.

#[rustfmt::skip]
#[path = "../spec/intent/cairn_verified.rs"]
mod verified_kernel;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::json::{Json, parse as parse_json};
use cairn::proof::parse_proof;
use cairn::sha256::sha256_hex;
use cairn::verify::ExternPolicy;

use verified_kernel::{
    CairnKernelBudgetVerdict, CairnKernelPolicyMode, CairnKernelProofStatus,
    cairn_kernel_check_budget_envelope, cairn_kernel_check_extern_policy,
    cairn_kernel_decide_proof_verdict,
};

const CLI_SCHEMA: &str = "cairn.cli.v1";
const EXPECTED_CASES: u64 = 697;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_self_bootstrap_{label}_{}_{id}",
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

fn spec_dir() -> PathBuf {
    repo_root().join("spec/intent")
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn find_rustc() -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let candidate = dir.join("rustc");
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".cargo/bin/rustc");
        if candidate.is_file() {
            return candidate;
        }
    }
    panic!("rustc not found on PATH or in $HOME/.cargo/bin");
}

fn run_cairnc(cwd: &Path, args: &[&str], extra_path: Option<&Path>, log: Option<&Path>) -> Output {
    let mut cmd = Command::new(cairnc_bin());
    cmd.current_dir(cwd).args(args);
    if let Some(bin) = extra_path {
        let old = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{}:{old}", bin.display()));
    }
    if let Some(log_path) = log {
        cmd.env("CAIRN_FAKE_CC_LOG", log_path);
    }
    cmd.output().expect("spawn cairnc")
}

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed (code={:?}):\nSTDOUT:\n{}\nSTDERR:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn parse_single_json_line(out: &Output) -> Json {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.is_empty(),
        "expected empty stderr with --json, got:\n{stderr}"
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 1, "expected 1 JSON line, got:\n{stdout:?}");
    let parsed = parse_json(lines[0]).expect("valid JSON");
    assert_eq!(
        parsed.get("schema").and_then(Json::as_str),
        Some(CLI_SCHEMA)
    );
    for (k, v) in parsed.as_object().expect("object") {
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

#[test]
fn committed_kernel_artifacts_have_zero_drift_and_pass_proof_verify() {
    let tmp = TempDir::new("drift");
    let intent_dir = spec_dir();
    let kernel_path = intent_dir.join("kernel.ca");
    let out_dir = tmp.path().join("out");

    let build_out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "--emit-rust",
            kernel_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&build_out, "cairnc build --emit-rust spec/intent/kernel.ca");
    let build_json = parse_single_json_line(&build_out);

    let committed_kernel = fs::read(&kernel_path).expect("read spec/intent/kernel.ca");
    let committed_header = fs::read(intent_dir.join("cairn.h")).expect("read spec/intent/cairn.h");
    let committed_ll =
        fs::read(intent_dir.join("cairn.release.ll")).expect("read spec/intent/cairn.release.ll");
    let committed_rust =
        fs::read(intent_dir.join("cairn_verified.rs")).expect("read spec/intent/cairn_verified.rs");
    let committed_proof_text = fs::read_to_string(intent_dir.join("cairn.proof.json"))
        .expect("read spec/intent/cairn.proof.json");

    let built_header = fs::read(out_dir.join("cairn.h")).expect("read built cairn.h");
    let built_ll = fs::read(out_dir.join("release.ll")).expect("read built release.ll");
    let built_rust =
        fs::read(out_dir.join("cairn_verified.rs")).expect("read built cairn_verified.rs");
    let built_proof_text =
        fs::read_to_string(out_dir.join("cairn.proof.json")).expect("read built cairn.proof.json");

    assert_eq!(built_rust, committed_rust, "cairn_verified.rs drifted");
    assert_eq!(built_header, committed_header, "cairn.h drifted");
    assert_eq!(built_ll, committed_ll, "cairn.release.ll drifted");

    let kernel_sha = sha256_hex(&committed_kernel);
    let header_sha = sha256_hex(&committed_header);
    let ll_sha = sha256_hex(&committed_ll);
    let rust_sha = sha256_hex(&committed_rust);

    assert_eq!(build_json.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        build_json.get("verified_cases").and_then(Json::as_u64),
        Some(EXPECTED_CASES)
    );
    assert_eq!(
        build_json.get("extern_policy").and_then(Json::as_str),
        Some("require_real")
    );
    assert_eq!(
        build_json.get("rust_sha256").and_then(Json::as_str),
        Some(rust_sha.as_str())
    );

    let committed = parse_proof(&committed_proof_text).expect("parse committed proof");
    let built = parse_proof(&built_proof_text).expect("parse built proof");

    assert_eq!(
        committed.sources,
        vec![("kernel.ca".to_string(), kernel_sha)]
    );
    assert_eq!(
        committed.header_sha256.as_deref(),
        Some(header_sha.as_str())
    );
    assert_eq!(committed.release_llvm_ir_sha256, ll_sha);
    assert_eq!(committed.rust_sha256.as_deref(), Some(rust_sha.as_str()));
    assert_eq!(committed.verified_cases, EXPECTED_CASES);
    assert_eq!(committed.extern_policy, Some(ExternPolicy::RequireReal));
    assert!(committed.extern_stubbed.is_empty());

    assert_eq!(committed.sources, built.sources);
    assert_eq!(committed.canonical_ir_sha256, built.canonical_ir_sha256);
    assert_eq!(committed.verify_llvm_ir_sha256, built.verify_llvm_ir_sha256);
    assert_eq!(
        committed.release_llvm_ir_sha256,
        built.release_llvm_ir_sha256
    );
    assert_eq!(committed.header_sha256, built.header_sha256);
    assert_eq!(committed.rust_sha256, built.rust_sha256);
    assert_eq!(committed.verified_cases, built.verified_cases);
    assert_eq!(committed.extern_policy, built.extern_policy);
    assert_eq!(committed.extern_stubbed, built.extern_stubbed);

    let fake_bin = tmp.path().join("fake_bin");
    let fake_log = tmp.path().join("fake.log");
    install_failing_toolchain_shims(&fake_bin);

    if committed.backend == built.backend && committed.compiler == built.compiler {
        assert_eq!(
            committed.native_archive_sha256, built.native_archive_sha256,
            "native archive sha256 drifted for identical backend/compiler"
        );
        let pv_committed = run_cairnc(
            tmp.path(),
            &[
                "proof",
                "verify",
                intent_dir.join("cairn.proof.json").to_str().unwrap(),
                "--out",
                out_dir.to_str().unwrap(),
                "--source-root",
                intent_dir.to_str().unwrap(),
                "--require-real-externs",
            ],
            Some(&fake_bin),
            Some(&fake_log),
        );
        assert_ok(&pv_committed, "cairnc proof verify committed proof");
    }

    let pv_built = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            out_dir.join("cairn.proof.json").to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            intent_dir.to_str().unwrap(),
            "--require-real-externs",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_ok(&pv_built, "cairnc proof verify built proof");
    let pv_json = parse_single_json_line(&pv_built);
    assert_eq!(pv_json.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        pv_json.get("verified_cases").and_then(Json::as_u64),
        Some(EXPECTED_CASES)
    );
    assert_eq!(
        pv_json.get("ir_sha256").and_then(Json::as_str),
        Some(committed.canonical_ir_sha256.as_str())
    );
    assert!(
        !fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty(),
        "proof verify must not spawn compiler or archiver tools"
    );
}

#[test]
fn committed_verified_rust_kernel_enforces_tcb_invariants_and_zero_unsafe() {
    let rust_src = fs::read_to_string(spec_dir().join("cairn_verified.rs"))
        .expect("read spec/intent/cairn_verified.rs");
    assert!(
        rust_src.starts_with("#![forbid(unsafe_code)]\n"),
        "missing #![forbid(unsafe_code)] header"
    );
    assert!(
        !rust_src.contains("#![allow("),
        "generated cairn_verified.rs must not contain crate-level #![allow(...)]"
    );
    assert!(
        !rust_src.contains("#[allow("),
        "generated cairn_verified.rs must not contain #[allow(...)]"
    );
    for line in rust_src.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") || trimmed == "#![forbid(unsafe_code)]" {
            continue;
        }
        assert!(
            !trimmed.contains("unsafe ") && !trimmed.contains("unsafe{"),
            "unexpected `unsafe` token in code line: {line}"
        );
    }

    for d in 0..2 {
        assert_eq!(CairnKernelPolicyMode::from_i32(d).unwrap().as_i32(), d);
    }
    assert_eq!(CairnKernelPolicyMode::from_i32(-1), None);
    assert_eq!(CairnKernelPolicyMode::from_i32(2), None);

    for d in 0..5 {
        assert_eq!(CairnKernelProofStatus::from_i32(d).unwrap().as_i32(), d);
    }
    assert_eq!(CairnKernelProofStatus::from_i32(-1), None);
    assert_eq!(CairnKernelProofStatus::from_i32(5), None);

    for d in 0..4 {
        assert_eq!(CairnKernelBudgetVerdict::from_i32(d).unwrap().as_i32(), d);
    }
    assert_eq!(CairnKernelBudgetVerdict::from_i32(-1), None);
    assert_eq!(CairnKernelBudgetVerdict::from_i32(4), None);

    let vals = [i32::MIN, -1, 0, 1, i32::MAX];
    let mut budget_cases = 0u64;
    for used_mem in vals {
        for max_mem in vals {
            for used_steps in vals {
                for max_steps in vals {
                    let expected = if used_mem < 0 || max_mem < 0 || used_steps < 0 || max_steps < 0
                    {
                        CairnKernelBudgetVerdict::Overflow
                    } else if used_mem > max_mem {
                        CairnKernelBudgetVerdict::MemExceeded
                    } else if used_steps > max_steps {
                        CairnKernelBudgetVerdict::StepsExceeded
                    } else {
                        CairnKernelBudgetVerdict::WithinBudget
                    };
                    assert_eq!(
                        cairn_kernel_check_budget_envelope(
                            used_mem, max_mem, used_steps, max_steps
                        ),
                        expected,
                        "check_budget_envelope({used_mem}, {max_mem}, {used_steps}, {max_steps})"
                    );
                    budget_cases += 1;
                }
            }
        }
    }
    assert_eq!(budget_cases, 625);

    let mut extern_cases = 0u64;
    for policy in [
        CairnKernelPolicyMode::RequireReal,
        CairnKernelPolicyMode::AllowStubs,
    ] {
        for has_extern_c in [false, true] {
            for has_stubs in [false, true] {
                let got = cairn_kernel_check_extern_policy(policy, has_extern_c, has_stubs);
                if policy == CairnKernelPolicyMode::RequireReal && has_stubs {
                    assert!(!got);
                }
                if !has_stubs || policy == CairnKernelPolicyMode::AllowStubs {
                    assert!(got);
                }
                extern_cases += 1;
            }
        }
    }
    assert_eq!(extern_cases, 8);

    let mut verdict_cases = 0u64;
    for ir_ok in [false, true] {
        for archive_ok in [false, true] {
            for header_ok in [false, true] {
                for rust_ok in [false, true] {
                    for extern_ok in [false, true] {
                        for cases_ok in [false, true] {
                            let got = cairn_kernel_decide_proof_verdict(
                                ir_ok, archive_ok, header_ok, rust_ok, extern_ok, cases_ok,
                            );
                            let all_hash_ok = ir_ok && archive_ok && header_ok && rust_ok;
                            let expected = if !all_hash_ok {
                                assert_ne!(got, CairnKernelProofStatus::Verified);
                                CairnKernelProofStatus::TamperedHash
                            } else if !extern_ok {
                                CairnKernelProofStatus::ExternPolicyViolation
                            } else if !cases_ok {
                                CairnKernelProofStatus::CaseCountMismatch
                            } else {
                                CairnKernelProofStatus::Verified
                            };
                            assert_eq!(
                                got, expected,
                                "decide_proof_verdict({ir_ok}, {archive_ok}, {header_ok}, {rust_ok}, {extern_ok}, {cases_ok})"
                            );
                            assert_eq!(
                                got == CairnKernelProofStatus::Verified,
                                all_hash_ok && extern_ok && cases_ok
                            );
                            verdict_cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(verdict_cases, 64);
    assert_eq!(budget_cases + extern_cases + verdict_cases, EXPECTED_CASES);
}

#[test]
fn committed_rust_kernel_matches_llvm_archive_on_all_verified_cases() {
    let tmp = TempDir::new("parity");
    let intent_dir = spec_dir();
    let kernel_path = intent_dir.join("kernel.ca");
    let rust_file = intent_dir.join("cairn_verified.rs");
    let out_dir = tmp.path().join("out");

    let build_out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "--emit-rust",
            kernel_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
        ],
        None,
        None,
    );
    assert_ok(&build_out, "cairnc build --emit-rust kernel.ca");

    let rustc = find_rustc();
    let rlib_2021 = tmp.path().join("libcairn_verified_2021.rlib");
    let rlib_2024 = tmp.path().join("libcairn_verified_2024.rlib");
    for (edition, rlib) in [("2021", &rlib_2021), ("2024", &rlib_2024)] {
        let out = Command::new(&rustc)
            .args([
                "--edition",
                edition,
                "--crate-type",
                "lib",
                "--crate-name",
                "cairn_verified",
                "-D",
                "warnings",
            ])
            .arg(&rust_file)
            .arg("-o")
            .arg(rlib)
            .output()
            .expect("spawn rustc");
        assert_ok(
            &out,
            &format!("rustc --edition {edition} cairn_verified.rs"),
        );
    }

    let harness_rs = tmp.path().join("parity_harness.rs");
    let harness_bin = tmp.path().join("parity_harness");
    let harness = r#"
use cairn_verified::{
    CairnKernelPolicyMode,
    cairn_kernel_check_budget_envelope,
    cairn_kernel_check_extern_policy,
    cairn_kernel_decide_proof_verdict,
};

unsafe extern "C" {
    safe fn cairn_cairn_kernel__check_budget_envelope(
        used_mem: i32,
        max_mem: i32,
        used_steps: i32,
        max_steps: i32,
    ) -> i32;
    safe fn cairn_cairn_kernel__check_extern_policy(
        policy: i32,
        has_extern_c: bool,
        has_stubs: bool,
    ) -> bool;
    safe fn cairn_cairn_kernel__decide_proof_verdict(
        ir_ok: bool,
        archive_ok: bool,
        header_ok: bool,
        rust_ok: bool,
        extern_ok: bool,
        cases_ok: bool,
    ) -> i32;
}

fn main() {
    let vals = [i32::MIN, -1, 0, 1, i32::MAX];
    let mut cases = 0u64;
    for used_mem in vals {
        for max_mem in vals {
            for used_steps in vals {
                for max_steps in vals {
                    let rs = cairn_kernel_check_budget_envelope(
                        used_mem, max_mem, used_steps, max_steps,
                    )
                    .as_i32();
                    let ll = cairn_cairn_kernel__check_budget_envelope(
                        used_mem, max_mem, used_steps, max_steps,
                    );
                    assert_eq!(rs, ll, "budget({used_mem}, {max_mem}, {used_steps}, {max_steps})");
                    cases += 1;
                }
            }
        }
    }
    for p in 0..2 {
        let policy = CairnKernelPolicyMode::from_i32(p).unwrap();
        for has_extern_c in [false, true] {
            for has_stubs in [false, true] {
                let rs = cairn_kernel_check_extern_policy(policy, has_extern_c, has_stubs);
                let ll = cairn_cairn_kernel__check_extern_policy(p, has_extern_c, has_stubs);
                assert_eq!(rs, ll, "extern({p}, {has_extern_c}, {has_stubs})");
                cases += 1;
            }
        }
    }
    for ir_ok in [false, true] {
        for archive_ok in [false, true] {
            for header_ok in [false, true] {
                for rust_ok in [false, true] {
                    for extern_ok in [false, true] {
                        for cases_ok in [false, true] {
                            let rs = cairn_kernel_decide_proof_verdict(
                                ir_ok, archive_ok, header_ok, rust_ok, extern_ok, cases_ok,
                            )
                            .as_i32();
                            let ll = cairn_cairn_kernel__decide_proof_verdict(
                                ir_ok, archive_ok, header_ok, rust_ok, extern_ok, cases_ok,
                            );
                            assert_eq!(
                                rs, ll,
                                "verdict({ir_ok}, {archive_ok}, {header_ok}, {rust_ok}, {extern_ok}, {cases_ok})"
                            );
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(cases, 697);
}
"#;
    fs::write(&harness_rs, harness).expect("write parity harness");
    let compile = Command::new(&rustc)
        .args(["--edition", "2024", "-D", "warnings"])
        .arg(&harness_rs)
        .arg("--extern")
        .arg(format!("cairn_verified={}", rlib_2024.display()))
        .arg("-L")
        .arg(format!("native={}", out_dir.display()))
        .args(["-l", "static=cairn"])
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .expect("compile parity harness");
    assert_ok(&compile, "compile parity harness");
    let run = Command::new(&harness_bin)
        .output()
        .expect("run parity harness");
    assert_ok(&run, "run parity harness");
}
