//! Parity, reproducibility, and proof-chain hardening tests for `--emit-rust`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::{ProofField, ProofStatus, parse_proof, verify_proof};
use cairn::rust_emit::emit_rust_module;
use cairn::sha256::sha256_hex;

const CLI_SCHEMA: &str = "cairn.cli.v1";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_rust_emit_{label}_{}_{id}",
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

fn compile_rust_both_editions(rust_file: &Path, out_dir: &Path) -> PathBuf {
    let rustc = find_rustc();
    let rlib_2021 = out_dir.join("libcairn_verified_2021.rlib");
    let rlib_2024 = out_dir.join("libcairn_verified_2024.rlib");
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
            .arg(rust_file)
            .arg("-o")
            .arg(rlib)
            .output()
            .expect("spawn rustc");
        assert_ok(
            &out,
            &format!("rustc --edition {edition} cairn_verified.rs"),
        );
    }
    rlib_2024
}

fn run_parity_harness(tmp: &Path, lib_dir: &Path, rlib: &Path, harness_src: &str) {
    let rustc = find_rustc();
    let harness_rs = tmp.join("parity_harness.rs");
    let harness_bin = tmp.join("parity_harness");
    fs::write(&harness_rs, harness_src).expect("write harness");
    let compile = Command::new(&rustc)
        .args(["--edition", "2024", "-D", "warnings"])
        .arg(&harness_rs)
        .arg("--extern")
        .arg(format!("cairn_verified={}", rlib.display()))
        .arg("-L")
        .arg(format!("native={}", lib_dir.display()))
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

fn assert_clean_zero_unsafe_header(src: &str) {
    assert!(
        src.starts_with("#![forbid(unsafe_code)]\n"),
        "missing forbid(unsafe_code):\n{src}"
    );
    assert!(
        !src.contains("#![allow("),
        "must not relax crate-level lints:\n{src}"
    );
    for line in src.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") || trimmed == "#![forbid(unsafe_code)]" {
            continue;
        }
        assert!(
            !trimmed.contains("unsafe ") && !trimmed.contains("unsafe{"),
            "unexpected `unsafe` in code line: {line}"
        );
    }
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
fn pa_approval_and_guard_emit_rust_and_match_llvm_exhaustively() {
    let tmp = TempDir::new("pa_parity");
    let pa_dir = repo_root().join("examples/pa");
    let approval = pa_dir.join("approval.ca");
    let guard = pa_dir.join("guard.ca");
    let out_dir = tmp.path().join("out");
    let out_rev = tmp.path().join("out_rev");

    let build_out = run_cairnc(
        tmp.path(),
        &[
            "build",
            approval.to_str().unwrap(),
            guard.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&build_out, "cairnc build --emit-rust pa approval+guard");
    let json = parse_single_json_line(&build_out);

    let rust_path = out_dir.join("cairn_verified.rs");
    let rust_src = fs::read_to_string(&rust_path).expect("read cairn_verified.rs");
    assert_clean_zero_unsafe_header(&rust_src);
    assert!(rust_src.contains("pa.approval (v1)") && rust_src.contains("pa.guard (v1)"));
    let rust_sha = sha256_hex(rust_src.as_bytes());
    assert_eq!(
        json.get("rust_sha256").and_then(Json::as_str),
        Some(rust_sha.as_str())
    );

    let proof_text = fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap();
    let proof = parse_proof(&proof_text).expect("parse proof");
    assert_eq!(proof.rust_sha256.as_deref(), Some(rust_sha.as_str()));

    // Deterministic output regardless of input file order.
    let build_rev = run_cairnc(
        tmp.path(),
        &[
            "build",
            guard.to_str().unwrap(),
            approval.to_str().unwrap(),
            "--out",
            out_rev.to_str().unwrap(),
            "--emit-rust",
        ],
        None,
        None,
    );
    assert_ok(&build_rev, "cairnc build --emit-rust reversed order");
    assert_eq!(
        rust_src,
        fs::read_to_string(out_rev.join("cairn_verified.rs")).unwrap()
    );

    let rlib = compile_rust_both_editions(&rust_path, tmp.path());
    let harness = r#"
use cairn_verified::{
    PaApprovalApprovalDecision, PaApprovalApprovalState, PaApprovalRiskLevel, PaApprovalVerdict,
    PaGuardGuardAction, PaGuardGuardState, pa_approval_decide, pa_approval_evaluate, pa_guard_step,
};

unsafe extern "C" {
    safe fn cairn_pa_approval__evaluate(risk: i32, denied_match: bool, allowed_match: bool) -> i32;
    safe fn cairn_pa_approval__decide(state: i32, decision: i32, expired: bool) -> i32;
    safe fn cairn_pa_guard__step(guard: i32, action: i32, req_state: i32, same_id: bool, blank_id: bool) -> i32;
}

fn main() {
    for d in 0..3 {
        assert_eq!(PaApprovalRiskLevel::from_i32(d).unwrap().as_i32(), d);
        assert_eq!(PaApprovalVerdict::from_i32(d).unwrap().as_i32(), d);
        assert_eq!(PaGuardGuardState::from_i32(d).unwrap().as_i32(), d);
    }
    for d in 0..4 {
        assert_eq!(PaApprovalApprovalState::from_i32(d).unwrap().as_i32(), d);
        assert_eq!(PaGuardGuardAction::from_i32(d).unwrap().as_i32(), d);
    }
    for d in 0..2 {
        assert_eq!(PaApprovalApprovalDecision::from_i32(d).unwrap().as_i32(), d);
    }
    assert_eq!(PaApprovalRiskLevel::from_i32(-1), None);
    assert_eq!(PaApprovalRiskLevel::from_i32(3), None);
    assert_eq!(PaApprovalRiskLevel::from_i32(i32::MAX), None);
    assert_eq!(PaGuardGuardAction::from_i32(4), None);

    let mut eval_cases = 0u32;
    for r in 0..3 {
        let risk = PaApprovalRiskLevel::from_i32(r).unwrap();
        for denied in [false, true] {
            for allowed in [false, true] {
                let got_rs = pa_approval_evaluate(risk, denied, allowed).as_i32();
                let got_ll = cairn_pa_approval__evaluate(r, denied, allowed);
                assert_eq!(got_rs, got_ll, "evaluate({r}, {denied}, {allowed})");
                eval_cases += 1;
            }
        }
    }
    assert_eq!(eval_cases, 12);

    let mut decide_cases = 0u32;
    for s in 0..4 {
        let state = PaApprovalApprovalState::from_i32(s).unwrap();
        for d in 0..2 {
            let dec = PaApprovalApprovalDecision::from_i32(d).unwrap();
            for expired in [false, true] {
                let got_rs = pa_approval_decide(state, dec, expired).as_i32();
                let got_ll = cairn_pa_approval__decide(s, d, expired);
                assert_eq!(got_rs, got_ll, "decide({s}, {d}, {expired})");
                decide_cases += 1;
            }
        }
    }
    assert_eq!(decide_cases, 16);

    let mut step_cases = 0u32;
    for g in 0..3 {
        let guard = PaGuardGuardState::from_i32(g).unwrap();
        for a in 0..4 {
            let action = PaGuardGuardAction::from_i32(a).unwrap();
            for rs in 0..4 {
                let req_state = PaApprovalApprovalState::from_i32(rs).unwrap();
                for same_id in [false, true] {
                    for blank_id in [false, true] {
                        let got_rs = pa_guard_step(guard, action, req_state, same_id, blank_id).as_i32();
                        let got_ll = cairn_pa_guard__step(g, a, rs, same_id, blank_id);
                        assert_eq!(got_rs, got_ll, "step({g}, {a}, {rs}, {same_id}, {blank_id})");
                        step_cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(step_cases, 192);
}
"#;
    run_parity_harness(tmp.path(), &out_dir, &rlib, harness);

    let pv = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            out_dir.join("cairn.proof.json").to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            pa_dir.to_str().unwrap(),
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&pv, "cairnc proof verify pa approval+guard");
    let pv_json = parse_single_json_line(&pv);
    assert_eq!(pv_json.get("ok"), Some(&Json::Bool(true)));
}

#[test]
fn struct_repeat_reassign_wrapping_parity_with_llvm() {
    let tmp = TempDir::new("struct_repeat");
    let src_path = tmp.path().join("kernel.ca");
    let out_dir = tmp.path().join("out");
    let ca = r#"
unit demo.kernel v1

type Mode = Zero | AddOne | SubOne
type Tiny = { ok: bool, code: i32 }
type Mid = { mode: Mode, count: i32, bump: bool, clamp: bool }
type Wide = { mode: Mode, a: i32, b: i32, c: i32, d: i32 }

op wrap_math(x: i32) -> i32
  budget mem <= 64B, steps <= 32
  trace forbid io
{
  let y: i32 = -x;
  if x == -2147483647 - 1 {
    return y - 1;
  }
  x = x + 1;
  return x + y;
}

op repeat_return() -> i32
  budget mem <= 16B, steps <= 16
  trace forbid io
{
  repeat 1 {
    return 7;
  }
}

op step_mid(in: Mid) -> Tiny
  budget mem <= 128B, steps <= 128
  trace forbid io
{
  if in == Mid { mode: Zero, count: 0, bump: false, clamp: false } {
    return Tiny { code: 42, ok: true };
  }
  let acc: i32 = in.count;
  repeat 0 {
    acc = acc + 99;
  }
  repeat 3 {
    if in.mode == Mode.AddOne {
      acc = acc + 1;
    } else {
      if in.mode == Mode.SubOne {
        acc = acc - 1;
      }
    }
  }
  if in.bump {
    acc = wrap_math(acc);
  }
  if in.clamp && acc < 0 {
    acc = 0;
  }
  return Tiny { code: acc, ok: acc >= 0 };
}

op shift_wide(w: Wide) -> Wide
  budget mem <= 128B, steps <= 64
  trace forbid io
{
  let cur: i32 = w.a;
  repeat 2 {
    if w.mode == AddOne {
      cur = cur + 1;
    } else {
      if w.mode == SubOne {
        cur = cur - 1;
      }
    }
  }
  return Wide { d: w.d + 1, c: -w.c, b: w.b - 1, a: cur, mode: w.mode };
}
"#;
    fs::write(&src_path, ca).unwrap();

    let build_out = run_cairnc(
        tmp.path(),
        &[
            "build",
            src_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(
        &build_out,
        "cairnc build --emit-rust struct+repeat+reassign",
    );

    let rust_path = out_dir.join("cairn_verified.rs");
    let rust_src = fs::read_to_string(&rust_path).unwrap();
    assert_clean_zero_unsafe_header(&rust_src);
    assert!(rust_src.contains("for _ in 0..3u32 {"));
    assert!(rust_src.contains("for _ in 0..0u32 {"));
    assert!(rust_src.contains("} else if "));
    assert!(rust_src.contains("r#in: DemoKernelMid"));
    assert!(rust_src.contains(".wrapping_add(") && rust_src.contains(".wrapping_sub("));
    assert!(rust_src.contains(".wrapping_neg()"));

    let rlib = compile_rust_both_editions(&rust_path, tmp.path());
    let harness = r#"
use cairn_verified::{
    DemoKernelMid, DemoKernelMode, DemoKernelTiny, DemoKernelWide,
    demo_kernel_repeat_return, demo_kernel_shift_wide, demo_kernel_step_mid, demo_kernel_wrap_math,
};

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CTiny {
    ok: bool,
    code: i32,
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CMid {
    mode: i32,
    count: i32,
    bump: bool,
    clamp: bool,
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CWide {
    mode: i32,
    a: i32,
    b: i32,
    c: i32,
    d: i32,
}

unsafe extern "C" {
    safe fn cairn_demo_kernel__wrap_math(x: i32) -> i32;
    safe fn cairn_demo_kernel__repeat_return() -> i32;
    safe fn cairn_demo_kernel__step_mid(r#in: CMid) -> CTiny;
    safe fn cairn_demo_kernel__shift_wide(w: CWide) -> CWide;
}

fn main() {
    let bounds = [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX - 1, i32::MAX];
    assert_eq!(demo_kernel_repeat_return(), 7);
    assert_eq!(demo_kernel_repeat_return(), cairn_demo_kernel__repeat_return());

    for x in bounds {
        assert_eq!(demo_kernel_wrap_math(x), cairn_demo_kernel__wrap_math(x), "wrap_math({x})");
    }

    for m in 0..3 {
        let mode = DemoKernelMode::from_i32(m).unwrap();
        for count in bounds {
            for bump in [false, true] {
                for clamp in [false, true] {
                    let rs = demo_kernel_step_mid(DemoKernelMid { mode, count, bump, clamp });
                    let ll = cairn_demo_kernel__step_mid(CMid { mode: m, count, bump, clamp });
                    assert_eq!(
                        DemoKernelTiny { ok: ll.ok, code: ll.code },
                        rs,
                        "step_mid({m}, {count}, {bump}, {clamp})"
                    );
                }
            }
            let rs_w = demo_kernel_shift_wide(DemoKernelWide {
                mode,
                a: count,
                b: i32::MIN,
                c: count,
                d: i32::MAX,
            });
            let ll_w = cairn_demo_kernel__shift_wide(CWide {
                mode: m,
                a: count,
                b: i32::MIN,
                c: count,
                d: i32::MAX,
            });
            assert_eq!(rs_w.mode.as_i32(), ll_w.mode);
            assert_eq!((rs_w.a, rs_w.b, rs_w.c, rs_w.d), (ll_w.a, ll_w.b, ll_w.c, ll_w.d));
        }
    }
}
"#;
    run_parity_harness(tmp.path(), &out_dir, &rlib, harness);
}

#[test]
fn proof_verify_and_lock_fail_closed_on_tampered_or_missing_rust() {
    let tmp = TempDir::new("proof_tamper");
    let src = tmp.path().join("approval.ca");
    let out_dir = tmp.path().join("out");
    let lock_path = tmp.path().join("cairn.lock.json");
    let fake_bin = tmp.path().join("fake_bin");
    let fake_log = tmp.path().join("fake.log");
    fs::copy(repo_root().join("examples/pa/approval.ca"), &src).unwrap();
    install_failing_toolchain_shims(&fake_bin);

    // 1. Build with --emit-rust --lock.
    let build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "approval.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&build, "build with --emit-rust --lock");
    let rust_path = out_dir.join("cairn_verified.rs");
    let orig_rust = fs::read(&rust_path).unwrap();
    let proof_path = out_dir.join("cairn.proof.json");
    let orig_proof = fs::read_to_string(&proof_path).unwrap();
    let lock_text = fs::read_to_string(&lock_path).unwrap();
    assert!(lock_text.contains("\"rust_sha256\""));

    // 2. Cache hit without invoking compilers.
    let hit = run_cairnc(
        tmp.path(),
        &[
            "build",
            "approval.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--emit-rust",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_ok(&hit, "lock cache hit");
    assert_eq!(
        parse_single_json_line(&hit).get("cache_hit"),
        Some(&Json::Bool(true))
    );
    let v_ok = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "approval.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_ok(&v_ok, "verify --lock");
    assert!(!fake_log.exists() || fs::read_to_string(&fake_log).unwrap().is_empty());

    // 3. Tamper out/cairn_verified.rs => proof verify exits 5 (proof), verify --lock exits 5 (lock).
    let mut bad_rust = orig_rust.clone();
    bad_rust.extend_from_slice(b"\n// tampered\n");
    fs::write(&rust_path, &bad_rust).unwrap();

    assert!(matches!(
        verify_proof(&proof_path, &out_dir, tmp.path()).unwrap(),
        ProofStatus::DigestMismatch {
            field: ProofField::RustModule,
            ..
        }
    ));
    let pv_tamper = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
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
    assert_eq!(pv_tamper.status.code(), Some(5));
    let jt = parse_single_json_line(&pv_tamper);
    assert_eq!(jt.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(jt.get("kind").and_then(Json::as_str), Some("proof"));

    let v_tamper = run_cairnc(
        tmp.path(),
        &[
            "verify",
            "approval.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
        Some(&fake_bin),
        Some(&fake_log),
    );
    assert_eq!(v_tamper.status.code(), Some(5));
    assert_eq!(
        parse_single_json_line(&v_tamper)
            .get("kind")
            .and_then(Json::as_str),
        Some("lock")
    );

    // 4. Delete out/cairn_verified.rs => MissingArtifact and exit 5 (proof).
    fs::remove_file(&rust_path).unwrap();
    assert!(matches!(
        verify_proof(&proof_path, &out_dir, tmp.path()).unwrap(),
        ProofStatus::MissingArtifact { .. }
    ));
    let pv_missing = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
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
    assert_eq!(pv_missing.status.code(), Some(5));
    assert_eq!(
        parse_single_json_line(&pv_missing)
            .get("kind")
            .and_then(Json::as_str),
        Some("proof")
    );

    // 5. Forged rust_sha256 matching tampered file is still caught by regeneration.
    fs::write(&rust_path, &bad_rust).unwrap();
    let bad_sha = sha256_hex(&bad_rust);
    let mut entries = parse_json(&orig_proof)
        .unwrap()
        .as_object()
        .unwrap()
        .to_vec();
    for (k, v) in &mut entries {
        if k == "rust_sha256" {
            *v = Json::String(bad_sha.clone());
        }
    }
    fs::write(&proof_path, Json::Object(entries).to_json()).unwrap();
    let pv_forged = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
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
    assert_eq!(pv_forged.status.code(), Some(5));
    assert_eq!(
        parse_single_json_line(&pv_forged)
            .get("kind")
            .and_then(Json::as_str),
        Some("proof")
    );

    // 6. Backwards compatibility without --emit-rust, then lock upgrades when --emit-rust is requested.
    let no_rust_out = tmp.path().join("no_rust_out");
    let no_rust_lock = tmp.path().join("no_rust.lock.json");
    let build_no_rust = run_cairnc(
        tmp.path(),
        &[
            "build",
            "approval.ca",
            "--out",
            no_rust_out.to_str().unwrap(),
            "--lock",
            no_rust_lock.to_str().unwrap(),
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&build_no_rust, "build without --emit-rust");
    assert!(!no_rust_out.join("cairn_verified.rs").exists());
    assert!(
        !fs::read_to_string(no_rust_out.join("cairn.proof.json"))
            .unwrap()
            .contains("rust_sha256")
    );
    assert!(
        !fs::read_to_string(&no_rust_lock)
            .unwrap()
            .contains("rust_sha256")
    );
    let pv_no_rust = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            no_rust_out.join("cairn.proof.json").to_str().unwrap(),
            "--out",
            no_rust_out.to_str().unwrap(),
            "--source-root",
            ".",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&pv_no_rust, "proof verify without rust_sha256");

    let upgrade = run_cairnc(
        tmp.path(),
        &[
            "build",
            "approval.ca",
            "--out",
            no_rust_out.to_str().unwrap(),
            "--lock",
            no_rust_lock.to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&upgrade, "upgrade lock with --emit-rust");
    let up_json = parse_single_json_line(&upgrade);
    assert_eq!(up_json.get("cache_hit"), Some(&Json::Bool(false)));
    assert!(no_rust_out.join("cairn_verified.rs").exists());
    assert!(
        fs::read_to_string(&no_rust_lock)
            .unwrap()
            .contains("\"rust_sha256\"")
    );
}

#[test]
fn rejects_extern_ops_and_failed_verification_writes_no_rust() {
    let ext_c_prog = check_program(vec![
        parse_unit(
            r#"
unit extc v1
op extern "c" ext_fn as "c_ext_fn"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
"#,
        )
        .unwrap(),
    ])
    .unwrap();
    let err_c = emit_rust_module(&ext_c_prog).expect_err("extern c must fail");
    assert!(
        err_c.contains("extern \"c\"") && err_c.contains("c_ext_fn"),
        "got: {err_c}"
    );

    let ext_exec_prog = check_program(vec![
        parse_unit(
            r#"
unit extx v1
op extern "exec" run_true as "/bin/true"() -> i32
  budget mem <= 0B, steps <= 4
"#,
        )
        .unwrap(),
    ])
    .unwrap();
    let err_exec = emit_rust_module(&ext_exec_prog).expect_err("extern exec must fail");
    assert!(
        err_exec.contains("extern \"exec\"") && err_exec.contains("/bin/true"),
        "got: {err_exec}"
    );

    let tmp = TempDir::new("fail_closed");
    let ext_ca = tmp.path().join("extc.ca");
    let ext_out = tmp.path().join("ext_out");
    fs::write(
        &ext_ca,
        r#"
unit extc v1
op extern "c" ext_fn as "c_ext_fn"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
"#,
    )
    .unwrap();
    let ext_cli = run_cairnc(
        tmp.path(),
        &[
            "build",
            "extc.ca",
            "--out",
            ext_out.to_str().unwrap(),
            "--allow-extern-stubs",
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(ext_cli.status.code(), Some(4));
    assert_eq!(
        parse_single_json_line(&ext_cli)
            .get("kind")
            .and_then(Json::as_str),
        Some("verify")
    );
    assert!(!ext_out.join("cairn_verified.rs").exists());
    assert!(!ext_out.join("cairn.proof.json").exists());

    // Failing rule removes pre-existing stale cairn_verified.rs and writes neither artifact.
    let bad_ca = tmp.path().join("bad.ca");
    let bad_out = tmp.path().join("bad_out");
    fs::create_dir_all(&bad_out).unwrap();
    fs::write(bad_out.join("cairn_verified.rs"), "// stale\n").unwrap();
    fs::write(
        &bad_ca,
        r#"
unit bad v1
op always_bad(x: bool) -> bool
  budget mem <= 0B, steps <= 4
  rule when x == true => out == false
{
  return x;
}
"#,
    )
    .unwrap();
    let bad_cli = run_cairnc(
        tmp.path(),
        &[
            "build",
            "bad.ca",
            "--out",
            bad_out.to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_eq!(bad_cli.status.code(), Some(4));
    assert!(!bad_out.join("cairn_verified.rs").exists());
    assert!(!bad_out.join("cairn.proof.json").exists());
}

fn compile_rust_lib_strict(dir: &Path, src: &str, stem: &str) -> PathBuf {
    let rs = dir.join(format!("{stem}.rs"));
    let rlib = dir.join(format!("lib{stem}.rlib"));
    fs::write(&rs, src).expect("write rust source");
    let out = Command::new(find_rustc())
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            "--crate-name",
            stem,
            "-D",
            "warnings",
        ])
        .arg(&rs)
        .arg("-o")
        .arg(&rlib)
        .output()
        .expect("spawn rustc");
    assert_ok(&out, &format!("rustc -D warnings on {stem}.rs"));
    rlib
}

#[test]
fn rust_emitter_unused_param_prefix_never_collides_with_other_params() {
    let src = r#"
unit rust.unused_params v1
op f(p: i32, _p: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
{
  return _p;
}
op both_unused(p: i32, _p: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
{
  return 1;
}
"#;
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let emitted = emit_rust_module(&prog).expect("emit rust");
    let tmp = TempDir::new("unused_param_prefix");
    compile_rust_lib_strict(tmp.path(), &emitted, "cairn_verified");
}

#[test]
fn rust_emitter_omits_div_rem_helpers_only_referenced_by_dead_statements() {
    let src = r#"
unit rust.dead_div v1
op dead(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  let unused: i32 = x / 2;
  let unused_rem: i32 = x % 3;
  return x + 1;
}
op live(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return x / 2;
}
"#;
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let emitted = emit_rust_module(&prog).expect("emit rust");
    assert!(
        emitted.contains("fn cairn_i32_div("),
        "live division must retain the helper:\n{emitted}"
    );
    assert!(
        !emitted.contains("fn cairn_i32_rem("),
        "dead-only remainder must not emit an unused helper:\n{emitted}"
    );
    let tmp = TempDir::new("dead_div_helpers");
    compile_rust_lib_strict(tmp.path(), &emitted, "cairn_verified");
}

#[test]
fn emit_rust_preserves_elseif_tail_and_identity_cast_precedence() {
    let src = r#"
unit emit_soundness v1

op branch_partial_return(c1: bool, c2: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  let x: i32 = 0;
  if c1 {
    x = x + 1;
  } else if c2 {
    return 2;
  } else {
    return 3;
  }
  return x;
}

op chain_all_return(c1: bool, c2: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  if c1 {
    return 10;
  } else if c2 {
    return 20;
  } else {
    return 30;
  }
}

op identity_cast_prec() -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return i32(-1) + 2;
}
"#;
    let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
    let emitted = emit_rust_module(&prog).expect("emit rust");
    let tmp = TempDir::new("emit_soundness");
    let rs_path = tmp.path().join("gen.rs");
    let harness_path = tmp.path().join("main.rs");
    let bin_path = tmp.path().join("run");
    fs::write(&rs_path, &emitted).unwrap();
    fs::write(
        &harness_path,
        r#"
#[allow(dead_code)]
mod gen;
fn main() {
    assert_eq!(gen::emit_soundness_branch_partial_return(true, false), 1);
    assert_eq!(gen::emit_soundness_branch_partial_return(false, true), 2);
    assert_eq!(gen::emit_soundness_branch_partial_return(false, false), 3);
    assert_eq!(gen::emit_soundness_chain_all_return(true, false), 10);
    assert_eq!(gen::emit_soundness_chain_all_return(false, true), 20);
    assert_eq!(gen::emit_soundness_chain_all_return(false, false), 30);
    assert_eq!(gen::emit_soundness_identity_cast_prec(), 1);
}
"#,
    )
    .unwrap();
    let rustc = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "-D",
            "warnings",
            harness_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("compile emitted rust");
    assert!(
        rustc.status.success(),
        "rustc failed:\n{}\nemitted:\n{emitted}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run binary");
    assert!(run.status.success(), "binary assertion failed: {:?}", run);
}

#[test]
fn shadowed_dead_reassignment_emits_no_uninitialized_unused_let() {
    let tmp = TempDir::new("shadow_dead");
    fs::write(
        tmp.path().join("shadow.ca"),
        r#"
unit shadow_dead v1
op f(c: bool) -> i32
  budget mem <= 0B, steps <= 100
{
  let a: i32 = 0;
  let b: i32 = 0;
  if c {
    let a: i32 = 7;
    a = 8;
  }
  b = a;
  return a + b;
}
"#,
    )
    .unwrap();
    let out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "shadow.ca",
            "--out",
            "out",
            "--emit-rust",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&out, "build shadowed dead reassignment with --emit-rust");
    let emitted =
        fs::read_to_string(tmp.path().join("out/cairn_verified.rs")).expect("read emitted rust");
    assert!(
        !emitted.contains("let a: i32;"),
        "dead shadowed assignment must not emit an uninitialized `let`:\n{emitted}"
    );
    compile_rust_both_editions(&tmp.path().join("out/cairn_verified.rs"), tmp.path());
}

#[test]
fn rust_emit_clippy_clean_shorthand_collapsible_if_and_needless_bool() {
    let tmp = TempDir::new("rust_clippy_clean");
    fs::write(
        tmp.path().join("clean.ca"),
        r#"unit clippy_clean v1

type Verdict = { should_evict: bool, count: i32, r_code: i32 }

op make_verdict(should_evict: bool, count: i32) -> Verdict
  budget auto
{
  let r_code: i32 = count + 1;
  return Verdict { should_evict: should_evict, count: count, r_code: r_code };
}

op make_shadowed(should_evict: bool, count: i32) -> Verdict
  budget auto
{
  let mut x: i32 = count;
  if should_evict {
    let count: i32 = count + 2;
    x = count;
  }
  return Verdict { should_evict: should_evict, count: x, r_code: count };
}

type Collision = { clippy_clean_make_verdict: i32 }

op renamed_field(clippy_clean_make_verdict: i32) -> Collision
  budget auto
{
  return Collision { clippy_clean_make_verdict: clippy_clean_make_verdict };
}

op early_bool(guard: bool, a: bool, b: bool) -> bool
  budget auto
{
  if guard {
    if a || b { return true; }
    return false;
  }
  return b;
}

op nested_guard(a: bool, b: bool, c: bool, d: bool) -> i32
  budget auto
{
  if a || d {
    if b {
      if c || d {
        return 42;
      }
    }
  }
  return 0;
}

op needless_bool_false_true(a: bool, b: bool) -> bool
  budget auto
{
  if a || b {
    return false;
  }
  return true;
}

op needless_bool_true_false(a: bool, b: bool) -> bool
  budget auto
{
  if a && b {
    return true;
  } else {
    return false;
  }
}

op needless_bool_neg_cond(a: bool) -> bool
  budget auto
{
  if !a {
    return false;
  }
  return true;
}

op needless_bool_nested(a: bool, b: bool) -> bool
  budget auto
{
  if a {
    if b {
      return false;
    }
  }
  return true;
}
"#,
    )
    .unwrap();
    let out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "clean.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(
        &out,
        "build clippy_clean --emit-rust --fast --verify-emitted",
    );
    let rust_path = tmp.path().join("out/cairn_verified.rs");
    let emitted = fs::read_to_string(&rust_path).unwrap();
    assert!(
        emitted.contains("ClippyCleanVerdict { should_evict, count, r_code }"),
        "expected struct field shorthand:\n{emitted}"
    );
    assert!(
        !emitted.contains("should_evict: should_evict"),
        "redundant field name must not appear:\n{emitted}"
    );
    assert!(
        emitted.contains("if (a || d) && b && (c || d) {"),
        "expected collapsed 3-deep if preserving || precedence:\n{emitted}"
    );
    assert!(
        emitted.contains("!(a || b)") && !emitted.contains("return false;"),
        "expected simplified needless_bool returns:\n{emitted}"
    );
    compile_rust_both_editions(&rust_path, tmp.path());

    assert!(
        emitted.contains("clippy_clean_make_verdict: cairn_l_clippy_clean_make_verdict"),
        "{emitted}"
    );
    assert!(emitted.contains("return a || b;"), "{emitted}");
    assert!(emitted.contains("!(a && b)"), "{emitted}");
    match Command::new("clippy-driver")
        .args(["--edition=2024", "--crate-type=lib", "--deny", "warnings"])
        .arg(&rust_path)
        .arg("--out-dir")
        .arg(tmp.path())
        .output()
    {
        Ok(out) => assert_ok(&out, "clippy-driver --deny warnings"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("failed to run clippy-driver: {e}"),
    }

    // Verify self-bootstrap rust_sha256 remains byte-for-byte identical.
    let self_ver = run_cairnc(&repo_root(), &["self-verify", "--json"], None, None);
    assert_ok(&self_ver, "self-verify zero drift");
    let self_stdout = String::from_utf8_lossy(&self_ver.stdout);
    assert!(
        self_stdout.contains("555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae"),
        "self-bootstrap rust_sha256 drifted: {self_stdout}"
    );
}

#[test]
fn rust_emit_clippy_clean_fold_edges_and_comparison_negation() {
    let tmp = TempDir::new("rust_clippy_fold_edges");
    fs::write(
        tmp.path().join("fold_edges.ca"),
        r#"unit clippy_fold_edges v1

op hot(x: i32) -> i32
  budget auto
{
  return x + 1;
}

op tail_eq(a: i32, b: i32) -> bool
  budget auto
{
  if a == b {
    return false;
  }
  return true;
}

op tail_ne(a: i32, b: i32) -> bool
  budget auto
{
  if a != b {
    return false;
  }
  return true;
}

op tail_lt(a: i32, b: i32) -> bool
  budget auto
{
  if a < b {
    return true;
  }
  return false;
}

op tail_ge(a: i32, b: i32) -> bool
  budget auto
{
  if a >= b {
    return false;
  }
  return true;
}

op tail_gt(a: i32, b: i32) -> bool
  budget auto
{
  if a > b {
    return false;
  }
  return true;
}

op tail_le(a: i32, b: i32) -> bool
  budget auto
{
  if a <= b {
    return true;
  }
  return false;
}

op early_cmp(guard: bool, a: i32, b: i32, out: bool) -> bool
  budget auto
{
  if guard {
    if a == b {
      return false;
    }
    return true;
  }
  return out;
}

op nested_or_cmp(a: bool, b: bool, x: i32, y: i32) -> bool
  budget auto
{
  if a {
    if b || x < y {
      return false;
    }
  }
  return true;
}

op nb_call_cond(a: i32) -> bool
  budget auto
{
  if hot(a) > 0 {
    return false;
  }
  return true;
}

op no_fold_multi(a: bool, x: i32) -> bool
  budget auto
{
  if a {
    let y: i32 = hot(x);
    return false;
  }
  return true;
}

op no_fold_else(a: bool, x: i32, out: bool) -> bool
  budget auto
{
  if a {
    return false;
  } else {
    let y: i32 = hot(x);
    if y > 0 {
      return true;
    }
  }
  return out;
}
"#,
    )
    .unwrap();
    let out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "fold_edges.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&out, "build fold_edges --emit-rust --fast --verify-emitted");
    let rust_path = tmp.path().join("out/cairn_verified.rs");
    let emitted = fs::read_to_string(&rust_path).unwrap();

    let fn_block = |name: &str| -> &str {
        let start = emitted
            .find(&format!("pub fn {name}("))
            .unwrap_or_else(|| panic!("missing fn {name}:\n{emitted}"));
        let rest = &emitted[start..];
        let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
        &rest[..end]
    };

    let tail_eq = fn_block("clippy_fold_edges_tail_eq");
    assert!(tail_eq.contains("a != b"), "{tail_eq}");
    assert!(!tail_eq.contains("return "), "{tail_eq}");

    let tail_ne = fn_block("clippy_fold_edges_tail_ne");
    assert!(tail_ne.contains("a == b"), "{tail_ne}");
    assert!(!tail_ne.contains("return "), "{tail_ne}");

    let tail_lt = fn_block("clippy_fold_edges_tail_lt");
    assert!(tail_lt.contains("a < b"), "{tail_lt}");

    let tail_ge = fn_block("clippy_fold_edges_tail_ge");
    assert!(tail_ge.contains("a < b"), "{tail_ge}");
    assert!(!tail_ge.contains("!(a >= b)"), "{tail_ge}");

    let tail_gt = fn_block("clippy_fold_edges_tail_gt");
    assert!(tail_gt.contains("a <= b"), "{tail_gt}");

    let tail_le = fn_block("clippy_fold_edges_tail_le");
    assert!(tail_le.contains("a <= b"), "{tail_le}");

    let early_cmp = fn_block("clippy_fold_edges_early_cmp");
    assert!(early_cmp.contains("return a != b;"), "{early_cmp}");

    let nested = fn_block("clippy_fold_edges_nested_or_cmp");
    assert!(
        nested.contains("!(a && (b || x < y))"),
        "collapsed nested if must preserve || precedence:\n{nested}"
    );

    let call_cond = fn_block("clippy_fold_edges_nb_call_cond");
    assert!(call_cond.contains("hot(a) <= 0i32"), "{call_cond}");

    let no_fold_multi = fn_block("clippy_fold_edges_no_fold_multi");
    assert!(
        no_fold_multi.contains("if a {") && no_fold_multi.contains("return false;"),
        "multi-statement then body must not fold:\n{no_fold_multi}"
    );

    let no_fold_else = fn_block("clippy_fold_edges_no_fold_else");
    assert!(
        no_fold_else.contains("} else {") && no_fold_else.contains("return true;"),
        "non-bool else body must not fold:\n{no_fold_else}"
    );

    compile_rust_both_editions(&rust_path, tmp.path());
    match Command::new("clippy-driver")
        .args(["--edition=2024", "--crate-type=lib", "--deny", "warnings"])
        .arg(&rust_path)
        .arg("--out-dir")
        .arg(tmp.path())
        .output()
    {
        Ok(out) => assert_ok(&out, "clippy-driver --deny warnings (fold_edges)"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("failed to run clippy-driver: {e}"),
    }
}

fn run_clippy_lib_if_present(rust_path: &Path, out_dir: &Path, label: &str) {
    match Command::new("clippy-driver")
        .args(["--crate-type=lib", "--edition=2024", "-D", "warnings"])
        .arg(rust_path)
        .arg("--out-dir")
        .arg(out_dir)
        .output()
    {
        Ok(out) => assert_ok(&out, label),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("failed to run clippy-driver: {e}"),
    }
}

#[test]
fn rust_emit_late_init_folding_builtins_if_match_and_mut() {
    let tmp = TempDir::new("rust_late_init_fold");
    fs::write(
        tmp.path().join("late_init.ca"),
        r#"unit late_init v1

type Mode = Alpha | Beta | Gamma | Delta

op uadd_sat_op(a: i64, b: i64) -> i64
  budget auto
{
  return i64_uadd_sat(a, b);
}

op usub_sat_op(a: i64, b: i64) -> i64
  budget auto
{
  return i64_usub_sat(a, b);
}

op add_sat_op(a: i64, b: i64) -> i64
  budget auto
{
  return i64_add_sat(a, b);
}

op sub_sat_op(a: i64, b: i64) -> i64
  budget auto
{
  return i64_sub_sat(a, b);
}

op abs_sat_op(a: i64) -> i64
  budget auto
{
  return i64_abs_sat(a);
}

op clamp_i64_op(x: i64, lo: i64, hi: i64) -> i64
  budget auto
{
  return i64_clamp(x, lo, hi);
}

op clamp_i32_op(x: i32, lo: i32, hi: i32) -> i32
  budget auto
{
  return i32_clamp(x, lo, hi);
}

op min_max_op(a: i64, b: i64) -> i64
  budget auto
{
  return i64_min(a, b) + i64_max(a, b);
}

op nested_if_let(c1: bool, c2: bool, a: i64, b: i64, d: i64) -> i64
  budget auto
{
  let r: i64 = if c1 { if c2 { a } else { b } } else { d };
  return r + 1i64;
}

op nested_if_cond(a: i64, b: i64, x: i64, y: i64) -> i64
  budget auto
{
  let r: i64 = if i64_uadd_sat(a, b) > 10i64 { x } else { y };
  return r + 1i64;
}

op two_hoisted_ifs(c1: bool, c2: bool, a: i64, b: i64, c: i64, d: i64) -> i64
  budget auto
{
  return (if c1 { a } else { b }) + (if c2 { c } else { d });
}

op hoisted_match_let(m: Mode, c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let r: i64 = match m {
    Alpha | Beta => if c { a } else { b },
    Gamma => a + b,
    _ => 0i64,
  };
  return r + 1i64;
}

op hoisted_match_expr(c: bool, m: Mode, a: i64, b: i64) -> i64
  budget auto
{
  return (if c { match m { Alpha => a, _ => b } } else { a - b }) + 1i64;
}

op user_imm_if(c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    x = a;
  } else {
    x = b;
  }
  return x;
}

op user_mut_if(c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let mut x: i64;
  if c {
    x = a;
  } else {
    x = b;
  }
  x = x + 1i64;
  return x;
}

op user_dead_reassign_if(c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    x = a;
  } else {
    x = b;
  }
  let y: i64 = x;
  x = 99i64;
  return y;
}

op simple_late_assign(a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  x = i64_uadd_sat(a, b);
  return x;
}

op early_ret_if_else(bad: bool, a: i64) -> i64
  budget auto
{
  let x: i64;
  if bad {
    return 0i64;
  } else {
    x = a;
  }
  return x + 1i64;
}

op early_ret_nested(c: bool, bad: bool, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    if bad {
      return 0i64;
    }
    x = a;
  } else {
    x = b;
  }
  return x + 1i64;
}

op early_ret_match(m: Mode, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  match m {
    Alpha => { return 0i64; }
    Beta => { x = a; }
    _ => { x = b; }
  }
  return x + 1i64;
}

op bool_if_expr(a: i64, c: i64) -> bool
  budget auto
{
  let b: bool = if a == c { false } else { true };
  return b;
}

op bool_elseif_expr(c1: bool, c2: bool, v: bool) -> bool
  budget auto
{
  let b: bool = if c1 { v } else if c2 { false } else { true };
  return b;
}
"#,
    )
    .unwrap();

    let out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "late_init.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&out, "build late_init --emit-rust --fast --verify-emitted");
    let rust_path = tmp.path().join("out/cairn_verified.rs");
    let emitted = fs::read_to_string(&rust_path).unwrap();
    assert_clean_zero_unsafe_header(&emitted);
    assert!(
        !emitted.contains("#[allow("),
        "must not emit #[allow(...)]:\n{emitted}"
    );
    assert!(
        emitted.contains("let __b_2: i64 = if "),
        "expected folded __b_2:\n{emitted}"
    );
    assert!(
        emitted.contains("let __b_3: i64 = if "),
        "expected folded __b_3:\n{emitted}"
    );
    assert!(
        emitted.contains("let x: i64 = if "),
        "expected immutable folded x:\n{emitted}"
    );
    assert!(
        emitted.contains("let mut x: i64 = if "),
        "expected mutable folded x:\n{emitted}"
    );
    assert!(
        emitted.contains("= match "),
        "expected folded match expression:\n{emitted}"
    );
    for forbidden in [
        "let __b_2: i64;\n    if ",
        "let __b_3: i64;\n    if ",
        "let r: i64;\n",
        "let x: i64;\n",
        "let mut x: i64;\n",
    ] {
        assert!(
            !emitted.contains(forbidden),
            "found uninitialized late-init `{forbidden}`:\n{emitted}"
        );
    }

    let rlib = compile_rust_both_editions(&rust_path, tmp.path());
    run_clippy_lib_if_present(&rust_path, tmp.path(), "clippy-driver late_init");

    let harness_rs = tmp.path().join("late_init_harness.rs");
    let harness_bin = tmp.path().join("late_init_harness");
    fs::write(
        &harness_rs,
        r#"
use cairn_verified::*;

fn main() {
    assert_eq!(late_init_uadd_sat_op(u64::MAX as i64, 1), -1);
    assert_eq!(late_init_uadd_sat_op(10, 20), 30);
    assert_eq!(late_init_uadd_sat_op(i64::MAX, 1), i64::MIN);
    assert_eq!(late_init_uadd_sat_op(-10, 20), -1);
    assert_eq!(late_init_uadd_sat_op(-10, 5), -5);

    assert_eq!(late_init_usub_sat_op(5, 10), 0);
    assert_eq!(late_init_usub_sat_op(10, 5), 5);
    assert_eq!(late_init_usub_sat_op(-1, 0), -1);
    assert_eq!(late_init_usub_sat_op(0, -1), 0);

    assert_eq!(late_init_add_sat_op(i64::MAX, 1), i64::MAX);
    assert_eq!(late_init_add_sat_op(i64::MIN, -1), i64::MIN);
    assert_eq!(late_init_add_sat_op(12, -5), 7);

    assert_eq!(late_init_sub_sat_op(i64::MIN, 1), i64::MIN);
    assert_eq!(late_init_sub_sat_op(i64::MAX, -1), i64::MAX);
    assert_eq!(late_init_abs_sat_op(i64::MIN), i64::MAX);
    assert_eq!(late_init_abs_sat_op(-5), 5);

    assert_eq!(late_init_clamp_i64_op(i64::MIN, -10, 10), -10);
    assert_eq!(late_init_clamp_i64_op(i64::MAX, -10, 10), 10);
    assert_eq!(late_init_clamp_i64_op(3, -10, 10), 3);
    assert_eq!(late_init_clamp_i32_op(-99, -10, 10), -10);
    assert_eq!(late_init_min_max_op(i64::MIN, i64::MAX), -1);

    assert_eq!(late_init_nested_if_let(true, true, 10, 20, 30), 11);
    assert_eq!(late_init_nested_if_let(true, false, 10, 20, 30), 21);
    assert_eq!(late_init_nested_if_let(false, true, 10, 20, 30), 31);

    assert_eq!(late_init_nested_if_cond(5, 6, 100, 200), 101);
    assert_eq!(late_init_nested_if_cond(5, 5, 100, 200), 201);
    assert_eq!(late_init_nested_if_cond(-1, -1, 100, 200), 201);
    assert_eq!(late_init_two_hoisted_ifs(true, false, 1, 2, 10, 20), 21);

    assert_eq!(late_init_hoisted_match_let(LateInitMode::Alpha, true, 5, 9), 6);
    assert_eq!(late_init_hoisted_match_let(LateInitMode::Beta, false, 5, 9), 10);
    assert_eq!(late_init_hoisted_match_let(LateInitMode::Gamma, false, 5, 9), 15);
    assert_eq!(late_init_hoisted_match_let(LateInitMode::Delta, true, 5, 9), 1);

    assert_eq!(late_init_hoisted_match_expr(true, LateInitMode::Alpha, 5, 9), 6);
    assert_eq!(late_init_hoisted_match_expr(true, LateInitMode::Delta, 5, 9), 10);
    assert_eq!(late_init_hoisted_match_expr(false, LateInitMode::Alpha, 5, 9), -3);

    assert_eq!(late_init_user_imm_if(true, 10, 20), 10);
    assert_eq!(late_init_user_imm_if(false, 10, 20), 20);
    assert_eq!(late_init_user_mut_if(true, 10, 20), 11);
    assert_eq!(late_init_user_mut_if(false, 10, 20), 21);
    assert_eq!(late_init_user_dead_reassign_if(true, 10, 20), 10);
    assert_eq!(late_init_simple_late_assign(i64::MAX, i64::MAX), -2);
    assert_eq!(late_init_early_ret_if_else(true, 7), 0);
    assert_eq!(late_init_early_ret_if_else(false, 7), 8);
    assert_eq!(late_init_early_ret_nested(true, true, 7, 9), 0);
    assert_eq!(late_init_early_ret_nested(true, false, 7, 9), 8);
    assert_eq!(late_init_early_ret_nested(false, true, 7, 9), 10);
    assert_eq!(late_init_early_ret_match(LateInitMode::Alpha, 7, 9), 0);
    assert_eq!(late_init_early_ret_match(LateInitMode::Beta, 7, 9), 8);
    assert_eq!(late_init_early_ret_match(LateInitMode::Gamma, 7, 9), 10);

    assert!(!late_init_bool_if_expr(3, 3));
    assert!(late_init_bool_if_expr(3, 4));
    assert!(late_init_bool_elseif_expr(true, true, true));
    assert!(!late_init_bool_elseif_expr(false, true, true));
    assert!(late_init_bool_elseif_expr(false, false, false));
}
"#,
    )
    .unwrap();
    let compile = Command::new(find_rustc())
        .args(["--edition", "2024", "-D", "warnings"])
        .arg(&harness_rs)
        .arg("--extern")
        .arg(format!("cairn_verified={}", rlib.display()))
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .expect("compile late_init harness");
    assert_ok(&compile, "compile late_init harness");
    let run = Command::new(&harness_bin)
        .output()
        .expect("run late_init harness");
    assert_ok(&run, "run late_init harness");

    // Verify self-bootstrap rust_sha256 and verified_cases remain unchanged.
    let self_ver = run_cairnc(&repo_root(), &["self-verify", "--json"], None, None);
    assert_ok(&self_ver, "self-verify zero drift (late_init)");
    let self_json = parse_single_json_line(&self_ver);
    assert_eq!(
        self_json.get("rust_sha256").and_then(Json::as_str),
        Some("555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae")
    );
    assert_eq!(
        self_json.get("verified_cases").and_then(Json::as_u64),
        Some(697)
    );
}

#[test]
fn rust_emit_late_init_nonfoldable_guards_and_shadowing() {
    let tmp = TempDir::new("rust_late_init_guards");
    fs::write(
        tmp.path().join("guards.ca"),
        r#"unit late_init_guards v1

op read_zero_in_branch(c: bool) -> i64
  budget auto
{
  let x: i64;
  if c {
    x = 1i64;
  } else {
    x = x + 1i64;
  }
  return x;
}

op assign_and_read_before_early_ret(c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    x = a;
    if x < 0i64 {
      return x;
    }
    x = x + 1i64;
  } else {
    x = b;
  }
  return x;
}

op non_exhaustive_if(c: bool, a: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    x = a;
  }
  return x;
}

op same_block_shadow(c: bool, a: i64, b: i64) -> i64
  budget auto
{
  let x: i64 = a;
  let y: i64 = x;
  let x: i64;
  if c {
    x = b;
  } else {
    x = a + 1i64;
  }
  return x + y;
}

op inner_branch_shadow(c: bool, a: i64) -> i64
  budget auto
{
  let x: i64;
  if c {
    let x: i64 = 9i64;
    return x;
  } else {
    x = a;
  }
  return x;
}
"#,
    )
    .unwrap();

    let out = run_cairnc(
        tmp.path(),
        &[
            "build",
            "guards.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
        None,
        None,
    );
    assert_ok(&out, "build guards --emit-rust --fast --verify-emitted");
    let rust_path = tmp.path().join("out/cairn_verified.rs");
    let emitted = fs::read_to_string(&rust_path).unwrap();
    assert_clean_zero_unsafe_header(&emitted);

    let fn_block = |name: &str| -> &str {
        let start = emitted
            .find(&format!("pub fn {name}("))
            .unwrap_or_else(|| panic!("missing fn {name}:\n{emitted}"));
        let rest = &emitted[start..];
        let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
        &rest[..end]
    };

    let read_zero = fn_block("late_init_guards_read_zero_in_branch");
    assert!(
        read_zero.contains("let mut x: i64 = 0i64;"),
        "branch reading initial zero must keep zero init:\n{read_zero}"
    );
    let non_exh = fn_block("late_init_guards_non_exhaustive_if");
    assert!(
        non_exh.contains("let mut x: i64 = 0i64;"),
        "non-exhaustive if reading default zero must keep zero init:\n{non_exh}"
    );
    let shadow = fn_block("late_init_guards_same_block_shadow");
    assert!(
        shadow.contains("let x: i64 = a;")
            && shadow.contains("let y: i64 = x;")
            && shadow.contains("let x: i64 = if c {"),
        "outer shadow must be preserved while inner late-init folds:\n{shadow}"
    );
    let inner_shadow = fn_block("late_init_guards_inner_branch_shadow");
    assert!(
        inner_shadow.contains("let x: i64 = if c {"),
        "diverging branch that only shadows x must still fold cleanly:\n{inner_shadow}"
    );

    let rlib = compile_rust_both_editions(&rust_path, tmp.path());
    run_clippy_lib_if_present(&rust_path, tmp.path(), "clippy-driver late_init_guards");

    let harness_rs = tmp.path().join("guards_harness.rs");
    let harness_bin = tmp.path().join("guards_harness");
    fs::write(
        &harness_rs,
        r#"
use cairn_verified::*;

fn main() {
    assert_eq!(late_init_guards_read_zero_in_branch(true), 1);
    assert_eq!(late_init_guards_read_zero_in_branch(false), 1);
    assert_eq!(late_init_guards_assign_and_read_before_early_ret(true, -5, 9), -5);
    assert_eq!(late_init_guards_assign_and_read_before_early_ret(true, 5, 9), 6);
    assert_eq!(late_init_guards_assign_and_read_before_early_ret(false, 5, 9), 9);
    assert_eq!(late_init_guards_non_exhaustive_if(true, 42), 42);
    assert_eq!(late_init_guards_non_exhaustive_if(false, 42), 0);
    assert_eq!(late_init_guards_same_block_shadow(true, 10, 20), 30);
    assert_eq!(late_init_guards_same_block_shadow(false, 10, 20), 21);
    assert_eq!(late_init_guards_inner_branch_shadow(true, 3), 9);
    assert_eq!(late_init_guards_inner_branch_shadow(false, 3), 3);
}
"#,
    )
    .unwrap();
    let compile = Command::new(find_rustc())
        .args(["--edition", "2024", "-D", "warnings"])
        .arg(&harness_rs)
        .arg("--extern")
        .arg(format!("cairn_verified={}", rlib.display()))
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .expect("compile guards harness");
    assert_ok(&compile, "compile guards harness");
    let run = Command::new(&harness_bin)
        .output()
        .expect("run guards harness");
    assert_ok(&run, "run guards harness");
}
