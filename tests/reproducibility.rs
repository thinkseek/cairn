//! Byte-reproducibility tests for Cairn artifacts and canonical proof ordering.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, parse_proof, verify_proof};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    ArtifactDigests, BuildOptions, ExternPolicy, artifact_digests, load_units_from_paths,
    verify_and_build, verify_and_build_with_policy,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SINGLE_UNIT_CA: &str = r#"unit repro v1

type Mode = Quiet | Loud
type Packet = { mode: Mode, flag: bool, value: i32 }

op extern "c" ext_z_sink(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op bump(p: Packet) -> i32
  budget mem <= 128B, steps <= 64
  trace forbid io
  rule when true => out >= 0
{
  let acc: i32 = 0;
  repeat 3 {
    acc = acc + 1;
  }
  if p.flag && p.value > 0 && p.value < 1000 {
    return acc + p.value;
  }
  return acc;
}
"#;

const ZEBRA_BASE_CA: &str = r#"unit zebra_base v1

type Kind = Alpha | Beta
type Boxed = { kind: Kind, n: i32 }

op extern "c" z_ext_hook(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op make_val(b: Boxed) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  if b.n < 0 {
    return 0;
  }
  return b.n;
}
"#;

const ALPHA_APP_CA: &str = r#"unit alpha_app v1
uses zebra_base

op extern "c" a_ext_hook(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0

op run(b: Boxed) -> i32
  budget mem <= 128B, steps <= 32
  trace forbid io
  rule when true => out >= 0
{
  let v: i32 = zebra_base.make_val(b);
  return v;
}
"#;

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("cairn-repro-{label}-{}-{seq}", std::process::id()));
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

fn build_paths(paths: &[PathBuf], out_dir: &Path, extern_inputs: Vec<PathBuf>) -> ArtifactDigests {
    let (units, source_digests) = load_units_from_paths(paths).expect("load units");
    let prog = check_program(units).expect("check program");
    let policy = if extern_inputs.is_empty() {
        ExternPolicy::AllowStubs
    } else {
        ExternPolicy::RequireReal
    };
    verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.to_path_buf(),
            extern_inputs,
            source_digests,
        },
        policy,
    )
    .expect("verify_and_build_with_policy must succeed");
    artifact_digests(out_dir).expect("artifact_digests must succeed")
}

fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
}

fn find_on_path(name: &str) -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    for dir in env::split_paths(&path) {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn env_flag_enabled(name: &str) -> bool {
    env::var(name)
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"))
}

fn write_executable(path: &Path, contents: &str) {
    fs::write(path, contents).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

fn sh_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\"'\"'"))
}

#[test]
fn identical_source_in_two_temp_dirs_yields_identical_digests_and_no_path_leaks() {
    let dir_a = TempDir::new("a");
    let dir_b = TempDir::new("longer_distinct_dir_b");
    let src_a = dir_a.path().join("repro.ca");
    let src_b = dir_b.path().join("repro.ca");
    let out_a = dir_a.path().join("out_a");
    let out_b = dir_b.path().join("out_b_longer");
    fs::write(&src_a, SINGLE_UNIT_CA).unwrap();
    fs::write(&src_b, SINGLE_UNIT_CA).unwrap();

    let (units_a, source_digests_a) = load_units_from_paths(std::slice::from_ref(&src_a)).unwrap();
    let prog_a = check_program(units_a).unwrap();
    let report_a = verify_and_build_with_policy(
        &prog_a,
        &BuildOptions {
            out_dir: out_a.clone(),
            extern_inputs: Vec::new(),
            source_digests: source_digests_a,
        },
        ExternPolicy::AllowStubs,
    )
    .unwrap();
    let digests_a = artifact_digests(&out_a).unwrap();

    let (units_b, source_digests_b) = load_units_from_paths(std::slice::from_ref(&src_b)).unwrap();
    let prog_b = check_program(units_b).unwrap();
    verify_and_build_with_policy(
        &prog_b,
        &BuildOptions {
            out_dir: out_b.clone(),
            extern_inputs: Vec::new(),
            source_digests: source_digests_b,
        },
        ExternPolicy::AllowStubs,
    )
    .unwrap();
    let digests_b = artifact_digests(&out_b).unwrap();

    assert_eq!(digests_a, digests_b);
    assert_eq!(digests_a.ir_sha256, report_a.ir_sha256);
    assert_eq!(digests_a.release_ll_sha256, report_a.release_ll_sha256);
    assert_eq!(digests_a.archive_sha256, report_a.archive_sha256);

    let pid_str = std::process::id().to_string();
    let base_a = dir_a.path().file_name().unwrap().to_string_lossy();
    let base_b = dir_b.path().file_name().unwrap().to_string_lossy();
    let full_a = dir_a.path().to_string_lossy();
    let full_b = dir_b.path().to_string_lossy();
    let forbidden = [
        full_a.as_ref(),
        full_b.as_ref(),
        base_a.as_ref(),
        base_b.as_ref(),
        pid_str.as_str(),
    ];

    for name in ["verify.ll", "release.ll", "cairn.h", "cairn.ir.json"] {
        let text_a = fs::read_to_string(out_a.join(name)).unwrap();
        let text_b = fs::read_to_string(out_b.join(name)).unwrap();
        assert_eq!(text_a, text_b, "{name} must match across directories");
        for needle in forbidden {
            assert!(
                !text_a.contains(needle),
                "{name} leaked `{needle}`:\n{text_a}"
            );
        }
    }

    for ll_name in ["verify.ll", "release.ll"] {
        let ll = fs::read_to_string(out_a.join(ll_name)).unwrap();
        assert!(
            ll.starts_with("; ModuleID = 'cairn'\n"),
            "{ll_name} missing constant ModuleID:\n{ll}"
        );
        assert!(
            ll.contains("source_filename = \"cairn\"\n"),
            "{ll_name} missing constant source_filename:\n{ll}"
        );
    }

    let archive_a = fs::read(out_a.join("libcairn.a")).unwrap();
    let archive_b = fs::read(out_b.join("libcairn.a")).unwrap();
    assert_eq!(archive_a, archive_b);
    assert!(!contains_bytes(&archive_a, base_a.as_bytes()));
    assert!(!contains_bytes(&archive_a, base_b.as_bytes()));

    let ar_t = Command::new("ar")
        .arg("t")
        .arg(out_a.join("libcairn.a"))
        .output()
        .expect("run ar t");
    assert!(ar_t.status.success());
    let members: Vec<&str> = std::str::from_utf8(&ar_t.stdout)
        .unwrap()
        .lines()
        .filter(|line| !line.starts_with("__.SYMDEF"))
        .collect();
    assert_eq!(members, vec!["release.o"]);

    assert!(matches!(
        verify_proof(&out_a.join("cairn.proof.json"), &out_a, dir_a.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof(&out_b.join("cairn.proof.json"), &out_b, dir_b.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));
}

#[test]
fn rebuild_twice_into_same_directory_keeps_all_digests_unchanged() {
    let dir = TempDir::new("same_dir");
    let src = dir.path().join("repro.ca");
    let out = dir.path().join("out");
    fs::write(&src, SINGLE_UNIT_CA).unwrap();

    let d1 = build_paths(std::slice::from_ref(&src), &out, Vec::new());
    let bytes1 = fs::read(out.join("libcairn.a")).unwrap();

    let d2 = build_paths(std::slice::from_ref(&src), &out, Vec::new());
    let bytes2 = fs::read(out.join("libcairn.a")).unwrap();

    assert_eq!(d1, d2);
    assert_eq!(d1.archive_sha256, d2.archive_sha256);
    assert_eq!(bytes1, bytes2);
}

#[test]
fn reversed_two_unit_input_order_produces_identical_artifacts_and_sorted_proof_sources() {
    let dir = TempDir::new("two_unit");
    let zebra = dir.path().join("zebra_base.ca");
    let alpha = dir.path().join("alpha_app.ca");
    fs::write(&zebra, ZEBRA_BASE_CA).unwrap();
    fs::write(&alpha, ALPHA_APP_CA).unwrap();

    let out_fwd = dir.path().join("out_fwd");
    let out_rev = dir.path().join("out_rev");
    let d_fwd = build_paths(&[zebra.clone(), alpha.clone()], &out_fwd, Vec::new());
    let d_rev = build_paths(&[alpha.clone(), zebra.clone()], &out_rev, Vec::new());
    assert_eq!(d_fwd, d_rev);

    let proof_fwd = fs::read_to_string(out_fwd.join("cairn.proof.json")).unwrap();
    let proof_rev = fs::read_to_string(out_rev.join("cairn.proof.json")).unwrap();
    assert_eq!(proof_fwd, proof_rev);

    let parsed = parse_proof(&proof_fwd).unwrap();
    let names: Vec<&str> = parsed.sources.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(names, vec!["alpha_app.ca", "zebra_base.ca"]);

    assert!(matches!(
        verify_proof(&out_fwd.join("cairn.proof.json"), &out_fwd, dir.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof(&out_rev.join("cairn.proof.json"), &out_rev, dir.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));

    // Verify paths passed with subdirectories are preserved verbatim and sorted.
    let sub_dir = dir.path().join("sub");
    fs::create_dir_all(&sub_dir).unwrap();
    fs::write(sub_dir.join("zebra_base.ca"), ZEBRA_BASE_CA).unwrap();
    fs::write(sub_dir.join("alpha_app.ca"), ALPHA_APP_CA).unwrap();
    let (units, _) = load_units_from_paths(&[zebra, alpha]).unwrap();
    let prog = check_program(units).unwrap();
    let out_sub = dir.path().join("out_sub");
    verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_sub.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![
                (
                    "sub/zebra_base.ca".to_string(),
                    sha256_hex(ZEBRA_BASE_CA.as_bytes()),
                ),
                (
                    "sub/alpha_app.ca".to_string(),
                    sha256_hex(ALPHA_APP_CA.as_bytes()),
                ),
            ],
        },
        ExternPolicy::AllowStubs,
    )
    .unwrap();
    let sub_proof =
        parse_proof(&fs::read_to_string(out_sub.join("cairn.proof.json")).unwrap()).unwrap();
    let sub_names: Vec<&str> = sub_proof.sources.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(sub_names, vec!["sub/alpha_app.ca", "sub/zebra_base.ca"]);
    assert!(matches!(
        verify_proof(&out_sub.join("cairn.proof.json"), &out_sub, dir.path()).unwrap(),
        ProofStatus::Valid { .. }
    ));
}

#[test]
fn cli_builds_from_different_working_directories_are_byte_identical() {
    let cwd_a = TempDir::new("cwd_a");
    let cwd_b = TempDir::new("cwd_longer_name_b");
    for cwd in [&cwd_a, &cwd_b] {
        fs::write(cwd.path().join("zebra_base.ca"), ZEBRA_BASE_CA).unwrap();
        fs::write(cwd.path().join("alpha_app.ca"), ALPHA_APP_CA).unwrap();
    }

    let out_a = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd_a.path())
        .args([
            "build",
            "zebra_base.ca",
            "alpha_app.ca",
            "--out",
            "out",
            "--allow-extern-stubs",
        ])
        .output()
        .expect("spawn cairnc in cwd_a");
    assert!(
        out_a.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_a.stderr)
    );

    let out_b = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd_b.path())
        .args([
            "build",
            "alpha_app.ca",
            "zebra_base.ca",
            "--out",
            "out",
            "--allow-extern-stubs",
        ])
        .output()
        .expect("spawn cairnc in cwd_b");
    assert!(
        out_b.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_b.stderr)
    );

    let d_a = artifact_digests(&cwd_a.path().join("out")).unwrap();
    let d_b = artifact_digests(&cwd_b.path().join("out")).unwrap();
    assert_eq!(d_a, d_b);

    let proof_a = fs::read_to_string(cwd_a.path().join("out/cairn.proof.json")).unwrap();
    let proof_b = fs::read_to_string(cwd_b.path().join("out/cairn.proof.json")).unwrap();
    assert_eq!(proof_a, proof_b);
}

#[test]
fn compiler_invocations_pass_repro_flags_and_ar_falls_back_to_zero_ar_date() {
    let dir = TempDir::new("shims");
    let src = dir.path().join("repro.ca");
    fs::write(&src, SINGLE_UNIT_CA).unwrap();
    let real_ar = find_on_path("ar").expect("ar must exist on PATH");
    let real_clang = find_on_path("clang");
    let old_path = env::var("PATH").unwrap_or_default();

    // Part A: verify clang invocations carry -ffile-prefix-map=<out_dir>=. and
    // -frandom-seed=cairn, and ar is called with rcsD and release.o.
    let bin_a = dir.path().join("bin_a");
    fs::create_dir_all(&bin_a).unwrap();
    let ar_log_a = dir.path().join("ar_a.log");
    let clang_log_a = dir.path().join("clang_a.log");
    write_executable(
        &bin_a.join("ar"),
        &format!(
            "#!/bin/sh\nprintf '%s\\n' \"$*\" >> {}\nexec {} \"$@\"\n",
            sh_quote(&ar_log_a.to_string_lossy()),
            sh_quote(&real_ar.to_string_lossy()),
        ),
    );
    let check_clang = !env_flag_enabled("CAIRN_FORCE_C99_FALLBACK") && real_clang.is_some();
    if let Some(clang) = &real_clang {
        write_executable(
            &bin_a.join("clang"),
            &format!(
                "#!/bin/sh\nif [ \"$1\" != \"--version\" ]; then\n  printf '%s\\n' \"$*\" >> {}\nfi\nexec {} \"$@\"\n",
                sh_quote(&clang_log_a.to_string_lossy()),
                sh_quote(&clang.to_string_lossy()),
            ),
        );
    }

    let out_a = dir.path().join("out_a");
    let status_a = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .env("PATH", format!("{}:{old_path}", bin_a.display()))
        .args([
            "build",
            src.to_str().unwrap(),
            "--out",
            out_a.to_str().unwrap(),
            "--allow-extern-stubs",
        ])
        .output()
        .expect("spawn cairnc with logging shims");
    assert!(
        status_a.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&status_a.stderr)
    );

    if check_clang {
        let clang_log = fs::read_to_string(&clang_log_a).unwrap();
        let lines: Vec<&str> = clang_log.lines().collect();
        assert!(!lines.is_empty(), "expected clang invocations");
        let expected_prefix = format!("-ffile-prefix-map={}=.", out_a.display());
        for line in lines {
            assert!(
                line.contains(&expected_prefix),
                "missing `{expected_prefix}` in clang invocation: {line}"
            );
            assert!(
                line.contains("-frandom-seed=cairn"),
                "missing `-frandom-seed=cairn` in clang invocation: {line}"
            );
        }
    }

    let ar_log = fs::read_to_string(&ar_log_a).unwrap();
    let ar_line = ar_log.lines().next().expect("expected ar invocation");
    assert!(
        ar_line.starts_with("rcsD "),
        "expected rcsD, got: {ar_line}"
    );
    assert!(
        ar_line.contains("release.o"),
        "expected release.o, got: {ar_line}"
    );

    // Part B: force `ar rcsD` failure and assert fallback uses `ar rcs` with ZERO_AR_DATE=1.
    let bin_b = dir.path().join("bin_b");
    fs::create_dir_all(&bin_b).unwrap();
    let ar_log_b = dir.path().join("ar_b.log");
    write_executable(
        &bin_b.join("ar"),
        &format!(
            "#!/bin/sh\nif [ \"$1\" = \"rcsD\" ]; then\n  printf 'rcsD-rejected\\n' >> {log}\n  exit 1\nfi\nif [ \"$1\" = \"rcs\" ]; then\n  printf 'rcs ZERO_AR_DATE=%s\\n' \"${{ZERO_AR_DATE:-}}\" >> {log}\n  if [ \"${{ZERO_AR_DATE:-}}\" != \"1\" ]; then\n    exit 2\n  fi\nfi\nexec {real_ar} \"$@\"\n",
            log = sh_quote(&ar_log_b.to_string_lossy()),
            real_ar = sh_quote(&real_ar.to_string_lossy()),
        ),
    );
    let out_b = dir.path().join("out_b");
    let status_b = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .env("PATH", format!("{}:{old_path}", bin_b.display()))
        .args([
            "build",
            src.to_str().unwrap(),
            "--out",
            out_b.to_str().unwrap(),
            "--allow-extern-stubs",
        ])
        .output()
        .expect("spawn cairnc with ar fallback shim");
    assert!(
        status_b.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&status_b.stderr)
    );
    let fallback_log = fs::read_to_string(&ar_log_b).unwrap();
    let fallback_lines: Vec<&str> = fallback_log.lines().collect();
    assert_eq!(fallback_lines, vec!["rcsD-rejected", "rcs ZERO_AR_DATE=1"]);
    assert!(artifact_digests(&out_b).is_ok());
}

#[test]
fn pa_example_build_passes_and_is_reproducible() {
    let dir = TempDir::new("pa");
    let pa_dir = repo_root().join("examples/pa");
    let approval = pa_dir.join("approval.ca");
    let tools = pa_dir.join("tools.ca");
    let guard = pa_dir.join("guard.ca");
    let ext = pa_dir.join("extern_impl.c");

    let out_1 = dir.path().join("out_1");
    let out_2 = dir.path().join("out_2");

    let (units_1, digests_1) =
        load_units_from_paths(&[approval.clone(), tools.clone(), guard.clone()]).unwrap();
    let prog_1 = check_program(units_1).unwrap();
    let rep_1 = verify_and_build(
        &prog_1,
        &BuildOptions {
            out_dir: out_1.clone(),
            extern_inputs: vec![ext.clone()],
            source_digests: digests_1,
        },
    )
    .unwrap();
    assert_eq!(rep_1.verified_cases, 295);

    let (units_2, digests_2) = load_units_from_paths(&[guard, tools, approval]).unwrap();
    let prog_2 = check_program(units_2).unwrap();
    let rep_2 = verify_and_build(
        &prog_2,
        &BuildOptions {
            out_dir: out_2.clone(),
            extern_inputs: vec![ext],
            source_digests: digests_2,
        },
    )
    .unwrap();
    assert_eq!(rep_2.verified_cases, 295);

    let d1 = artifact_digests(&out_1).unwrap();
    let d2 = artifact_digests(&out_2).unwrap();
    assert_eq!(d1, d2);

    let proof = parse_proof(&fs::read_to_string(out_1.join("cairn.proof.json")).unwrap()).unwrap();
    let names: Vec<&str> = proof.sources.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(names, vec!["approval.ca", "guard.ca", "tools.ca"]);

    assert!(matches!(
        verify_proof(&out_1.join("cairn.proof.json"), &out_1, &pa_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));
    assert!(matches!(
        verify_proof(&out_2.join("cairn.proof.json"), &out_2, &pa_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));
}

#[test]
fn artifact_digests_errors_on_missing_artifact() {
    let empty = TempDir::new("empty");
    let err = artifact_digests(empty.path()).unwrap_err();
    assert!(err.contains("cairn.ir.json"), "got: {err}");

    let built = TempDir::new("missing_archive");
    let src = built.path().join("repro.ca");
    let out = built.path().join("out");
    fs::write(&src, SINGLE_UNIT_CA).unwrap();
    let _ = build_paths(std::slice::from_ref(&src), &out, Vec::new());
    fs::remove_file(out.join("libcairn.a")).unwrap();
    let err = artifact_digests(&out).unwrap_err();
    assert!(err.contains("libcairn.a"), "got: {err}");
}

#[test]
fn llvm_ir_and_header_use_constant_module_id_and_sorted_extern_decls() {
    let prog_fwd = check_program(vec![
        parse_unit(ZEBRA_BASE_CA).unwrap(),
        parse_unit(ALPHA_APP_CA).unwrap(),
    ])
    .unwrap();
    let prog_rev = check_program(vec![
        parse_unit(ALPHA_APP_CA).unwrap(),
        parse_unit(ZEBRA_BASE_CA).unwrap(),
    ])
    .unwrap();

    for mode in [EmitMode::Verify, EmitMode::Release] {
        let ll_fwd = emit_llvm_ir(&prog_fwd, mode);
        let ll_rev = emit_llvm_ir(&prog_rev, mode);
        assert_eq!(ll_fwd, ll_rev);
        assert!(ll_fwd.starts_with("; ModuleID = 'cairn'\n"));
        assert!(ll_fwd.contains("source_filename = \"cairn\"\n"));

        let a_pos = ll_fwd
            .find("declare i32 @a_ext_hook(")
            .expect("a_ext_hook declaration");
        let z_pos = ll_fwd
            .find("declare i32 @z_ext_hook(")
            .expect("z_ext_hook declaration");
        assert!(
            a_pos < z_pos,
            "extern declarations must be sorted:\n{ll_fwd}"
        );
    }

    let h_fwd = emit_c_header(&prog_fwd);
    let h_rev = emit_c_header(&prog_rev);
    assert_eq!(h_fwd, h_rev);
}
