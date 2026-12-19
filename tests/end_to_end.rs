//! End-to-end verification tests for Cairn (`cairnc`):
//! - Full PA production specs (`approval.ca` + `tools.ca` + `guard.ca`) via LLVM
//! - Adversarial negative checks: budget violation, pure/effect violation, trace violation,
//!   and buggy foreign `extern "c"` black-box violation caught at FFI boundary
//! - Real cross-language Swift 6 FFI call into Cairn's LLVM-compiled `libcairn.a`

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::verify::{BuildOptions, load_units_from_paths, verify_and_build};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fresh_tmp(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("cairn_test_{name}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn pa_specs_compile_verify_and_link_with_swift() {
    let pa_dir = repo_root().join("examples/pa");
    let paths = vec![
        pa_dir.join("approval.ca"),
        pa_dir.join("tools.ca"),
        pa_dir.join("guard.ca"),
    ];
    let (units, digests) = load_units_from_paths(&paths).expect("parse PA .ca units");
    let prog = check_program(units).expect("static + compositional check PA units");

    let out_dir = fresh_tmp("pa_ok");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![pa_dir.join("extern_impl.c")],
            source_digests: digests,
        },
    )
    .expect("Compile == Verify must pass for PA units");

    // 12 (evaluate) + 16 (decide) + 60 (dispatch) + 192 (guard.step) = 280 exhaustive cases
    assert_eq!(report.verified_cases, 280);
    assert!(report.archive_path.is_file());
    assert!(report.header_path.is_file());
    assert!(report.proof_path.is_file());

    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(proof.contains("\"schema\": \"cairn.proof.v1\""));
    assert!(proof.contains("\"verified_cases\": 280"));
    assert!(proof.contains("pa_ext_run_handler"));
    assert!(proof.contains("pa_ext_redact_output"));

    // Cross-language FFI proof: compile & run real Swift binary against libcairn.a + extern_impl.c!
    if Command::new("swiftc").arg("--version").output().is_ok() {
        let ext_obj = out_dir.join("extern_impl.o");
        let cc = Command::new("clang")
            .args([
                "-O2",
                "-c",
                pa_dir.join("extern_impl.c").to_str().unwrap(),
                "-o",
                ext_obj.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));

        let swift_bin = out_dir.join("swift_pa_consumer");
        let sc = Command::new("swiftc")
            .args([
                pa_dir.join("swift_consumer.swift").to_str().unwrap(),
                report.archive_path.to_str().unwrap(),
                ext_obj.to_str().unwrap(),
                "-o",
                swift_bin.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            sc.status.success(),
            "swiftc link failed: {}",
            String::from_utf8_lossy(&sc.stderr)
        );

        let run = Command::new(&swift_bin).output().unwrap();
        assert!(
            run.status.success(),
            "swift consumer failed: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("SWIFT_CAIRN_FFI_OK"));
    }

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn rejects_compositional_budget_under_declaration_statically() {
    let base = parse_unit(
        r#"
unit a v1
op child(x: i32) -> i32
  budget mem <= 1KiB, steps <= 32
  trace forbid io
{
  return x;
}
"#,
    )
    .unwrap();
    let parent = parse_unit(
        r#"
unit b v1
uses a
op parent(x: i32) -> i32
  budget mem <= 512B, steps <= 64
  trace forbid io
{
  return a.child(x);
}
"#,
    )
    .unwrap();
    let err = check_program(vec![base, parent]).unwrap_err();
    assert!(err.contains("budget violation"), "got: {err}");
}

#[test]
fn rejects_pure_op_calling_effectful_extern() {
    let u = parse_unit(
        r#"
unit eff v1
op extern "c" ext_io(x: i32) -> i32
  budget mem <= 64B, steps <= 8
op pure_fn(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return ext_io(x);
}
"#,
    )
    .unwrap();
    let err = check_program(vec![u]).unwrap_err();
    assert!(err.contains("cannot call effectful op"), "got: {err}");
}

#[test]
fn catches_trace_forbidden_call_and_emits_no_proof() {
    let u = parse_unit(
        r#"
unit bad_trace v1
type Risk = Low | High
op extern "c" dangerous(x: i32) -> i32
  budget mem <= 64B, steps <= 8
op run(r: Risk, x: i32) -> i32
  budget mem <= 64B, steps <= 32
  trace when r == High => forbid dangerous
{
  // Bug: calls dangerous even on High risk!
  return dangerous(x);
}
"#,
    )
    .unwrap();
    let prog = check_program(vec![u]).unwrap();
    let out_dir = fresh_tmp("bad_trace");
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![],
            source_digests: vec![],
        },
    )
    .unwrap_err();
    assert!(err.contains("forbid dangerous"), "got: {err}");
    assert!(!out_dir.join("cairn.proof.json").exists());
    assert!(!out_dir.join("libcairn.a").exists());
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn catches_buggy_foreign_black_box_at_ffi_boundary() {
    let pa_dir = repo_root().join("examples/pa");
    let paths = vec![pa_dir.join("approval.ca"), pa_dir.join("tools.ca")];
    let (units, digests) = load_units_from_paths(&paths).unwrap();
    let prog = check_program(units).unwrap();

    let out_dir = fresh_tmp("bad_extern");
    let buggy_c = out_dir.join("buggy_extern.c");
    fs::write(
        &buggy_c,
        r#"
#include <stdint.h>
int32_t pa_ext_run_handler(int32_t tool_id) { return tool_id; }
int32_t pa_ext_enqueue_approval(int32_t tool_id) { (void)tool_id; return 1; }
/* BUG: violates `rule when true => out >= 0`! */
int32_t pa_ext_redact_output(int32_t raw_code) { (void)raw_code; return -7; }
"#,
    )
    .unwrap();

    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![buggy_c],
            source_digests: digests,
        },
    )
    .unwrap_err();
    assert!(
        err.contains("extern black-box `pa.tools.redact_output` violated rule #0"),
        "got: {err}"
    );
    assert!(!out_dir.join("cairn.proof.json").exists());
    assert!(!out_dir.join("libcairn.a").exists());
    let _ = fs::remove_dir_all(&out_dir);
}
