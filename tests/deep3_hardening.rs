//! Regression suite for Deep-3 audit findings F1–F11.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use cairn::check::{ResolvedProgram, check_program};
use cairn::go_emit::{emit_go_module, go_field_name, go_op_name};
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, expected_verified_cases, verify_proof, verify_proof_with_policy};
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::sha256::sha256_hex;
use cairn::smt::{find_smt_solver, verify_program_smt};
use cairn::ts_emit::emit_ts_module;
use cairn::verify::{
    BuildOptions, CCodeMode, ExternPolicy, emit_native_c, load_units_from_paths, verify_and_build,
    verify_and_build_with_policy,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_deep3_{label}_{}_{id}", std::process::id()));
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

fn find_tool(name: &str, fallback: &[&str]) -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for dir in fallback {
        let cand = PathBuf::from(dir).join(name);
        if cand.is_file() {
            return cand;
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for dir in [".local/bin", ".cargo/bin"] {
            let cand = PathBuf::from(&home).join(dir).join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    panic!("required tool `{name}` not found");
}

fn has_tool(name: &str) -> bool {
    std::env::var_os("PATH")
        .is_some_and(|path| std::env::split_paths(&path).any(|dir| dir.join(name).is_file()))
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

fn combined(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_check(src: &str) -> ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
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

fn replace_extern_input_sha(proof_text: &str, name: &str, new_sha: &str) -> String {
    let mut entries = parse_json(proof_text)
        .unwrap()
        .as_object()
        .unwrap()
        .to_vec();
    for (k, v) in &mut entries {
        if k == "extern_inputs" {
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

/// Forge a source file and recompute every *text* digest the non-compiling
/// verifier checks, leaving the native archive untouched (its recorded digest
/// still matches the on-disk archive). Only semantic re-verification or SMT
/// can detect the semantic mutation.
fn forge_source(
    src_path: &Path,
    source_name: &str,
    out_dir: &Path,
    proof_path: &Path,
    new_src: &str,
) -> String {
    fs::write(src_path, new_src).expect("write forged source");
    let prog = parse_check(new_src);
    let (new_ir, new_ir_sha) = emit_canonical_ir(&prog);
    let new_verify = emit_llvm_ir(&prog, EmitMode::Verify);
    let new_release = emit_llvm_ir(&prog, EmitMode::Release);
    let new_header = emit_c_header(&prog);
    fs::write(out_dir.join("cairn.ir.json"), &new_ir).unwrap();
    fs::write(out_dir.join("verify.ll"), &new_verify).unwrap();
    fs::write(out_dir.join("release.ll"), &new_release).unwrap();
    fs::write(out_dir.join("cairn.h"), &new_header).unwrap();
    let mut text = fs::read_to_string(proof_path).unwrap();
    text = with_proof_field(&text, "canonical_ir_sha256", Json::String(new_ir_sha));
    text = with_proof_field(
        &text,
        "verify_llvm_ir_sha256",
        Json::String(sha256_hex(new_verify.as_bytes())),
    );
    text = with_proof_field(
        &text,
        "release_llvm_ir_sha256",
        Json::String(sha256_hex(new_release.as_bytes())),
    );
    text = with_proof_field(
        &text,
        "header_sha256",
        Json::String(sha256_hex(new_header.as_bytes())),
    );
    text = with_proof_field(
        &text,
        "verified_cases",
        Json::Number(i64::try_from(expected_verified_cases(&prog)).unwrap()),
    );
    text = replace_source_sha(&text, source_name, &sha256_hex(new_src.as_bytes()));
    fs::write(proof_path, &text).unwrap();
    text
}

struct SingleFixture {
    _tmp: TempDir,
    src_dir: PathBuf,
    out_dir: PathBuf,
    ca_path: PathBuf,
    proof_path: PathBuf,
    proof_text: String,
}

fn build_single_fixture(label: &str, source_name: &str, src: &str) -> SingleFixture {
    let tmp = TempDir::new(label);
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join(source_name);
    if let Some(parent) = ca_path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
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
    .expect("fixture build must verify");
    let proof_text = fs::read_to_string(&report.proof_path).unwrap();
    SingleFixture {
        proof_path: report.proof_path.clone(),
        _tmp: tmp,
        src_dir,
        out_dir,
        ca_path,
        proof_text,
    }
}

fn compile_and_run_rust(label: &str, module_src: &str, harness_src: &str) -> String {
    compile_and_run_rust_opts(label, module_src, harness_src, false)
}

fn compile_and_run_rust_opts(
    label: &str,
    module_src: &str,
    harness_src: &str,
    allow_non_snake_case: bool,
) -> String {
    let tmp = TempDir::new(label);
    let rustc = find_tool("rustc", &["/usr/bin", "/usr/local/bin"]);
    let module_path = tmp.path().join("cairn_verified.rs");
    let rlib = tmp.path().join("libcairn_verified.rlib");
    fs::write(&module_path, module_src).unwrap();
    let mut cmd = Command::new(&rustc);
    cmd.args([
        "--edition",
        "2024",
        "--crate-type",
        "lib",
        "--crate-name",
        "cairn_verified",
        "-D",
        "warnings",
    ]);
    if allow_non_snake_case {
        // F8 intentionally tests uppercase user identifiers such as `True`.
        cmd.args(["-A", "non_snake_case"]);
    }
    let compile_lib = cmd
        .arg(&module_path)
        .arg("-o")
        .arg(&rlib)
        .output()
        .expect("spawn rustc lib");
    assert_ok(&compile_lib, "compile emitted Rust module");
    let harness_path = tmp.path().join("harness.rs");
    let bin = tmp.path().join("harness");
    fs::write(&harness_path, harness_src).unwrap();
    let compile_harness = Command::new(&rustc)
        .args(["--edition", "2024", "-D", "warnings"])
        .arg(&harness_path)
        .arg("--extern")
        .arg(format!("cairn_verified={}", rlib.display()))
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("spawn rustc harness");
    assert_ok(&compile_harness, "compile Rust harness");
    let run = Command::new(&bin).output().expect("run Rust harness");
    assert_ok(&run, "run Rust harness");
    String::from_utf8(run.stdout).unwrap()
}

// ---------------------------------------------------------------------------
// F1: compacted trace contracts must fail closed
// ---------------------------------------------------------------------------

#[test]
fn f1_compacted_traced_op_with_branch_literal_never_reports_verified() {
    let src = r#"
unit f1trace v1

op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}

op guarded(
  p0: i32, p1: i32, p2: i32,
  p3: i32, p4: i32, p5: i32,
  p6: i32, p7: i32, p8: i32
) -> i32
  budget mem <= 0B, steps <= 64
  trace forbid helper
  rule when p0 >= 0 => out == p0
{
  if p0 == 42 {
    let v: i32 = helper(p0);
    return v + (p1 - p1) + (p2 - p2) + (p3 - p3) + (p4 - p4) + (p5 - p5) + (p6 - p6) + (p7 - p7) + (p8 - p8);
  }
  return p0 + (p1 - p1) + (p2 - p2) + (p3 - p3) + (p4 - p4) + (p5 - p5) + (p6 - p6) + (p7 - p7) + (p8 - p8);
}
"#;
    let prog = parse_check(src);
    let tmp = TempDir::new("f1");
    let out = tmp.path().join("out");
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("f1trace.ca".into(), sha256_hex(src.as_bytes()))],
        },
    )
    .expect_err("compacted traced op must fail closed");
    assert!(
        err.contains("exceeds concrete enumeration cap") && err.contains("runtime trace contract"),
        "unexpected diagnostic: {err}"
    );
    assert!(!out.join("cairn.proof.json").exists());
}

// ---------------------------------------------------------------------------
// F2: proof verify must never skip SMT re-verification
// ---------------------------------------------------------------------------

const SMT_FORGE_SRC: &str = r#"unit smtforge v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out == x
{
  return x;
}
"#;

#[test]
fn f2_proof_verify_fails_closed_when_smt_is_disabled_or_unavailable() {
    let fx = build_single_fixture("f2", "smtforge.ca", SMT_FORGE_SRC);
    let empty_home = fx._tmp.path().join("empty_home");
    fs::create_dir_all(&empty_home).unwrap();

    // Valid proof + CAIRN_DISABLE_SMT=1 must not report VALID (solver skipped).
    let disabled = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(fx._tmp.path())
        .env("CAIRN_DISABLE_SMT", "1")
        .env("PATH", "")
        .env("HOME", &empty_home)
        .args([
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(disabled.status.code(), Some(5));
    let text = combined(&disabled);
    assert!(
        !text.contains("\"ok\":true") && !text.contains("cairnc proof: VALID"),
        "{text}"
    );
    assert!(text.contains("SMT re-verification required"), "{text}");

    // Forge a false rule implementation and recompute every text digest.
    let forged = SMT_FORGE_SRC.replace("return x;", "return 0;");
    assert_ne!(forged, SMT_FORGE_SRC);
    forge_source(
        &fx.ca_path,
        "smtforge.ca",
        &fx.out_dir,
        &fx.proof_path,
        &forged,
    );

    let forged_out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(fx._tmp.path())
        .env("CAIRN_DISABLE_SMT", "1")
        .env("PATH", "")
        .env("HOME", &empty_home)
        .args([
            "proof",
            "verify",
            fx.proof_path.to_str().unwrap(),
            "--out",
            fx.out_dir.to_str().unwrap(),
            "--source-root",
            fx.src_dir.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    let text = combined(&forged_out);
    assert_eq!(forged_out.status.code(), Some(5), "{text}");
    assert!(
        !text.contains("\"ok\":true") && !text.contains("cairnc proof: VALID"),
        "{text}"
    );
    assert!(text.contains("SMT re-verification required"), "{text}");
}

// ---------------------------------------------------------------------------
// F3: proof verify semantically re-verifies traces and extern-calling rules
// ---------------------------------------------------------------------------

const TRACE_FORGE_SRC: &str = r#"unit traceforge v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
{
  return x;
}
op caller(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return helper(x);
}
"#;

#[test]
fn f3_proof_verify_rejects_forged_trace_clause() {
    let fx = build_single_fixture("f3_trace", "traceforge.ca", TRACE_FORGE_SRC);
    assert!(matches!(
        verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap(),
        ProofStatus::Valid { .. }
    ));
    let forged = TRACE_FORGE_SRC.replace("trace forbid io", "trace forbid io, forbid helper");
    assert_ne!(forged, TRACE_FORGE_SRC);
    forge_source(
        &fx.ca_path,
        "traceforge.ca",
        &fx.out_dir,
        &fx.proof_path,
        &forged,
    );
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("semantic re-verification") && reason.contains("forbid helper"),
                "got: {reason}"
            );
        }
        other => panic!("forged trace clause must be rejected, got {other:?}"),
    }
}

fn build_extern_fixture(
    label: &str,
    source_name: &str,
    src: &str,
    c_name: &str,
    c_src: &str,
) -> SingleFixture {
    let tmp = TempDir::new(label);
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join(source_name);
    let c_path = src_dir.join(c_name);
    fs::write(&ca_path, src).unwrap();
    fs::write(&c_path, c_src).unwrap();
    let (units, source_digests) = load_units_from_paths(std::slice::from_ref(&ca_path)).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: vec![c_path],
            source_digests,
        },
        ExternPolicy::RequireReal,
    )
    .expect("extern fixture build must verify");
    let proof_text = fs::read_to_string(&report.proof_path).unwrap();
    SingleFixture {
        proof_path: report.proof_path.clone(),
        _tmp: tmp,
        src_dir,
        out_dir,
        ca_path,
        proof_text,
    }
}

#[test]
fn f3_proof_verify_rejects_forged_extern_and_native_extern_caller_rules() {
    let extern_src = r#"unit extforge v1
op extern "c" ext_ok as "extforge_sym"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out >= 0
"#;
    let extern_c = r#"#include <stdint.h>
int32_t extforge_sym(int32_t x) { return x >= 0 ? x : 0; }
"#;
    let fx = build_extern_fixture(
        "f3_extrule",
        "extforge.ca",
        extern_src,
        "extforge.c",
        extern_c,
    );
    assert!(matches!(
        verify_proof_with_policy(
            &fx.proof_path,
            &fx.out_dir,
            &fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    let forged_ext = extern_src.replace("out >= 0", "out > 0");
    assert_ne!(forged_ext, extern_src);
    forge_source(
        &fx.ca_path,
        "extforge.ca",
        &fx.out_dir,
        &fx.proof_path,
        &forged_ext,
    );
    match verify_proof_with_policy(
        &fx.proof_path,
        &fx.out_dir,
        &fx.src_dir,
        ExternPolicy::RequireReal,
    )
    .unwrap()
    {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("semantic re-verification") && reason.contains("rule #0"),
                "got: {reason}"
            );
        }
        other => panic!("forged extern rule must be rejected, got {other:?}"),
    }

    let nat_src = r#"unit natforge v1
op extern "c" ext_get as "natforge_sym"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
op call_ext(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when true => out >= 0
{
  return ext_get(x);
}
"#;
    let nat_c = r#"#include <stdint.h>
int32_t natforge_sym(int32_t x) { return x >= 0 ? x : 0; }
"#;
    let nfx = build_extern_fixture("f3_natrule", "natforge.ca", nat_src, "natforge.c", nat_c);
    let forged_nat = nat_src.replace("out >= 0", "out > 0");
    assert_ne!(forged_nat, nat_src);
    forge_source(
        &nfx.ca_path,
        "natforge.ca",
        &nfx.out_dir,
        &nfx.proof_path,
        &forged_nat,
    );
    match verify_proof_with_policy(
        &nfx.proof_path,
        &nfx.out_dir,
        &nfx.src_dir,
        ExternPolicy::RequireReal,
    )
    .unwrap()
    {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("semantic re-verification") && reason.contains("rule #0"),
                "got: {reason}"
            );
        }
        other => panic!("forged native-calling-extern rule must be rejected, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// F4: require-real-externs symbol check rejects comments/strings/prototypes
// ---------------------------------------------------------------------------

#[test]
fn f4_require_real_externs_rejects_comment_string_and_prototype_only_symbols() {
    let src = r#"unit f4ext v1
op extern "c" ext_ok as "f4_real_sym"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out >= 0
"#;
    let good_c = r#"#include <stdint.h>
int32_t f4_real_sym(int32_t x) { return x >= 0 ? x : 0; }
"#;
    let fx = build_extern_fixture("f4", "f4ext.ca", src, "f4_impl.c", good_c);
    assert!(matches!(
        verify_proof_with_policy(
            &fx.proof_path,
            &fx.out_dir,
            &fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    let c_path = fx.src_dir.join("f4_impl.c");
    for (label, fake_c) in [
        (
            "comment-only",
            r#"#include <stdint.h>
/* int32_t f4_real_sym(int32_t x) { return x >= 0 ? x : 0; } */
static const char *doc = "int32_t f4_real_sym(int32_t x) { return x; }";
int32_t other_sym(int32_t x) { return x; }
"#,
        ),
        (
            "prototype-only",
            r#"#include <stdint.h>
int32_t f4_real_sym(int32_t x);
int32_t other_sym(int32_t x) { return x; }
"#,
        ),
    ] {
        fs::write(&c_path, fake_c).unwrap();
        let new_sha = sha256_hex(fake_c.as_bytes());
        let forged_proof = replace_extern_input_sha(&fx.proof_text, "f4_impl.c", &new_sha);
        fs::write(&fx.proof_path, &forged_proof).unwrap();
        match verify_proof_with_policy(
            &fx.proof_path,
            &fx.out_dir,
            &fx.src_dir,
            ExternPolicy::RequireReal,
        )
        .unwrap()
        {
            ProofStatus::Malformed { reason } => {
                assert!(
                    reason.contains("does not bind declared extern symbol `f4_real_sym`"),
                    "{label}: {reason}"
                );
            }
            other => panic!("{label} symbol must be rejected, got {other:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// F5: C99 fallback qualified-enum-variant match parity with LLVM
// ---------------------------------------------------------------------------

#[test]
fn f5_c99_fallback_qualified_enum_match_matches_llvm() {
    let tmp = TempDir::new("f5");
    let src = r#"unit qualmatch v1
type E = A | B
op pick(_dummy: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  match E.A {
    E.A => { return 1; }
    E.B => { return 2; }
  }
}
op flip(e: E) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  match e {
    E.A => { return 10; }
    E.B => { return 20; }
  }
}
"#;
    fs::write(tmp.path().join("qualmatch.ca"), src).unwrap();
    let harness = r#"#include <stdio.h>
#include "cairn.h"
int main(void) {
  printf("%d %d %d\n",
    (int)cairn_qualmatch__pick(7),
    (int)cairn_qualmatch__flip(0),
    (int)cairn_qualmatch__flip(1));
  return 0;
}
"#;
    let cc = find_tool("cc", &["/usr/bin", "/usr/local/bin"]);
    let mut outputs = Vec::new();
    for (label, force_c99) in [("llvm", false), ("c99", true)] {
        let out_dir = tmp.path().join(format!("out_{label}"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.current_dir(tmp.path()).args([
            "build",
            "qualmatch.ca",
            "--out",
            out_dir.to_str().unwrap(),
        ]);
        if force_c99 {
            cmd.env("CAIRN_FORCE_C99_FALLBACK", "1");
        } else {
            cmd.env_remove("CAIRN_FORCE_C99_FALLBACK");
        }
        let build = cmd.output().unwrap();
        assert_ok(&build, &format!("qualmatch build ({label})"));
        let harness_path = tmp.path().join(format!("harness_{label}.c"));
        let bin = tmp.path().join(format!("harness_{label}"));
        fs::write(&harness_path, harness).unwrap();
        let link = Command::new(&cc)
            .args(["-O2", "-I"])
            .arg(&out_dir)
            .arg(&harness_path)
            .arg(out_dir.join("libcairn.a"))
            .arg("-o")
            .arg(&bin)
            .output()
            .unwrap();
        assert_ok(&link, &format!("link qualmatch harness ({label})"));
        let run = Command::new(&bin).output().unwrap();
        assert_ok(&run, &format!("run qualmatch harness ({label})"));
        outputs.push(String::from_utf8(run.stdout).unwrap());
        assert_eq!(outputs.last().unwrap(), "1 10 20\n", "{label}");
    }
    assert_eq!(outputs[0], outputs[1], "LLVM and C99 parity");
}

// ---------------------------------------------------------------------------
// F6/F7: Rust emitter block parentheses and type-changing shadowing
// ---------------------------------------------------------------------------

#[test]
fn f6_rust_cast_block_expressions_compile_and_run_in_operators() {
    let src = r#"unit castops v1
op cast_ops(v: i64) -> bool
  budget mem <= 0B, steps <= 64
  trace forbid io
{
  let a: i32 = i32(v);
  let b: bool = i32(v) > 0;
  let c: bool = i32(v) == 5;
  let d: bool = i32(v) < 10;
  let e: i32 = i32(v) + 1;
  let f: bool = i32(v) >= 0 && i32(v) <= e;
  return a > 0 && b && c && d && f;
}
"#;
    let prog = parse_check(src);
    let module = emit_rust_module(&prog).expect("emit rust");
    let harness = r#"
use cairn_verified::castops_cast_ops;
fn main() {
    assert!(castops_cast_ops(5));
    assert!(!castops_cast_ops(0));
    assert!(!castops_cast_ops(10));
    assert!(!castops_cast_ops(-1));
    assert!(castops_cast_ops(4_294_967_301));
    assert_eq!(castops_cast_ops(i64::MIN), castops_cast_ops(0));
    println!("F6_OK");
}
"#;
    let stdout = compile_and_run_rust("f6", &module, harness);
    assert_eq!(stdout.trim(), "F6_OK");
}

#[test]
fn f7_rust_type_changing_shadow_initializer_sees_prior_binding() {
    let src = r#"unit shadowcast v1
op widen_shadow(x: i32) -> i64
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  let x: i64 = i64(x);
  return x + 1i64;
}
op round_shadow(v: i64) -> i32
  budget mem <= 0B, steps <= 24
  trace forbid io
{
  let x: i32 = i32(v);
  let x: i64 = i64(x);
  let x: i32 = i32(x);
  return x;
}
"#;
    let prog = parse_check(src);
    let module = emit_rust_module(&prog).expect("emit rust");
    let harness = r#"
use cairn_verified::{shadowcast_round_shadow, shadowcast_widen_shadow};
fn main() {
    assert_eq!(shadowcast_widen_shadow(-1), 0);
    assert_eq!(shadowcast_widen_shadow(2_147_483_647), 2_147_483_648);
    assert_eq!(shadowcast_round_shadow(-1), -1);
    assert_eq!(shadowcast_round_shadow(4_294_967_301), 5);
    assert_eq!(shadowcast_round_shadow(i64::MIN), 0);
    println!("F7_OK");
}
"#;
    let stdout = compile_and_run_rust("f7", &module, harness);
    assert_eq!(stdout.trim(), "F7_OK");
}

// ---------------------------------------------------------------------------
// F8: identifier hygiene across emitters
// ---------------------------------------------------------------------------

#[test]
fn f8_emitters_escape_reserved_and_prefixed_identifiers_injectively() {
    let src = r#"unit ident v1
op collide(int: i32, cairn_int: i32, self: i32, cairn_self: i32,
           True: i32, cairn_True: i32, _cairn_l0: i32, _cairn_m_1: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  let tmp: i32 = _cairn_l0 + 1;
  return int + cairn_int + self + cairn_self + True + cairn_True + tmp + _cairn_m_1;
}
"#;
    let prog = parse_check(src);
    let tmp = TempDir::new("f8_ident");
    // C header + native C must keep keyword/escape-prefix identifiers distinct
    // and compile cleanly (including user `_cairn_l0` vs CGen temp names).
    let header = emit_c_header(&prog);
    let native_release = emit_native_c(&prog, CCodeMode::Release);
    let native_verify = emit_native_c(&prog, CCodeMode::Verify);
    assert!(
        header.contains("cairn_k_int")
            && header.contains("cairn_u_cairn_int")
            && header.contains("cairn_u__cairn_l0"),
        "C escaping must be injective:\n{header}"
    );
    fs::write(tmp.path().join("cairn.h"), &header).unwrap();
    fs::write(tmp.path().join("native.c"), &native_release).unwrap();
    fs::write(tmp.path().join("native_verify.c"), &native_verify).unwrap();
    let harness_c = r#"#include <stdio.h>
#include "cairn.h"
int main(void) {
  printf("%d\n", (int)cairn_ident__collide(1, 2, 3, 4, 5, 6, 7, 8));
  return 0;
}
"#;
    let harness_path = tmp.path().join("harness.c");
    fs::write(&harness_path, harness_c).unwrap();
    let cc = find_tool("cc", &["/usr/bin", "/usr/local/bin"]);
    let verify_obj = tmp.path().join("native_verify.o");
    let compile_verify = Command::new(&cc)
        .args(["-O1", "-fwrapv", "-I"])
        .arg(tmp.path())
        .args(["-c"])
        .arg(tmp.path().join("native_verify.c"))
        .arg("-o")
        .arg(&verify_obj)
        .output()
        .unwrap();
    assert_ok(&compile_verify, "compile C99 verify native");
    let c_bin = tmp.path().join("c_bin");
    let compile_c = Command::new(&cc)
        .args(["-O2", "-fwrapv", "-I"])
        .arg(tmp.path())
        .arg(tmp.path().join("native.c"))
        .arg(&harness_path)
        .arg("-o")
        .arg(&c_bin)
        .output()
        .unwrap();
    assert_ok(&compile_c, "compile C99 native harness");
    let run_c = Command::new(&c_bin).output().unwrap();
    assert_ok(&run_c, "run C99 native harness");
    assert_eq!(String::from_utf8(run_c.stdout).unwrap().trim(), "37");

    // Rust.
    let rust_src = emit_rust_module(&prog).expect("emit rust");
    assert!(
        rust_src.contains("cairn_self") && rust_src.contains("cairn_u_cairn_self"),
        "Rust escaping must be injective:\n{rust_src}"
    );
    let rust_harness = r#"
use cairn_verified::ident_collide;
fn main() {
    assert_eq!(ident_collide(1, 2, 3, 4, 5, 6, 7, 8), 37);
    println!("RUST_IDENT_OK");
}
"#;
    let rust_out = compile_and_run_rust_opts("f8_rust", &rust_src, rust_harness, true);
    assert_eq!(rust_out.trim(), "RUST_IDENT_OK");

    // Python.
    let py_src = emit_py_module(&prog).expect("emit python");
    assert!(
        py_src.contains("cairn_int") && py_src.contains("cairn_u_cairn_int"),
        "Python escaping must be injective:\n{py_src}"
    );
    fs::write(tmp.path().join("cairn_verified.py"), &py_src).unwrap();
    fs::write(
        tmp.path().join("runner.py"),
        "import cairn_verified as k\nprint(k.ident_collide(1, 2, 3, 4, 5, 6, 7, 8))\n",
    )
    .unwrap();
    let py = find_tool("python3", &["/usr/bin", "/usr/local/bin"]);
    let py_run = Command::new(&py)
        .arg(tmp.path().join("runner.py"))
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_ok(&py_run, "run Python identifier harness");
    assert_eq!(String::from_utf8(py_run.stdout).unwrap().trim(), "37");

    // The full pipeline (LLVM verifier + C header/driver) also accepts every
    // colliding identifier and emits a proof.
    let out_dir = tmp.path().join("out");
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir,
            extern_inputs: Vec::new(),
            source_digests: vec![("ident.ca".into(), sha256_hex(src.as_bytes()))],
        },
    )
    .expect("identifier-heavy program must verify via LLVM");
    assert!(report.proof_path.is_file());
}

#[test]
fn f8_llvm_extern_slot_and_chunk_and_smt_flat_names_do_not_collide() {
    // LLVM struct chunk `%p_a_c0` vs scalar param `a_c0`.
    let chunk_src = r#"unit chunkcol v1
type Pair = { x: i32 }
op collide(a: Pair, a_c0: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
{
  return a.x + a_c0;
}
"#;
    let chunk_prog = parse_check(chunk_src);
    let chunk_ll = emit_llvm_ir(&chunk_prog, EmitMode::Release);
    assert!(
        chunk_ll.contains("%p_a_c0_1"),
        "LLVM chunk/param names must disambiguate:\n{chunk_ll}"
    );
    let chunk_tmp = TempDir::new("f8_chunk");
    verify_and_build(
        &chunk_prog,
        &BuildOptions {
            out_dir: chunk_tmp.path().join("out"),
            extern_inputs: Vec::new(),
            source_digests: vec![("chunkcol.ca".into(), sha256_hex(chunk_src.as_bytes()))],
        },
    )
    .expect("LLVM chunk-collision program must compile and verify");

    // SMT flattened `p_s__x` vs scalar param `s__x`, plus tautology fresh
    // symbol vs user `taut0_out`.
    let smt_src = r#"unit smtcol v1
type Pair = { x: i32 }
op collide(s: Pair, s__x: i32, taut0_out: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when s.x == s__x => out == s.x
{
  return s.x;
}
"#;
    let smt_prog = parse_check(smt_src);
    let smt_tmp = TempDir::new("f8_smt");
    let report = verify_and_build(
        &smt_prog,
        &BuildOptions {
            out_dir: smt_tmp.path().join("out"),
            extern_inputs: Vec::new(),
            source_digests: vec![("smtcol.ca".into(), sha256_hex(smt_src.as_bytes()))],
        },
    )
    .expect("SMT flattened-name collision program must verify");
    assert!(report.proof_path.is_file());

    // Extern wrapper `out` local vs user parameter named `out`, on both
    // LLVM and C99 fallback backends.
    let extern_src = r#"unit outcol v1
op extern "c" ext as "outcol_ext"(out: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out >= 0
"#;
    let extern_c = r#"#include <stdint.h>
int32_t outcol_ext(int32_t out) { return out >= 0 ? out : 0; }
"#;
    let out_tmp = TempDir::new("f8_out");
    fs::write(out_tmp.path().join("outcol.ca"), extern_src).unwrap();
    fs::write(out_tmp.path().join("outcol.c"), extern_c).unwrap();
    for (label, force_c99) in [("llvm", false), ("c99", true)] {
        let out_dir = out_tmp.path().join(format!("out_{label}"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.current_dir(out_tmp.path()).args([
            "build",
            "outcol.ca",
            "--out",
            out_dir.to_str().unwrap(),
            "--extern",
            "outcol.c",
        ]);
        if force_c99 {
            cmd.env("CAIRN_FORCE_C99_FALLBACK", "1");
        } else {
            cmd.env_remove("CAIRN_FORCE_C99_FALLBACK");
        }
        let build = cmd.output().unwrap();
        assert_ok(&build, &format!("extern `out` param build ({label})"));
        assert!(out_dir.join("cairn.proof.json").is_file());
    }
    let llvm_out = out_tmp.path().join("out_llvm");
    let release_ll = fs::read_to_string(llvm_out.join("release.ll")).unwrap();
    assert!(
        release_ll.contains("%slot_out_1"),
        "LLVM extern `out` slot must be renamed away from `%slot_out`:\n{release_ll}"
    );
    let c99_release =
        fs::read_to_string(out_tmp.path().join("out_c99/cairn_native_release.c")).unwrap();
    assert!(
        c99_release.contains("int32_t cairn_out = outcol_ext(cairn_p0);")
            && c99_release.contains("int32_t cairn_p0"),
        "C99 extern wrapper must use protected cairn_ param/result names:\n{c99_release}"
    );
}

#[test]
fn f8_go_field_and_op_pascal_collisions_disambiguate_and_compile() {
    assert_ne!(go_field_name("a_b"), go_field_name("aB"));
    assert_ne!(go_op_name("foo", "a_b"), go_op_name("foo", "aB"));
    let src = r#"unit gocol v1
type Rec = { a_b: i32, aB: i32 }
op a_b(r: Rec) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return r.a_b + r.aB;
}
op aB(r: Rec) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return r.a_b - r.aB;
}
"#;
    let prog = parse_check(src);
    let go_src = emit_go_module(&prog, "gocol").expect("emit go");
    let field_a = go_field_name("a_b");
    let field_b = go_field_name("aB");
    assert_ne!(field_a, field_b);
    assert!(
        go_src.contains(&field_a) && go_src.contains(&field_b),
        "Go struct/access must use both distinct fields:\n{go_src}"
    );
    let op_a = go_op_name("gocol", "a_b");
    let op_b = go_op_name("gocol", "aB");
    assert_ne!(op_a, op_b);
    assert!(
        go_src.contains(&format!("func {op_a}(")) && go_src.contains(&format!("func {op_b}(")),
        "Go op functions must be distinct:\n{go_src}"
    );
    if has_tool("go") {
        let tmp = TempDir::new("f8_go");
        fs::write(tmp.path().join("go.mod"), "module cairnident\n\ngo 1.22\n").unwrap();
        fs::write(tmp.path().join("cairn_verified.go"), &go_src).unwrap();
        let go = find_tool("go", &["/usr/local/bin"]);
        let build = Command::new(&go)
            .current_dir(tmp.path())
            .env("CGO_ENABLED", "0")
            .env("GOCACHE", tmp.path().join("gocache"))
            .args(["build", "./..."])
            .output()
            .unwrap();
        assert_ok(&build, "go build identifier-collision module");
    }
}

#[test]
fn f8_ts_proto_field_emits_computed_own_property() {
    let src = r#"unit tproto v1
type Box = { __proto__: i32, value: i32 }
op make(x: i32) -> Box
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return Box { __proto__: x, value: 1 };
}
op get(b: Box) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return b.__proto__;
}
"#;
    let prog = parse_check(src);
    let ts_src = emit_ts_module(&prog).expect("emit ts");
    assert!(
        ts_src.contains("[\"__proto__\"]:"),
        "TS object literal must use computed key for __proto__:\n{ts_src}"
    );
    assert!(
        ts_src.contains("[\"__proto__\"]"),
        "TS field access must not read prototype:\n{ts_src}"
    );
    if Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let tmp = TempDir::new("f8_ts");
        fs::write(tmp.path().join("cairn_verified.ts"), &ts_src).unwrap();
        fs::write(
            tmp.path().join("driver.mts"),
            r#"import * as k from './cairn_verified.ts';
const b = k.tproto_make(7);
const hasOwn = Object.prototype.hasOwnProperty.call(b, "__proto__");
const protoOk = Object.getPrototypeOf(b) === Object.prototype;
console.log(`${hasOwn ? 1 : 0} ${b["__proto__"]} ${k.tproto_get(b)} ${protoOk ? 1 : 0}`);
"#,
        )
        .unwrap();
        let run = Command::new("node")
            .arg(tmp.path().join("driver.mts"))
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_ok(&run, "run TS __proto__ harness");
        assert_eq!(
            String::from_utf8(run.stdout).unwrap().trim(),
            "1 7 7 1",
            "TS __proto__ field must be own data property without prototype mutation"
        );
    }
}

// ---------------------------------------------------------------------------
// F9: proof verify rejects symlinks, FIFOs, and files outside source_root
// ---------------------------------------------------------------------------

const F9_SRC: &str = r#"unit f9 v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return x;
}
"#;

#[cfg(unix)]
#[test]
fn f9_proof_verify_rejects_symlinks_fifos_and_outside_root_escapes() {
    use std::os::unix::fs::symlink;

    let fx = build_single_fixture("f9_symlinks", "f9.ca", F9_SRC);
    // Final-path symlink to a same-content file outside the source root.
    let outside_dir = fx._tmp.path().join("outside");
    fs::create_dir_all(&outside_dir).unwrap();
    let outside_file = outside_dir.join("f9.ca");
    fs::write(&outside_file, F9_SRC).unwrap();
    fs::remove_file(&fx.ca_path).unwrap();
    symlink(&outside_file, &fx.ca_path).unwrap();
    match verify_proof(&fx.proof_path, &fx.out_dir, &fx.src_dir).unwrap() {
        ProofStatus::Malformed { reason } => {
            assert!(reason.contains("symlink"), "got: {reason}");
        }
        other => panic!("symlink source must be rejected, got {other:?}"),
    }

    // Directory-component symlink escaping source_root: the source itself is
    // a regular file but its parent directory resolves outside.
    let fx2 = TempDir::new("f9_dir_escape");
    let src_dir2 = fx2.path().join("src");
    let out_dir2 = fx2.path().join("out");
    fs::create_dir_all(src_dir2.join("sub")).unwrap();
    let ca2 = src_dir2.join("sub/f9.ca");
    fs::write(&ca2, F9_SRC).unwrap();
    let prog = parse_check(F9_SRC);
    let report2 = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir2.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("sub/f9.ca".into(), sha256_hex(F9_SRC.as_bytes()))],
        },
    )
    .expect("nested-source fixture must build");
    let outside_sub = fx2.path().join("outside_sub");
    fs::create_dir_all(&outside_sub).unwrap();
    fs::write(outside_sub.join("f9.ca"), F9_SRC).unwrap();
    fs::remove_file(&ca2).unwrap();
    fs::remove_dir(src_dir2.join("sub")).unwrap();
    symlink(&outside_sub, src_dir2.join("sub")).unwrap();
    match verify_proof(&report2.proof_path, &out_dir2, &src_dir2).unwrap() {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("outside source root") || reason.contains("symlink"),
                "got: {reason}"
            );
        }
        other => panic!("outside-root directory symlink must be rejected, got {other:?}"),
    }

    // FIFO symlink and direct FIFO must be rejected promptly (no open/read hang).
    for (label, via_symlink) in [("fifo_symlink", true), ("fifo_direct", false)] {
        let fx3 = build_single_fixture(label, "f9.ca", F9_SRC);
        let fifo = fx3._tmp.path().join("fake.fifo");
        let mk = Command::new("mkfifo").arg(&fifo).status().unwrap();
        assert!(mk.success(), "mkfifo must succeed");
        fs::remove_file(&fx3.ca_path).unwrap();
        if via_symlink {
            symlink(&fifo, &fx3.ca_path).unwrap();
        } else {
            let mk2 = Command::new("mkfifo").arg(&fx3.ca_path).status().unwrap();
            assert!(mk2.success());
        }
        let start = Instant::now();
        let status = verify_proof(&fx3.proof_path, &fx3.out_dir, &fx3.src_dir).unwrap();
        assert!(
            start.elapsed() < Duration::from_secs(2),
            "{label} must fail fast, took {:?}",
            start.elapsed()
        );
        match status {
            ProofStatus::Malformed { reason } => {
                let needle = if via_symlink {
                    "symlink"
                } else {
                    "non-regular"
                };
                assert!(reason.contains(needle), "{label}: {reason}");
            }
            other => panic!("{label} must be rejected, got {other:?}"),
        }
    }

    // Symlinked artifact to /dev/zero must be rejected without unbounded read.
    let fx4 = build_single_fixture("f9_devzero", "f9.ca", F9_SRC);
    let header = fx4.out_dir.join("cairn.h");
    fs::remove_file(&header).unwrap();
    symlink("/dev/zero", &header).unwrap();
    let start = Instant::now();
    let status = verify_proof(&fx4.proof_path, &fx4.out_dir, &fx4.src_dir).unwrap();
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "/dev/zero symlink must fail fast"
    );
    match status {
        ProofStatus::Malformed { reason } => {
            assert!(reason.contains("symlink"), "got: {reason}");
        }
        other => panic!("/dev/zero symlink artifact must be rejected, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// F10: cumulative nested repeat unroll budget fails fast
// ---------------------------------------------------------------------------

#[test]
fn f10_smt_nested_repeat_256x256_fails_fast_under_cumulative_budget() {
    let solver = find_smt_solver().expect("z3/bitwuzla required for SMT budget regression");
    let src = r#"unit repeat_budget v1
op nested(x: i32) -> i32
  budget mem <= 64B, steps <= 200000
  trace forbid io
  rule when x >= 0 => out == x
{
  let acc: i32 = x;
  repeat 256 {
    repeat 256 {
      acc = acc + 0;
    }
  }
  return acc;
}
"#;
    let prog = parse_check(src);
    let start = Instant::now();
    let err = verify_program_smt(&prog, &solver).expect_err("nested repeat must fail closed");
    assert!(
        start.elapsed() < Duration::from_secs(1),
        "cumulative unroll budget failure took too long: {:?}",
        start.elapsed()
    );
    assert!(
        err.contains("cumulative repeat unroll budget exhausted"),
        "unexpected SMT error: {err}"
    );
}

// ---------------------------------------------------------------------------
// F11: extern rule helpers do not leak budget/trace; LLVM short-circuits rule assert
// ---------------------------------------------------------------------------

#[test]
fn f11_extern_rule_helpers_isolated_and_llvm_short_circuits_assert() {
    let tmp = TempDir::new("f11");
    let src = r#"unit f11 v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return x;
}
op extern "c" ext_guard as "f11_ext"(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid helper
  rule when x > 1000000000 => out == helper(x)
"#;
    let c_src = r#"#include <stdint.h>
int32_t f11_ext(int32_t x) { return x; }
"#;
    fs::write(tmp.path().join("f11.ca"), src).unwrap();
    fs::write(tmp.path().join("f11.c"), c_src).unwrap();
    let mut out_dirs = Vec::new();
    for (label, force_c99) in [("llvm", false), ("c99", true)] {
        let out_dir = tmp.path().join(format!("out_{label}"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.current_dir(tmp.path()).args([
            "build",
            "f11.ca",
            "--out",
            out_dir.to_str().unwrap(),
            "--extern",
            "f11.c",
        ]);
        if force_c99 {
            cmd.env("CAIRN_FORCE_C99_FALLBACK", "1");
        } else {
            cmd.env_remove("CAIRN_FORCE_C99_FALLBACK");
        }
        let build = cmd.output().unwrap();
        assert_ok(
            &build,
            &format!("F11 extern rule isolation build ({label})"),
        );
        out_dirs.push(out_dir);
    }
    let verify_ll = fs::read_to_string(out_dirs[0].join("verify.ll")).unwrap();
    let fn_start = verify_ll
        .find("define .* @cairn_extwrap_f11__ext_guard(")
        .or_else(|| verify_ll.find("@cairn_extwrap_f11__ext_guard("))
        .expect("extern wrapper definition present");
    let body = &verify_ll[fn_start..];
    let lines: Vec<&str> = body.lines().collect();
    let when_label_idx = lines
        .iter()
        .position(|l| l.contains("ext_rule_when_") && l.trim_end().ends_with(':'))
        .expect("when-true block label");
    let helper_call_idx = lines
        .iter()
        .position(|l| l.contains("call i32 @cairn_f11__helper("))
        .expect("helper call in assert");
    let false_label_idx = lines
        .iter()
        .position(|l| l.contains("ext_rule_false_") && l.trim_end().ends_with(':'))
        .expect("when-false block label");
    assert!(
        when_label_idx < helper_call_idx && helper_call_idx < false_label_idx,
        "LLVM boundary rule must only evaluate assert inside the when-true block"
    );
    let suspend_idx = lines
        .iter()
        .position(|l| l.contains("call void @cairn_rt_suspend_rule_effects()"))
        .expect("suspend call");
    let resume_idx = lines
        .iter()
        .position(|l| l.contains("call void @cairn_rt_resume_rule_effects()"))
        .expect("resume call");
    assert!(suspend_idx < when_label_idx && resume_idx > helper_call_idx);

    let c_verify = fs::read_to_string(out_dirs[1].join("cairn_native_verify.c")).unwrap();
    assert!(c_verify.contains("cairn_rt_suspend_rule_effects();"));
    assert!(c_verify.contains("cairn_rt_resume_rule_effects();"));
    assert!(c_verify.contains("_cairn_rule_bad_0"));
}
