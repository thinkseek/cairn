//! First-class external contract verification (`--contract <spec.ca>`):
//! immutable type/op/rule/trace/budget/protocol enforcement, proof binding,
//! and anti-cheating fail-closed behavior.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::json::{Json, parse as parse_json};
use cairn::parser::{parse_contract_unit, parse_unit};
use cairn::proof::parse_proof;
use cairn::sha256::sha256_hex;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_external_contract_{label}_{}_{id}",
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

fn run_cairnc(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(dir)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_REQUIRE_SMT")
        .env_remove("CAIRN_VERIFY_EMITTED")
        .args(args)
        .output()
        .expect("spawn cairnc")
}

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed (code={:?}):\n{}",
        out.status.code(),
        combined(out)
    );
}

fn write_files(dir: &Path, files: &[(&str, &str)]) {
    for (name, src) in files {
        fs::write(dir.join(name), src).expect("write fixture");
    }
}

const SPEC_SETTLE: &str = r#"unit settle v1

type Mode = Fast | Slow

op settle(amount: i32) -> i32
  budget auto
  rule when true => out == amount + 1
  trace forbid io;
"#;

const IMPL_SETTLE_CLEAN: &str = r#"unit settle v1

type Mode = Fast | Slow

op settle(amount: i32) -> i32
  budget auto
{
  return amount + 1;
}
"#;

#[test]
fn bodyless_contract_injects_rules_traces_and_binds_proof() {
    let dir = TempDir::new("inject");
    write_files(
        dir.path(),
        &[("spec.ca", SPEC_SETTLE), ("impl.ca", IMPL_SETTLE_CLEAN)],
    );
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--require-total-rules",
            "--json",
        ],
    );
    assert_ok(&build, "build with external contract");
    let report: Json =
        parse_json(std::str::from_utf8(&build.stdout).expect("utf8")).expect("parse build json");
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(dir.path().join("out/cairn_verified.rs").is_file());

    let proof_text = fs::read_to_string(dir.path().join("out/cairn.proof.json")).expect("proof");
    let chain = parse_proof(&proof_text).expect("parse proof with contracts");
    assert_eq!(
        chain.contracts,
        vec![("spec.ca".to_string(), sha256_hex(SPEC_SETTLE.as_bytes()))]
    );
    assert!(proof_text.contains("\"contracts\": ["));

    let verify = run_cairnc(
        dir.path(),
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
    );
    assert_ok(&verify, "proof verify bound contract");
    let verify_summary = run_cairnc(
        dir.path(),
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
    );
    assert_ok(&verify_summary, "proof summary bound contract");
}

#[test]
fn weakened_implementation_rule_cannot_bypass_contract() {
    let dir = TempDir::new("anticheat");
    let buggy = r#"unit settle v1

type Mode = Fast | Slow

op settle(amount: i32) -> i32
  budget auto
  rule when true => out >= 0
{
  return 0;
}
"#;
    write_files(dir.path(), &[("spec.ca", SPEC_SETTLE), ("impl.ca", buggy)]);
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--json",
        ],
    );
    assert_eq!(build.status.code(), Some(4), "got:\n{}", combined(&build));
    assert!(
        combined(&build).contains("COUNTEREXAMPLE:"),
        "expected contract rule counterexample:\n{}",
        combined(&build)
    );
}

#[test]
fn signature_and_type_tampering_fail_closed() {
    let spec = r#"unit tamper v1

type Mode = Fast | Slow | Auto

type Order = { id: i32, mode: Mode }

op score(order: Order, bonus: i32) -> i32
  budget auto;
"#;
    let base = r#"unit tamper v1

type Mode = Fast | Slow | Auto

type Order = { id: i32, mode: Mode }

op score(order: Order, bonus: i32) -> i32
  budget auto
{
  return order.id + bonus;
}
"#;
    let dir = TempDir::new("tamper");
    write_files(dir.path(), &[("spec.ca", spec)]);
    fs::write(dir.path().join("base.ca"), base).unwrap();
    assert_ok(
        &run_cairnc(dir.path(), &["check", "base.ca", "--contract", "spec.ca"]),
        "matching contract check",
    );

    let variants = [
        (
            "struct field reorder",
            base.replace(
                "type Order = { id: i32, mode: Mode }",
                "type Order = { mode: Mode, id: i32 }",
            ),
        ),
        (
            "enum variant reorder",
            base.replace(
                "type Mode = Fast | Slow | Auto",
                "type Mode = Slow | Fast | Auto",
            ),
        ),
        (
            "param type change",
            base.replace("bonus: i32", "bonus: i64"),
        ),
        (
            "missing op",
            base.replace(
                r#"op score(order: Order, bonus: i32) -> i32
  budget auto
{
  return order.id + bonus;
}
"#,
                "",
            ),
        ),
    ];
    for (label, src) in variants {
        let file = format!("{}.ca", label.replace(' ', "_"));
        fs::write(dir.path().join(&file), src).unwrap();
        let out = run_cairnc(dir.path(), &["check", &file, "--contract", "spec.ca"]);
        assert_eq!(
            out.status.code(),
            Some(3),
            "{label} expected check error:\n{}",
            combined(&out)
        );
        assert!(
            combined(&out).contains("CONTRACT MISMATCH:"),
            "{label} expected CONTRACT MISMATCH:\n{}",
            combined(&out)
        );
    }
}

const SPEC_PROTO: &str = r#"unit counter v1

type Counter = { n: i32, ok: bool }

op init() -> Counter
  budget auto;

op inc(s: Counter) -> Counter
  budget auto;

protocol CounterProto {
  state: Counter
  init: init
  bound: 3
  step: inc
  invariant always_ok: state.ok
}
"#;

#[test]
fn protocol_injection_proves_valid_and_rejects_violation() {
    let good_impl = r#"unit counter v1

type Counter = { n: i32, ok: bool }

op init() -> Counter
  budget auto
{
  return Counter { n: 0, ok: true };
}

op inc(s: Counter) -> Counter
  budget auto
{
  return Counter { n: s.n + 1, ok: true };
}
"#;
    let bad_impl = good_impl.replace("ok: true };", "ok: false };");
    let dir = TempDir::new("protocol");
    write_files(
        dir.path(),
        &[("spec.ca", SPEC_PROTO), ("good.ca", good_impl)],
    );
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "good.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--json",
        ],
    );
    assert_ok(&build, "protocol contract valid build");
    let proof_text = fs::read_to_string(dir.path().join("out/cairn.proof.json")).expect("proof");
    let chain = parse_proof(&proof_text).expect("parse proof");
    assert_eq!(chain.protocols.len(), 1);
    assert_eq!(chain.protocols[0].name, "CounterProto");
    assert!(
        chain.protocols[0]
            .invariants
            .iter()
            .any(|inv| inv.name == "always_ok")
    );

    fs::write(dir.path().join("bad.ca"), bad_impl).unwrap();
    let bad = run_cairnc(
        dir.path(),
        &[
            "build",
            "bad.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_bad",
            "--emit-rust",
            "--fast",
            "--json",
        ],
    );
    assert_eq!(bad.status.code(), Some(4), "got:\n{}", combined(&bad));
    assert!(
        combined(&bad).contains("PROTOCOL COUNTEREXAMPLE:"),
        "expected protocol counterexample:\n{}",
        combined(&bad)
    );
}

#[test]
fn proof_verify_rejects_tampered_or_missing_contract() {
    let dir = TempDir::new("tamperproof");
    write_files(
        dir.path(),
        &[("spec.ca", SPEC_SETTLE), ("impl.ca", IMPL_SETTLE_CLEAN)],
    );
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out",
            "--emit-rust",
            "--fast",
            "--json",
        ],
    );
    assert_ok(&build, "build before tampering");

    let tampered = SPEC_SETTLE.replace("+ 1", "+ 2");
    fs::write(dir.path().join("spec.ca"), tampered).unwrap();
    for action in ["verify", "summary"] {
        let out = run_cairnc(
            dir.path(),
            &[
                "proof",
                action,
                "out/cairn.proof.json",
                "--out",
                "out",
                "--source-root",
                ".",
                "--json",
            ],
        );
        assert_eq!(
            out.status.code(),
            Some(5),
            "proof {action} tampered contract must drift:\n{}",
            combined(&out)
        );
    }

    fs::remove_file(dir.path().join("spec.ca")).unwrap();
    let missing = run_cairnc(
        dir.path(),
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
    );
    assert_eq!(
        missing.status.code(),
        Some(5),
        "proof verify missing contract must drift:\n{}",
        combined(&missing)
    );
}

#[test]
fn contract_budget_ceiling_fails_closed() {
    let spec = r#"unit budgeted v1

op work(x: i32) -> i32
  budget mem <= 64B, steps <= 16;
"#;
    let within = r#"unit budgeted v1

op work(x: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return x;
}
"#;
    let over_explicit = r#"unit budgeted v1

op work(x: i32) -> i32
  budget mem <= 64B, steps <= 32
{
  return x;
}
"#;
    let over_auto = r#"unit budgeted v1

op work(x: i32) -> i32
  budget auto
{
  repeat 20 {
    x = x + 1;
  }
  return x;
}
"#;
    let auto_within = r#"unit budgeted v1

op work(x: i32) -> i32
  budget auto
{
  return x;
}
"#;
    let dir = TempDir::new("budget");
    write_files(
        dir.path(),
        &[
            ("spec.ca", spec),
            ("within.ca", within),
            ("auto_within.ca", auto_within),
        ],
    );
    assert_ok(
        &run_cairnc(dir.path(), &["check", "within.ca", "--contract", "spec.ca"]),
        "explicit budget within ceiling",
    );
    assert_ok(
        &run_cairnc(
            dir.path(),
            &["check", "auto_within.ca", "--contract", "spec.ca"],
        ),
        "auto budget within ceiling",
    );
    for (name, src) in [("over.ca", over_explicit), ("over_auto.ca", over_auto)] {
        fs::write(dir.path().join(name), src).unwrap();
        let out = run_cairnc(dir.path(), &["check", name, "--contract", "spec.ca"]);
        assert_eq!(out.status.code(), Some(3), "got:\n{}", combined(&out));
        assert!(
            combined(&out).contains("CONTRACT MISMATCH:") && combined(&out).contains("ceiling"),
            "expected budget ceiling mismatch:\n{}",
            combined(&out)
        );
    }
}

#[test]
fn bodyless_contract_is_rejected_as_plain_implementation() {
    let dir = TempDir::new("stub");
    write_files(dir.path(), &[("spec.ca", SPEC_SETTLE)]);
    let out = run_cairnc(dir.path(), &["check", "spec.ca"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "bodyless op must fail parse without --contract:\n{}",
        combined(&out)
    );
    assert!(parse_unit(SPEC_SETTLE).is_err());
    let contract = parse_contract_unit(SPEC_SETTLE).expect("contract parse");
    assert!(contract.ops[0].is_contract_stub);
    assert_eq!(contract.ops[0].body, cairn::ast::OpBody::Native(Vec::new()));
    assert!(parse_contract_unit("unit bad v1\nop f(x: i32) -> i32\n  budget auto\n").is_err());
}

#[test]
fn contract_with_lock_is_usage_error() {
    let dir = TempDir::new("lock");
    write_files(
        dir.path(),
        &[("spec.ca", SPEC_SETTLE), ("impl.ca", IMPL_SETTLE_CLEAN)],
    );
    let out = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl.ca",
            "--out",
            "out",
            "--contract",
            "spec.ca",
            "--lock",
            "cairn.lock.json",
        ],
    );
    assert_eq!(out.status.code(), Some(2), "got:\n{}", combined(&out));
    assert!(
        combined(&out).contains("--contract cannot be combined with --lock"),
        "expected usage error:\n{}",
        combined(&out)
    );
}
