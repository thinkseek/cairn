//! PR #61 coverage: zero-friction `.ca` ergonomics (uninitialized typed
//! `let [mut] x: T;`, built-in `i64_/i32_ min|max|clamp` with exact-once
//! argument evaluation and full-domain SMT proofs) and external `--contract`
//! stateful protocol verification (valid impl passes BMC+induction; a subtly
//! buggy impl whose local rules hold is rejected with a multi-step
//! `COUNTEREXAMPLE` trace).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::parse_proof;
use cairn::sha256::sha256_hex;
use cairn::smt::{find_smt_solver, verify_program_smt};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("cairn_pr61_{label}_{}_{id}", std::process::id());
        if Path::new("/data01/tmp").is_dir() {
            let preferred = Path::new("/data01/tmp").join(&name);
            let _ = fs::remove_dir_all(&preferred);
            if fs::create_dir_all(&preferred).is_ok() {
                return Self(preferred);
            }
        }
        let dir = std::env::temp_dir().join(name);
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

fn run_cairnc(cwd: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd).args(args);
    for key in [
        "CAIRN_DISABLE_SMT",
        "CAIRN_SMT_CACHE",
        "CAIRN_SMT_CACHE_DIR",
        "CAIRN_EVAL_CACHE",
        "CAIRN_EVAL_CACHE_DIR",
        "CAIRN_REQUIRE_SMT",
        "CAIRN_VERIFY_EMITTED",
        "CAIRN_SMT_BIN",
        "CAIRN_BV_SMT_BIN",
        "CAIRN_DISABLE_BITWUZLA",
        "CAIRN_SMT_TIMEOUT_MS",
        "CAIRN_FORCE_C99_FALLBACK",
    ] {
        cmd.env_remove(key);
    }
    cmd.output().expect("spawn cairnc")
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

fn json_of(out: &Output) -> Json {
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    parse_json(text.trim()).unwrap_or_else(|e| panic!("invalid json ({e}): {text}"))
}

const UNINIT_CA: &str = r#"unit uninit v1
type Mode = Fast | Slow
type Payload = { amount: i64, mode: Mode, ready: bool }

op route(seed: i64, up: bool) -> i64
  budget auto
  rule when up && seed < 100i64 => out == seed + 1i64
  rule when !up && seed > -100i64 => out == seed - 1i64
{
  let mut p: Payload;
  p = Payload { amount: seed, mode: Mode.Fast, ready: up };
  let mode: Mode;
  if p.ready {
    mode = Mode.Fast;
  } else {
    mode = Mode.Slow;
  }
  let mut delta: i64;
  if mode == Mode.Fast {
    delta = 1i64;
  } else {
    delta = -1i64;
  }
  let flag: bool;
  flag = p.amount > 0i64;
  let mut outv: i64;
  if flag {
    outv = p.amount + delta;
  } else {
    outv = p.amount + delta;
  }
  return outv;
}

op zeroed(flag: bool) -> Payload
  budget auto
  rule when flag => out.amount == 0i64 && out.mode == Mode.Fast && out.ready
  rule when !flag => out.amount == 0i64 && out.mode == Mode.Fast && !out.ready
{
  let p: Payload;
  if flag {
    p = Payload { amount: 0i64, mode: Mode.Fast, ready: true };
  } else {
    p = Payload { amount: 0i64, mode: Mode.Fast, ready: false };
  }
  return p;
}
"#;

#[test]
fn version_flags_print_package_version_and_exit_zero() {
    let dir = TempDir::new("version");
    for flag in ["--version", "-V"] {
        let out = run_cairnc(dir.path(), &[flag]);
        assert_ok(&out, flag);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "cairnc 0.4.0");
        assert!(
            out.stderr.is_empty(),
            "{flag} wrote unexpected stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn uninitialized_typed_lets_pass_all_targets_and_untyped_is_rejected() {
    let dir = TempDir::new("uninit");
    fs::write(dir.path().join("uninit.ca"), UNINIT_CA).unwrap();

    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "uninit.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--json",
        ],
    );
    assert_ok(&build, "build --emit-all --fast");
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(
        report
            .get("verified_cases")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            > 0
    );

    let out_dir = dir.path().join("out");
    for artifact in [
        "cairn.h",
        "verify.ll",
        "release.ll",
        "cairn.ir.json",
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
        "cairn.proof.json",
    ] {
        assert!(
            out_dir.join(artifact).is_file(),
            "missing emitted artifact `{artifact}`"
        );
    }

    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "proof verify");
    let verified = json_of(&verify);
    assert_eq!(verified.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        verified
            .get("message")
            .and_then(Json::as_str)
            .map(|m| m.contains("VALID")),
        Some(true)
    );

    let proof_text = fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap();
    let chain = parse_proof(&proof_text).expect("parse proof");
    assert!(chain.header_sha256.is_some());
    assert!(chain.rust_sha256.is_some());
    assert!(chain.go_sha256.is_some());
    assert!(chain.ts_sha256.is_some());
    assert!(chain.py_sha256.is_some());

    // Untyped uninitialized `let x;` must be rejected cleanly.
    fs::write(
        dir.path().join("untyped.ca"),
        r#"unit untyped v1
op f(a: i64) -> i64
  budget auto
  rule when true => out == a
{
  let x;
  x = a;
  return x;
}
"#,
    )
    .unwrap();
    let untyped = run_cairnc(dir.path(), &["check", "untyped.ca", "--json"]);
    assert_eq!(untyped.status.code(), Some(3), "{}", combined(&untyped));
    let msg = combined(&untyped);
    assert!(msg.contains("expected ':' or '='"), "{msg}");
    assert!(msg.contains("uninitialized `let x`"), "{msg}");

    // The reserved zero intrinsic cannot be called explicitly.
    fs::write(
        dir.path().join("intrinsic.ca"),
        r#"unit intrinsic v1
op f(a: i64) -> i64
  budget auto
  rule when true => out == a
{
  return __cairn_zero();
}
"#,
    )
    .unwrap();
    let intrinsic = run_cairnc(dir.path(), &["check", "intrinsic.ca", "--json"]);
    assert_eq!(intrinsic.status.code(), Some(3), "{}", combined(&intrinsic));
    assert!(
        combined(&intrinsic).contains("reserved compiler intrinsic"),
        "{}",
        combined(&intrinsic)
    );
}

const BUILTINS_CA: &str = r#"unit ergo v1
type Level = Low | Mid | High
type Sample = { x: i64, lvl: Level, flag: bool }

op min64(a: i64, b: i64) -> i64
  budget auto
  rule when true => out <= a && out <= b && (out == a || out == b)
{
  return i64_min(a, b);
}

op max64(a: i64, b: i64) -> i64
  budget auto
  rule when true => out >= a && out >= b && (out == a || out == b)
{
  return i64_max(a, b);
}

op clamp64(x: i64, lo: i64, hi: i64) -> i64
  budget auto
  rule when lo <= hi => out >= lo && out <= hi && (out == x || out == lo || out == hi)
{
  return i64_clamp(x, lo, hi);
}

op min32(a: i32, b: i32) -> i32
  budget auto
  rule when true => out <= a && out <= b && (out == a || out == b)
{
  return i32_min(a, b);
}

op max32(a: i32, b: i32) -> i32
  budget auto
  rule when true => out >= a && out >= b && (out == a || out == b)
{
  return i32_max(a, b);
}

op clamp32(x: i32, lo: i32, hi: i32) -> i32
  budget auto
  rule when lo <= hi => out >= lo && out <= hi && (out == x || out == lo || out == hi)
{
  return i32_clamp(x, lo, hi);
}

op nested_minmax(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when a <= b && b <= c => out == b
  rule when c <= b && b <= a => out == b
{
  return i64_max(i64_min(a, b), i64_min(b, c));
}

op nested_clamp32(a: i32, b: i32, c: i32) -> i32
  budget auto
  rule when b <= c => out >= b && out <= c
{
  return i32_clamp(i32_max(a, b), b, c);
}
"#;

#[test]
fn minmax_clamp_builtins_full_smt_proofs_and_polyglot_parity() {
    let solver = find_smt_solver().expect("z3 required for builtin SMT proof test");
    let unit = parse_unit(BUILTINS_CA).expect("parse builtins fixture");
    let prog = check_program(vec![unit]).expect("check builtins fixture");
    let smt = verify_program_smt(&prog, &solver).expect("all builtin rules must prove via SMT");
    assert_eq!(smt.proved_protocols, 0);

    let dir = TempDir::new("builtins");
    fs::write(dir.path().join("ergo.ca"), BUILTINS_CA).unwrap();

    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "ergo.ca",
            "--out",
            "out",
            "--emit-all",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build, "build --emit-all --verify-emitted");
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(
        report
            .get("verified_cases")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            >= 100
    );

    let out_dir = dir.path().join("out");
    let proof_text = fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap();
    let chain = parse_proof(&proof_text).expect("parse builtins proof");
    assert!(chain.rust_sha256.is_some());
    assert!(chain.go_sha256.is_some());
    assert!(chain.ts_sha256.is_some());
    assert!(chain.py_sha256.is_some());
    assert!(out_dir.join("cairn_verified.rs").is_file());
    assert!(out_dir.join("cairn_verified.go").is_file());
    assert!(out_dir.join("cairn_verified.ts").is_file());
    assert!(out_dir.join("cairn_verified.py").is_file());

    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "proof verify builtins");
}

#[test]
fn minmax_clamp_shadowing_and_type_errors_are_crisp() {
    let dir = TempDir::new("shadow");
    fs::write(
        dir.path().join("provider.ca"),
        r#"unit provider v1
op i64_min(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a + b
{
  return a + b;
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("consumer.ca"),
        r#"unit consumer v1
uses provider
op shadowed(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a + b
{
  return i64_min(a, b);
}
op max_builtin(a: i64, b: i64) -> i64
  budget auto
  rule when true => out >= a && out >= b && (out == a || out == b)
{
  return i64_max(a, b);
}
"#,
    )
    .unwrap();
    let shadow = run_cairnc(
        dir.path(),
        &[
            "build",
            "provider.ca",
            "consumer.ca",
            "--out",
            "out_shadow",
            "--emit-all",
            "--fast",
            "--json",
        ],
    );
    assert_ok(&shadow, "cross-unit shadowed build");

    let write_and_check = |name: &str, src: &str| -> Output {
        fs::write(dir.path().join(name), src).unwrap();
        run_cairnc(dir.path(), &["check", name, "--json"])
    };

    let arity = write_and_check(
        "arity.ca",
        r#"unit arity v1
op f(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a
{
  return i64_min(a);
}
"#,
    );
    assert_eq!(arity.status.code(), Some(3), "{}", combined(&arity));
    assert!(
        combined(&arity).contains("call to `i64_min` expected 2 args, got 1"),
        "{}",
        combined(&arity)
    );

    let arg_ty = write_and_check(
        "arg_ty.ca",
        r#"unit arg_ty v1
op f(a: i32, b: i64) -> i64
  budget auto
  rule when true => out == b
{
  return i64_min(a, b);
}
"#,
    );
    assert_eq!(arg_ty.status.code(), Some(3), "{}", combined(&arg_ty));
    assert!(
        combined(&arg_ty).contains("arg 0 of `i64_min` expected `I64`, got `I32`"),
        "{}",
        combined(&arg_ty)
    );

    let clamp_ty = write_and_check(
        "clamp_ty.ca",
        r#"unit clamp_ty v1
op f(x: i32, lo: i32, hi: i64) -> i32
  budget auto
  rule when true => out == x
{
  return i32_clamp(x, lo, hi);
}
"#,
    );
    assert_eq!(clamp_ty.status.code(), Some(3), "{}", combined(&clamp_ty));
    assert!(
        combined(&clamp_ty).contains("arg 2 of `i32_clamp` expected `I32`, got `I64`"),
        "{}",
        combined(&clamp_ty)
    );

    let in_rule = write_and_check(
        "in_rule.ca",
        r#"unit in_rule v1
op f(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == i64_min(a, b)
{
  return a;
}
"#,
    );
    assert_eq!(in_rule.status.code(), Some(3), "{}", combined(&in_rule));
    assert!(
        combined(&in_rule).contains("`i64_min` is only supported inside op bodies"),
        "{}",
        combined(&in_rule)
    );
}

const PROTOCOL_SPEC: &str = r#"unit counter_proto v1

type Phase = Idle | Active | Done
type CounterState = { phase: Phase, count: i32 }

op init_counter() -> CounterState
  budget auto;

op step_start(s: CounterState) -> CounterState
  budget auto
  rule when s.phase == Phase.Idle => out.phase == Phase.Active;

op step_work(s: CounterState) -> CounterState
  budget auto
  rule when s.phase == Phase.Active && s.count < 100 => out.count == s.count + 1;

op step_finish(s: CounterState) -> CounterState
  budget auto
  rule when s.count >= 1 && s.phase == Phase.Active => out.phase == Phase.Done;

protocol CounterProtocol {
  state: CounterState
  init: init_counter
  bound: 3
  step: step_start
  step: step_work
  step: step_finish
  invariant done_has_count: state.phase != Phase.Done || state.count >= 1
}
"#;

const PROTOCOL_IMPL_GOOD: &str = r#"unit counter_proto v1

type Phase = Idle | Active | Done
type CounterState = { phase: Phase, count: i32 }

op init_counter() -> CounterState
  budget auto
{
  return CounterState { phase: Phase.Idle, count: 0 };
}

op step_start(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Idle {
    return CounterState { phase: Phase.Active, count: s.count };
  }
  return s;
}

op step_work(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active && s.count < 100 {
    return CounterState { phase: s.phase, count: s.count + 1 };
  }
  return s;
}

op step_finish(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active && s.count >= 1 {
    return CounterState { phase: Phase.Done, count: s.count };
  }
  return s;
}
"#;

const PROTOCOL_IMPL_BAD: &str = r#"unit counter_proto v1

type Phase = Idle | Active | Done
type CounterState = { phase: Phase, count: i32 }

op init_counter() -> CounterState
  budget auto
{
  return CounterState { phase: Phase.Idle, count: 0 };
}

op step_start(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Idle {
    return CounterState { phase: Phase.Active, count: s.count };
  }
  return s;
}

op step_work(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active && s.count < 100 {
    return CounterState { phase: s.phase, count: s.count + 1 };
  }
  return s;
}

op step_finish(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active {
    return CounterState { phase: Phase.Done, count: s.count };
  }
  return s;
}
"#;

#[test]
fn external_contract_protocol_passes_and_buggy_impl_rejected_with_trace() {
    let dir = TempDir::new("proto_contract");
    fs::write(dir.path().join("spec.ca"), PROTOCOL_SPEC).unwrap();
    fs::write(dir.path().join("good.ca"), PROTOCOL_IMPL_GOOD).unwrap();
    fs::write(dir.path().join("bad.ca"), PROTOCOL_IMPL_BAD).unwrap();

    let good = run_cairnc(
        dir.path(),
        &[
            "build",
            "good.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_good",
            "--emit-all",
            "--fast",
            "--json",
        ],
    );
    assert_ok(&good, "valid contract protocol build");
    let report = json_of(&good);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));

    let proof_text = fs::read_to_string(dir.path().join("out_good/cairn.proof.json")).unwrap();
    assert!(proof_text.contains("\"contracts\""), "{proof_text}");
    assert!(proof_text.contains("\"protocols\""), "{proof_text}");
    let chain = parse_proof(&proof_text).expect("parse contract protocol proof");
    assert_eq!(
        chain.contracts,
        vec![("spec.ca".to_string(), sha256_hex(PROTOCOL_SPEC.as_bytes()))]
    );
    let [proto] = &chain.protocols[..] else {
        panic!("expected one protocol record, got {:?}", chain.protocols);
    };
    assert_eq!(proto.unit, "counter_proto");
    assert_eq!(proto.name, "CounterProtocol");
    assert_eq!(proto.bound, 3);
    assert!(proto.inductive, "valid protocol must be 1-step inductive");
    assert_eq!(proto.invariants.len(), 1);
    assert_eq!(proto.invariants[0].name, "done_has_count");
    assert_eq!(proto.invariants[0].bmc, "unsat");
    assert_eq!(proto.invariants[0].inductive, "unsat");

    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out_good/cairn.proof.json",
            "--out",
            "out_good",
            "--json",
        ],
    );
    assert_ok(&verify, "proof verify contract protocol");
    let verified = json_of(&verify);
    assert_eq!(verified.get("ok"), Some(&Json::Bool(true)));
    let verified_protocols = verified
        .get("protocols")
        .and_then(Json::as_array)
        .expect("protocols in proof verify output");
    assert_eq!(verified_protocols.len(), 1);
    assert_eq!(
        verified_protocols[0].get("inductive"),
        Some(&Json::Bool(true))
    );
    assert_eq!(
        verified_protocols[0].get("name").and_then(Json::as_str),
        Some("CounterProtocol")
    );

    // Buggy step_finish satisfies the local single-op contract rules but
    // breaks the multi-step protocol invariant after Idle -> Active -> Done.
    let bad = run_cairnc(
        dir.path(),
        &[
            "build",
            "bad.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_bad",
            "--emit-all",
            "--fast",
            "--json",
        ],
    );
    assert_eq!(bad.status.code(), Some(4), "{}", combined(&bad));
    let msg = combined(&bad);
    assert!(msg.contains("PROTOCOL COUNTEREXAMPLE"), "{msg}");
    assert!(msg.contains("CounterProtocol.done_has_count"), "{msg}");
    assert!(msg.contains("step 0 [init_counter]"), "{msg}");
    assert!(msg.contains("step 1 [step_start]"), "{msg}");
    assert!(msg.contains("step 2 [step_finish]"), "{msg}");
    assert!(
        !msg.contains("COUNTEREXAMPLE: rule"),
        "buggy impl should pass local single-op rules: {msg}"
    );
    assert!(
        !dir.path().join("out_bad/cairn.proof.json").exists(),
        "failed protocol verification must not emit a proof"
    );
}

const STRICT_SMT_CA: &str = r#"unit strict_smt v1

type Wrap = { v: i64 }
type Color = Red | Blue

op wrap_same(a: Wrap, b: Wrap) -> bool
  budget auto
  rule when a == b => out == true
  rule when a != b => out == false
{
  return a == b;
}

op classify(c: Color) -> i64
  budget auto
  rule when c == Color.Red => out == 1i64
  rule when c != Color.Red => out == 2i64
{
  match c {
    Color.Red => { return 1i64; }
    _ => { return 2i64; }
  }
}

op clamp10(a: i64) -> i64
  budget auto
  rule when true => out >= 0i64 && out <= 10i64 && (a < 0i64 || a > 10i64 || out == a) && (a >= 0i64 || out == 0i64) && (a <= 10i64 || out == 10i64)
{
  let mut x: i64;
  x = a;
  let mut clamped: i64;
  clamped = i64_clamp(x, 0i64, 10i64);
  return clamped;
}

type Phase = Idle | Active | Done
type CounterState = { phase: Phase, count: i32 }

op init_counter() -> CounterState
  budget auto
{
  return CounterState { phase: Phase.Idle, count: 0 };
}

op step_start(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Idle {
    return CounterState { phase: Phase.Active, count: s.count };
  }
  return s;
}

op step_work(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active && s.count < 100 {
    return CounterState { phase: s.phase, count: s.count + 1 };
  }
  return s;
}

op step_finish(s: CounterState) -> CounterState
  budget auto
{
  if s.phase == Phase.Active && s.count >= 1 {
    return CounterState { phase: Phase.Done, count: s.count };
  }
  return s;
}

protocol CounterProtocol {
  state: CounterState
  init: init_counter
  bound: 3
  step: step_start
  step: step_work
  step: step_finish
  invariant safe_progress: (state.phase != Phase.Done || state.count >= 1) && state.count >= 0
}
"#;

fn find_bitwuzla() -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let candidate = dir.join("bitwuzla");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    let home = std::env::var_os("HOME")?;
    let candidate = PathBuf::from(home).join(".local/bin/bitwuzla");
    candidate.is_file().then_some(candidate)
}

fn run_cairnc_bitwuzla(cwd: &Path, bitwuzla: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd)
        .args(args)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_BV_SMT_BIN")
        .env_remove("CAIRN_SMT_TIMEOUT_MS")
        .env_remove("CAIRN_REQUIRE_SMT")
        .env("CAIRN_SMT_BIN", bitwuzla)
        .env("CAIRN_SMT_CACHE", "0")
        .env("CAIRN_EVAL_CACHE", "0");
    cmd.output().expect("spawn cairnc")
}

#[test]
fn strict_smtlib2_bitwuzla_only_build_and_proof_verify() {
    let Some(bitwuzla) = find_bitwuzla() else {
        eprintln!("skipping: bitwuzla not found on PATH or ~/.local/bin");
        return;
    };
    let dir = TempDir::new("bitwuzla_v031");
    fs::write(dir.path().join("strict.ca"), STRICT_SMT_CA).unwrap();
    let start = std::time::Instant::now();
    let build = run_cairnc_bitwuzla(
        dir.path(),
        &bitwuzla,
        &[
            "build",
            "strict.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--require-total-rules",
            "--require-strong-contracts",
            "--json",
        ],
    );
    let elapsed = start.elapsed();
    assert_ok(&build, "bitwuzla-only strict build");
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    let proof_text = fs::read_to_string(dir.path().join("out/cairn.proof.json")).unwrap();
    let chain = parse_proof(&proof_text).expect("parse strict proof");
    let [proto] = &chain.protocols[..] else {
        panic!("expected one protocol, got {:?}", chain.protocols);
    };
    assert_eq!(proto.name, "CounterProtocol");
    assert_eq!(proto.bound, 3);
    assert!(
        proto.inductive,
        "protocol must be 1-step inductive under bitwuzla"
    );
    assert_eq!(proto.solver, "bitwuzla");
    assert_eq!(proto.logic, "QF_BV");
    assert_eq!(proto.invariants.len(), 1);
    assert_eq!(proto.invariants[0].name, "safe_progress");
    assert_eq!(proto.invariants[0].bmc, "unsat");
    assert_eq!(proto.invariants[0].inductive, "unsat");

    let verify = run_cairnc_bitwuzla(
        dir.path(),
        &bitwuzla,
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "bitwuzla-only proof verify");
    let verified = json_of(&verify);
    assert_eq!(verified.get("ok"), Some(&Json::Bool(true)));
    eprintln!(
        "bitwuzla-only strict build + proof verify: {elapsed:?} (bitwuzla={})",
        bitwuzla.display()
    );
    assert!(
        elapsed.as_secs() < 5,
        "bitwuzla-only strict build took too long: {elapsed:?}"
    );
}

const SAT_BUILTINS_CA: &str = r#"unit demo.sat v1

op add_sat64(a: i64, b: i64) -> i64
  budget auto
  rule when b > 0i64 && a > 9223372036854775807i64 - b => out == 9223372036854775807i64
  rule when b < 0i64 && a < -9223372036854775808i64 - b => out == -9223372036854775808i64
  rule when b > 0i64 && a <= 9223372036854775807i64 - b => out == a + b
  rule when b < 0i64 && a >= -9223372036854775808i64 - b => out == a + b
  rule when b == 0i64 => out == a
{
  return i64_add_sat(a, b);
}

op sub_sat64(a: i64, b: i64) -> i64
  budget auto
  rule when b < 0i64 && a > 9223372036854775807i64 + b => out == 9223372036854775807i64
  rule when b > 0i64 && a < -9223372036854775808i64 + b => out == -9223372036854775808i64
  rule when b < 0i64 && a <= 9223372036854775807i64 + b => out == a - b
  rule when b > 0i64 && a >= -9223372036854775808i64 + b => out == a - b
  rule when b == 0i64 => out == a
{
  return i64_sub_sat(a, b);
}

op abs_sat64(a: i64) -> i64
  budget auto
  rule when a == -9223372036854775808i64 => out == 9223372036854775807i64
  rule when a > -9223372036854775808i64 && a < 0i64 => out == -a
  rule when a >= 0i64 => out == a
{
  return i64_abs_sat(a);
}

op add_sat32(a: i32, b: i32) -> i32
  budget auto
  rule when b > 0 && a > 2147483647 - b => out == 2147483647
  rule when b < 0 && a < -2147483648 - b => out == -2147483648
  rule when b > 0 && a <= 2147483647 - b => out == a + b
  rule when b < 0 && a >= -2147483648 - b => out == a + b
  rule when b == 0 => out == a
{
  return i32_add_sat(a, b);
}

op sub_sat32(a: i32, b: i32) -> i32
  budget auto
  rule when b < 0 && a > 2147483647 + b => out == 2147483647
  rule when b > 0 && a < -2147483648 + b => out == -2147483648
  rule when b < 0 && a <= 2147483647 + b => out == a - b
  rule when b > 0 && a >= -2147483648 + b => out == a - b
  rule when b == 0 => out == a
{
  return i32_sub_sat(a, b);
}

op abs_sat32(a: i32) -> i32
  budget auto
  rule when a == -2147483648 => out == 2147483647
  rule when a > -2147483648 && a < 0 => out == -a
  rule when a >= 0 => out == a
{
  return i32_abs_sat(a);
}

op corners64(a: i64, b: i64) -> i64
  budget auto
  rule when a == 9223372036854775807i64 && b == 1i64 => out == 9223372036854775807i64
  rule when a == -9223372036854775808i64 && b == -1i64 => out == -9223372036854775808i64
  rule when a == 0i64 && b == 0i64 => out == 0i64
{
  return i64_add_sat(a, b);
}

op corners32(a: i32, b: i32) -> i32
  budget auto
  rule when a == 2147483647 && b == 1 => out == 2147483647
  rule when a == -2147483648 && b == -1 => out == -2147483648
  rule when a == 0 && b == 0 => out == 0
{
  return i32_add_sat(a, b);
}
"#;

#[test]
fn saturating_builtins_full_smt_proofs_and_parity() {
    let solver = find_smt_solver().expect("z3 required for saturating builtin SMT proof test");
    let unit = parse_unit(SAT_BUILTINS_CA).expect("parse saturating builtins fixture");
    let prog = check_program(vec![unit]).expect("check saturating builtins fixture");
    let smt = verify_program_smt(&prog, &solver)
        .expect("all saturating builtin rules must prove via SMT");
    assert_eq!(smt.proved_protocols, 0);

    let dir = TempDir::new("sat_builtins");
    fs::write(dir.path().join("sat.ca"), SAT_BUILTINS_CA).unwrap();

    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "sat.ca",
            "--out",
            "out",
            "--emit-all",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(
        &build,
        "build saturating builtins --emit-all --verify-emitted",
    );
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(
        report
            .get("verified_cases")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            >= 100
    );

    let out_dir = dir.path().join("out");
    let proof_text = fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap();
    let chain = parse_proof(&proof_text).expect("parse saturating builtins proof");
    assert!(chain.rust_sha256.is_some());
    assert!(chain.go_sha256.is_some());
    assert!(chain.ts_sha256.is_some());
    assert!(chain.py_sha256.is_some());
    for artifact in [
        "cairn.h",
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
        "cairn.ir.json",
    ] {
        assert!(
            out_dir.join(artifact).is_file(),
            "missing emitted artifact `{artifact}`"
        );
    }

    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "proof verify saturating builtins");
    assert_eq!(json_of(&verify).get("ok"), Some(&Json::Bool(true)));
}

#[test]
fn saturating_builtins_shadowing_and_rejections_are_crisp() {
    let dir = TempDir::new("sat_shadow");
    fs::write(
        dir.path().join("provider.ca"),
        r#"unit provider v1
op i64_add_sat(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a
{
  return a;
}
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("consumer.ca"),
        r#"unit consumer v1
uses provider
op shadowed(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a
{
  return i64_add_sat(a, b);
}

op builtin_sub(a: i64, b: i64) -> i64
  budget auto
  rule when b < 0i64 && a > 9223372036854775807i64 + b => out == 9223372036854775807i64
  rule when b > 0i64 && a < -9223372036854775808i64 + b => out == -9223372036854775808i64
  rule when b < 0i64 && a <= 9223372036854775807i64 + b => out == a - b
  rule when b > 0i64 && a >= -9223372036854775808i64 + b => out == a - b
  rule when b == 0i64 => out == a
{
  return i64_sub_sat(a, b);
}
"#,
    )
    .unwrap();
    let shadow = run_cairnc(
        dir.path(),
        &[
            "build",
            "provider.ca",
            "consumer.ca",
            "--out",
            "out_shadow",
            "--emit-all",
            "--json",
        ],
    );
    assert_ok(&shadow, "cross-unit saturating builtin shadow build");
    assert_eq!(json_of(&shadow).get("ok"), Some(&Json::Bool(true)));

    let write_and_check = |name: &str, src: &str| -> Output {
        fs::write(dir.path().join(name), src).unwrap();
        run_cairnc(dir.path(), &["check", name, "--json"])
    };

    let arity = write_and_check(
        "arity.ca",
        r#"unit arity v1
op f(a: i64) -> i64
  budget auto
  rule when true => out == a
{
  return i64_add_sat(a);
}
"#,
    );
    assert_eq!(arity.status.code(), Some(3), "{}", combined(&arity));
    assert!(
        combined(&arity).contains("call to `i64_add_sat` expected 2 args, got 1"),
        "{}",
        combined(&arity)
    );

    let arg_ty = write_and_check(
        "arg_ty.ca",
        r#"unit arg_ty v1
op f(a: i32, b: i64) -> i64
  budget auto
  rule when true => out == b
{
  return i32_add_sat(a, b);
}
"#,
    );
    assert_eq!(arg_ty.status.code(), Some(3), "{}", combined(&arg_ty));
    assert!(
        combined(&arg_ty).contains("arg 1 of `i32_add_sat` expected `I32`, got `I64`"),
        "{}",
        combined(&arg_ty)
    );

    let in_rule_add = write_and_check(
        "in_rule_add.ca",
        r#"unit in_rule_add v1
op f(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == i64_add_sat(a, b)
{
  return a;
}
"#,
    );
    assert_eq!(
        in_rule_add.status.code(),
        Some(3),
        "{}",
        combined(&in_rule_add)
    );
    assert!(
        combined(&in_rule_add).contains("`i64_add_sat` is only supported inside op bodies"),
        "{}",
        combined(&in_rule_add)
    );

    let in_rule_abs = write_and_check(
        "in_rule_abs.ca",
        r#"unit in_rule_abs v1
op f(a: i32) -> i32
  budget auto
  rule when true => out == i32_abs_sat(a)
{
  return a;
}
"#,
    );
    assert_eq!(
        in_rule_abs.status.code(),
        Some(3),
        "{}",
        combined(&in_rule_abs)
    );
    assert!(
        combined(&in_rule_abs).contains("`i32_abs_sat` is only supported inside op bodies"),
        "{}",
        combined(&in_rule_abs)
    );
}

const UNDERSCORE_CA: &str = r#"unit demo.under v1

op million() -> i32
  budget auto
  rule when true => out == 1000000
{
  return 1_000_000;
}

op big63() -> i64
  budget auto
  rule when true => out == 700000000000000000i64
{
  return 700_000_000_000_000_000i64;
}

op min64() -> i64
  budget auto
  rule when true => out == -9223372036854775808i64
{
  return -9_223_372_036_854_775_808i64;
}

op min32() -> i32
  budget auto
  rule when true => out == -2147483648
{
  return -2_147_483_648;
}

op add_under(a: i64, b: i64) -> i64
  budget auto
  rule when a == 1_000_000i64 && b == 300_000i64 => out == 1_300_000i64
  rule when a == 1_000i64 && b == 2_000i64 => out == 3_000i64
{
  return a + b;
}
"#;

#[test]
fn numeric_literal_underscores_e2e_and_malformed_rejection() {
    let solver = find_smt_solver().expect("z3 required for underscore literal SMT proof test");
    let unit = parse_unit(UNDERSCORE_CA).expect("parse underscore fixture");
    let prog = check_program(vec![unit]).expect("check underscore fixture");
    let smt = verify_program_smt(&prog, &solver).expect("underscore rules must prove via SMT");
    assert_eq!(smt.proved_protocols, 0);

    let dir = TempDir::new("underscores");
    fs::write(dir.path().join("under.ca"), UNDERSCORE_CA).unwrap();
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "under.ca",
            "--out",
            "out",
            "--emit-all",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(
        &build,
        "build underscore literals --emit-all --verify-emitted",
    );
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(
        report
            .get("verified_cases")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            > 0
    );
    let out_dir = dir.path().join("out");
    for artifact in [
        "cairn.h",
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
        "cairn.proof.json",
    ] {
        assert!(
            out_dir.join(artifact).is_file(),
            "missing emitted artifact `{artifact}`"
        );
    }
    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "proof verify underscore literals");

    for (name, lit) in [
        ("bad_double.ca", "1__0"),
        ("bad_trail.ca", "1_"),
        ("bad_suffix.ca", "1_i64"),
    ] {
        let src = format!(
            r#"unit bad v1
op f() -> i32
  budget auto
{{
  return {lit};
}}
"#
        );
        fs::write(dir.path().join(name), src).unwrap();
        let out = run_cairnc(dir.path(), &["check", name, "--json"]);
        assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
        assert!(
            combined(&out).contains("5:11:")
                && combined(&out).contains("invalid numeric literal underscore placement"),
            "unexpected error for {lit}: {}",
            combined(&out)
        );
    }
}

#[test]
fn hex_literals_and_i32_unsigned_cmp_diagnostics_and_shadowing() {
    let valid_src = r#"unit hex_u32 v1

op u32_order(a: i32, b: i32) -> i32
  budget auto
  rule when i32_ult(a, b) => out == -0x1
  rule when a == b => out == 0x0
  rule when i32_ugt(a, b) => out == 0x1
{
  if i32_ult(a, b) {
    return 0xffff_ffff;
  }
  if i32_ule(a, b) && i32_uge(a, b) {
    return 0x0;
  }
  return 0x1;
}

op hex_corners() -> i32
  budget auto
  rule when true => out == 0x0 && i32_ult(0x7fff_ffff, 0x8000_0000) && i32_ult(0x8000_0000, 0xffff_ffff) && 0xFF_FF == 65535 && -0x8000_0000 == 0x8000_0000
{
  let lo: i32 = 0x7fff_ffff;
  let mid: i32 = 0x8000_0000;
  let hi: i32 = 0xffff_ffff;
  if i32_ult(lo, mid) && i32_ult(mid, hi) && i32_ugt(hi, lo) {
    return 0x0;
  }
  return 0x1;
}
"#;
    let dir = TempDir::new("hex_u32_diag");
    fs::write(dir.path().join("hex_u32.ca"), valid_src).unwrap();
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "hex_u32.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build, "hex + i32 unsigned cmp fast build");

    // User-defined op shadowing of unsigned comparison and uadd_sat builtins.
    let shadow_src = r#"unit shadow_u v1
op i32_ult(a: i32, b: i32) -> bool
  budget auto
{
  return a == b;
}
op i64_uadd_sat(a: i64, b: i64) -> i64
  budget auto
{
  return a;
}
op caller(x: i32, y: i64) -> i64
  budget auto
  rule when x == 0 => out == y
{
  if i32_ult(x, 0) {
    return i64_uadd_sat(y, 1i64);
  }
  return 0i64;
}
"#;
    let u = parse_unit(shadow_src).expect("parse shadow");
    let p = check_program(vec![u]).expect("user op shadowing must succeed");
    let solver = find_smt_solver().expect("z3 required");
    verify_program_smt(&p, &solver).expect("shadowed op SMT must pass");

    // Body-only rejection for i64_uadd_sat / i64_usub_sat in rules.
    for builtin in ["i64_uadd_sat", "i64_usub_sat"] {
        let bad_rule = format!(
            r#"unit bad_r v1
op f(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == {builtin}(a, b)
{{
  return a;
}}
"#
        );
        let err = check_program(vec![parse_unit(&bad_rule).unwrap()])
            .expect_err("unsigned sat in rule must fail");
        assert!(
            err.contains(builtin) && err.contains("only supported inside op bodies"),
            "unexpected error for {builtin}: {err}"
        );
    }

    // Wrong arity / type diagnostics for unsigned cmp builtins in body & rule.
    for (label, snippet, needle) in [
        (
            "wrong_arity_rule",
            "unit e1 v1\nop f(a: i64) -> bool budget auto rule when i64_ult(a) => out == true { return true; }\n",
            "expected 2 args",
        ),
        (
            "wrong_type_rule",
            "unit e2 v1\nop f(a: i32, b: i32) -> bool budget auto rule when i64_ult(a, b) => out == true { return true; }\n",
            "expected `I64`, got `I32`",
        ),
        (
            "wrong_type_body",
            "unit e3 v1\nop f(a: i64, b: i64) -> bool budget auto { return i32_ult(a, b); }\n",
            "expected `I32`, got `I64`",
        ),
    ] {
        let err = check_program(vec![parse_unit(snippet).unwrap()])
            .expect_err(&format!("{label} must fail"));
        assert!(err.contains(needle), "{label}: {err}");
    }

    // Malformed hex literals rejected with line:col errors.
    for (bad_lit, needle) in [
        ("0x", "invalid hex literal"),
        ("0X", "invalid hex literal"),
        ("0x_1", "invalid numeric literal underscore placement"),
        ("0x1_", "invalid numeric literal underscore placement"),
        ("0x1__2", "invalid numeric literal underscore placement"),
        ("0x1_i64", "invalid numeric literal underscore placement"),
        ("0x1_0000_0000", "exceeds 32-bit range"),
        ("0x1_0000_0000_0000_0000i64", "invalid integer"),
    ] {
        let src = format!("unit bh v1\nop f() -> i32 budget auto {{ return {bad_lit}; }}\n");
        let err = parse_unit(&src).expect_err(&format!("{bad_lit} must fail"));
        assert!(
            err.contains("2:") && err.contains(needle),
            "bad_lit={bad_lit}: {err}"
        );
    }
}


#[test]
fn unsigned_builtins_invariant_trace_rejections_and_shadowing_edges() {
    // Uppercase 0X prefix and underscore separators in rules and invariants,
    // plus i32 unsigned comparisons in rule `=>` and protocol `invariant`.
    let ok_src = r#"unit pos_u v1
type S = { n: i32, m: i64 }

op init_s() -> S
  budget auto
{
  return S { n: 0x7fff_ffff, m: 0XFFi64 };
}

op step_s(s: S) -> S
  budget auto
{
  return s;
}

op body_cmp(a: i32, b: i32) -> bool
  budget auto
  rule when i32_ult(a, b) => out == false
  rule when i32_ugt(a, b) => out == true
  rule when i32_ule(a, b) && a != b => !out
{
  return i32_ugt(a, b);
}

protocol PosP {
  state: S
  init: init_s
  bound: 2
  step: step_s
  invariant i32_bounds: i32_uge(state.n, 0x0) && i32_ule(state.n, 0x7fff_ffff)
  invariant i64_hex: i64_uge(state.m, 0X0i64) && i64_ult(state.m, 0x1_0000i64)
}
"#;
    let p = check_program(vec![parse_unit(ok_src).expect("parse ok")]).expect("check ok");
    let solver = find_smt_solver().expect("z3 required");
    verify_program_smt(&p, &solver).expect("SMT must pass");

    // User-op shadowing of i64_ult and i64_usub_sat in rules and invariants.
    let shadow_src = r#"unit sh2 v1
type St = { v: i64 }
op i64_ult(a: i64, b: i64) -> bool
  budget auto
{
  return a == b;
}
op i64_usub_sat(a: i64, b: i64) -> i64
  budget auto
{
  return a + b;
}
op caller(a: i64, b: i64) -> i64
  budget auto
  rule when true => out == a + b
{
  if i64_ult(a, b) {
    return i64_usub_sat(a, b);
  }
  return i64_usub_sat(a, b);
}
op init_st() -> St budget auto { return St { v: 0x0i64 }; }
op step_st(s: St) -> St budget auto { return St { v: i64_usub_sat(s.v, 0x1i64) }; }
protocol ShP {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant nonneg: state.v >= 0x0i64
}
"#;
    let sp = check_program(vec![parse_unit(shadow_src).expect("parse shadow")])
        .expect("shadow i64_ult/i64_usub_sat must check");
    verify_program_smt(&sp, &solver).expect("shadowed SMT must pass");

    // Body-only builtins rejected in rule when/assert, trace when, and invariant.
    let rule_pos_srcs = [
        (
            "rule assert",
            "unit r1 v1\nop h(x: i64) -> i64 budget auto { return x; }\nop f(a: i64, b: i64) -> i64 budget auto rule when true => out == i64_uadd_sat(a, b) { return a; }\n".to_string(),
        ),
        (
            "rule when",
            "unit r2 v1\nop h(x: i64) -> i64 budget auto { return x; }\nop f(a: i64, b: i64) -> i64 budget auto rule when i64_usub_sat(a, b) == a => out == b { return a; }\n".to_string(),
        ),
        (
            "trace when",
            "unit r3 v1\nop helper() -> i32 budget auto { return 1; }\nop f(a: i64, b: i64) -> i64 budget auto trace when i64_uadd_sat(a, b) > a => forbid helper { return a; }\n".to_string(),
        ),
        (
            "invariant",
            "unit r4 v1\ntype St = { v: i64 }\nop init_s() -> St budget auto { return St { v: 0x0i64 }; }\nop step_s(s: St) -> St budget auto { return s; }\nprotocol P { state: St init: init_s bound: 2 step: step_s invariant bad: i64_usub_sat(state.v, 0x1i64) >= 0x0i64 }\n".to_string(),
        ),
    ];
    for (label, src) in rule_pos_srcs {
        let err = check_program(vec![parse_unit(&src).expect("parse pos")])
            .expect_err(&format!("{label} body-only builtin must fail"));
        assert!(
            err.contains("only supported inside op bodies")
                && (err.contains("i64_uadd_sat") || err.contains("i64_usub_sat")),
            "{label}: {err}"
        );
    }

    // Arity/type diagnostics for sat builtins in body and unsigned cmps in invariant/body.
    for (label, snippet, needle) in [
        (
            "uadd_arity_body",
            "unit b1 v1\nop f(a: i64) -> i64 budget auto { return i64_uadd_sat(a); }\n",
            "expected 2 args",
        ),
        (
            "usub_type_body",
            "unit b2 v1\nop f(a: i32, b: i32) -> i64 budget auto { return i64_usub_sat(a, b); }\n",
            "expected `I64`, got `I32`",
        ),
        (
            "ult_arity_body",
            "unit b3 v1\nop f(a: i64) -> bool budget auto { return i64_ult(a); }\n",
            "expected 2 args",
        ),
        (
            "ult_type_invariant",
            "unit b4 v1\ntype St = { x: i32 }\nop init_s() -> St budget auto { return St { x: 0x0 }; }\nop step_s(s: St) -> St budget auto { return s; }\nprotocol P { state: St init: init_s bound: 2 step: step_s invariant bad: i64_ult(state.x, state.x) || state.x > 0 }\n",
            "expected `I64`, got `I32`",
        ),
        (
            "ule_type_rule",
            "unit b5 v1\nop f(a: i32, b: i32) -> bool budget auto rule when i32_ule(a, 0x1i64) => out == true { return true; }\n",
            "expected `I32`, got `I64`",
        ),
    ] {
        let err = check_program(vec![parse_unit(snippet).expect("parse err case")])
            .expect_err(label);
        assert!(err.contains(needle), "{label}: {err}");
    }

    // Additional malformed hex literals: bare with suffix and beyond u64::MAX without suffix.
    for bad in [
        "0x0g",
        "0x_i64",
        "0xffffffffffffffffffff",
        "0x1_ffff_ffff_ffff_ffffi64",
    ] {
        let src = format!("unit hx v1\nop f() -> i32 budget auto {{ return {bad}; }}\n");
        let err = parse_unit(&src).expect_err("malformed hex must fail");
        assert!(err.contains("2:"), "expected line:col in {bad}: {err}");
    }
}

const CONST_BASE_CA: &str = r#"unit cbase v1
type BaseMode = On | Off
const LIMIT: i64 = 0x10i64 + 6i64;
const DOUBLE: i64 = LIMIT * 2i64;
const NEG_DIV: i32 = i32(-7) / 2;
const REM_MIN: i64 = -9223372036854775808i64 % -1i64;
const DIV_MIN: i64 = -9223372036854775808i64 / -1i64;
const ENABLED: bool = LIMIT > 10i64 && !false;
const DEFAULT_MODE: BaseMode = BaseMode.On;
op base_add(x: i64) -> i64
  budget auto
{
  return x + LIMIT;
}
op base_pick(m: BaseMode) -> i64
  budget auto
{
  if m == BaseMode.On {
    return LIMIT;
  }
  return DOUBLE;
}
"#;

const CONST_MAIN_CA: &str = r#"unit cmain v1
uses cbase
const ALIAS: i64 = cbase.DOUBLE;
const COMBINED: i64 = cbase.LIMIT + ALIAS;
const DIVCHECK: i64 = cbase.DIV_MIN;
op helper_io() -> i32
  budget auto
{
  return 1;
}
op f(x: i64, m: BaseMode) -> i64
  budget auto
  rule when x >= 0i64 && x <= 1_000_000i64 => out == x + COMBINED + i64(cbase.NEG_DIV)
  rule when x < 0i64 => out == COMBINED + i64(cbase.NEG_DIV)
  rule when m == cbase.DEFAULT_MODE && x >= 0i64 && x <= 1_000_000i64 => out >= 0i64
  trace when cbase.ENABLED => forbid helper_io
{
  let mut COMBINED: i64 = 0i64;
  if x >= 0i64 {
    COMBINED = x + 66i64;
  } else {
    COMBINED = 66i64;
  }
  return COMBINED - 3i64;
}
op pick(m: BaseMode) -> i64
  budget auto
  rule when m == cbase.DEFAULT_MODE => out == 22i64
  rule when m != cbase.DEFAULT_MODE => out == 44i64
{
  if m == cbase.DEFAULT_MODE {
    return 22i64;
  }
  return 44i64;
}
op init_c() -> i64
  budget auto
{
  return 0i64;
}
op step_c(x: i64) -> i64
  budget auto
{
  if x < 2i64 {
    return x + 1i64;
  }
  return x;
}
protocol COnly {
  state: i64
  init: init_c
  bound: 2
  step: step_c
  invariant bounds: state >= 0i64 && state <= 2i64 && 2i64 < COMBINED && cbase.REM_MIN == 0i64
}
"#;

#[test]
fn typed_consts_fold_across_units_backends_and_protocol_proofs() {
    let dir = TempDir::new("consts_e2e");
    fs::write(dir.path().join("cbase.ca"), CONST_BASE_CA).unwrap();
    fs::write(dir.path().join("cmain.ca"), CONST_MAIN_CA).unwrap();
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "cbase.ca",
            "cmain.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build, "const --emit-all --fast --verify-emitted");
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert!(report.get("rust_sha256").is_some());
    assert!(report.get("go_sha256").is_some());
    assert!(report.get("ts_sha256").is_some());
    assert!(report.get("py_sha256").is_some());
    let out_dir = dir.path().join("out");
    let chain = parse_proof(&fs::read_to_string(out_dir.join("cairn.proof.json")).unwrap()).unwrap();
    let [proto] = &chain.protocols[..] else {
        panic!("expected one protocol record");
    };
    assert!(proto.inductive);
    let verify = run_cairnc(
        dir.path(),
        &["proof", "verify", "out/cairn.proof.json", "--out", "out", "--json"],
    );
    assert_ok(&verify, "proof verify consts");
    // Folded constants substitute cleanly into canonical IR + all emitters.
    let rust = fs::read_to_string(out_dir.join("cairn_verified.rs")).unwrap();
    assert!(rust.contains("66") || rust.contains("+ 66"), "{rust}");
}

#[test]
fn typed_const_shadowing_and_contract_injection() {
    let dir = TempDir::new("consts_contract");
    fs::write(
        dir.path().join("spec.ca"),
        r#"unit csettle v1
type CMode = Fast | Slow
const STEP: i32 = 3;
const DEFAULT_MODE: CMode = CMode.Fast
op csettle(amount: i32) -> i32
  budget auto
  rule when amount > 0 => out == amount + STEP
  rule when amount <= 0 => out == STEP
;
"#,
    )
    .unwrap();
    let impl_omit = r#"unit csettle v1
type CMode = Fast | Slow
op csettle(amount: i32) -> i32
  budget auto
{
  if amount > 0 {
    return amount + 3;
  }
  return 3;
}
"#;
    fs::write(dir.path().join("omit.ca"), impl_omit).unwrap();
    let good = run_cairnc(
        dir.path(),
        &[
            "build",
            "omit.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_ok",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&good, "contract const injection build");
    let bad = impl_omit.replace("amount + 3", "amount + 4").replace("return 3;", "return 4;");
    let bad = format!("{}\nconst STEP: i32 = 4;\n", bad);
    fs::write(dir.path().join("bad.ca"), bad).unwrap();
    let out = run_cairnc(dir.path(), &["check", "bad.ca", "--contract", "spec.ca"]);
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    assert!(
        combined(&out).contains("CONTRACT MISMATCH: const `csettle.STEP`"),
        "{}",
        combined(&out)
    );

    // Parameter and local shadowing must not rewrite identifiers to consts.
    let p = check_program(vec![
        parse_unit(
            "unit psh v1\nconst X: i32 = 7;\nop f(X: i32) -> i32\n  budget auto\n  rule when X > 0 => out == X + 1\n{\n  let X: i32 = X + 1;\n  return X;\n}\n",
        )
        .unwrap(),
    ])
    .expect("param/local shadow const");
    let f = &p.units[0].ops[0];
    assert!(matches!(f.rules[0].assert, cairn::ast::Expr::Binary { .. }));
    match &f.body {
        cairn::ast::OpBody::Native(stmts) => match &stmts[0] {
            cairn::ast::Stmt::Let { expr, .. } => {
                assert!(matches!(expr, cairn::ast::Expr::Binary { .. }))
            }
            other => panic!("expected let, got {other:?}"),
        },
        other => panic!("expected native body, got {other:?}"),
    }
}

#[test]
fn typed_const_errors_are_crisp() {
    for (label, src, needle) in [
        (
            "duplicate",
            "unit e1 v1\nconst A: i32 = 1;\nconst A: i32 = 2;\n",
            "duplicate const `A`",
        ),
        (
            "type_mismatch",
            "unit e2 v1\nconst A: i64 = 1;\n",
            "type mismatch",
        ),
        (
            "cycle",
            "unit e3 v1\nconst A: i32 = B;\nconst B: i32 = A;\n",
            "cyclic const definition: A -> B -> A",
        ),
        (
            "non_const_call",
            "unit e4 v1\nop h() -> i32 budget auto { return 1; }\nconst A: i32 = h();\n",
            "non-constant expression",
        ),
        (
            "enum_collision",
            "unit e5 v1\ntype E = A | B\nconst A: i32 = 1;\n",
            "collides with enum variant",
        ),
        (
            "struct_type_rejected",
            "unit e6 v1\ntype P = { a: i32 }\nconst A: P = P { a: 1 };\n",
            "not bool/i32/i64/enum",
        ),
        (
            "struct_literal_rejected",
            "unit e6b v1\ntype P = { a: i32 }\nconst A: i32 = P { a: 1 };\n",
            "non-constant expression",
        ),
        (
            "dotted_name",
            "unit e7 v1\nconst A.B: i32 = 1;\n",
            "invalid const name",
        ),
    ] {
        let err = check_program(vec![parse_unit(src).expect("parse err case")])
            .expect_err(&format!("{label} must fail"));
        assert!(
            err.contains(":") && err.contains(needle),
            "{label}: expected line:col + {needle}, got {err}"
        );
        assert!(err.split(':').next().unwrap().chars().all(|c| c.is_ascii_digit()));
    }
    let u1 = parse_unit("unit u1 v1\nconst X: i32 = 1;\n").unwrap();
    let u2 = parse_unit("unit u2 v1\nconst X: i32 = 2;\n").unwrap();
    let uc = parse_unit("unit uc v1\nuses u1, u2\nconst Y: i32 = X;\n").unwrap();
    let err = check_program(vec![u1, u2, uc]).expect_err("ambiguous const must fail");
    assert!(
        err.contains("ambiguous const `X`") && err.starts_with("3:"),
        "{err}"
    );
}

#[test]
fn module_consts_fold_across_units_bodies_rules_traces_invariants_and_all_backends() {
    let dir = TempDir::new("consts_e2e");
    let limits_src = r#"unit pa.limits v1
type Mode = Fast | Slow

const MAX_TMPFS_MB: i64 = 8_796_093_022_207i64;
const SENTINEL_FE: i64 = 0xffff_ffff_ffff_fffei64;
const SENTINEL_FF: i64 = 0xffff_ffff_ffff_ffffi64;
const LOW_I32: i32 = -16_500
const CAP_I32: i32 = 20_000_000;
const FWD_I32: i32 = BASE_I32 + 10;
const BASE_I32: i32 = 32;
const WRAP_ADD32: i32 = 0x7fff_ffff + 1;
const WRAP_SUB32: i32 = -2147483648 - 1;
const WRAP_MUL32: i32 = 65_536 * 65_536;
const DIV_ZERO32: i32 = 42 / 0;
const REM_ZERO32: i32 = 42 % 0;
const MIN_DIV_NEG1_32: i32 = -2147483648 / -1;
const MIN_REM_NEG1_32: i32 = -2147483648 % -1;
const NEG_MIN32: i32 = -WRAP_ADD32;
const WRAP_ADD64: i64 = 0x7fff_ffff_ffff_ffffi64 + 1i64;
const DIV_ZERO64: i64 = 99i64 / 0i64;
const REM_ZERO64: i64 = 99i64 % 0i64;
const MIN_DIV_NEG1_64: i64 = WRAP_ADD64 / -1i64;
const MIN_REM_NEG1_64: i64 = WRAP_ADD64 % -1i64;
const CAST_W: i64 = i64(LOW_I32);
const CAST_N: i32 = i32(SENTINEL_FE);
const FLAG_OK: bool = (FWD_I32 == 42) && (LOW_I32 < CAP_I32) && (SENTINEL_FF == -1i64) && !(WRAP_MUL32 != 0);
const DEFAULT_MODE: Mode = Mode.Fast;

op helper() -> i32
  budget auto
{
  return BASE_I32;
}
"#;
    let policy_src = r#"unit policy v1
uses pa.limits

type Cfg = { limit: i64, mode: Mode, tag: i32 }

const LOCAL_BONUS: i32 = 8;

op check_arith(x: i64) -> i64
  budget auto
  trace when FLAG_OK => forbid helper
  rule when i64_ult(x, pa.limits.SENTINEL_FE) && x >= CAST_W && x <= MAX_TMPFS_MB => out == x
  rule when x < CAST_W => out == CAST_W
{
  let m = DEFAULT_MODE;
  let bonus = match m {
    Mode.Fast => LOCAL_BONUS,
    Mode.Slow => LOW_I32,
  };
  let adj = if bonus == policy.LOCAL_BONUS {
    DIV_ZERO64 + REM_ZERO64 + MIN_REM_NEG1_64
  } else {
    pa.limits.MIN_DIV_NEG1_64 - WRAP_ADD64
  };
  return i64_clamp(x, CAST_W, MAX_TMPFS_MB) + adj;
}

op check_i32_edges() -> i32
  budget auto
  rule when true => out == 48
{
  return policy.LOCAL_BONUS + FWD_I32 + DIV_ZERO32 + REM_ZERO32 + MIN_REM_NEG1_32 + CAST_N;
}

op check_wrap32(pick: i32) -> i32
  budget auto
  rule when pick == 0 => out == -2147483648
  rule when pick == 1 => out == -2147483648
  rule when pick == 2 => out == -2147483648
  rule when pick != 0 && pick != 1 && pick != 2 => out == 2147483647
{
  if pick == 0 {
    return WRAP_ADD32;
  }
  if pick == 1 {
    return MIN_DIV_NEG1_32;
  }
  if pick == 2 {
    return NEG_MIN32;
  }
  return WRAP_SUB32;
}

op check_min64(pick: i32) -> i64
  budget auto
  rule when pick == 0 => out == -9223372036854775808i64
  rule when pick != 0 => out == -9223372036854775808i64
{
  if pick == 0 {
    return WRAP_ADD64;
  }
  return MIN_DIV_NEG1_64;
}

op init_cfg() -> Cfg
  budget auto
{
  return Cfg { limit: MAX_TMPFS_MB, mode: DEFAULT_MODE, tag: CAP_I32 };
}

op step_cfg(c: Cfg) -> Cfg
  budget auto
{
  return Cfg { tag: pa.limits.CAP_I32, ..c };
}

protocol CfgProto {
  state: Cfg
  init: init_cfg
  bound: 2
  step: step_cfg
  invariant limit_ok: i64_ule(state.limit, MAX_TMPFS_MB) && state.mode == DEFAULT_MODE && state.tag == pa.limits.CAP_I32
}
"#;
    fs::write(dir.path().join("pa_limits.ca"), limits_src).unwrap();
    fs::write(dir.path().join("policy.ca"), policy_src).unwrap();

    let prog = check_program(vec![
        parse_unit(limits_src).expect("parse pa.limits"),
        parse_unit(policy_src).expect("parse policy"),
    ])
    .expect("check consts program");
    let solver = find_smt_solver().expect("z3 required");
    verify_program_smt(&prog, &solver).expect("SMT must pass on folded consts");

    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "pa_limits.ca",
            "policy.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build, "consts build --emit-all --fast --verify-emitted");
    let report = json_of(&build);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));

    let verify = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_ok(&verify, "consts proof verify");
    assert_eq!(json_of(&verify).get("ok"), Some(&Json::Bool(true)));

    let lint = run_cairnc(
        dir.path(),
        &["lint", "pa_limits.ca", "policy.ca", "--json"],
    );
    assert_ok(&lint, "consts lint");
    assert_eq!(json_of(&lint).get("ok"), Some(&Json::Bool(true)));
}

#[test]
fn module_consts_shadowing_by_params_locals_out_and_state() {
    let dir = TempDir::new("consts_shadow");
    let src = r#"unit shadow_c v1
type St = { v: i32 }

const LIMIT: i64 = 100i64;
const K: i32 = 5;
const out: i32 = 77;
const state: i32 = 99;

op h() -> i32
  budget auto
{
  return 1;
}

op param_shadow(LIMIT: i64) -> i64
  budget auto
  trace when LIMIT == 0i64 => forbid h
  rule when LIMIT > shadow_c.LIMIT => out == LIMIT
  rule when LIMIT <= shadow_c.LIMIT => out == shadow_c.LIMIT
{
  if LIMIT > shadow_c.LIMIT {
    return LIMIT;
  }
  return shadow_c.LIMIT;
}

op local_shadow(x: i64) -> i64
  budget auto
  rule when x >= -100i64 && x <= 100i64 => out == x + LIMIT + 1i64
{
  let LIMIT: i64 = x + LIMIT;
  return LIMIT + 1i64;
}

op block_shadow(flag: bool) -> i32
  budget auto
  rule when flag => out == 25
  rule when !flag => out == 5
{
  let mut acc: i32 = 0;
  if flag {
    let K: i32 = 20;
    acc = K;
  }
  return acc + K;
}

op out_shadow() -> i32
  budget auto
  rule when true => out == 77
{
  return out;
}

op out_rule_shadow(x: i32) -> i32
  budget auto
  rule when x != 77 => out == x
{
  return x;
}

op init_st() -> St
  budget auto
{
  return St { v: state };
}

op step_st(s: St) -> St
  budget auto
{
  return s;
}

protocol StP {
  state: St
  init: init_st
  bound: 2
  step: step_st
  invariant keep: state.v == 99
}
"#;
    fs::write(dir.path().join("shadow_c.ca"), src).unwrap();
    let prog = check_program(vec![parse_unit(src).expect("parse shadow")]).expect("check shadow");
    let solver = find_smt_solver().expect("z3 required");
    verify_program_smt(&prog, &solver).expect("shadow SMT must pass");

    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "shadow_c.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build, "shadow build --emit-all --fast --verify-emitted");
}

#[test]
fn module_consts_contract_injection_equivalence_and_mismatch() {
    let dir = TempDir::new("consts_contract");
    let spec_src = r#"unit ctr v1
type Mode = Ok | Halt

const CAP: i64 = 100i64;
const STEP: i64 = 50i64 + 50i64;
const DEF: Mode = Mode.Ok;

op clamp_cap(x: i64) -> i64
  budget auto
  rule when x > CAP => out == CAP
  rule when x >= 0i64 && x <= STEP => out == x;

op init_m() -> Mode
  budget auto;

op step_m(m: Mode) -> Mode
  budget auto;

protocol MP {
  state: Mode
  init: init_m
  bound: 2
  step: step_m
  invariant ok_only: state == DEF
}
"#;
    let impl_omit_src = r#"unit ctr v1
type Mode = Ok | Halt

op clamp_cap(x: i64) -> i64
  budget auto
{
  if x > CAP {
    return CAP;
  }
  return x;
}

op init_m() -> Mode
  budget auto
{
  return DEF;
}

op step_m(m: Mode) -> Mode
  budget auto
{
  return m;
}
"#;
    let impl_equiv_src = r#"unit ctr v1
type Mode = Ok | Halt

const CAP: i64 = 25i64 * 4i64;
const STEP: i64 = 100i64;
const DEF: Mode = Mode.Ok;

op clamp_cap(x: i64) -> i64
  budget auto
  rule when x > 100i64 => out == 100i64
  rule when x >= 0i64 && x <= 100i64 => out == x
{
  return i64_min(x, CAP);
}

op init_m() -> Mode
  budget auto
{
  return DEF;
}

op step_m(m: Mode) -> Mode
  budget auto
{
  return m;
}

protocol MP {
  state: Mode
  init: init_m
  bound: 2
  step: step_m
  invariant ok_only: state == Mode.Ok
}
"#;
    let impl_violate_src = r#"unit ctr v1
type Mode = Ok | Halt

op clamp_cap(x: i64) -> i64
  budget auto
{
  return x;
}

op init_m() -> Mode
  budget auto
{
  return DEF;
}

op step_m(m: Mode) -> Mode
  budget auto
{
  return m;
}
"#;
    let impl_bad_val_src = format!(
        "{}\nconst CAP: i64 = 99i64;\n",
        impl_omit_src
    );
    let impl_bad_ty_src = format!(
        "{}\nconst CAP: i32 = 100;\n",
        impl_omit_src
    );
    fs::write(dir.path().join("spec.ca"), spec_src).unwrap();
    fs::write(dir.path().join("impl_omit.ca"), impl_omit_src).unwrap();
    fs::write(dir.path().join("impl_equiv.ca"), impl_equiv_src).unwrap();
    fs::write(dir.path().join("impl_violate.ca"), impl_violate_src).unwrap();
    fs::write(dir.path().join("impl_bad_val.ca"), impl_bad_val_src).unwrap();
    fs::write(dir.path().join("impl_bad_ty.ca"), impl_bad_ty_src).unwrap();

    // Case G: standalone contract lint.
    let lint = run_cairnc(dir.path(), &["lint", "--contract", "spec.ca", "--json"]);
    assert_ok(&lint, "standalone contract lint");

    // Case A: impl omits consts, inherits folded consts + rules + protocol.
    let build_a = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl_omit.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_a",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build_a, "contract omit consts build");
    let pv_a = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out_a/cairn.proof.json",
            "--out",
            "out_a",
            "--json",
        ],
    );
    assert_ok(&pv_a, "contract omit consts proof verify");

    // Case B: impl redeclares equivalent folded consts + literal rules/invariants.
    let build_b = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl_equiv.ca",
            "--contract",
            "spec.ca",
            "--out",
            "out_b",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build_b, "contract equiv consts build");

    // Case C: multi-unit impl where non-contracted `app` uses impl-only const on `base`.
    let base_spec = r#"unit base v1
const LIMIT: i64 = 50i64;
op clamp_b(x: i64) -> i64
  budget auto
  rule when x > LIMIT => out == LIMIT;
"#;
    let base_impl = r#"unit base v1
const EXTRA: i64 = 7i64;
op clamp_b(x: i64) -> i64
  budget auto
{
  return i64_min(x, LIMIT);
}
"#;
    let app_impl = r#"unit app v1
uses base
op bonus() -> i64
  budget auto
  rule when true => out == 7i64
{
  return EXTRA;
}
"#;
    fs::write(dir.path().join("base_spec.ca"), base_spec).unwrap();
    fs::write(dir.path().join("base.ca"), base_impl).unwrap();
    fs::write(dir.path().join("app.ca"), app_impl).unwrap();
    let build_c = run_cairnc(
        dir.path(),
        &[
            "build",
            "base.ca",
            "app.ca",
            "--contract",
            "base_spec.ca",
            "--out",
            "out_c",
            "--emit-all",
            "--fast",
            "--verify-emitted",
            "--json",
        ],
    );
    assert_ok(&build_c, "multi-unit contract with impl-only const");

    // Case D: impl violates injected contract rule -> exit code 4.
    let viol = run_cairnc(
        dir.path(),
        &["verify", "impl_violate.ca", "--contract", "spec.ca"],
    );
    assert_eq!(
        viol.status.code(),
        Some(4),
        "expected exit 4 on injected rule violation:\n{}",
        combined(&viol)
    );

    // Cases E & F: mismatched value or type -> CONTRACT MISMATCH.
    for file in ["impl_bad_val.ca", "impl_bad_ty.ca"] {
        let out = run_cairnc(dir.path(), &["verify", file, "--contract", "spec.ca"]);
        assert!(!out.status.success(), "{file} must fail");
        let text = combined(&out);
        assert!(text.contains("CONTRACT MISMATCH"), "{file}: {text}");
    }
}

#[test]
fn module_consts_diagnostics_fail_closed_with_line_col() {
    let check_src = |units: Vec<&str>| -> Result<(), String> {
        let parsed = units
            .into_iter()
            .map(|s| parse_unit(s).expect("parse fixture"))
            .collect();
        check_program(parsed).map(|_| ())
    };

    for (label, src, needles) in [
        (
            "duplicate",
            "unit d v1\nconst A: i32 = 1;\nconst A: i32 = 2;\n",
            vec!["3:", "duplicate const `A`"],
        ),
        (
            "dotted_name",
            "unit d v1\nconst a.b: i32 = 1;\n",
            vec!["2:", "invalid const name `a.b`"],
        ),
        (
            "builtin_i64",
            "unit d v1\nconst i64: i32 = 1;\n",
            vec!["2:", "collides with built-in"],
        ),
        (
            "builtin_true",
            "unit d v1\nconst true: bool = false;\n",
            vec!["2:", "collides with built-in"],
        ),
        (
            "variant_collision",
            "unit d v1\ntype E = Ok | Err\nconst Ok: i32 = 1;\n",
            vec!["3:", "collides with enum variant"],
        ),
        (
            "struct_const",
            "unit d v1\ntype P = { x: i32 }\nconst C: P = 1;\n",
            vec!["3:", "cannot have struct type"],
        ),
        (
            "decl_type_mismatch",
            "unit d v1\nconst X: i32 = true;\n",
            vec!["2:", "declared `I32`, got `Bool`"],
        ),
        (
            "binary_type_mismatch",
            "unit d v1\nconst X: i32 = 1 + 2i64;\n",
            vec!["2:", "type mismatch"],
        ),
        (
            "self_cycle",
            "unit d v1\nconst A: i32 = A;\n",
            vec!["2:", "cyclic const definition: A -> A"],
        ),
        (
            "mutual_cycle",
            "unit d v1\nconst A: i32 = B;\nconst B: i32 = A;\n",
            vec!["2:", "cyclic const definition: A -> B -> A"],
        ),
        (
            "non_const_op_call",
            "unit d v1\nop f() -> i32 budget auto { return 1; }\nconst X: i32 = f();\n",
            vec!["3:", "non-const", "f"],
        ),
        (
            "non_const_if_expr",
            "unit d v1\nconst X: i32 = if true { 1 } else { 2 };\n",
            vec!["2:", "non-const `if`"],
        ),
        (
            "non_const_match_expr",
            "unit d v1\ntype E = A | B\nconst X: i32 = match E.A { E.A => 1, E.B => 2 };\n",
            vec!["3:", "non-const `match`"],
        ),
        (
            "non_const_struct_lit",
            "unit d v1\ntype P = { x: i32 }\nconst X: i32 = P { x: 1 };\n",
            vec!["3:", "struct lit `P`"],
        ),
        (
            "unknown_ident",
            "unit d v1\nconst X: i32 = NOPE;\n",
            vec!["2:", "unknown or non-const `NOPE`"],
        ),
    ] {
        let err = check_src(vec![src]).expect_err(&format!("{label} must fail"));
        for needle in needles {
            assert!(err.contains(needle), "{label}: missing {needle:?} in {err}");
        }
        assert!(
            !err.contains("__cairn_if") && !err.contains("__cairn_match"),
            "{label}: leaked internal intrinsic name: {err}"
        );
    }

    // Ambiguous cross-unit const fails with candidate unit names; qualified succeeds.
    let ua = "unit ua v1\nconst SHARED: i32 = 1;\n";
    let ub = "unit ub v1\nconst SHARED: i32 = 2;\n";
    let uc_ambig = "unit uc v1\nuses ua, ub\nop f() -> i32 budget auto { return SHARED; }\n";
    let ambig_err = check_src(vec![ua, ub, uc_ambig]).expect_err("ambiguous const must fail");
    assert!(
        ambig_err.contains("3:")
            && ambig_err.contains("ambiguous const `SHARED`")
            && ambig_err.contains("ua")
            && ambig_err.contains("ub"),
        "unexpected ambiguous err: {ambig_err}"
    );
    let uc_qual = "unit uc v1\nuses ua, ub\nop f() -> i32 budget auto rule when true => out == 3 { return ua.SHARED + ub.SHARED; }\n";
    check_src(vec![ua, ub, uc_qual]).expect("qualified cross-unit consts must succeed");

    // Non-visible transitive const is rejected.
    let ta = "unit ta v1\nconst ONLY_A: i32 = 9;\n";
    let tb = "unit tb v1\nuses ta\n";
    let tc = "unit tc v1\nuses tb\nop f() -> i32 budget auto { return ta.ONLY_A; }\n";
    let trans_err = check_src(vec![ta, tb, tc]).expect_err("transitive const must fail");
    assert!(
        trans_err.contains("unknown") && trans_err.contains("ta"),
        "unexpected transitive err: {trans_err}"
    );

    // Cross-unit nominal enum shadowing soundness: `main.E` shadows `other.E`.
    let other = "unit other v1\ntype E = X | Y\nconst C: E = E.X;\n";
    let main_u = "unit main v1\nuses other\ntype E = P | Q\nop f() -> E budget auto { return other.C; }\n";
    let nom_err = check_src(vec![other, main_u]).expect_err("nominal enum shadowing must fail");
    assert!(
        nom_err.contains("4:") && nom_err.contains("not visible"),
        "unexpected nominal enum err: {nom_err}"
    );
}
