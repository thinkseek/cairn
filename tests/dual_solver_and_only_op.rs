//! Integration tests for `cairnc verify --only-op`, parallel per-op `eval.rs`
//! caching, and Z3 + Bitwuzla dual-solver `QF_BV` fallback routing.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::expected_verified_cases;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_dual_{label}_{}_{id}", std::process::id()));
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

const OPS_CA: &str = r#"unit incops v1

op clamp(x: i32) -> i32
  budget auto
  rule when x < 0 => out == x
{
  return x;
}

op good(x: i32) -> i32
  budget auto
  rule when x >= 0 => out == x + 1
  rule when x < 0 => out == clamp(x)
{
  if x >= 0 {
    return x + 1;
  }
  return clamp(x);
}

op bad(x: i32) -> i32
  budget auto
  rule when x >= 0 => out > 0
{
  return x;
}
"#;

const CACHE_CA: &str = r#"unit evalcache v1

op beta(a: i32, b: i32) -> i32
  budget auto
  rule when a >= 0 => out == a + b
  rule when a < 0 => out == a - b
{
  if a >= 0 {
    return a + b;
  }
  return a - b;
}

op alpha(x: i32) -> i32
  budget auto
  rule when x >= 0 => out == x + 1
  rule when x < 0 => out == x - 1
{
  if x >= 0 {
    return x + 1;
  }
  return x - 1;
}
"#;

const BUGGY_SINGLE_CA: &str = r#"unit buggycache v1

op bad(x: i32) -> i32
  budget auto
  rule when x >= 0 => out > 0
{
  return x;
}
"#;

const ROUTE_CA: &str = r#"unit bvroute v1

op keep(x: i32) -> i32
  budget auto
  rule when x >= 0 => out == x
{
  return x;
}
"#;

const TWO_BAD_CA: &str = r#"unit two_bad v1

op first(x: i32) -> i32
  budget auto
  rule when x == 0 => out == 1
{
  return 0;
}

op second(x: i32) -> i32
  budget auto
  rule when x == 0 => out == 2
{
  return 0;
}
"#;

fn run_cairnc(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd)
        .args(args)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_SMT_CACHE")
        .env_remove("CAIRN_SMT_CACHE_DIR")
        .env_remove("CAIRN_EVAL_CACHE")
        .env_remove("CAIRN_EVAL_CACHE_DIR")
        .env_remove("CAIRN_REQUIRE_SMT")
        .env_remove("CAIRN_VERIFY_EMITTED")
        .env_remove("CAIRN_SMT_BIN")
        .env_remove("CAIRN_BV_SMT_BIN")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_SMT_TIMEOUT_MS");
    for (k, v) in envs {
        cmd.env(k, v);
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

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn json_of(out: &Output) -> Json {
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    parse_json(text.trim()).unwrap_or_else(|e| panic!("invalid json ({e}): {text}"))
}

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

fn cache_files(dir: &Path) -> Vec<PathBuf> {
    match fs::read_dir(dir) {
        Ok(rd) => rd
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_file())
            .collect(),
        Err(_) => Vec::new(),
    }
}

#[test]
fn only_op_verifies_single_op_ignores_unrelated_buggy_ops_and_fails_closed() {
    let root = TempDir::new("onlyop");
    let src = root.path().join("ops.ca");
    fs::write(&src, OPS_CA).expect("write ops");
    let smt_dir = TempDir::new("onlyop_smt");
    let eval_dir = TempDir::new("onlyop_eval");
    let envs: [(&str, String); 2] = [
        (
            "CAIRN_SMT_CACHE_DIR",
            smt_dir.path().to_string_lossy().into_owned(),
        ),
        (
            "CAIRN_EVAL_CACHE_DIR",
            eval_dir.path().to_string_lossy().into_owned(),
        ),
    ];
    let env_refs: Vec<(&str, &str)> = envs.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let out_dir = root.path().join("never-created");

    let r = run_cairnc(
        root.path(),
        &[
            "verify",
            "ops.ca",
            "--only-op",
            "incops.good",
            "--out",
            out_dir.to_str().unwrap(),
            "--json",
        ],
        &env_refs,
    );
    assert_ok(&r, "only-op good");
    let j = json_of(&r);
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("verify"));
    assert_eq!(j.get("only_op").and_then(Json::as_str), Some("incops.good"));
    assert!(j.get("verified_cases").and_then(Json::as_u64).unwrap_or(0) > 0);
    assert_eq!(
        j.get("ir_sha256").and_then(Json::as_str).map(str::len),
        Some(64)
    );
    assert!(
        !out_dir.exists(),
        "--only-op must not create --out or emit proof/archive artifacts"
    );

    // Bare unambiguous op name works too.
    let bare = run_cairnc(
        root.path(),
        &["verify", "ops.ca", "--only-op", "clamp", "--json"],
        &env_refs,
    );
    assert_ok(&bare, "only-op bare");
    assert_eq!(
        json_of(&bare).get("only_op").and_then(Json::as_str),
        Some("incops.clamp")
    );
    assert!(!root.path().join("cairn-out").exists());

    // Buggy target op rejects with a concrete COUNTEREXAMPLE.
    let bad = run_cairnc(
        root.path(),
        &["verify", "ops.ca", "--only-op", "bad", "--json"],
        &env_refs,
    );
    assert_eq!(
        bad.status.code(),
        Some(4),
        "buggy op output: {}",
        combined(&bad)
    );
    assert!(
        combined(&bad).contains("COUNTEREXAMPLE:"),
        "expected COUNTEREXAMPLE in: {}",
        combined(&bad)
    );

    // Unknown op fails closed with exit 3.
    let unknown = run_cairnc(
        root.path(),
        &["verify", "ops.ca", "--only-op", "missing_op", "--json"],
        &env_refs,
    );
    assert_eq!(unknown.status.code(), Some(3));
    assert!(combined(&unknown).contains("no matching op"));

    // Ambiguous bare op across units fails closed with exit 3.
    fs::write(
        root.path().join("a.ca"),
        "unit ua v1\nop dup(x: i32) -> i32\n  budget auto\n  rule when true => out == x\n{\n  return x;\n}\n",
    )
    .expect("write a");
    fs::write(
        root.path().join("b.ca"),
        "unit ub v1\nop dup(x: i32) -> i32\n  budget auto\n  rule when true => out == x\n{\n  return x;\n}\n",
    )
    .expect("write b");
    let amb = run_cairnc(
        root.path(),
        &["verify", "a.ca", "b.ca", "--only-op", "dup", "--json"],
        &env_refs,
    );
    assert_eq!(amb.status.code(), Some(3));
    assert!(combined(&amb).contains("ambiguous"));

    // --only-op combined with --lock is a usage error and writes no lock.
    let lock = root.path().join("cairn.lock.json");
    let locked = run_cairnc(
        root.path(),
        &[
            "verify",
            "ops.ca",
            "--only-op",
            "good",
            "--lock",
            lock.to_str().unwrap(),
            "--json",
        ],
        &env_refs,
    );
    assert_eq!(locked.status.code(), Some(2));
    assert!(combined(&locked).contains("--only-op"));
    assert!(
        !lock.exists(),
        "--only-op --lock must fail before touching lock"
    );
}

fn fast_build(
    root: &Path,
    src_name: &str,
    out_dir: &Path,
    eval_dir: &Path,
    smt_dir: &Path,
    extra: &[(&str, &str)],
) -> Output {
    let mut envs: Vec<(&str, &str)> = vec![
        ("CAIRN_EVAL_CACHE_DIR", eval_dir.to_str().unwrap()),
        ("CAIRN_SMT_CACHE_DIR", smt_dir.to_str().unwrap()),
    ];
    envs.extend_from_slice(extra);
    run_cairnc(
        root,
        &[
            "build",
            src_name,
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        &envs,
    )
}

#[test]
fn eval_cache_is_parallel_content_addressed_and_invalidates_only_edited_op() {
    let root = TempDir::new("evalcache");
    fs::write(root.path().join("prog.ca"), CACHE_CA).expect("write prog");
    let eval_dir = TempDir::new("evalcache_eval");
    let smt_dir = TempDir::new("evalcache_smt");
    let out1 = TempDir::new("evalcache_out1");
    let out2 = TempDir::new("evalcache_out2");
    let out3 = TempDir::new("evalcache_out3");
    let out_disabled = TempDir::new("evalcache_out_disabled");
    let disabled_eval = TempDir::new("evalcache_disabled_eval");

    let cold = fast_build(
        root.path(),
        "prog.ca",
        out1.path(),
        eval_dir.path(),
        smt_dir.path(),
        &[],
    );
    assert_ok(&cold, "cold fast build");
    let cold_cases = json_of(&cold)
        .get("verified_cases")
        .and_then(Json::as_u64)
        .expect("verified_cases");
    let entries1 = cache_files(eval_dir.path());
    assert_eq!(entries1.len(), 2, "one cache entry per op");
    let mut cached_sum = 0u64;
    for f in &entries1 {
        let text = fs::read_to_string(f).expect("read eval cache");
        assert!(text.starts_with("ok\n"), "eval cache must be success-only");
        cached_sum += text
            .strip_prefix("ok\n")
            .and_then(|s| s.trim().parse::<u64>().ok())
            .expect("cached case count");
    }
    assert_eq!(
        cached_sum, cold_cases,
        "per-op cached counts must sum exactly"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(eval_dir.path()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "eval cache dir must be 0700, got {mode:o}");
    }

    let warm = fast_build(
        root.path(),
        "prog.ca",
        out2.path(),
        eval_dir.path(),
        smt_dir.path(),
        &[],
    );
    assert_ok(&warm, "warm fast build");
    assert_eq!(
        json_of(&warm).get("verified_cases").and_then(Json::as_u64),
        Some(cold_cases)
    );
    assert_eq!(
        cache_files(eval_dir.path()).len(),
        2,
        "warm hit adds no entry"
    );
    assert_eq!(
        fs::read(out1.path().join("cairn.proof.json")).unwrap(),
        fs::read(out2.path().join("cairn.proof.json")).unwrap()
    );

    let disabled = fast_build(
        root.path(),
        "prog.ca",
        out_disabled.path(),
        disabled_eval.path(),
        smt_dir.path(),
        &[("CAIRN_EVAL_CACHE", "0")],
    );
    assert_ok(&disabled, "disabled eval cache build");
    assert_eq!(
        json_of(&disabled)
            .get("verified_cases")
            .and_then(Json::as_u64),
        Some(cold_cases)
    );
    assert!(
        cache_files(disabled_eval.path()).is_empty(),
        "CAIRN_EVAL_CACHE=0 must not write entries"
    );

    let edited_src = CACHE_CA
        .replace(
            "  if a >= 0 {\n    return a + b;\n  }",
            "  if a >= 0 {\n\n    return a + b;\n  }",
        )
        .replace("return a - b;", "return a - b + 0;");
    assert_ne!(edited_src, CACHE_CA);
    fs::write(root.path().join("prog2.ca"), &edited_src).expect("write edited");
    let edited = fast_build(
        root.path(),
        "prog2.ca",
        out3.path(),
        eval_dir.path(),
        smt_dir.path(),
        &[],
    );
    assert_ok(&edited, "edited op build");
    assert_eq!(
        json_of(&edited)
            .get("verified_cases")
            .and_then(Json::as_u64),
        Some(cold_cases)
    );
    assert_eq!(
        cache_files(eval_dir.path()).len(),
        3,
        "editing op beta must invalidate only beta, keeping alpha cached"
    );

    // Never cache failures (rule violation caught by eval and/or SMT).
    fs::write(root.path().join("buggy.ca"), BUGGY_SINGLE_CA).expect("write buggy");
    let bad_eval = TempDir::new("evalcache_bad_eval");
    let bad_out = TempDir::new("evalcache_bad_out");
    let bad = fast_build(
        root.path(),
        "buggy.ca",
        bad_out.path(),
        bad_eval.path(),
        smt_dir.path(),
        &[],
    );
    assert!(!bad.status.success(), "buggy program must fail fast build");
    assert!(
        cache_files(bad_eval.path()).is_empty(),
        "failed evaluation must never populate eval cache"
    );
}

#[test]
fn parallel_inproc_eval_preserves_deterministic_first_error_and_counts() {
    let bad = parse_check(TWO_BAD_CA);
    for _ in 0..3 {
        let err = cairn::eval::verify_program_inproc(&bad).expect_err("both ops violate rules");
        assert!(
            err.contains("COUNTEREXAMPLE:") && err.contains("two_bad.first"),
            "first error must deterministically come from two_bad.first, got:\n{err}"
        );
    }
    let good = parse_check(CACHE_CA);
    let cases = cairn::eval::verify_program_inproc(&good).expect("parallel inproc eval");
    assert_eq!(cases, expected_verified_cases(&good));
}

#[cfg(unix)]
fn write_script(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).expect("write script");
    let mut perms = fs::metadata(path).expect("stat script").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).expect("chmod script");
}

#[cfg(unix)]
fn fake_z3_script() -> &'static str {
    r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "4.99.0-fake-z3"
  exit 0
fi
buf=$(cat)
n=$(printf '%s' "$buf" | grep -o '(check-sat' | wc -l)
i=0
while [ "$i" -lt "$n" ]; do
  echo unknown
  i=$((i + 1))
done
"#
}

#[cfg(unix)]
fn mock_bitwuzla_script(log: &Path, stdin_log: &Path) -> String {
    format!(
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "0.11.1-mock"
  exit 0
fi
echo call >> "{log}"
buf=$(cat)
printf '%s' "$buf" > "{stdin_log}"
n=$(printf '%s' "$buf" | grep -o '(check-sat' | wc -l)
i=0
while [ "$i" -lt "$n" ]; do
  case $((i % 3)) in
    0) echo unsat ;;
    1) echo sat ;;
    *) echo sat ;;
  esac
  i=$((i + 1))
done
"#,
        log = log.display(),
        stdin_log = stdin_log.display()
    )
}

#[cfg(unix)]
fn routing_setup(label: &str) -> (TempDir, PathBuf, PathBuf, PathBuf, PathBuf) {
    let root = TempDir::new(label);
    fs::write(root.path().join("route.ca"), ROUTE_CA).expect("write route");
    let bin = root.path().join("bin");
    fs::create_dir_all(&bin).expect("mkdir bin");
    write_script(&bin.join("z3"), fake_z3_script());
    let mock = root.path().join("mock_bitwuzla");
    let log = root.path().join("bitwuzla.log");
    let stdin_log = root.path().join("bitwuzla.stdin");
    write_script(&mock, &mock_bitwuzla_script(&log, &stdin_log));
    let cache = root.path().join("cache");
    fs::create_dir_all(&cache).expect("mkdir cache");
    (root, bin, mock, log, stdin_log)
}

#[cfg(unix)]
fn path_with_bin(bin: &Path) -> String {
    let old = std::env::var("PATH").unwrap_or_default();
    format!("{}:{old}", bin.display())
}

#[cfg(unix)]
fn run_route(root: &Path, bin: &Path, cache: &Path, extra: &[(&str, &str)]) -> Output {
    let path = path_with_bin(bin);
    let mut envs: Vec<(&str, &str)> = vec![
        ("PATH", path.as_str()),
        ("CAIRN_SMT_CACHE_DIR", cache.to_str().unwrap()),
        ("CAIRN_EVAL_CACHE_DIR", cache.to_str().unwrap()),
    ];
    envs.extend_from_slice(extra);
    run_cairnc(
        root,
        &["verify", "route.ca", "--only-op", "keep", "--json"],
        &envs,
    )
}

#[cfg(unix)]
#[test]
fn dual_solver_routes_qf_bv_fallback_and_respects_overrides() {
    let (root, bin, mock, log, stdin_log) = routing_setup("route");
    let cache = root.path().join("cache");
    let mock_str = mock.to_str().unwrap();

    // QF_LIA primary fake z3 returns unknown -> fallback QF_BV routes to mock bitwuzla.
    let ok = run_route(root.path(), &bin, &cache, &[("CAIRN_BV_SMT_BIN", mock_str)]);
    assert_ok(&ok, "dual-solver fallback");
    assert_eq!(
        json_of(&ok).get("only_op").and_then(Json::as_str),
        Some("bvroute.keep")
    );
    assert!(
        log.is_file(),
        "mock bitwuzla must be invoked for QF_BV fallback"
    );
    let stdin_text = fs::read_to_string(&stdin_log).expect("read bitwuzla stdin");
    assert!(
        stdin_text.contains("(set-logic QF_BV)"),
        "fallback script must be QF_BV, got:\n{stdin_text}"
    );

    // CAIRN_DISABLE_BITWUZLA=1 disables the secondary solver.
    let _ = fs::remove_file(&log);
    let disabled = run_route(
        root.path(),
        &bin,
        &cache,
        &[
            ("CAIRN_BV_SMT_BIN", mock_str),
            ("CAIRN_DISABLE_BITWUZLA", "1"),
        ],
    );
    assert_eq!(
        disabled.status.code(),
        Some(4),
        "disabled output: {}",
        combined(&disabled)
    );
    assert!(!log.exists(), "disabled bitwuzla must not be invoked");

    // Explicit CAIRN_SMT_BIN keeps single-solver behavior (no bitwuzla routing).
    let _ = fs::remove_file(&log);
    let z3_bin = bin.join("z3");
    let pinned = run_route(
        root.path(),
        &bin,
        &cache,
        &[
            ("CAIRN_BV_SMT_BIN", mock_str),
            ("CAIRN_SMT_BIN", z3_bin.to_str().unwrap()),
        ],
    );
    assert_eq!(
        pinned.status.code(),
        Some(4),
        "pinned output: {}",
        combined(&pinned)
    );
    assert!(
        !log.exists(),
        "explicit CAIRN_SMT_BIN must disable bitwuzla routing"
    );

    // If a real bitwuzla is installed, auto-discovery proves the same fallback.
    let real_available = Command::new("bitwuzla")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        || std::env::var("HOME")
            .ok()
            .map(|h| PathBuf::from(h).join(".local/bin/bitwuzla").is_file())
            .unwrap_or(false);
    if real_available {
        let real_cache = root.path().join("real_cache");
        fs::create_dir_all(&real_cache).expect("mkdir real cache");
        let real = run_route(root.path(), &bin, &real_cache, &[]);
        assert_ok(&real, "auto-discovered real bitwuzla fallback");
    }
}
