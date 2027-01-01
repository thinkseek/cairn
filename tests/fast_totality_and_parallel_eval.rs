//! Regression tests for body-free parallel cached rule totality,
//! `--require-total-rules` on build/verify, intra-op parallel representative
//! evaluation, and Z3/Bitwuzla exact `QF_NIA` vs `QF_BV` race cancellation.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::expected_verified_cases;
use cairn::smt::{check_op_rule_totality, find_smt_solver, verify_program_smt};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("cairn_fasttotality_{label}_{}_{id}", std::process::id());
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

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

const TOTAL_CA: &str = r#"unit ttotal v1

op good(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out == x
  rule when x < 0 => out >= 0
{
  if x < 0 {
    return 0;
  }
  return x;
}
"#;

const PARTIAL_CA: &str = r#"unit tpartial v1

op sign(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x > 0 => out == 1
  rule when x < 0 => out == -1
{
  if x > 0 {
    return 1;
  }
  if x < 0 {
    return -1;
  }
  return 0;
}
"#;

const MIXED_CA: &str = r#"unit tmixed v1

op good(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out == x
  rule when x < 0 => out >= 0
{
  if x < 0 {
    return 0;
  }
  return x;
}

op bad(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x > 0 => out == 1
{
  return x;
}
"#;

#[test]
fn require_total_rules_enforced_on_build_and_verify() {
    if find_smt_solver().is_none() {
        eprintln!("skipping totality CLI test: no SMT solver on PATH");
        return;
    }
    let root = TempDir::new("requiretot");
    fs::write(root.path().join("total.ca"), TOTAL_CA).expect("write total");
    fs::write(root.path().join("partial.ca"), PARTIAL_CA).expect("write partial");
    fs::write(root.path().join("mixed.ca"), MIXED_CA).expect("write mixed");
    let cache = root.path().join("cache");
    let cache_s = cache.to_string_lossy().into_owned();
    let envs = [
        ("CAIRN_SMT_CACHE_DIR", cache_s.as_str()),
        ("CAIRN_EVAL_CACHE_DIR", cache_s.as_str()),
    ];
    let out = root.path().join("out");

    let ok_build = run_cairnc(
        root.path(),
        &[
            "build",
            "total.ca",
            "--out",
            out.to_str().unwrap(),
            "--fast",
            "--emit-rust",
            "--require-total-rules",
            "--json",
        ],
        &envs,
    );
    assert_eq!(
        ok_build.status.code(),
        Some(0),
        "total build must pass: {}",
        combined(&ok_build)
    );
    let report = parse_json(String::from_utf8_lossy(&ok_build.stdout).trim()).expect("json");
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));

    let bad_out = root.path().join("bad_out");
    let bad_build = run_cairnc(
        root.path(),
        &[
            "build",
            "partial.ca",
            "--out",
            bad_out.to_str().unwrap(),
            "--fast",
            "--emit-rust",
            "--require-total-rules",
            "--json",
        ],
        &envs,
    );
    assert_eq!(bad_build.status.code(), Some(4));
    let text = combined(&bad_build);
    assert!(
        text.contains("UNCOVERED RULE:")
            && text.contains("tpartial.sign")
            && text.contains("param x = 0"),
        "build must fail closed with UNCOVERED RULE witness, got:\n{text}"
    );
    assert!(!bad_out.exists(), "failed totality must not emit artifacts");

    let ok_verify = run_cairnc(
        root.path(),
        &[
            "verify",
            "total.ca",
            "--only-op",
            "good",
            "--require-total-rules",
            "--json",
        ],
        &envs,
    );
    assert_eq!(
        ok_verify.status.code(),
        Some(0),
        "verify --only-op total must pass: {}",
        combined(&ok_verify)
    );

    let bad_verify = run_cairnc(
        root.path(),
        &[
            "verify",
            "partial.ca",
            "--only-op",
            "sign",
            "--require-total-rules",
            "--json",
        ],
        &envs,
    );
    assert_eq!(bad_verify.status.code(), Some(4));
    let text = combined(&bad_verify);
    assert!(
        text.contains("UNCOVERED RULE:")
            && text.contains("tpartial.sign")
            && text.contains("param x = 0"),
        "verify --only-op must fail closed with UNCOVERED RULE witness, got:\n{text}"
    );

    let full_verify = run_cairnc(
        root.path(),
        &["verify", "partial.ca", "--require-total-rules", "--json"],
        &envs,
    );
    assert_eq!(full_verify.status.code(), Some(4));
    assert!(
        combined(&full_verify).contains("UNCOVERED RULE:"),
        "program-level verify totality must fail closed: {}",
        combined(&full_verify)
    );

    let scoped = run_cairnc(
        root.path(),
        &[
            "verify",
            "mixed.ca",
            "--only-op",
            "good",
            "--require-total-rules",
            "--json",
        ],
        &envs,
    );
    assert_eq!(
        scoped.status.code(),
        Some(0),
        "--only-op must scope totality to the target op: {}",
        combined(&scoped)
    );
}

#[test]
fn body_free_totality_skips_complex_nonlinear_body_and_out_when_uses_full_body() {
    let Some(solver) = find_smt_solver() else {
        eprintln!("skipping body-free totality test: no SMT solver on PATH");
        return;
    };
    let heavy = r#"unit heavy_tot v1

op heavy(x: i64) -> i64
  budget auto
  rule when x >= 0i64 => out >= 0i64
  rule when x < 0i64 => out <= 0i64
{
  let a: i64 = x;
  repeat 256 {
    a = a * a + x;
  }
  return a;
}
"#;
    let prog = parse_check(heavy);
    let unit = &prog.units[0];
    let op = &unit.ops[0];
    let start = Instant::now();
    let res = check_op_rule_totality(&prog, unit, op, &solver).expect("totality query");
    let elapsed = start.elapsed();
    assert_eq!(res, None, "heavy op linear guards must be total");
    assert!(
        elapsed < Duration::from_millis(200),
        "body-free totality took {elapsed:?} (body must not be encoded)"
    );

    let out_src = r#"unit out_tot v1

op outtotal(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when out >= 0 => out == x * x
  rule when out < 0 => out == x * x
{
  return x * x;
}

op outpartial(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when out == 7 => out == x * x
{
  return x * x;
}
"#;
    let prog = parse_check(out_src);
    let unit = &prog.units[0];
    let total = &unit.ops[0];
    let partial = &unit.ops[1];
    assert_eq!(
        check_op_rule_totality(&prog, unit, total, &solver).expect("out-when total"),
        None,
        "out-dependent total whens must cover all outputs"
    );
    let witness = check_op_rule_totality(&prog, unit, partial, &solver)
        .expect("out-when partial")
        .expect("x*x == 7 has no i32 solution, so body-derived out never matches `when`");
    assert!(
        witness.contains("param x ="),
        "expected body-derived uncovered witness, got:\n{witness}"
    );
}

#[test]
fn parallel_inproc_eval_large_grid_preserves_counts_and_first_error() {
    let pid = std::process::id();
    let lits: Vec<String> = (0..48).map(|i| (5000 + i * 4).to_string()).collect();
    let disj = lits
        .iter()
        .map(|l| format!("x == {l}"))
        .collect::<Vec<_>>()
        .join(" || ");
    let good = format!(
        "unit wide_ok_{pid} v1\n\n\
         op tally(x: i32, y: i32) -> i32\n  budget auto\n\
         rule when x < 0 || {disj} => out == x\n\
         rule when x >= 0 => out == x\n{{\n  return x;\n}}\n"
    );
    let prog = parse_check(&good);
    let expected = expected_verified_cases(&prog);
    assert!(
        expected >= 16_384,
        "test op must cross the intra-op parallel threshold, got {expected} cases"
    );
    let got = cairn::eval::verify_program_inproc(&prog).expect("parallel eval must pass");
    assert_eq!(got, expected, "verified_cases must match sequential count");

    let bad = format!(
        "unit wide_bad_{pid} v1\n\n\
         op bad(x: i32, y: i32) -> i32\n  budget auto\n\
         rule when x < 0 || {disj} => out == 1000000\n\
         rule when x >= 0 => out == 2000000\n{{\n  return x;\n}}\n"
    );
    let bad_prog = parse_check(&bad);
    assert!(expected_verified_cases(&bad_prog) >= 16_384);
    for _ in 0..3 {
        let err = cairn::eval::verify_program_inproc(&bad_prog)
            .expect_err("all representative cases violate a rule");
        assert!(
            err.contains("COUNTEREXAMPLE:")
                && err.contains(&format!("rule #0 of `wide_bad_{pid}.bad`")),
            "lowest failing case index (x = i32::MIN) must deterministically report rule #0, got:\n{err}"
        );
    }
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
fn process_alive(pid: u32) -> bool {
    let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return false;
    };
    let Some(pos) = stat.rfind(')') else {
        return false;
    };
    !matches!(
        stat.as_bytes().get(pos + 2).copied(),
        Some(b'Z') | Some(b'X')
    )
}

#[cfg(unix)]
fn wait_dead(pid: u32) -> bool {
    for _ in 0..100 {
        if !process_alive(pid) {
            return true;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    false
}

#[cfg(unix)]
const RACE_CA: &str = r#"unit race v1

op nl(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when x >= 0 => out >= 0
  rule when x < 0 => out >= 0
{
  return x * x;
}
"#;

#[cfg(unix)]
fn race_setup(label: &str) -> (TempDir, PathBuf, PathBuf, PathBuf) {
    let root = TempDir::new(label);
    fs::write(root.path().join("race.ca"), RACE_CA).expect("write race");
    let bin = root.path().join("bin");
    fs::create_dir_all(&bin).expect("mkdir bin");
    let pidfile = root.path().join("slow.pid");
    let mock = root.path().join("mock_bitwuzla");
    let cache = root.path().join("cache");
    fs::create_dir_all(&cache).expect("mkdir cache");
    (root, bin, pidfile, mock)
}

#[cfg(unix)]
fn run_race(
    root: &Path,
    bin: &Path,
    mock: &Path,
    cache: &Path,
    extra: &[(&str, &str)],
) -> Output {
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut envs: Vec<(&str, &str)> = vec![
        ("PATH", path.as_str()),
        ("CAIRN_SMT_CACHE_DIR", cache.to_str().unwrap()),
        ("CAIRN_EVAL_CACHE_DIR", cache.to_str().unwrap()),
        ("CAIRN_BV_SMT_BIN", mock.to_str().unwrap()),
    ];
    envs.extend_from_slice(extra);
    run_cairnc(
        root,
        &["verify", "race.ca", "--only-op", "nl", "--json"],
        &envs,
    )
}

#[cfg(unix)]
#[test]
fn z3_fast_wins_race_and_kills_slow_bitwuzla() {
    let (root, bin, pidfile, mock) = race_setup("race_z3");
    let z3 = bin.join("z3");
    write_script(
        &z3,
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "4.99.0-fast-z3"
  exit 0
fi
buf=$(cat)
n=$(printf '%s' "$buf" | grep -o '(check-sat' | wc -l)
if printf '%s' "$buf" | grep -q 'smt.arith.nl.grobner false'; then
  i=0
  while [ "$i" -lt "$n" ]; do echo unknown; i=$((i + 1)); done
  exit 0
fi
sleep 0.25
i=0
while [ "$i" -lt "$n" ]; do
  case $((i % 3)) in 0) echo unsat ;; *) echo sat ;; esac
  i=$((i + 1))
done
"#,
    );
    write_script(
        &mock,
        &format!(
            r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "0.11.1-slow-bv"
  exit 0
fi
echo $$ > "{pid}"
sleep 30
"#,
            pid = pidfile.display()
        ),
    );
    let cache = root.path().join("cache");
    let start = Instant::now();
    let out = run_race(root.path(), &bin, &mock, &cache, &[]);
    let elapsed = start.elapsed();
    assert_eq!(
        out.status.code(),
        Some(0),
        "fast Z3 exact must win the race: {}",
        combined(&out)
    );
    assert!(
        elapsed < Duration::from_secs(2),
        "slow Bitwuzla must be killed promptly, took {elapsed:?}"
    );
    let pid: u32 = fs::read_to_string(&pidfile)
        .expect("slow bitwuzla must have recorded its pid")
        .trim()
        .parse()
        .expect("pid");
    assert!(
        wait_dead(pid),
        "slow Bitwuzla process {pid} must be terminated after Z3 wins"
    );
}

#[cfg(unix)]
#[test]
fn bitwuzla_fast_wins_race_and_kills_slow_z3() {
    let (root, bin, pidfile, mock) = race_setup("race_bv");
    let z3 = bin.join("z3");
    write_script(
        &z3,
        &format!(
            r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "4.99.0-slow-z3"
  exit 0
fi
buf=$(cat)
if printf '%s' "$buf" | grep -q 'smt.arith.nl.grobner false'; then
  n=$(printf '%s' "$buf" | grep -o '(check-sat' | wc -l)
  i=0
  while [ "$i" -lt "$n" ]; do echo unknown; i=$((i + 1)); done
  exit 0
fi
echo $$ > "{pid}"
sleep 30
"#,
            pid = pidfile.display()
        ),
    );
    write_script(
        &mock,
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "0.11.1-fast-bv"
  exit 0
fi
buf=$(cat)
n=$(printf '%s' "$buf" | grep -o '(check-sat' | wc -l)
sleep 0.25
i=0
while [ "$i" -lt "$n" ]; do
  case $((i % 3)) in 0) echo unsat ;; *) echo sat ;; esac
  i=$((i + 1))
done
"#,
    );
    let cache = root.path().join("cache");
    let start = Instant::now();
    let out = run_race(root.path(), &bin, &mock, &cache, &[]);
    let elapsed = start.elapsed();
    assert_eq!(
        out.status.code(),
        Some(0),
        "fast Bitwuzla BV must win the race: {}",
        combined(&out)
    );
    assert!(
        elapsed < Duration::from_secs(2),
        "slow Z3 exact must be killed promptly, took {elapsed:?}"
    );
    let pid: u32 = fs::read_to_string(&pidfile)
        .expect("slow Z3 must have recorded its pid")
        .trim()
        .parse()
        .expect("pid");
    assert!(
        wait_dead(pid),
        "slow Z3 process {pid} must be terminated after Bitwuzla wins"
    );
}

#[test]
fn body_free_totality_also_used_by_program_checker() {
    let Some(solver) = find_smt_solver() else {
        eprintln!("skipping program totality test: no SMT solver on PATH");
        return;
    };
    let src = format!(
        "unit prog_tot_{} v1\n\n\
         op p(x: i32) -> i32\n  budget mem <= 0B, steps <= 8\n\
         rule when x >= 0 => out >= 0\n\
         rule when x < 0 => out < 0\n{{\n  return x;\n}}\n",
        std::process::id()
    );
    let prog = parse_check(&src);
    let uncovered = cairn::smt::check_program_rule_totality(&prog, &solver).expect("totality");
    assert!(uncovered.is_empty(), "expected total program, got {uncovered:?}");
    let partial = prog;
    let err = verify_program_smt(&partial, &solver);
    assert!(err.is_ok(), "sound op must still verify via SMT: {err:?}");
}
