//! Fast nonlinear 64-bit SMT verification, Body-NoWrap soundness negatives,
//! and single-rule totality-lint coverage.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::smt::{find_smt_solver, verify_program_smt};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_nonlinear_fast_{label}_{}_{id}",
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

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

const NONLINEAR_FAST_CA: &str = r#"unit nonlinear_fast v1

op mul_div_floor(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when a < 0i64 || a > 1000000000001024i64 || b < 0i64 || b > 1000000000001024i64 || c < 1i64 || c > 1000000000001024i64 => out == 0i64
  rule when true => out >= 0i64
{
  if a < 0i64 || a > 1000000000001024i64 || b < 0i64 || b > 1000000000001024i64 || c < 1i64 || c > 1000000000001024i64 {
    return 0i64;
  }
  if a == 0i64 || b == 0i64 {
    return 0i64;
  }
  let d4: i64 = b / 281474976710656i64;
  let d3: i64 = (b / 68719476736i64) % 4096i64;
  let d2: i64 = (b / 16777216i64) % 4096i64;
  let d1: i64 = (b / 4096i64) % 4096i64;
  let d0: i64 = b % 4096i64;
  let numerator: i64 = a * d4;
  let quotient: i64 = numerator / c;
  let remainder: i64 = numerator % c;
  let carry: i64 = 0i64;
  let scaled: i64 = 0i64;
  numerator = remainder * 4096i64 + a * d3;
  carry = numerator / c;
  if quotient > 2251799813685247i64 { return 9223372036854775807i64; }
  scaled = quotient * 4096i64;
  if carry > 9223372036854775807i64 - scaled { return 9223372036854775807i64; }
  quotient = scaled + carry;
  remainder = numerator % c;
  numerator = remainder * 4096i64 + a * d2;
  carry = numerator / c;
  if quotient > 2251799813685247i64 { return 9223372036854775807i64; }
  scaled = quotient * 4096i64;
  if carry > 9223372036854775807i64 - scaled { return 9223372036854775807i64; }
  quotient = scaled + carry;
  remainder = numerator % c;
  numerator = remainder * 4096i64 + a * d1;
  carry = numerator / c;
  if quotient > 2251799813685247i64 { return 9223372036854775807i64; }
  scaled = quotient * 4096i64;
  if carry > 9223372036854775807i64 - scaled { return 9223372036854775807i64; }
  quotient = scaled + carry;
  remainder = numerator % c;
  numerator = remainder * 4096i64 + a * d0;
  carry = numerator / c;
  if quotient > 2251799813685247i64 { return 9223372036854775807i64; }
  scaled = quotient * 4096i64;
  if carry > 9223372036854775807i64 - scaled { return 9223372036854775807i64; }
  quotient = scaled + carry;
  return quotient;
}

op mul_div_floor_signed(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when a < -1000000000001024i64 || a > 1000000000001024i64 || b < -1000000000001024i64 || b > 1000000000001024i64 || c < 1i64 || c > 1000000000001024i64 => out == 0i64
  rule when a >= -1000000000001024i64 && a <= 1000000000001024i64 && b >= -1000000000001024i64 && b <= 1000000000001024i64 && c >= 1i64 && c <= 1000000000001024i64 && (a == 0i64 || b == 0i64 || (a < 0i64 && b < 0i64) || (a > 0i64 && b > 0i64)) => out >= 0i64
  rule when a >= -1000000000001024i64 && a <= 1000000000001024i64 && b >= -1000000000001024i64 && b <= 1000000000001024i64 && c >= 1i64 && c <= 1000000000001024i64 && a != 0i64 && b != 0i64 && ((a < 0i64 && b > 0i64) || (a > 0i64 && b < 0i64)) => out <= 0i64
{
  if a < -1000000000001024i64 || a > 1000000000001024i64 || b < -1000000000001024i64 || b > 1000000000001024i64 || c < 1i64 || c > 1000000000001024i64 {
    return 0i64;
  }
  if a == 0i64 || b == 0i64 {
    return 0i64;
  }
  let negative: bool = (a < 0i64 && b > 0i64) || (a > 0i64 && b < 0i64);
  let x: i64 = a;
  let y: i64 = b;
  if x < 0i64 { x = -x; }
  if y < 0i64 { y = -y; }
  if !negative {
    return mul_div_floor(x, y, c);
  }
  let q: i64 = x / c;
  let r: i64 = x % c;
  if q > 0i64 && y > 9223372036854775807i64 / q {
    return -9223372036854775808i64;
  }
  let base: i64 = q * y;
  let residual_ceil: i64 = 0i64;
  if r > 0i64 {
    let complement_floor: i64 = mul_div_floor(c - r, y, c);
    residual_ceil = y - complement_floor;
    if residual_ceil < 0i64 { residual_ceil = 0i64; }
  }
  if base > 9223372036854775807i64 - residual_ceil {
    return -9223372036854775808i64;
  }
  let magnitude: i64 = base + residual_ceil;
  return -magnitude;
}

type Split = { net: i64, fee: i64 }

op settle_split(amount: i64, bps: i64) -> Split
  budget auto
  rule when amount < 0i64 || amount > 1000000000000000i64 || bps < 0i64 || bps > 10000i64 => out.net == 0i64 && out.fee == 0i64
  rule when amount >= 0i64 && amount <= 1000000000000000i64 && bps >= 0i64 && bps <= 10000i64 => out.net + out.fee == amount && out.net >= 0i64 && out.fee >= 0i64
{
  if amount < 0i64 || amount > 1000000000000000i64 || bps < 0i64 || bps > 10000i64 {
    return Split { net: 0i64, fee: 0i64 };
  }
  let q: i64 = amount / 10000i64;
  let r: i64 = amount % 10000i64;
  let fee: i64 = q * bps + (r * bps) / 10000i64;
  return Split { net: amount - fee, fee: fee };
}
"#;

#[test]
fn nonlinear_64bit_kernels_prove_fast() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let prog = parse_check(NONLINEAR_FAST_CA);
    let start = Instant::now();
    verify_program_smt(&prog, &solver).expect("nonlinear 64-bit kernels must prove");
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(5),
        "nonlinear 64-bit kernels took {elapsed:?}, expected < 5s"
    );
}

const WRAP_OK_CA: &str = r#"unit wrap_ok v1
op wrap_add(x: i64) -> i64
  budget auto
  rule when x == 9223372036854775807i64 => out == -9223372036854775808i64
{
  return x + 1i64;
}
"#;

const WRAP_BAD_CA: &str = r#"unit wrap_bad v1
op wrap_add(x: i64) -> i64
  budget auto
  rule when x == 9223372036854775807i64 => out > 0i64
{
  return x + 1i64;
}
"#;

const BAD_DIV_CA: &str = r#"unit bad_div v1
op bad_div(a: i64, c: i64) -> i64
  budget auto
  rule when true => out >= 0i64
{
  if c <= 0i64 { return 0i64; }
  return a / c;
}
"#;

const OUT_WHEN_WRAP_CA: &str = r#"unit out_when_wrap v1
op f(x: i64) -> i64
  budget auto
  rule when out < 0i64 => out == 0i64
{
  return x + 1i64;
}
"#;

const DIV0_OK_CA: &str = r#"unit div0_ok v1
op div0(a: i64, b: i64) -> i64
  budget auto
  rule when b == 0i64 => out == 0i64
{
  return a / b;
}
"#;

const MINDIV_OK_CA: &str = r#"unit mindiv_ok v1
op min_neg_div(den: i64) -> i64
  budget auto
  rule when den >= -1000000i64 && den <= -2i64 => out >= 0i64
{
  let abs: i64 = -den;
  let base: i64 = -9223372036854775808i64;
  return base / (-abs);
}
"#;

#[test]
fn wrapping_and_buggy_ops_never_false_pass_via_raw_body() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    verify_program_smt(&parse_check(WRAP_OK_CA), &solver)
        .expect("intentional wrapping add must pass via exact fallback");
    verify_program_smt(&parse_check(DIV0_OK_CA), &solver)
        .expect("intentional division by zero must pass via exact fallback");
    verify_program_smt(&parse_check(MINDIV_OK_CA), &solver)
        .expect("negative divisor MIN / (-abs_delta) must pass cleanly");

    for (name, src) in [
        ("wrap_bad", WRAP_BAD_CA),
        ("bad_div", BAD_DIV_CA),
        ("out_when_wrap", OUT_WHEN_WRAP_CA),
    ] {
        let err = verify_program_smt(&parse_check(src), &solver)
            .expect_err("buggy rule must fail SMT verification");
        assert!(
            err.contains("COUNTEREXAMPLE:"),
            "{name} must report COUNTEREXAMPLE:, got:\n{err}"
        );
    }
}

const PARTIAL_TOTAL_CA: &str = r#"unit partial_total v1
op gated(x: i64) -> i64
  budget mem <= 0B, steps <= 8
  rule when x > 0i64 => out == 0i64
{
  return 0i64;
}
"#;

const TOTAL_ONE_RULE_CA: &str = r#"unit total_one v1
op always_zero(x: i64) -> i64
  budget mem <= 0B, steps <= 8
  rule when true => out == 0i64
{
  return 0i64;
}
"#;

#[test]
fn lint_check_total_rules_catches_single_rule_partial_ops() {
    if find_smt_solver().is_none() {
        return;
    }
    let dir = TempDir::new("total_one_rule");
    let partial = dir.path().join("partial.ca");
    let total = dir.path().join("total.ca");
    fs::write(&partial, PARTIAL_TOTAL_CA).expect("write partial");
    fs::write(&total, TOTAL_ONE_RULE_CA).expect("write total");

    let strict = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .args([
            "lint",
            partial.to_str().unwrap(),
            "--check-total-rules",
            "--json",
        ])
        .output()
        .expect("run totality lint on one-rule partial op");
    assert_eq!(
        strict.status.code(),
        Some(3),
        "partial one-rule op must fail strict totality lint"
    );
    let report = parse_json(std::str::from_utf8(&strict.stdout).unwrap()).expect("json");
    let warnings = report
        .get("warnings")
        .and_then(Json::as_array)
        .expect("warnings");
    assert!(
        warnings.iter().any(|w| {
            w.get("code").and_then(Json::as_str) == Some("uncovered_rule")
                && w.get("message")
                    .and_then(Json::as_str)
                    .is_some_and(|m| m.contains("param x ="))
        }),
        "expected uncovered_rule witness for single-rule partial op, got: {report:?}"
    );

    let ok = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .args([
            "lint",
            total.to_str().unwrap(),
            "--check-total-rules",
            "--json",
        ])
        .output()
        .expect("run totality lint on one-rule total op");
    assert!(
        ok.status.success(),
        "single-rule total op must pass strict totality lint: {}{}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    let ok_report = parse_json(std::str::from_utf8(&ok.stdout).unwrap()).expect("json");
    assert_eq!(ok_report.get("ok"), Some(&Json::Bool(true)));
}

const MIXED_WRAP_FALSE_CA: &str = r#"unit mixed_wrap_false v1
op mixed_wrap_two_obligs(x: i64, y: i64) -> i64
  budget auto
  rule when x == 9223372036854775807i64 && y == 1i64 => out > 0i64
{
  let a: i64 = x * y;
  let b: i64 = a + y;
  let c: i64 = y * y;
  return b + c;
}
"#;

const MIXED_WRAP_OK_CA: &str = r#"unit mixed_wrap_ok v1
op wrap_then_nowrap(x: i64, y: i64, u: i64, v: i64) -> i64
  budget auto
  rule when x == 4611686018427387904i64 && y == 2i64 && u == 3i64 && v == 4i64 => out == -9223372036854775796i64
{
  let a: i64 = x * y;
  let b: i64 = u * v;
  return a + b;
}
"#;

const MIXED_WRAP_FALSE_2_CA: &str = r#"unit mixed_wrap_false_2 v1
op wrap_then_nowrap(x: i64, y: i64, u: i64, v: i64) -> i64
  budget auto
  rule when x == 4611686018427387904i64 && y == 2i64 && u == 3i64 && v == 4i64 => out > 0i64
{
  let a: i64 = x * y;
  let b: i64 = u * v;
  return a + b;
}
"#;

#[test]
fn multi_obligation_nowrap_requires_all_obligations_to_hold() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    let err = verify_program_smt(&parse_check(MIXED_WRAP_FALSE_CA), &solver)
        .expect_err("mixed wrapping/non-wrapping op must reject the false rule");
    assert!(
        err.contains("COUNTEREXAMPLE:"),
        "mixed wrap rule must report COUNTEREXAMPLE:, got:\n{err}"
    );

    verify_program_smt(&parse_check(MIXED_WRAP_OK_CA), &solver)
        .expect("exact wrapping postcondition must verify");

    let err = verify_program_smt(&parse_check(MIXED_WRAP_FALSE_2_CA), &solver)
        .expect_err("wrapping x*y with non-wrapping u*v must reject the false rule");
    assert!(
        err.contains("COUNTEREXAMPLE:"),
        "wrapping pair rule must report COUNTEREXAMPLE:, got:\n{err}"
    );
}

const MULTI_WRAP_MUL_OK_CA: &str = r#"unit multi_wrap_mul_ok v1
op big_mul(x: i64, y: i64) -> i64
  budget auto
  rule when x == 10000000000i64 && y == 10000000000i64 => out == 7766279631452241920i64
{
  let p: i64 = x * y;
  return p;
}
"#;

const MULTI_WRAP_MUL_BAD_CA: &str = r#"unit multi_wrap_mul_bad v1
op big_mul(x: i64, y: i64) -> i64
  budget auto
  rule when x == 10000000000i64 && y == 10000000000i64 => out > 9000000000000000000i64
{
  let p: i64 = x * y;
  return p;
}
"#;

#[test]
fn multi_wrap_mul_uses_exact_modulo_2_64() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    verify_program_smt(&parse_check(MULTI_WRAP_MUL_OK_CA), &solver)
        .expect("10^10 * 10^10 must wrap modulo 2^64 to 7766279631452241920");
    let err = verify_program_smt(&parse_check(MULTI_WRAP_MUL_BAD_CA), &solver)
        .expect_err("false rule above the wrapped product must fail");
    assert!(
        err.contains("COUNTEREXAMPLE:"),
        "multi-wrap multiplication false rule must report COUNTEREXAMPLE:, got:\n{err}"
    );
}
