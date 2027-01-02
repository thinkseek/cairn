#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::smt::{find_smt_solver, verify_program_smt};

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn check_err(src: &str) -> String {
    let unit = match parse_unit(src) {
        Ok(u) => u,
        Err(e) => return e,
    };
    check_program(vec![unit]).expect_err("expected check error")
}

#[test]
fn match_exhaustiveness_and_cast_static_errors() {
    // Missing variants reported by name
    let err = check_err(
        r#"
unit m.err v1
type Color = Red | Green | Blue
op f(c: Color) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  match c {
    Color.Red => { return 1; }
  }
}
"#,
    );
    assert!(
        err.contains("non-exhaustive match")
            && err.contains("Color.Green")
            && err.contains("Color.Blue"),
        "unexpected error: {err}"
    );

    // Duplicate variant rejected
    let err = check_err(
        r#"
unit m.dup v1
type Color = Red | Green
op f(c: Color) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  match c {
    Color.Red => { return 1; }
    Color.Red => { return 2; }
    Color.Green => { return 3; }
  }
}
"#,
    );
    assert!(
        err.contains("duplicate match pattern"),
        "unexpected error: {err}"
    );

    // Unreachable wildcard when all variants are covered
    let err = check_err(
        r#"
unit m.wild v1
type Color = Red | Green
op f(c: Color) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  match c {
    Color.Red => { return 1; }
    Color.Green => { return 2; }
    _ => { return 3; }
  }
}
"#,
    );
    assert!(
        err.contains("unreachable wildcard"),
        "unexpected error: {err}"
    );

    // Non-enum scrutinee rejected
    let err = check_err(
        r#"
unit m.nonenum v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out >= 0
{
  match x {
    _ => { return 0; }
  }
}
"#,
    );
    assert!(
        err.contains("must be a closed enum"),
        "unexpected error: {err}"
    );

    // Invalid cast on bool rejected
    let err = check_err(
        r#"
unit m.badcast v1
op f(b: bool) -> i64
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out >= 0i64
{
  return i64(b);
}
"#,
    );
    assert!(
        err.contains("invalid cast `i64(...)`"),
        "unexpected error: {err}"
    );
}

#[test]
fn casts_and_exhaustive_match_five_backend_bit_exact_parity_and_smt() {
    let dir = std::env::temp_dir().join(format!("cairn-casts-match-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let src_path = dir.join("casts_match.ca");
    let out_dir = dir.join("out");

    // Covers:
    // 1. i64(i32) sign-extending widen (QF_LIA + QF_BV)
    // 2. i32(i64) wrapping narrowing truncation across full 2^64 domain (QF_LIA + QF_BV)
    // 3. Exhaustive match with single-arm, OR-patterns, local mutation, and wildcard arm
    let src = r#"
unit demo.cm v1

type Tier = Free | Pro | Team | Enterprise | Custom

op widen_and_scale(x: i32, mult: i64) -> i64
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when x == 0 => out == 0i64
  rule   when mult == 1i64 => out == i64(x)
{
  return i64(x) * mult;
}

op narrow_wrap(v: i64) -> i32
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when v >= -2147483648i64 && v <= 2147483647i64 => i64(out) == v
  rule   when v == 2147483648i64 => out == -2147483648
  rule   when v == 4294967296i64 => out == 0
  rule   when v == -9223372036854775808i64 => out == 0
  rule   when v == 9223372036854775807i64 => out == -1
{
  return i32(v);
}

op tier_quota_mb(t: Tier, bonus: i32) -> i64
  budget mem <= 32B, steps <= 24
  trace  forbid io
  rule   when t == Tier.Free && bonus == 0 => out == 100i64
  rule   when t == Tier.Pro && bonus == 0 => out == 1000i64
  rule   when (t == Tier.Team || t == Tier.Enterprise) && bonus == 0 => out == 10000i64
  rule   when t == Tier.Custom && bonus == 0 => out == 50000i64
{
  let base: i64 = 0i64;
  match t {
    Tier.Free => { base = 100i64; }
    Tier.Pro => { base = 1000i64; }
    Tier.Team | Tier.Enterprise => { base = 10000i64; }
    _ => { base = 50000i64; }
  }
  return base + i64(bonus);
}

op tier_code(t: Tier) -> i32
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when t == Tier.Free => out == 10
  rule   when true => out >= 10 && out <= 50
{
  match t {
    Tier.Free => { return 10; }
    Tier.Pro => { return 20; }
    Tier.Team => { return 30; }
    Tier.Enterprise => { return 40; }
    Tier.Custom => { return 50; }
  }
}
"#;
    fs::write(&src_path, src).expect("write .ca");

    let build = Command::new(cairnc_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-all",
            "--go-package",
            "cmkernel",
            "--json",
        ])
        .output()
        .expect("run cairnc build");
    assert!(
        build.status.success(),
        "cairnc build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    // 1. C99 / LLVM native archive driver
    let c_driver = dir.join("driver.c");
    let c_bin = dir.join("driver_c");
    fs::write(
        &c_driver,
        r#"
#include <stdio.h>
#include <stdint.h>
#include "cairn.h"
int main(void) {
    int32_t xs[] = { INT32_MIN, -1, 0, 1, 42, INT32_MAX };
    int64_t ms[] = { -2, 0, 1, 1000000LL };
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 4; j++)
        printf("W %lld\n", (long long)cairn_demo_cm__widen_and_scale(xs[i], ms[j]));
    int64_t vs[] = {
        INT64_MIN, -4294967296LL, -2147483649LL, -2147483648LL, -1LL,
        0LL, 1LL, 2147483647LL, 2147483648LL, 4294967295LL, 4294967296LL, INT64_MAX
    };
    for (int i = 0; i < 12; i++)
        printf("N %d\n", cairn_demo_cm__narrow_wrap(vs[i]));
    for (int t = 0; t < 5; t++)
        printf("T %lld %d\n", (long long)cairn_demo_cm__tier_quota_mb(t, -5), cairn_demo_cm__tier_code(t));
    return 0;
}
"#,
    )
    .expect("write driver.c");
    let cc = Command::new("cc")
        .args([
            "-std=c99",
            "-I",
            out_dir.to_str().unwrap(),
            c_driver.to_str().unwrap(),
            out_dir.join("libcairn.a").to_str().unwrap(),
            "-o",
            c_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile C driver");
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let c_out = String::from_utf8(Command::new(&c_bin).output().expect("run C").stdout).unwrap();

    // 2. Rust (-D warnings)
    let rlib = dir.join("libcairn_verified.rlib");
    let rc_lib = Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "-D",
            "warnings",
            "--crate-name",
            "cairn_verified",
            out_dir.join("cairn_verified.rs").to_str().unwrap(),
            "-o",
            rlib.to_str().unwrap(),
        ])
        .output()
        .expect("rustc lib");
    assert!(
        rc_lib.status.success(),
        "rustc lib failed: {}",
        String::from_utf8_lossy(&rc_lib.stderr)
    );
    let rs_main = dir.join("main.rs");
    let rs_bin = dir.join("driver_rs");
    fs::write(
        &rs_main,
        r#"
#![forbid(unsafe_code)]
extern crate cairn_verified as k;
fn main() {
    for &x in &[i32::MIN, -1, 0, 1, 42, i32::MAX] {
        for &m in &[-2i64, 0, 1, 1_000_000] {
            println!("W {}", k::demo_cm_widen_and_scale(x, m));
        }
    }
    for &v in &[i64::MIN, -4_294_967_296, -2_147_483_649, -2_147_483_648, -1, 0, 1, 2_147_483_647, 2_147_483_648, 4_294_967_295, 4_294_967_296, i64::MAX] {
        println!("N {}", k::demo_cm_narrow_wrap(v));
    }
    for t in [k::DemoCmTier::Free, k::DemoCmTier::Pro, k::DemoCmTier::Team, k::DemoCmTier::Enterprise, k::DemoCmTier::Custom] {
        println!("T {} {}", k::demo_cm_tier_quota_mb(t, -5), k::demo_cm_tier_code(t));
    }
}
"#,
    )
    .expect("write main.rs");
    let rc_bin = Command::new("rustc")
        .args([
            "--edition=2024",
            "-D",
            "warnings",
            "--extern",
            &format!("cairn_verified={}", rlib.display()),
            rs_main.to_str().unwrap(),
            "-o",
            rs_bin.to_str().unwrap(),
        ])
        .output()
        .expect("rustc bin");
    assert!(
        rc_bin.status.success(),
        "rustc bin failed: {}",
        String::from_utf8_lossy(&rc_bin.stderr)
    );
    let rs_out = String::from_utf8(Command::new(&rs_bin).output().expect("run rs").stdout).unwrap();
    assert_eq!(rs_out, c_out, "Rust != C/LLVM");

    // 3. Go (CGO_ENABLED=0 + go vet)
    if Command::new("go")
        .arg("version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let go_dir = dir.join("go_test");
        let pkg_dir = go_dir.join("cmkernel");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::copy(
            out_dir.join("cairn_verified.go"),
            pkg_dir.join("cairn_verified.go"),
        )
        .unwrap();
        fs::write(go_dir.join("go.mod"), "module cmtest\n\ngo 1.22\n").unwrap();
        fs::write(
            go_dir.join("main.go"),
            r#"package main
import (
    "cmtest/cmkernel"
    "fmt"
    "math"
)
func main() {
    xs := []int32{math.MinInt32, -1, 0, 1, 42, math.MaxInt32}
    ms := []int64{-2, 0, 1, 1000000}
    for _, x := range xs {
        for _, m := range ms {
            fmt.Printf("W %d\n", cmkernel.DemoCmWidenAndScale(x, m))
        }
    }
    vs := []int64{math.MinInt64, -4294967296, -2147483649, -2147483648, -1, 0, 1, 2147483647, 2147483648, 4294967295, 4294967296, math.MaxInt64}
    for _, v := range vs {
        fmt.Printf("N %d\n", cmkernel.DemoCmNarrowWrap(v))
    }
    for t := int32(0); t < 5; t++ {
        tier, _ := cmkernel.DemoCmTierFromI32(t)
        fmt.Printf("T %d %d\n", cmkernel.DemoCmTierQuotaMb(tier, -5), cmkernel.DemoCmTierCode(tier))
    }
}
"#,
        )
        .unwrap();
        let vet = Command::new("go")
            .args(["vet", "./..."])
            .current_dir(&go_dir)
            .env("CGO_ENABLED", "0")
            .output()
            .expect("go vet");
        assert!(
            vet.status.success(),
            "go vet failed: {}",
            String::from_utf8_lossy(&vet.stderr)
        );
        let go_run = Command::new("go")
            .args(["run", "."])
            .current_dir(&go_dir)
            .env("CGO_ENABLED", "0")
            .output()
            .expect("go run");
        assert!(
            go_run.status.success(),
            "go run failed: {}",
            String::from_utf8_lossy(&go_run.stderr)
        );
        assert_eq!(
            String::from_utf8(go_run.stdout).unwrap(),
            c_out,
            "Go != C/LLVM"
        );
    }

    // 4. TypeScript (native Node)
    if Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let ts_driver = out_dir.join("driver.mts");
        fs::write(
            &ts_driver,
            r#"
import * as k from './cairn_verified.ts';
for (const x of [-2147483648, -1, 0, 1, 42, 2147483647]) {
    for (const m of [-2n, 0n, 1n, 1000000n]) {
        console.log(`W ${k.demo_cm_widen_and_scale(x, m)}`);
    }
}
for (const v of [-9223372036854775808n, -4294967296n, -2147483649n, -2147483648n, -1n, 0n, 1n, 2147483647n, 2147483648n, 4294967295n, 4294967296n, 9223372036854775807n]) {
    console.log(`N ${k.demo_cm_narrow_wrap(v)}`);
}
for (const t of [0, 1, 2, 3, 4] as const) {
    console.log(`T ${k.demo_cm_tier_quota_mb(t, -5)} ${k.demo_cm_tier_code(t)}`);
}
"#,
        )
        .unwrap();
        let node_run = Command::new("node")
            .arg(ts_driver.to_str().unwrap())
            .output()
            .expect("node run");
        assert!(
            node_run.status.success(),
            "node failed: {}",
            String::from_utf8_lossy(&node_run.stderr)
        );
        assert_eq!(
            String::from_utf8(node_run.stdout).unwrap(),
            c_out,
            "TS != C/LLVM"
        );
    }

    // 5. Python 3
    if Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let py_driver = out_dir.join("driver.py");
        fs::write(
            &py_driver,
            r#"
import cairn_verified as k
for x in [-2147483648, -1, 0, 1, 42, 2147483647]:
    for m in [-2, 0, 1, 1000000]:
        print(f"W {k.demo_cm_widen_and_scale(x, m)}")
for v in [-9223372036854775808, -4294967296, -2147483649, -2147483648, -1, 0, 1, 2147483647, 2147483648, 4294967295, 4294967296, 9223372036854775807]:
    print(f"N {k.demo_cm_narrow_wrap(v)}")
for t in range(5):
    tier = k.DemoCmTier(t)
    print(f"T {k.demo_cm_tier_quota_mb(tier, -5)} {k.demo_cm_tier_code(tier)}")
"#,
        )
        .unwrap();
        let py_run = Command::new("python3")
            .arg(py_driver.to_str().unwrap())
            .current_dir(&out_dir)
            .output()
            .expect("python3 run");
        assert!(
            py_run.status.success(),
            "python3 failed: {}",
            String::from_utf8_lossy(&py_run.stderr)
        );
        assert_eq!(
            String::from_utf8(py_run.stdout).unwrap(),
            c_out,
            "Python != C/LLVM"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn match_expression_static_rejections() {
    // Exhaustiveness, duplicate, unreachable wildcard, and type consistency are
    // inherited from `Stmt::Match` after desugaring.
    let err = check_err(
        r#"
unit me.nonex v1
type Color = Red | Green | Blue
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  return match c { Color.Red => 1 };
}
"#,
    );
    assert!(
        err.contains("non-exhaustive match")
            && err.contains("Color.Green")
            && err.contains("Color.Blue"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.dup v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  return match c { Color.Red => 1, Color.Red => 2, Color.Green => 3 };
}
"#,
    );
    assert!(
        err.contains("duplicate match pattern"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.wild v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  return match c { Color.Red => 1, Color.Green => 2, _ => 3 };
}
"#,
    );
    assert!(
        err.contains("unreachable wildcard"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.let_ty v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  let x = match c { Color.Red => 1, Color.Green => true };
  return x;
}
"#,
    );
    assert!(
        err.contains("expects `I32`, got `Bool`"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.ret_ty v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  return match c { Color.Red => 1, Color.Green => true };
}
"#,
    );
    assert!(
        err.contains("`return` expected `I32`, got `Bool`"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.empty v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out >= 0
{
  return match c { };
}
"#,
    );
    assert!(
        err.contains("`match` expression must have at least one arm"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.nonenum v1
op f(x: i32) -> i32
  budget auto
  rule when true => out >= 0
{
  return match x { _ => 0 };
}
"#,
    );
    assert!(
        err.contains("`match` scrutinee must be a closed enum"),
        "unexpected error: {err}"
    );

    for intrinsic in ["__cairn_match", "__cairn_arm"] {
        let src = format!(
            r#"
unit me.reserved v1
op f(a: i32) -> i32
  budget auto
  rule when true => out >= 0
{{
  return {intrinsic}(a);
}}
"#
        );
        let err = check_err(&src);
        assert!(
            err.contains(&format!(
                "`{intrinsic}` is a reserved compiler intrinsic and cannot be called explicitly"
            )),
            "unexpected error for {intrinsic}: {err}"
        );
    }

    let err = check_err(
        r#"
unit me.rule v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  rule when true => out == match c { Color.Red => 1, Color.Green => 2 }
{
  return 1;
}
"#,
    );
    assert!(
        err.contains("in op `f` rule")
            && err.contains("`__cairn_match` is a reserved compiler intrinsic"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.trace v1
type Color = Red | Green
op f(c: Color) -> i32
  budget auto
  trace when match c { Color.Red => true, Color.Green => false } => forbid io
  rule when true => out >= 0
{
  return match c { Color.Red => 1, Color.Green => 2 };
}
"#,
    );
    assert!(
        err.contains("`__cairn_match` is a reserved compiler intrinsic")
            && err.contains("only allowed inside op bodies"),
        "unexpected error: {err}"
    );

    let err = check_err(
        r#"
unit me.protocol v1
type Color = Red | Green
type S = { c: Color }
op init() -> S
  budget auto
{
  return S { c: Color.Red };
}
op step(s: S) -> S
  budget auto
{
  return s;
}
protocol P {
  state: S
  init: init
  bound: 1
  step: step
  invariant ok: match state.c { Color.Red => true, Color.Green => false }
}
"#,
    );
    assert!(
        err.contains("`__cairn_match` is a reserved compiler intrinsic")
            && err.contains("only allowed inside op bodies"),
        "unexpected error: {err}"
    );
}

#[test]
fn match_expressions_five_backend_parity_and_smt() {
    let solver = find_smt_solver().expect("z3 required for match expression SMT proof test");
    let source = r#"
unit demo.mexpr v1

type Tier = Free | Pro | Team | Enterprise | Custom
type Plan = { quota: i64, code: i32, tier: Tier }

op bump(x: i32) -> i32
  budget auto
  rule when true => out == x + 1
{
  return x + 1;
}

op tier_code(t: Tier) -> i32
  budget auto
  rule when t == Tier.Free => out == 10
  rule when t == Tier.Pro => out == 20
  rule when t == Tier.Team || t == Tier.Enterprise => out == 30
  rule when t == Tier.Custom => out == 40
{
  return match t {
    Tier.Free => 10,
    Tier.Pro => 20,
    Tier.Team | Tier.Enterprise => 30,
    _ => 40,
  };
}

op tier_quota(t: Tier, bonus: i64) -> i64
  budget auto
  rule when t == Tier.Free => out == 100i64 + bonus
  rule when t == Tier.Pro => out == 1_000i64 + bonus
  rule when t == Tier.Team || t == Tier.Enterprise => out == 10_000i64 + bonus
  rule when t == Tier.Custom => out == 50_000i64 + bonus
{
  let base = match t {
    Free => 100i64,
    Pro => 1_000i64,
    Team | Enterprise => { 10_000i64 }
    _ => 50_000i64,
  };
  return base + bonus;
}

op tier_rank(t: Tier) -> i32
  budget auto
  rule when t == Tier.Free => out == 1
  rule when t == Tier.Pro => out == 2
  rule when t == Tier.Team => out == 3
  rule when t == Tier.Enterprise => out == 4
  rule when t == Tier.Custom => out == 5
{
  let mut rank: i32 = 0;
  rank = match t {
    Tier.Free => 1,
    Tier.Pro => 2,
    Tier.Team => 3,
    Tier.Enterprise => 4,
    Tier.Custom => 5,
  };
  return rank;
}

op nested_score(a: Tier, b: Tier) -> i32
  budget auto
  rule when true => out >= 1 && out <= 100
{
  if match a {
    Tier.Custom => b == Tier.Enterprise,
    _ => false,
  } {
    return 99;
  }
  return match a {
    Tier.Free => match b {
      Tier.Free => 1,
      Tier.Pro => 2,
      _ => 3,
    },
    Tier.Pro => if b == Tier.Free { 10 } else { 20 },
    _ => 100,
  };
}

op plan_of(t: Tier, boost: i64) -> Plan
  budget auto
  rule when t == Tier.Free && boost == 0i64 => out.quota == 100i64 && out.code == 10 && out.tier == t
  rule when t == Tier.Pro && boost == 0i64 => out.quota == 1_000i64 && out.code == 20 && out.tier == t
  rule when (t == Tier.Team || t == Tier.Enterprise) && boost == 0i64 => out.quota == 5_000i64 && out.code == 30 && out.tier == t
  rule when t == Tier.Custom && boost == 0i64 => out.quota == 5_000i64 && out.code == 30 && out.tier == t
{
  let quota = match t {
    Tier.Free => 100i64,
    Tier.Pro => 1_000i64,
    _ => 5_000i64,
  } + boost;
  let code = bump(match t {
    Tier.Free => 9,
    Tier.Pro => 19,
    _ => 29,
  });
  return Plan {
    quota: quota,
    code: code,
    tier: match t {
      Tier.Free => Tier.Free,
      Tier.Pro => Tier.Pro,
      _ => t,
    },
  };
}

op nested_scrutinee(a: Tier, b: Tier) -> i32
  budget auto
  rule when a == Tier.Free && b == Tier.Free => out == 1
  rule when a == Tier.Free && b != Tier.Free => out == 2
  rule when a != Tier.Free => out == 2
{
  return match (match a {
    Tier.Free => b,
    _ => Tier.Custom,
  }) {
    Tier.Free => 1,
    _ => 2,
  };
}
"#;
    let unit = parse_unit(source).expect("parse match expression fixture");
    let prog = check_program(vec![unit]).expect("check match expression fixture");
    let smt =
        verify_program_smt(&prog, &solver).expect("match expression rules must prove via SMT");
    assert_eq!(smt.proved_protocols, 0);

    let dir = std::env::temp_dir().join(format!("cairn-match-expr-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let src_path = dir.join("mexpr.ca");
    let out_dir = dir.join("out");
    fs::write(&src_path, source).expect("write .ca");

    let build = Command::new(cairnc_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-all",
            "--verify-emitted",
            "--go-package",
            "mexkernel",
            "--json",
        ])
        .output()
        .expect("run cairnc build");
    assert!(
        build.status.success(),
        "cairnc build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let stdout = String::from_utf8_lossy(&build.stdout);
    assert!(
        stdout.contains("\"ok\":true"),
        "unexpected build report: {stdout}"
    );
    let verified_cases = stdout
        .split("\"verified_cases\":")
        .nth(1)
        .and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next())
        .and_then(|digits| digits.parse::<u64>().ok())
        .unwrap_or(0);
    assert!(
        verified_cases >= 100,
        "expected >= 100 verified cases, got {verified_cases}"
    );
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

    // 1. C99 / LLVM native archive driver
    let c_driver = dir.join("driver.c");
    let c_bin = dir.join("driver_c");
    fs::write(
        &c_driver,
        r#"
#include <stdio.h>
#include <stdint.h>
#include "cairn.h"
int main(void) {
    int32_t tiers[] = { 0, 1, 2, 3, 4 };
    for (int i = 0; i < 5; i++) {
        int32_t t = tiers[i];
        printf("C %d %lld %d %d\n", t,
            (long long)cairn_demo_mexpr__tier_quota(t, 7),
            cairn_demo_mexpr__tier_code(t),
            cairn_demo_mexpr__tier_rank(t));
    }
    for (int i = 0; i < 5; i++) {
        for (int j = 0; j < 5; j++) {
            int32_t a = tiers[i], b = tiers[j];
            printf("N %d %d %d %d\n", a, b,
                cairn_demo_mexpr__nested_score(a, b),
                cairn_demo_mexpr__nested_scrutinee(a, b));
        }
    }
    for (int i = 0; i < 5; i++) {
        int32_t t = tiers[i];
        cairn_demo_mexpr_Plan p = cairn_demo_mexpr__plan_of(t, 0);
        printf("P %d %lld %d %d\n", t, (long long)p.quota, p.code, p.tier);
    }
    return 0;
}
"#,
    )
    .expect("write driver.c");
    let cc = Command::new("cc")
        .args([
            "-std=c99",
            "-I",
            out_dir.to_str().unwrap(),
            c_driver.to_str().unwrap(),
            out_dir.join("libcairn.a").to_str().unwrap(),
            "-o",
            c_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile C driver");
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let c_out = String::from_utf8(Command::new(&c_bin).output().expect("run C").stdout).unwrap();

    // 2. Rust (-D warnings)
    let rlib = dir.join("libcairn_verified.rlib");
    let rc_lib = Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "-D",
            "warnings",
            "--crate-name",
            "cairn_verified",
            out_dir.join("cairn_verified.rs").to_str().unwrap(),
            "-o",
            rlib.to_str().unwrap(),
        ])
        .output()
        .expect("rustc lib");
    assert!(
        rc_lib.status.success(),
        "rustc lib failed: {}",
        String::from_utf8_lossy(&rc_lib.stderr)
    );
    let rs_main = dir.join("main.rs");
    let rs_bin = dir.join("driver_rs");
    fs::write(
        &rs_main,
        r#"
#![forbid(unsafe_code)]
extern crate cairn_verified as k;
fn main() {
    use k::DemoMexprTier::{Custom, Enterprise, Free, Pro, Team};
    let tiers = [Free, Pro, Team, Enterprise, Custom];
    for &t in &tiers {
        println!(
            "C {} {} {} {}",
            t.as_i32(),
            k::demo_mexpr_tier_quota(t, 7),
            k::demo_mexpr_tier_code(t),
            k::demo_mexpr_tier_rank(t)
        );
    }
    for &a in &tiers {
        for &b in &tiers {
            println!(
                "N {} {} {} {}",
                a.as_i32(),
                b.as_i32(),
                k::demo_mexpr_nested_score(a, b),
                k::demo_mexpr_nested_scrutinee(a, b)
            );
        }
    }
    for &t in &tiers {
        let p = k::demo_mexpr_plan_of(t, 0);
        println!(
            "P {} {} {} {}",
            t.as_i32(),
            p.quota,
            p.code,
            p.tier.as_i32()
        );
    }
}
"#,
    )
    .expect("write main.rs");
    let rc_bin = Command::new("rustc")
        .args([
            "--edition=2024",
            "-D",
            "warnings",
            "--extern",
            &format!("cairn_verified={}", rlib.display()),
            rs_main.to_str().unwrap(),
            "-o",
            rs_bin.to_str().unwrap(),
        ])
        .output()
        .expect("rustc bin");
    assert!(
        rc_bin.status.success(),
        "rustc bin failed: {}",
        String::from_utf8_lossy(&rc_bin.stderr)
    );
    let rs_out = String::from_utf8(Command::new(&rs_bin).output().expect("run rs").stdout).unwrap();
    assert_eq!(rs_out, c_out, "Rust != C/LLVM");

    // 3. Go (CGO_ENABLED=0 + go vet)
    if Command::new("go")
        .arg("version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let go_dir = dir.join("go_test");
        let pkg_dir = go_dir.join("mexkernel");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::copy(
            out_dir.join("cairn_verified.go"),
            pkg_dir.join("cairn_verified.go"),
        )
        .unwrap();
        fs::write(go_dir.join("go.mod"), "module mextest\n\ngo 1.22\n").unwrap();
        fs::write(
            go_dir.join("main.go"),
            r#"package main
import (
    "fmt"
    "mextest/mexkernel"
)
func main() {
    tiers := []mexkernel.DemoMexprTier{
        mexkernel.DemoMexprTierFree,
        mexkernel.DemoMexprTierPro,
        mexkernel.DemoMexprTierTeam,
        mexkernel.DemoMexprTierEnterprise,
        mexkernel.DemoMexprTierCustom,
    }
    for _, t := range tiers {
        fmt.Printf("C %d %d %d %d\n", int32(t),
            mexkernel.DemoMexprTierQuota(t, 7),
            mexkernel.DemoMexprTierCode(t),
            mexkernel.DemoMexprTierRank(t))
    }
    for _, a := range tiers {
        for _, b := range tiers {
            fmt.Printf("N %d %d %d %d\n", int32(a), int32(b),
                mexkernel.DemoMexprNestedScore(a, b),
                mexkernel.DemoMexprNestedScrutinee(a, b))
        }
    }
    for _, t := range tiers {
        p := mexkernel.DemoMexprPlanOf(t, 0)
        fmt.Printf("P %d %d %d %d\n", int32(t), p.Quota, p.Code, int32(p.Tier))
    }
}
"#,
        )
        .unwrap();
        let vet = Command::new("go")
            .args(["vet", "./..."])
            .current_dir(&go_dir)
            .env("CGO_ENABLED", "0")
            .output()
            .expect("go vet");
        assert!(
            vet.status.success(),
            "go vet failed: {}",
            String::from_utf8_lossy(&vet.stderr)
        );
        let go_run = Command::new("go")
            .args(["run", "."])
            .current_dir(&go_dir)
            .env("CGO_ENABLED", "0")
            .output()
            .expect("go run");
        assert!(
            go_run.status.success(),
            "go run failed: {}",
            String::from_utf8_lossy(&go_run.stderr)
        );
        assert_eq!(
            String::from_utf8(go_run.stdout).unwrap(),
            c_out,
            "Go != C/LLVM"
        );
    }

    // 4. TypeScript (native Node)
    if Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let ts_driver = out_dir.join("driver.mts");
        fs::write(
            &ts_driver,
            r#"
import * as k from './cairn_verified.ts';
const tiers = [
    k.DemoMexprTier.Free,
    k.DemoMexprTier.Pro,
    k.DemoMexprTier.Team,
    k.DemoMexprTier.Enterprise,
    k.DemoMexprTier.Custom,
] as const;
for (const t of tiers) {
    console.log(`C ${t} ${k.demo_mexpr_tier_quota(t, 7n)} ${k.demo_mexpr_tier_code(t)} ${k.demo_mexpr_tier_rank(t)}`);
}
for (const a of tiers) {
    for (const b of tiers) {
        console.log(`N ${a} ${b} ${k.demo_mexpr_nested_score(a, b)} ${k.demo_mexpr_nested_scrutinee(a, b)}`);
    }
}
for (const t of tiers) {
    const p = k.demo_mexpr_plan_of(t, 0n);
    console.log(`P ${t} ${p.quota} ${p.code} ${p.tier}`);
}
"#,
        )
        .unwrap();
        let node_run = Command::new("node")
            .arg(ts_driver.to_str().unwrap())
            .output()
            .expect("node run");
        assert!(
            node_run.status.success(),
            "node failed: {}",
            String::from_utf8_lossy(&node_run.stderr)
        );
        assert_eq!(
            String::from_utf8(node_run.stdout).unwrap(),
            c_out,
            "TS != C/LLVM"
        );
    }

    // 5. Python 3
    if Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let py_driver = out_dir.join("driver.py");
        fs::write(
            &py_driver,
            r#"
import cairn_verified as k
tiers = [
    k.DemoMexprTier.Free,
    k.DemoMexprTier.Pro,
    k.DemoMexprTier.Team,
    k.DemoMexprTier.Enterprise,
    k.DemoMexprTier.Custom,
]
for t in tiers:
    print(f"C {int(t)} {k.demo_mexpr_tier_quota(t, 7)} {k.demo_mexpr_tier_code(t)} {k.demo_mexpr_tier_rank(t)}")
for a in tiers:
    for b in tiers:
        print(f"N {int(a)} {int(b)} {k.demo_mexpr_nested_score(a, b)} {k.demo_mexpr_nested_scrutinee(a, b)}")
for t in tiers:
    p = k.demo_mexpr_plan_of(t, 0)
    print(f"P {int(t)} {p.quota} {p.code} {int(p.tier)}")
"#,
        )
        .unwrap();
        let py_run = Command::new("python3")
            .arg(py_driver.to_str().unwrap())
            .current_dir(&out_dir)
            .output()
            .expect("python3 run");
        assert!(
            py_run.status.success(),
            "python3 failed: {}",
            String::from_utf8_lossy(&py_run.stderr)
        );
        assert_eq!(
            String::from_utf8(py_run.stdout).unwrap(),
            c_out,
            "Python != C/LLVM"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
