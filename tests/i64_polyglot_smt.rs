//! End-to-end `i64` verification suite covering:
//! 1. Lexer/parser/checker (`i64` type, `i64` literals including `i64::MIN`, strict `i32`/`i64` separation)
//! 2. Full `2^64` Z3 SMT proof (both `QF_LIA` and `QF_BV` paths) + counterexample catching on 64-bit overflow
//! 3. Mixed `bool` + `i32` + `i64` struct ABI across C99/LLVM (`8B`, `16B`, `>16B` sret/byval)
//! 4. Bit-exact 5-backend parity: C99/LLVM `int64_t`, Rust `i64` (`-D warnings`), Go `int64` (`CGO_ENABLED=0`),
//!    TypeScript `bigint` (`BigInt.asIntN(64, ...)`), and Python 3 (`_cairn_i64`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, verify_proof_with_policy};
use cairn::sha256::sha256_hex;
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_i64_{label}_{}_{id}", std::process::id()));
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

fn find_tool(name: &str, fallback_dirs: &[&str]) -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for dir in fallback_dirs {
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
    panic!("required binary `{name}` not found");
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

#[test]
fn i64_rejects_implicit_mixing_with_i32() {
    let bad = r#"
unit mix v1
op bad(a: i64, b: i32) -> i64
  budget mem <= 0B, steps <= 8
  trace  forbid io
  rule   when true => out == a
{
  return a + b;
}
"#;
    let unit = parse_unit(bad).expect("parse");
    let err = check_program(vec![unit]).expect_err("must reject i64 + i32");
    assert!(
        err.contains("I64") && err.contains("I32"),
        "unexpected err: {err}"
    );
}

#[test]
fn i64_smt_catches_64bit_overflow_bug() {
    // Naive `gross * bps / 10000i64` overflows i64 when gross > 922_337_203_685_477!
    let buggy = r#"
unit bad64 v1
op naive_fee(gross: i64, bps: i64) -> i64
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when gross > 0i64 && bps >= 0i64 && bps <= 10000i64 => out >= 0i64 && out <= gross
{
  if gross <= 0i64 || bps < 0i64 || bps > 10000i64 {
    return 0i64;
  }
  return (gross * bps) / 10000i64;
}
"#;
    let unit = parse_unit(buggy).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let tmp = TempDir::new("buggy64");
    let err = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: tmp.path().join("out"),
            source_digests: vec![("bad64.ca".into(), sha256_hex(buggy.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &EmitTargets::default(),
    )
    .expect_err("SMT/verifier must catch 64-bit multiplication overflow");
    assert!(
        err.contains("COUNTEREXAMPLE"),
        "expected counterexample, got: {err}"
    );
}

#[test]
fn i64_five_backend_bit_exact_parity_including_min_wrap_div_and_structs() {
    let src = r#"
unit finance64 v1

type Status64 = Ok | Expired | Invalid

type TransferReq = {
  now_ms: i64,
  expires_at_ms: i64,
  gross_cents: i64,
  fee_bps: i64,
  priority: i32,
  urgent: bool
}

type TransferOut = {
  status: Status64,
  fee_cents: i64,
  net_cents: i64
}

op settle_with_ttl(req: TransferReq) -> TransferOut
  budget mem <= 64B, steps <= 64
  trace  forbid io
  rule   when req.now_ms >= req.expires_at_ms => out.status == Status64.Expired && out.fee_cents == 0i64 && out.net_cents == 0i64
  rule   when req.now_ms < req.expires_at_ms && (req.gross_cents <= 0i64 || req.fee_bps < 0i64 || req.fee_bps > 10000i64) => out.status == Status64.Invalid && out.fee_cents == 0i64 && out.net_cents == 0i64
  rule   when req.now_ms < req.expires_at_ms && req.gross_cents > 0i64 && req.fee_bps >= 0i64 && req.fee_bps <= 10000i64 => out.status == Status64.Ok && out.fee_cents >= 0i64 && out.net_cents >= 0i64 && out.fee_cents + out.net_cents == req.gross_cents
{
  if req.now_ms >= req.expires_at_ms {
    return TransferOut { status: Status64.Expired, fee_cents: 0i64, net_cents: 0i64 };
  }
  if req.gross_cents <= 0i64 || req.fee_bps < 0i64 || req.fee_bps > 10000i64 {
    return TransferOut { status: Status64.Invalid, fee_cents: 0i64, net_cents: 0i64 };
  }
  let q: i64 = req.gross_cents / 10000i64;
  let r: i64 = req.gross_cents % 10000i64;
  let fee: i64 = q * req.fee_bps + (r * req.fee_bps) / 10000i64;
  return TransferOut { status: Status64.Ok, fee_cents: fee, net_cents: req.gross_cents - fee };
}

op arith64_edge(a: i64, b: i64) -> i64
  budget mem <= 0B, steps <= 32
  trace  forbid io
  rule   when b == 0i64 => out == 0i64
  rule   when a == -9223372036854775808i64 && b == -1i64 => out == -9223372036854775808i64
{
  if b == 0i64 {
    return 0i64;
  }
  let q: i64 = a / b;
  let r: i64 = a % b;
  return q + r;
}
"#;
    let tmp = TempDir::new("parity64");
    let src_path = tmp.path().join("finance64.ca");
    fs::write(&src_path, src).unwrap();
    let out_dir = tmp.path().join("out");
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("finance64".into()),
        ts: true,
        py: true,
        ..EmitTargets::default()
    };
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            source_digests: vec![("finance64.ca".into(), sha256_hex(src.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &targets,
    )
    .expect("verify and build i64 across all 5 backends");

    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            tmp.path(),
            ExternPolicy::RequireReal,
        )
        .expect("proof verify"),
        ProofStatus::Valid { .. }
    ));

    // 1. C99 / LLVM
    let cc = find_tool("cc", &["/usr/bin"]);
    let c_src = tmp.path().join("drv.c");
    let c_bin = tmp.path().join("drv_c");
    fs::write(
        &c_src,
        r#"
#include <stdio.h>
#include <stdint.h>
#include "cairn.h"

int main(void) {
    cairn_finance64_TransferReq reqs[] = {
        {1700000000000LL, 1700000060000LL, 9223372036854775807LL, 10000LL, 1, true},
        {1700000000000LL, 1700000060000LL, 9223372036854775807LL, 250LL, 2, false},
        {1700000060000LL, 1700000060000LL, 500000000000LL, 50LL, 0, false},
        {1700000000000LL, 1700000060000LL, (-9223372036854775807LL - 1LL), 50LL, 0, false},
        {1700000000000LL, 1700000060000LL, 100000000000001LL, 33LL, 3, true}
    };
    for (size_t i = 0; i < sizeof(reqs)/sizeof(reqs[0]); i++) {
        cairn_finance64_TransferOut o = cairn_finance64__settle_with_ttl(reqs[i]);
        printf("T:%d:%lld:%lld\n", o.status, (long long)o.fee_cents, (long long)o.net_cents);
    }
    int64_t edges[][2] = {
        {(-9223372036854775807LL - 1LL), -1LL},
        {9223372036854775807LL, 0LL},
        {9223372036854775807LL, 7LL},
        {-12345678901234567LL, 997LL}
    };
    for (size_t i = 0; i < sizeof(edges)/sizeof(edges[0]); i++) {
        printf("A:%lld\n", (long long)cairn_finance64__arith64_edge(edges[i][0], edges[i][1]));
    }
    return 0;
}
"#,
    )
    .unwrap();
    let out = Command::new(&cc)
        .args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-I"])
        .arg(&out_dir)
        .arg(&c_src)
        .arg(out_dir.join("libcairn.a"))
        .arg("-o")
        .arg(&c_bin)
        .output()
        .unwrap();
    assert_ok(&out, "C99 i64 compile");
    let c_stdout = Command::new(&c_bin).output().unwrap().stdout;

    // 2. Rust (-D warnings)
    let rustc = find_tool("rustc", &["/usr/bin"]);
    let rdir = tmp.path().join("rs");
    fs::create_dir_all(&rdir).unwrap();
    let rlib = rdir.join("libcairn_verified.rlib");
    assert_ok(
        &Command::new(&rustc)
            .args([
                "--edition=2024",
                "--crate-type=lib",
                "--crate-name=cairn_verified",
                "-D",
                "warnings",
            ])
            .arg(out_dir.join("cairn_verified.rs"))
            .arg("-o")
            .arg(&rlib)
            .output()
            .unwrap(),
        "Rust i64 lib compile",
    );
    fs::write(
        rdir.join("main.rs"),
        r#"
use cairn_verified::*;
fn main() {
    let reqs = [
        (1_700_000_000_000_i64, 1_700_000_060_000_i64, i64::MAX, 10_000_i64, 1_i32, true),
        (1_700_000_000_000_i64, 1_700_000_060_000_i64, i64::MAX, 250_i64, 2_i32, false),
        (1_700_000_060_000_i64, 1_700_000_060_000_i64, 500_000_000_000_i64, 50_i64, 0_i32, false),
        (1_700_000_000_000_i64, 1_700_000_060_000_i64, i64::MIN, 50_i64, 0_i32, false),
        (1_700_000_000_000_i64, 1_700_000_060_000_i64, 100_000_000_000_001_i64, 33_i64, 3_i32, true),
    ];
    for (now_ms, expires_at_ms, gross_cents, fee_bps, priority, urgent) in reqs {
        let o = finance64_settle_with_ttl(Finance64TransferReq {
            now_ms, expires_at_ms, gross_cents, fee_bps, priority, urgent,
        });
        println!("T:{}:{}:{}", o.status.as_i32(), o.fee_cents, o.net_cents);
    }
    for (a, b) in [
        (i64::MIN, -1_i64),
        (i64::MAX, 0_i64),
        (i64::MAX, 7_i64),
        (-12_345_678_901_234_567_i64, 997_i64),
    ] {
        println!("A:{}", finance64_arith64_edge(a, b));
    }
}
"#,
    )
    .unwrap();
    assert_ok(
        &Command::new(&rustc)
            .args(["--edition=2024", "-D", "warnings", "--extern"])
            .arg(format!("cairn_verified={}", rlib.display()))
            .arg(rdir.join("main.rs"))
            .arg("-o")
            .arg(rdir.join("drv_rs"))
            .output()
            .unwrap(),
        "Rust i64 driver compile",
    );
    let rs_stdout = Command::new(rdir.join("drv_rs")).output().unwrap().stdout;

    // 3. Go (CGO_ENABLED=0 + go vet)
    let go = find_tool("go", &["/opt/homebrew/bin", "/usr/local/go/bin"]);
    let gdir = tmp.path().join("go");
    fs::create_dir_all(gdir.join("finance64")).unwrap();
    fs::write(gdir.join("go.mod"), "module cairn.i64/check\n\ngo 1.20\n").unwrap();
    fs::copy(
        out_dir.join("cairn_verified.go"),
        gdir.join("finance64/cairn_verified.go"),
    )
    .unwrap();
    fs::write(
        gdir.join("main.go"),
        r#"package main

import (
	"fmt"
	f "cairn.i64/check/finance64"
)

func main() {
	reqs := []f.Finance64TransferReq{
		{NowMs: 1700000000000, ExpiresAtMs: 1700000060000, GrossCents: 9223372036854775807, FeeBps: 10000, Priority: 1, Urgent: true},
		{NowMs: 1700000000000, ExpiresAtMs: 1700000060000, GrossCents: 9223372036854775807, FeeBps: 250, Priority: 2, Urgent: false},
		{NowMs: 1700000060000, ExpiresAtMs: 1700000060000, GrossCents: 500000000000, FeeBps: 50, Priority: 0, Urgent: false},
		{NowMs: 1700000000000, ExpiresAtMs: 1700000060000, GrossCents: -9223372036854775808, FeeBps: 50, Priority: 0, Urgent: false},
		{NowMs: 1700000000000, ExpiresAtMs: 1700000060000, GrossCents: 100000000000001, FeeBps: 33, Priority: 3, Urgent: true},
	}
	for _, r := range reqs {
		o := f.Finance64SettleWithTtl(r)
		fmt.Printf("T:%d:%d:%d\n", o.Status, o.FeeCents, o.NetCents)
	}
	edges := [][2]int64{
		{-9223372036854775808, -1},
		{9223372036854775807, 0},
		{9223372036854775807, 7},
		{-12345678901234567, 997},
	}
	for _, e := range edges {
		fmt.Printf("A:%d\n", f.Finance64Arith64Edge(e[0], e[1]))
	}
}
"#,
    )
    .unwrap();
    assert_ok(
        &Command::new(&go)
            .current_dir(&gdir)
            .env("CGO_ENABLED", "0")
            .args(["vet", "./..."])
            .output()
            .unwrap(),
        "Go i64 vet",
    );
    let go_run = Command::new(&go)
        .current_dir(&gdir)
        .env("CGO_ENABLED", "0")
        .args(["run", "."])
        .output()
        .unwrap();
    assert_ok(&go_run, "Go i64 run");
    let go_stdout = go_run.stdout;

    // 4. TypeScript (bigint via Node)
    let node = find_tool("node", &["/opt/homebrew/bin", "/usr/local/bin"]);
    let tdir = tmp.path().join("ts");
    fs::create_dir_all(&tdir).unwrap();
    fs::copy(
        out_dir.join("cairn_verified.ts"),
        tdir.join("cairn_verified.ts"),
    )
    .unwrap();
    fs::write(
        tdir.join("main.ts"),
        r#"
import { finance64_settle_with_ttl, finance64_arith64_edge } from "./cairn_verified.ts";
const reqs = [
  { now_ms: 1700000000000n, expires_at_ms: 1700000060000n, gross_cents: 9223372036854775807n, fee_bps: 10000n, priority: 1, urgent: true },
  { now_ms: 1700000000000n, expires_at_ms: 1700000060000n, gross_cents: 9223372036854775807n, fee_bps: 250n, priority: 2, urgent: false },
  { now_ms: 1700000060000n, expires_at_ms: 1700000060000n, gross_cents: 500000000000n, fee_bps: 50n, priority: 0, urgent: false },
  { now_ms: 1700000000000n, expires_at_ms: 1700000060000n, gross_cents: -9223372036854775808n, fee_bps: 50n, priority: 0, urgent: false },
  { now_ms: 1700000000000n, expires_at_ms: 1700000060000n, gross_cents: 100000000000001n, fee_bps: 33n, priority: 3, urgent: true },
];
for (const r of reqs) {
  const o = finance64_settle_with_ttl(r);
  console.log(`T:${o.status}:${o.fee_cents}:${o.net_cents}`);
}
for (const [a, b] of [
  [-9223372036854775808n, -1n],
  [9223372036854775807n, 0n],
  [9223372036854775807n, 7n],
  [-12345678901234567n, 997n],
]) {
  console.log(`A:${finance64_arith64_edge(a, b)}`);
}
"#,
    )
    .unwrap();
    let ts_run = Command::new(&node)
        .arg(tdir.join("main.ts"))
        .output()
        .unwrap();
    assert_ok(&ts_run, "TS i64 run");
    let ts_stdout = ts_run.stdout;

    // 5. Python 3
    let py = find_tool("python3", &["/usr/bin", "/opt/homebrew/bin"]);
    let pdir = tmp.path().join("py");
    fs::create_dir_all(&pdir).unwrap();
    fs::copy(
        out_dir.join("cairn_verified.py"),
        pdir.join("cairn_verified.py"),
    )
    .unwrap();
    fs::write(
        pdir.join("main.py"),
        r#"
from cairn_verified import (
    Finance64TransferReq,
    finance64_arith64_edge,
    finance64_settle_with_ttl,
)
for r in [
    Finance64TransferReq(1700000000000, 1700000060000, 9223372036854775807, 10000, 1, True),
    Finance64TransferReq(1700000000000, 1700000060000, 9223372036854775807, 250, 2, False),
    Finance64TransferReq(1700000060000, 1700000060000, 500000000000, 50, 0, False),
    Finance64TransferReq(1700000000000, 1700000060000, -9223372036854775808, 50, 0, False),
    Finance64TransferReq(1700000000000, 1700000060000, 100000000000001, 33, 3, True),
]:
    o = finance64_settle_with_ttl(r)
    print(f"T:{int(o.status)}:{o.fee_cents}:{o.net_cents}")
for a, b in [
    (-9223372036854775808, -1),
    (9223372036854775807, 0),
    (9223372036854775807, 7),
    (-12345678901234567, 997),
]:
    print(f"A:{finance64_arith64_edge(a, b)}")
"#,
    )
    .unwrap();
    let py_run = Command::new(&py)
        .current_dir(&pdir)
        .arg(pdir.join("main.py"))
        .output()
        .unwrap();
    assert_ok(&py_run, "Python i64 run");
    let py_stdout = py_run.stdout;

    for (name, cand) in [
        ("Rust", &rs_stdout),
        ("Go", &go_stdout),
        ("TypeScript", &ts_stdout),
        ("Python", &py_stdout),
    ] {
        assert_eq!(
            String::from_utf8_lossy(cand),
            String::from_utf8_lossy(&c_stdout),
            "{name} diverged from C99/LLVM i64 reference"
        );
    }
}

#[test]
fn hex_literals_and_unsigned_i64_builtins_smt_protocol_and_polyglot() {
    let src = r#"unit unsigned64 v1

type UState = { seq: i64, cap: i64 }

op u_cmp_mask(a: i64, b: i64) -> i32
  budget auto
  rule when a == b => out == 10
  rule when i64_ult(a, b) => out == 3
  rule when i64_ugt(a, b) => out == 12
{
  let lt = i64_ult(a, b);
  let le = i64_ule(a, b);
  let gt = i64_ugt(a, b);
  let ge = i64_uge(a, b);
  let mut mask: i32 = 0x0;
  if lt { mask = mask + 0x1; }
  if le { mask = mask + 0x2; }
  if gt { mask = mask + 0x4; }
  if ge { mask = mask + 0x8; }
  return mask;
}

op u_add_sat_op(a: i64, b: i64) -> i64
  budget auto
  rule when a == 0x0i64 => out == b
  rule when b == 0x0i64 => out == a
  rule when a == 0xffff_ffff_ffff_ffffi64 => out == 0xffff_ffff_ffff_ffffi64
  rule when a == 0x8000_0000_0000_0000i64 && b == 0x8000_0000_0000_0000i64 => out == 0xffff_ffff_ffff_ffffi64
  rule when a == 0x7fff_ffff_ffff_ffffi64 && b == 0x1i64 => out == 0x8000_0000_0000_0000i64
  rule when true => i64_uge(out, a) && i64_uge(out, b)
{
  return i64_uadd_sat(a, b);
}

op u_sub_sat_op(a: i64, b: i64) -> i64
  budget auto
  rule when i64_ult(a, b) => out == 0x0i64
  rule when a == b => out == 0x0i64
  rule when a == 0x8000_0000_0000_0000i64 && b == 0x1i64 => out == 0x7fff_ffff_ffff_ffffi64
  rule when a == 0xffff_ffff_ffff_ffffi64 && b == 0x0i64 => out == 0xffff_ffff_ffff_ffffi64
  rule when true => i64_ule(out, a)
{
  return i64_usub_sat(a, b);
}

op init_state() -> UState
  budget auto
{
  return UState { seq: 0x7fff_ffff_ffff_fffei64, cap: 0xffff_ffff_ffff_ffffi64 };
}

op step_bump(s: UState, delta: i64) -> UState
  budget auto
{
  if i64_ule(delta, 0x10i64) {
    let next = i64_uadd_sat(s.seq, delta);
    if i64_ule(next, s.cap) {
      return UState { seq: next, cap: s.cap };
    }
  }
  return s;
}

op step_rewind(s: UState, delta: i64) -> UState
  budget auto
{
  if i64_ule(delta, 0x2i64) {
    let next = i64_usub_sat(s.seq, delta);
    if i64_uge(next, 0x7fff_ffff_ffff_fffei64) {
      return UState { seq: next, cap: s.cap };
    }
  }
  return s;
}

protocol UnsignedCounter {
  state: UState
  init: init_state
  bound: 3
  step: step_bump
  step: step_rewind
  invariant bounded_high: i64_uge(state.seq, 0x7fff_ffff_ffff_fffei64) && i64_ule(state.seq, state.cap) && state.cap == 0xffff_ffff_ffff_ffffi64
}
"#;
    let tmp = TempDir::new("unsigned64_w7");
    let src_path = tmp.path().join("unsigned64.ca");
    fs::write(&src_path, src).unwrap();
    let out_dir = tmp.path().join("out");
    let unit = parse_unit(src).expect("parse unsigned64");
    let prog = check_program(vec![unit]).expect("check unsigned64");
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("unsigned64".into()),
        ts: true,
        py: true,
        verify_emitted: true,
    };
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            source_digests: vec![("unsigned64.ca".into(), sha256_hex(src.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &targets,
    )
    .expect("unsigned64 SMT + --emit-all --verify-emitted must pass");
    assert_eq!(report.protocols.len(), 1);
    assert!(
        report.protocols[0].inductive,
        "UnsignedCounter protocol must be inductively proved"
    );
    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            tmp.path(),
            ExternPolicy::RequireReal,
        )
        .expect("proof verify"),
        ProofStatus::Valid { .. }
    ));
}

#[test]
fn unsigned_i64_exhaustive_sign_corners_and_cmp_qflia_proofs() {
    let corners: [u64; 7] = [
        0,
        1,
        0x7fff_ffff_ffff_ffff, // i64::MAX
        0x8000_0000_0000_0000, // i64::MIN bit pattern
        u64::MAX - 2,
        u64::MAX - 1,
        u64::MAX,
    ];
    let lit = |v: u64| format!("0x{v:016x}i64");
    let mut src = String::from(
        r#"unit u_corners v1

op id_i64(x: i64) -> i64
  budget auto
{
  return x;
}

op cmp_rel(a: i64, b: i64) -> i32
  budget auto
  rule when i64_ult(a, b) => out == 0X1
  rule when i64_ugt(a, b) => out == 0xFF_FF
  rule when a == b => out == 0x2
  rule when i64_ult(a, 0x1i64) => a == 0x0i64 && out >= 0
  rule when i64_ult(0xffff_ffff_ffff_fffdi64, b) => i64_uge(b, 0xffff_ffff_ffff_fffdi64) && out >= 0
  rule when i64_ult(a, 0x8000_0000_0000_0000i64) => a >= 0x0i64 && out >= 0
{
  if i64_ult(id_i64(a), id_i64(b)) { return 0X1; }
  if i64_ugt(a, b) { return 0xFF_FF; }
  return 0x2;
}
"#,
    );
    for (op_name, body_builtin) in [
        ("corner_uadd", "i64_uadd_sat"),
        ("corner_usub", "i64_usub_sat"),
    ] {
        src.push_str(&format!(
            "\nop {op_name}(a: i64, b: i64) -> i64\n  budget auto\n"
        ));
        for &x in &corners {
            for &y in &corners {
                let expected = if body_builtin == "i64_uadd_sat" {
                    let (s, over) = x.overflowing_add(y);
                    if over { u64::MAX } else { s }
                } else {
                    let (d, under) = x.overflowing_sub(y);
                    if under { 0 } else { d }
                };
                src.push_str(&format!(
                    "  rule when a == {} && b == {} => out == {}\n",
                    lit(x),
                    lit(y),
                    lit(expected)
                ));
            }
        }
        src.push_str(&format!(
            "{{\n  return {body_builtin}(id_i64(a), id_i64(b));\n}}\n"
        ));
    }
    src.push_str(
        r#"
op init_corner() -> i64
  budget auto
{
  return 0xffff_ffff_ffff_fffdi64;
}

op bump_corner(s: i64, step: i64) -> i64
  budget auto
{
  return i64_uadd_sat(s, i64_usub_sat(step, 0x0i64));
}

protocol CornerCeiling {
  state: i64
  init: init_corner
  bound: 3
  step: bump_corner
  invariant above_ceiling: i64_uge(state, 0xffff_ffff_ffff_fffdi64) && i64_ule(0x0i64, state)
}
"#,
    );

    let unit = parse_unit(&src).expect("parse corner unit");
    let prog = check_program(vec![unit]).expect("check corner unit");
    let tmp = TempDir::new("unsigned_corners");
    fs::write(tmp.path().join("u_corners.ca"), &src).expect("write source artifact");
    let out_dir = tmp.path().join("out");
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("ucorners".into()),
        ts: true,
        py: true,
        verify_emitted: true,
    };
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            source_digests: vec![("u_corners.ca".into(), sha256_hex(src.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &targets,
    )
    .expect("49-pair corner SMT proofs + emit-all verify-emitted must pass");
    assert!(report.protocols.iter().all(|p| p.inductive));
    let proof_res = verify_proof_with_policy(
        &report.proof_path,
        &out_dir,
        tmp.path(),
        ExternPolicy::RequireReal,
    )
    .expect("proof verify");
    assert!(
        matches!(proof_res, ProofStatus::Valid { .. }),
        "unexpected proof status: {proof_res:?}"
    );
}
