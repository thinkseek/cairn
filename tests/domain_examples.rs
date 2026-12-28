//! Cross-domain flagship example verification:
//! 1. `examples/fintech-ledger/ledger.ca` — FinTech fee conservation, margin risk & order lifecycle
//! 2. `examples/safety-bms/bms.ca` — Embedded EV BMS & robotics E-Stop safety interlock
//!
//! Each example is compiled once via `verify_and_build_with_targets` (`--emit-all`),
//! independently verified via `cairn.proof.json`, and executed across all 5 backends
//! (C99/LLVM `libcairn.a`, Rust `-D warnings`, Go `CGO_ENABLED=0` + `go vet`,
//! TypeScript via Node, and Python 3) with byte-for-byte parity assertions.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, verify_proof_with_policy};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, BuildReport, EmitTargets, ExternPolicy, verify_and_build_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_domain_examples_{label}_{}_{id}",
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

fn build_example(rel_dir: &str, filename: &str, go_pkg: &str) -> (TempDir, PathBuf, BuildReport) {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src_dir = repo_root.join(rel_dir);
    let src_path = src_dir.join(filename);
    let src = fs::read_to_string(&src_path).expect("read example .ca");
    let unit = parse_unit(&src).expect("parse example .ca");
    let prog = check_program(vec![unit]).expect("check example .ca");

    let tmp = TempDir::new(go_pkg);
    let out_dir = tmp.path().join("out");
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some(go_pkg.into()),
        ts: true,
        py: true,
        ..EmitTargets::default()
    };
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            source_digests: vec![(filename.into(), sha256_hex(src.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &targets,
    )
    .expect("verify and build example");

    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            &src_dir,
            ExternPolicy::RequireReal,
        )
        .expect("proof verify"),
        ProofStatus::Valid { .. }
    ));

    (tmp, out_dir, report)
}

fn run_c_driver(tmp: &Path, out_dir: &Path, code: &str) -> Vec<u8> {
    let cc = find_tool("cc", &["/usr/bin"]);
    let c_src = tmp.join("driver.c");
    let bin = tmp.join("driver_c");
    fs::write(&c_src, code).unwrap();
    let compile = Command::new(&cc)
        .arg("-std=c99")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-I")
        .arg(out_dir)
        .arg(&c_src)
        .arg(out_dir.join("libcairn.a"))
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("compile C driver");
    assert_ok(&compile, "C driver compile");
    let run = Command::new(&bin).output().expect("run C driver");
    assert_ok(&run, "C driver run");
    run.stdout
}

fn run_rust_driver(tmp: &Path, out_dir: &Path, main_rs: &str) -> Vec<u8> {
    let rustc = find_tool("rustc", &["/usr/bin"]);
    let dir = tmp.join("rust_drv");
    fs::create_dir_all(&dir).unwrap();
    let lib_src = dir.join("cairn_verified.rs");
    let lib_rlib = dir.join("libcairn_verified.rlib");
    fs::copy(out_dir.join("cairn_verified.rs"), &lib_src).unwrap();
    let compile_lib = Command::new(&rustc)
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=cairn_verified",
            "-D",
            "warnings",
        ])
        .arg(&lib_src)
        .arg("-o")
        .arg(&lib_rlib)
        .output()
        .expect("compile Rust cairn_verified lib");
    assert_ok(&compile_lib, "Rust cairn_verified lib compile");

    let main_path = dir.join("main.rs");
    let bin = dir.join("driver_rs");
    fs::write(&main_path, main_rs).unwrap();
    let compile = Command::new(&rustc)
        .args(["--edition=2024", "-D", "warnings"])
        .arg("--extern")
        .arg(format!("cairn_verified={}", lib_rlib.display()))
        .arg(&main_path)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("compile Rust driver");
    assert_ok(&compile, "Rust driver compile");
    let run = Command::new(&bin).output().expect("run Rust driver");
    assert_ok(&run, "Rust driver run");
    run.stdout
}

fn run_go_driver(tmp: &Path, out_dir: &Path, pkg: &str, main_go: &str) -> Vec<u8> {
    let go = find_tool("go", &["/opt/homebrew/bin", "/usr/local/go/bin"]);
    let mod_dir = tmp.join("go_drv");
    let pkg_dir = mod_dir.join(pkg);
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(
        mod_dir.join("go.mod"),
        "module cairn.example/check\n\ngo 1.20\n",
    )
    .unwrap();
    fs::copy(
        out_dir.join("cairn_verified.go"),
        pkg_dir.join("cairn_verified.go"),
    )
    .unwrap();
    fs::write(mod_dir.join("main.go"), main_go).unwrap();

    let vet = Command::new(&go)
        .current_dir(&mod_dir)
        .env("CGO_ENABLED", "0")
        .args(["vet", "./..."])
        .output()
        .expect("go vet");
    assert_ok(&vet, "Go vet");

    let run = Command::new(&go)
        .current_dir(&mod_dir)
        .env("CGO_ENABLED", "0")
        .args(["run", "."])
        .output()
        .expect("go run");
    assert_ok(&run, "Go run");
    run.stdout
}

fn run_ts_driver(tmp: &Path, out_dir: &Path, main_ts: &str) -> Vec<u8> {
    let node = find_tool("node", &["/opt/homebrew/bin", "/usr/local/bin"]);
    let dir = tmp.join("ts_drv");
    fs::create_dir_all(&dir).unwrap();
    fs::copy(
        out_dir.join("cairn_verified.ts"),
        dir.join("cairn_verified.ts"),
    )
    .unwrap();
    let main_path = dir.join("main.ts");
    fs::write(&main_path, main_ts).unwrap();
    let run = Command::new(&node)
        .arg(&main_path)
        .output()
        .expect("node run");
    assert_ok(&run, "TypeScript/Node run");
    run.stdout
}

fn run_py_driver(tmp: &Path, out_dir: &Path, main_py: &str) -> Vec<u8> {
    let py = find_tool("python3", &["/usr/bin", "/opt/homebrew/bin"]);
    let dir = tmp.join("py_drv");
    fs::create_dir_all(&dir).unwrap();
    fs::copy(
        out_dir.join("cairn_verified.py"),
        dir.join("cairn_verified.py"),
    )
    .unwrap();
    let main_path = dir.join("main.py");
    fs::write(&main_path, main_py).unwrap();
    let run = Command::new(&py)
        .current_dir(&dir)
        .arg(&main_path)
        .output()
        .expect("python3 run");
    assert_ok(&run, "Python 3 run");
    run.stdout
}

fn assert_five_backend_parity(
    c_out: &[u8],
    rs_out: &[u8],
    go_out: &[u8],
    ts_out: &[u8],
    py_out: &[u8],
) {
    for (name, cand) in [
        ("Rust", rs_out),
        ("Go", go_out),
        ("TypeScript", ts_out),
        ("Python", py_out),
    ] {
        assert_eq!(
            String::from_utf8_lossy(cand),
            String::from_utf8_lossy(c_out),
            "{name} diverged from C99/LLVM reference output"
        );
    }
}

#[test]
fn fintech_ledger_five_backend_adversarial_parity() {
    let (tmp, out_dir, report) =
        build_example("examples/fintech-ledger", "ledger.ca", "fintechledger");
    assert!(report.verified_cases > 0);

    // Adversarial vectors include i32::MAX ($21.47M), 214_749 (naive mul overflow threshold),
    // i32::MIN, 0 bps, 10_000 bps, ceiling margin rounding, circuit breaker, and terminal order states.
    let c_out = run_c_driver(
        tmp.path(),
        &out_dir,
        r#"
#include <stdio.h>
#include <stdint.h>
#include "cairn.h"

int main(void) {
    cairn_fintech_ledger_SettlementInput splits[] = {
        {2147483647, 10000},
        {2147483647, 250},
        {214749, 10000},
        {10001, 33},
        {1, 1},
        {0, 100},
        {-2147483648, 50},
        {50000, 10001}
    };
    for (size_t i = 0; i < sizeof(splits)/sizeof(splits[0]); i++) {
        cairn_fintech_ledger_SettlementOut r = cairn_fintech_ledger__settle_split(splits[i]);
        printf("S:%d:%d:%d\n", r.code, r.fee_cents, r.net_cents);
    }
    cairn_fintech_ledger_MarginInput margins[] = {
        {2147483647, 2147483647, 10000, 2147483647, false},
        {500000, 2147483647, 250, 2147483647, false},
        {100, 10001, 100, 100000, false},
        {101, 10001, 100, 100000, false},
        {999999, 10000, 100, 100000, true},
        {1000, 50000, 100, 10000, false}
    };
    for (size_t i = 0; i < sizeof(margins)/sizeof(margins[0]); i++) {
        cairn_fintech_ledger_MarginDecision d = cairn_fintech_ledger__evaluate_margin(margins[i]);
        printf("M:%d:%d:%d\n", d.code, d.required_margin_cents, d.headroom_cents);
    }
    cairn_fintech_ledger_OrderStepInput steps[] = {
        {0, 1, 100, 40},
        {1, 0, 60, 60},
        {2, 2, 0, 0},
        {0, 3, 500, 0},
        {4, 3, 0, 0},
        {0, 1, 100, 100}
    };
    for (size_t i = 0; i < sizeof(steps)/sizeof(steps[0]); i++) {
        cairn_fintech_ledger_OrderStepOut o = cairn_fintech_ledger__step_order(steps[i]);
        printf("O:%d:%d:%d\n", o.code, o.next_state, o.remaining_qty);
    }
    return 0;
}
"#,
    );

    let rs_out = run_rust_driver(
        tmp.path(),
        &out_dir,
        r#"
use cairn_verified::*;

fn main() {
    let splits = [
        (2_147_483_647, 10_000),
        (2_147_483_647, 250),
        (214_749, 10_000),
        (10_001, 33),
        (1, 1),
        (0, 100),
        (-2_147_483_648, 50),
        (50_000, 10_001),
    ];
    for (gross_cents, fee_bps) in splits {
        let r = fintech_ledger_settle_split(FintechLedgerSettlementInput { gross_cents, fee_bps });
        println!("S:{}:{}:{}", r.code.as_i32(), r.fee_cents, r.net_cents);
    }
    let margins = [
        (2_147_483_647, 2_147_483_647, 10_000, 2_147_483_647, false),
        (500_000, 2_147_483_647, 250, 2_147_483_647, false),
        (100, 10_001, 100, 100_000, false),
        (101, 10_001, 100, 100_000, false),
        (999_999, 10_000, 100, 100_000, true),
        (1_000, 50_000, 100, 10_000, false),
    ];
    for (equity_cents, notional_cents, maint_bps, max_notional_cents, circuit_breaker) in margins {
        let d = fintech_ledger_evaluate_margin(FintechLedgerMarginInput {
            equity_cents, notional_cents, maint_bps, max_notional_cents, circuit_breaker,
        });
        println!("M:{}:{}:{}", d.code.as_i32(), d.required_margin_cents, d.headroom_cents);
    }
    let steps = [
        (FintechLedgerOrderState::Open, FintechLedgerOrderAction::Partial, 100, 40),
        (FintechLedgerOrderState::PartialFill, FintechLedgerOrderAction::Fill, 60, 60),
        (FintechLedgerOrderState::Filled, FintechLedgerOrderAction::Cancel, 0, 0),
        (FintechLedgerOrderState::Open, FintechLedgerOrderAction::ForceLiquidate, 500, 0),
        (FintechLedgerOrderState::Liquidated, FintechLedgerOrderAction::ForceLiquidate, 0, 0),
        (FintechLedgerOrderState::Open, FintechLedgerOrderAction::Partial, 100, 100),
    ];
    for (state, action, remaining_qty, fill_qty) in steps {
        let o = fintech_ledger_step_order(FintechLedgerOrderStepInput {
            state, action, remaining_qty, fill_qty,
        });
        println!("O:{}:{}:{}", o.code.as_i32(), o.next_state.as_i32(), o.remaining_qty);
    }
}
"#,
    );

    let go_out = run_go_driver(
        tmp.path(),
        &out_dir,
        "fintechledger",
        r#"package main

import (
	"fmt"
	fl "cairn.example/check/fintechledger"
)

func main() {
	splits := []fl.FintechLedgerSettlementInput{
		{GrossCents: 2147483647, FeeBps: 10000},
		{GrossCents: 2147483647, FeeBps: 250},
		{GrossCents: 214749, FeeBps: 10000},
		{GrossCents: 10001, FeeBps: 33},
		{GrossCents: 1, FeeBps: 1},
		{GrossCents: 0, FeeBps: 100},
		{GrossCents: -2147483648, FeeBps: 50},
		{GrossCents: 50000, FeeBps: 10001},
	}
	for _, s := range splits {
		r := fl.FintechLedgerSettleSplit(s)
		fmt.Printf("S:%d:%d:%d\n", r.Code, r.FeeCents, r.NetCents)
	}
	margins := []fl.FintechLedgerMarginInput{
		{EquityCents: 2147483647, NotionalCents: 2147483647, MaintBps: 10000, MaxNotionalCents: 2147483647, CircuitBreaker: false},
		{EquityCents: 500000, NotionalCents: 2147483647, MaintBps: 250, MaxNotionalCents: 2147483647, CircuitBreaker: false},
		{EquityCents: 100, NotionalCents: 10001, MaintBps: 100, MaxNotionalCents: 100000, CircuitBreaker: false},
		{EquityCents: 101, NotionalCents: 10001, MaintBps: 100, MaxNotionalCents: 100000, CircuitBreaker: false},
		{EquityCents: 999999, NotionalCents: 10000, MaintBps: 100, MaxNotionalCents: 100000, CircuitBreaker: true},
		{EquityCents: 1000, NotionalCents: 50000, MaintBps: 100, MaxNotionalCents: 10000, CircuitBreaker: false},
	}
	for _, m := range margins {
		d := fl.FintechLedgerEvaluateMargin(m)
		fmt.Printf("M:%d:%d:%d\n", d.Code, d.RequiredMarginCents, d.HeadroomCents)
	}
	steps := []fl.FintechLedgerOrderStepInput{
		{State: 0, Action: 1, RemainingQty: 100, FillQty: 40},
		{State: 1, Action: 0, RemainingQty: 60, FillQty: 60},
		{State: 2, Action: 2, RemainingQty: 0, FillQty: 0},
		{State: 0, Action: 3, RemainingQty: 500, FillQty: 0},
		{State: 4, Action: 3, RemainingQty: 0, FillQty: 0},
		{State: 0, Action: 1, RemainingQty: 100, FillQty: 100},
	}
	for _, st := range steps {
		o := fl.FintechLedgerStepOrder(st)
		fmt.Printf("O:%d:%d:%d\n", o.Code, o.NextState, o.RemainingQty)
	}
}
"#,
    );

    let ts_out = run_ts_driver(
        tmp.path(),
        &out_dir,
        r#"
import {
  fintech_ledger_settle_split,
  fintech_ledger_evaluate_margin,
  fintech_ledger_step_order,
} from "./cairn_verified.ts";

const splits = [
  { gross_cents: 2147483647, fee_bps: 10000 },
  { gross_cents: 2147483647, fee_bps: 250 },
  { gross_cents: 214749, fee_bps: 10000 },
  { gross_cents: 10001, fee_bps: 33 },
  { gross_cents: 1, fee_bps: 1 },
  { gross_cents: 0, fee_bps: 100 },
  { gross_cents: -2147483648, fee_bps: 50 },
  { gross_cents: 50000, fee_bps: 10001 },
];
for (const s of splits) {
  const r = fintech_ledger_settle_split(s);
  console.log(`S:${r.code}:${r.fee_cents}:${r.net_cents}`);
}
const margins = [
  { equity_cents: 2147483647, notional_cents: 2147483647, maint_bps: 10000, max_notional_cents: 2147483647, circuit_breaker: false },
  { equity_cents: 500000, notional_cents: 2147483647, maint_bps: 250, max_notional_cents: 2147483647, circuit_breaker: false },
  { equity_cents: 100, notional_cents: 10001, maint_bps: 100, max_notional_cents: 100000, circuit_breaker: false },
  { equity_cents: 101, notional_cents: 10001, maint_bps: 100, max_notional_cents: 100000, circuit_breaker: false },
  { equity_cents: 999999, notional_cents: 10000, maint_bps: 100, max_notional_cents: 100000, circuit_breaker: true },
  { equity_cents: 1000, notional_cents: 50000, maint_bps: 100, max_notional_cents: 10000, circuit_breaker: false },
];
for (const m of margins) {
  const d = fintech_ledger_evaluate_margin(m);
  console.log(`M:${d.code}:${d.required_margin_cents}:${d.headroom_cents}`);
}
const steps = [
  { state: 0, action: 1, remaining_qty: 100, fill_qty: 40 },
  { state: 1, action: 0, remaining_qty: 60, fill_qty: 60 },
  { state: 2, action: 2, remaining_qty: 0, fill_qty: 0 },
  { state: 0, action: 3, remaining_qty: 500, fill_qty: 0 },
  { state: 4, action: 3, remaining_qty: 0, fill_qty: 0 },
  { state: 0, action: 1, remaining_qty: 100, fill_qty: 100 },
] as const;
for (const st of steps) {
  const o = fintech_ledger_step_order(st);
  console.log(`O:${o.code}:${o.next_state}:${o.remaining_qty}`);
}
"#,
    );

    let py_out = run_py_driver(
        tmp.path(),
        &out_dir,
        r#"
from cairn_verified import (
    FintechLedgerMarginInput,
    FintechLedgerOrderAction,
    FintechLedgerOrderState,
    FintechLedgerOrderStepInput,
    FintechLedgerSettlementInput,
    fintech_ledger_evaluate_margin,
    fintech_ledger_settle_split,
    fintech_ledger_step_order,
)

for gross, bps in [
    (2147483647, 10000),
    (2147483647, 250),
    (214749, 10000),
    (10001, 33),
    (1, 1),
    (0, 100),
    (-2147483648, 50),
    (50000, 10001),
]:
    r = fintech_ledger_settle_split(FintechLedgerSettlementInput(gross, bps))
    print(f"S:{int(r.code)}:{r.fee_cents}:{r.net_cents}")

for eq, nt, bps, mx, cb in [
    (2147483647, 2147483647, 10000, 2147483647, False),
    (500000, 2147483647, 250, 2147483647, False),
    (100, 10001, 100, 100000, False),
    (101, 10001, 100, 100000, False),
    (999999, 10000, 100, 100000, True),
    (1000, 50000, 100, 10000, False),
]:
    d = fintech_ledger_evaluate_margin(FintechLedgerMarginInput(eq, nt, bps, mx, cb))
    print(f"M:{int(d.code)}:{d.required_margin_cents}:{d.headroom_cents}")

for st, act, rem, fill in [
    (0, 1, 100, 40),
    (1, 0, 60, 60),
    (2, 2, 0, 0),
    (0, 3, 500, 0),
    (4, 3, 0, 0),
    (0, 1, 100, 100),
]:
    o = fintech_ledger_step_order(
        FintechLedgerOrderStepInput(FintechLedgerOrderState(st), FintechLedgerOrderAction(act), rem, fill)
    )
    print(f"O:{int(o.code)}:{int(o.next_state)}:{o.remaining_qty}")
"#,
    );

    assert_five_backend_parity(&c_out, &rs_out, &go_out, &ts_out, &py_out);
}

#[test]
fn safety_bms_five_backend_adversarial_parity() {
    let (tmp, out_dir, report) = build_example("examples/safety-bms", "bms.ca", "safetybms");
    assert!(report.verified_cases > 0);

    let c_out = run_c_driver(
        tmp.path(),
        &out_dir,
        r#"
#include <stdio.h>
#include <stdint.h>
#include "cairn.h"

int main(void) {
    cairn_safety_bms_SensorFrame frames[] = {
        {1, 2, true, false, 3700, 250, 10000, 50000},
        {4, 2, false, false, 3700, 250, 0, 50000},
        {4, 0, false, true, 3700, 250, 0, 50000},
        {1, 1, false, false, 3700, -1, 0, 50000},
        {1, 2, false, false, 3700, -1, 0, 50000},
        {1, 1, false, false, 4201, 250, 0, 50000},
        {1, 2, false, false, 2499, 250, 0, 50000},
        {1, 1, false, false, 3800, 500, 0, 40000},
        {1, 2, false, false, 3800, 250, 0, 120000}
    };
    for (size_t i = 0; i < sizeof(frames)/sizeof(frames[0]); i++) {
        cairn_safety_bms_InterlockDecision d = cairn_safety_bms__evaluate_interlock(frames[i]);
        printf("I:%d:%d:%d:%d\n", d.mode, d.contactor, d.fault, d.allow_current_ma);
    }
    int32_t derates[][3] = {
        {250, 80, 100000},
        {500, 80, 100000},
        {560, 80, 100000},
        {250, 4, 100000},
        {-201, 50, 100000},
        {250, 50, -100},
        {250, 50, 2147483647}
    };
    for (size_t i = 0; i < sizeof(derates)/sizeof(derates[0]); i++) {
        int32_t v = cairn_safety_bms__derate_current(derates[i][0], derates[i][1], derates[i][2]);
        printf("D:%d\n", v);
    }
    return 0;
}
"#,
    );

    let rs_out = run_rust_driver(
        tmp.path(),
        &out_dir,
        r#"
use cairn_verified::*;

fn main() {
    let frames = [
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Discharge, true, false, 3700, 250, 10000, 50000),
        (SafetyBmsBmsMode::FaultLockout, SafetyBmsDriveCommand::Discharge, false, false, 3700, 250, 0, 50000),
        (SafetyBmsBmsMode::FaultLockout, SafetyBmsDriveCommand::Stop, false, true, 3700, 250, 0, 50000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Charge, false, false, 3700, -1, 0, 50000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Discharge, false, false, 3700, -1, 0, 50000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Charge, false, false, 4201, 250, 0, 50000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Discharge, false, false, 2499, 250, 0, 50000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Charge, false, false, 3800, 500, 0, 40000),
        (SafetyBmsBmsMode::Standby, SafetyBmsDriveCommand::Discharge, false, false, 3800, 250, 0, 120000),
    ];
    for (prev_mode, cmd, estop, reset_authorized, cell_mv, temp_dc, pack_current_ma, max_current_ma) in frames {
        let d = safety_bms_evaluate_interlock(SafetyBmsSensorFrame {
            prev_mode, cmd, estop, reset_authorized, cell_mv, temp_dc, pack_current_ma, max_current_ma,
        });
        println!("I:{}:{}:{}:{}", d.mode.as_i32(), d.contactor.as_i32(), d.fault.as_i32(), d.allow_current_ma);
    }
    let derates = [
        (250, 80, 100_000),
        (500, 80, 100_000),
        (560, 80, 100_000),
        (250, 4, 100_000),
        (-201, 50, 100_000),
        (250, 50, -100),
        (250, 50, 2_147_483_647),
    ];
    for (t, s, m) in derates {
        println!("D:{}", safety_bms_derate_current(t, s, m));
    }
}
"#,
    );

    let go_out = run_go_driver(
        tmp.path(),
        &out_dir,
        "safetybms",
        r#"package main

import (
	"fmt"
	sb "cairn.example/check/safetybms"
)

func main() {
	frames := []sb.SafetyBmsSensorFrame{
		{PrevMode: 1, Cmd: 2, Estop: true, ResetAuthorized: false, CellMv: 3700, TempDc: 250, PackCurrentMa: 10000, MaxCurrentMa: 50000},
		{PrevMode: 4, Cmd: 2, Estop: false, ResetAuthorized: false, CellMv: 3700, TempDc: 250, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 4, Cmd: 0, Estop: false, ResetAuthorized: true, CellMv: 3700, TempDc: 250, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 1, Cmd: 1, Estop: false, ResetAuthorized: false, CellMv: 3700, TempDc: -1, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 1, Cmd: 2, Estop: false, ResetAuthorized: false, CellMv: 3700, TempDc: -1, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 1, Cmd: 1, Estop: false, ResetAuthorized: false, CellMv: 4201, TempDc: 250, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 1, Cmd: 2, Estop: false, ResetAuthorized: false, CellMv: 2499, TempDc: 250, PackCurrentMa: 0, MaxCurrentMa: 50000},
		{PrevMode: 1, Cmd: 1, Estop: false, ResetAuthorized: false, CellMv: 3800, TempDc: 500, PackCurrentMa: 0, MaxCurrentMa: 40000},
		{PrevMode: 1, Cmd: 2, Estop: false, ResetAuthorized: false, CellMv: 3800, TempDc: 250, PackCurrentMa: 0, MaxCurrentMa: 120000},
	}
	for _, f := range frames {
		d := sb.SafetyBmsEvaluateInterlock(f)
		fmt.Printf("I:%d:%d:%d:%d\n", d.Mode, d.Contactor, d.Fault, d.AllowCurrentMa)
	}
	derates := [][3]int32{
		{250, 80, 100000},
		{500, 80, 100000},
		{560, 80, 100000},
		{250, 4, 100000},
		{-201, 50, 100000},
		{250, 50, -100},
		{250, 50, 2147483647},
	}
	for _, x := range derates {
		fmt.Printf("D:%d\n", sb.SafetyBmsDerateCurrent(x[0], x[1], x[2]))
	}
}
"#,
    );

    let ts_out = run_ts_driver(
        tmp.path(),
        &out_dir,
        r#"
import {
  safety_bms_derate_current,
  safety_bms_evaluate_interlock,
} from "./cairn_verified.ts";

const frames = [
  { prev_mode: 1, cmd: 2, estop: true, reset_authorized: false, cell_mv: 3700, temp_dc: 250, pack_current_ma: 10000, max_current_ma: 50000 },
  { prev_mode: 4, cmd: 2, estop: false, reset_authorized: false, cell_mv: 3700, temp_dc: 250, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 4, cmd: 0, estop: false, reset_authorized: true, cell_mv: 3700, temp_dc: 250, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 1, cmd: 1, estop: false, reset_authorized: false, cell_mv: 3700, temp_dc: -1, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 1, cmd: 2, estop: false, reset_authorized: false, cell_mv: 3700, temp_dc: -1, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 1, cmd: 1, estop: false, reset_authorized: false, cell_mv: 4201, temp_dc: 250, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 1, cmd: 2, estop: false, reset_authorized: false, cell_mv: 2499, temp_dc: 250, pack_current_ma: 0, max_current_ma: 50000 },
  { prev_mode: 1, cmd: 1, estop: false, reset_authorized: false, cell_mv: 3800, temp_dc: 500, pack_current_ma: 0, max_current_ma: 40000 },
  { prev_mode: 1, cmd: 2, estop: false, reset_authorized: false, cell_mv: 3800, temp_dc: 250, pack_current_ma: 0, max_current_ma: 120000 },
] as const;
for (const f of frames) {
  const d = safety_bms_evaluate_interlock(f);
  console.log(`I:${d.mode}:${d.contactor}:${d.fault}:${d.allow_current_ma}`);
}
for (const [t, s, m] of [
  [250, 80, 100000],
  [500, 80, 100000],
  [560, 80, 100000],
  [250, 4, 100000],
  [-201, 50, 100000],
  [250, 50, -100],
  [250, 50, 2147483647],
]) {
  console.log(`D:${safety_bms_derate_current(t, s, m)}`);
}
"#,
    );

    let py_out = run_py_driver(
        tmp.path(),
        &out_dir,
        r#"
from cairn_verified import (
    SafetyBmsBmsMode,
    SafetyBmsDriveCommand,
    SafetyBmsSensorFrame,
    safety_bms_derate_current,
    safety_bms_evaluate_interlock,
)

for pm, cmd, estop, rst, mv, tdc, cur, mx in [
    (1, 2, True, False, 3700, 250, 10000, 50000),
    (4, 2, False, False, 3700, 250, 0, 50000),
    (4, 0, False, True, 3700, 250, 0, 50000),
    (1, 1, False, False, 3700, -1, 0, 50000),
    (1, 2, False, False, 3700, -1, 0, 50000),
    (1, 1, False, False, 4201, 250, 0, 50000),
    (1, 2, False, False, 2499, 250, 0, 50000),
    (1, 1, False, False, 3800, 500, 0, 40000),
    (1, 2, False, False, 3800, 250, 0, 120000),
]:
    d = safety_bms_evaluate_interlock(
        SafetyBmsSensorFrame(SafetyBmsBmsMode(pm), SafetyBmsDriveCommand(cmd), estop, rst, mv, tdc, cur, mx)
    )
    print(f"I:{int(d.mode)}:{int(d.contactor)}:{int(d.fault)}:{d.allow_current_ma}")

for t, s, m in [
    (250, 80, 100000),
    (500, 80, 100000),
    (560, 80, 100000),
    (250, 4, 100000),
    (-201, 50, 100000),
    (250, 50, -100),
    (250, 50, 2147483647),
]:
    print(f"D:{safety_bms_derate_current(t, s, m)}")
"#,
    );

    assert_five_backend_parity(&c_out, &rs_out, &go_out, &ts_out, &py_out);
}
