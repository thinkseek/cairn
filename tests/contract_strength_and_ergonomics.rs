//! Rust-like `.ca` ergonomics (`let mut`, inferred `let`, pure `if` expressions)
//! and SMT contract uniqueness (`--check-contract-strength`,
//! `--require-strong-contracts`, standalone `lint --contract`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::ast::{Expr, OpBody, Stmt, TypeRef};
use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("cairn_pr54_{label}_{}_{id}", std::process::id());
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
    cmd.current_dir(cwd)
        .args(args)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_SMT_CACHE")
        .env_remove("CAIRN_SMT_CACHE_DIR")
        .env_remove("CAIRN_SMT_TIMEOUT_MS")
        .env_remove("CAIRN_SMT_BIN")
        .env_remove("CAIRN_BV_SMT_BIN")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_REQUIRE_SMT");
    cmd.output().expect("spawn cairnc")
}

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn find_tool(name: &str) -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    for dir in ["/usr/bin", "/usr/local/bin"] {
        let candidate = PathBuf::from(dir).join(name);
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for sub in [".local/bin", ".cargo/bin"] {
            let candidate = PathBuf::from(&home).join(sub).join(name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    panic!("required binary `{name}` not found on PATH or fallback dirs");
}

fn run_ok(cmd: &mut Command, label: &str) -> Output {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
    assert!(
        out.status.success(),
        "{label} failed (code={:?}):\n{}",
        out.status.code(),
        combined(&out)
    );
    out
}

const ERGO_CA: &str = r#"unit ergo v1
type Res = { v: i64, ok: bool }

op pick(c: bool, a: i64, b: i64) -> i64
budget auto
rule when c => out == a
rule when !c => out == b
{
  let mut chosen: i64 = if c { a } else { b };
  let other = if a < b { a } else if a > b { b } else { a };
  chosen = if chosen < other { other } else { chosen };
  return if chosen > other { chosen } else { other };
}

op mid(c: bool, a: i64, b: i64) -> i64
budget auto
rule when c => out == a + b
rule when !c => out == a - b
{
  return (if c { a } else { a }) + (if c { b } else { 0i64 - b });
}

op sdiv(c: bool, a: i64, b: i64) -> i64
budget auto
rule when c && b != 0i64 => out == a / b
rule when c && b == 0i64 => out == 0i64
rule when !c => out == 0i64 - 1i64
{
  let r = if c { if b != 0i64 { a / b } else { 0i64 } } else { 0i64 - 1i64 };
  return r;
}

op make(c: bool, a: i64) -> Res
budget auto
rule when c => out.v == a && out.ok
rule when !c => out.v == 0i64 && !out.ok
{
  return Res { v: if c { a } else { 0i64 }, ok: if c { true } else { false } };
}

op assign_if(c: bool, a: i64, b: i64) -> i64
budget auto
rule when c => out == b
rule when !c => out == a
{
  let mut x: i64 = a;
  x = if c { b } else { a };
  return x;
}
"#;

const MISMATCH_CA: &str = r#"unit m v1
op f(c: bool) -> i64
budget auto
rule when c => out == 1i64
rule when !c => out == 1i64
{
  let x = if c { 1i64 } else { 1 };
  return x;
}
"#;

const NONBOOL_COND_CA: &str = r#"unit nb v1
op f(a: i64) -> i64
budget auto
rule when a >= 0i64 => out == a
rule when a < 0i64 => out == a
{
  let x = if a { 1i64 } else { 2i64 };
  return x;
}
"#;

const RULE_IF_CA: &str = r#"unit r v1
op f(c: bool, a: i64, b: i64) -> i64
budget auto
rule when (if c { a } else { b }) > 0i64 => out == a
rule when !((if c { a } else { b }) > 0i64) => out == b
{
  return a;
}
"#;

const RESERVED_CA: &str = r#"unit res v1
op f(a: i64) -> i64
budget auto
rule when a > 0i64 => out == a
rule when a <= 0i64 => out == a
{
  return __cairn_if(true, a, a);
}
"#;

const LOOSE_SETTLEMENT_CA: &str = r#"unit bench.settlement_loose v1
type SettlementReport = { status: i64, used_qty: i64, notional: i64 }
op settle(trader: i64, qty: i64) -> SettlementReport
budget auto
trace forbid io
rule when trader >= 0i64 && qty > 0i64
  => out.status >= 0i64 && out.status <= 3i64 && out.used_qty >= 0i64
rule when trader < 0i64 || qty <= 0i64
  => out.status == 0i64 && out.used_qty == 0i64 && out.notional == 0i64;
"#;

const LOOSE_VAULT_CA: &str = r#"unit bench.vault_loose v1
op preview_deposit(assets: i64, total_assets: i64, total_shares: i64) -> i64
budget auto
trace forbid io
rule when assets <= 0i64 || assets > 1000000000000000i64 || total_assets < 0i64 || total_assets > 1000000000000000i64 || total_shares < 0i64 || total_shares > 1000000000000000i64 || total_shares > total_assets
  => out == 0i64
rule when assets > 0i64 && assets <= 1000000000000000i64 && total_assets >= 0i64 && total_assets <= 1000000000000000i64 && total_shares >= 0i64 && total_shares <= 1000000000000000i64 && total_shares <= total_assets
  => out >= 0i64 && out <= assets;
"#;

const TIGHT_CA: &str = r#"unit tight v1
type R = { a: i64, ok: bool }
op pick(c: bool, a: i64, b: i64) -> i64
budget auto
rule when c => out == a
rule when !c => out == b;
op make(c: bool, a: i64) -> R
budget auto
rule when c => out.a == a && out.ok
rule when !c => out.a == 0i64 && !out.ok;
"#;

const STRONG_CONTRACT_CA: &str = r#"unit strong.impl v1
type Out = { s: i64, q: i64 }
op f(x: i64) -> Out
budget auto
rule when x >= 0i64 => out.s >= 0i64
rule when x < 0i64 => out.s == 0i64 && out.q == 0i64;
"#;

const STRONG_IMPL_CA: &str = r#"unit strong.impl v1
type Out = { s: i64, q: i64 }
op f(x: i64) -> Out
budget auto
{
  if x >= 0i64 {
    return Out { s: x, q: x };
  }
  return Out { s: 0i64, q: 0i64 };
}
"#;

fn assert_let_types_concrete(stmts: &[Stmt]) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { ty, .. } => assert!(
                !matches!(ty, TypeRef::Named(n) if n.is_empty()),
                "inferred let type must be materialized"
            ),
            Stmt::Repeat { body, .. } => assert_let_types_concrete(body),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                assert_let_types_concrete(then_body);
                assert_let_types_concrete(else_body);
            }
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    assert_let_types_concrete(&arm.body);
                }
            }
            Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                assert!(!expr_contains_if_sentinel(expr));
            }
        }
    }
}

fn expr_contains_if_sentinel(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args } => {
            callee == "__cairn_if" || args.iter().any(expr_contains_if_sentinel)
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_contains_if_sentinel(expr)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_if_sentinel(lhs) || expr_contains_if_sentinel(rhs)
        }
        Expr::StructLit { fields, spread, .. } => {
            fields.iter().any(|(_, e)| expr_contains_if_sentinel(e))
                || spread.as_deref().is_some_and(expr_contains_if_sentinel)
        }
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => false,
    }
}

#[test]
fn if_expressions_desugar_cleanly_before_downstream_stages() {
    let unit = parse_unit(ERGO_CA).expect("parse ergo");
    let prog = check_program(vec![unit]).expect("check ergo");
    for unit in &prog.units {
        for op in &unit.ops {
            if let OpBody::Native(stmts) = &op.body {
                assert_let_types_concrete(stmts);
            }
        }
    }
}

const SHORT_CIRCUIT_TRACE_CA: &str = r#"unit sc v1
op helper() -> i32
  budget auto
{
  return 1;
}

op guard_effect(flag: bool) -> i32
  budget auto
  rule when flag => out == 1
  rule when !flag => out == 7
  trace when !flag => forbid helper
{
  let x = if flag { helper() } else { 7 };
  return x;
}
"#;

#[test]
fn if_expression_desugars_with_true_short_circuit() {
    let dir = TempDir::new("short_circuit");
    fs::write(dir.path().join("sc.ca"), SHORT_CIRCUIT_TRACE_CA).unwrap();
    let build = run_cairnc(
        dir.path(),
        &["build", "sc.ca", "--out", "out", "--emit-rust", "--fast"],
    );
    assert_eq!(build.status.code(), Some(0), "{}", combined(&build));
    let unit = parse_unit(SHORT_CIRCUIT_TRACE_CA).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let guard = prog.find_op("sc.guard_effect").expect("guard op");
    let OpBody::Native(stmts) = &guard.body else {
        panic!("expected native body");
    };
    let init = stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Let { name, expr, .. } if name == "x" => Some(expr),
            _ => None,
        })
        .expect("let x");
    assert!(
        matches!(init, Expr::Int(0)),
        "let must be zero-initialized before the branch, got {init:?}"
    );
    let if_stmt = stmts
        .iter()
        .find_map(|s| match s {
            Stmt::If {
                cond: Expr::Ident(c),
                then_body,
                else_body,
                ..
            } if c == "flag" => Some((then_body, else_body)),
            _ => None,
        })
        .expect("if flag");
    assert!(
        if_stmt.0.iter().any(|s| matches!(s, Stmt::Assign { .. })),
        "then branch must assign x"
    );
    assert!(
        if_stmt.1.iter().any(|s| matches!(s, Stmt::Assign { .. })),
        "else branch must assign x"
    );
}

const MATCH_ARM_IF_CA: &str = r#"unit mi v1
type E = A | B

op pick(e: E, x: i32) -> i32
  budget auto
  rule when e == E.A && x > 0 => out == x
  rule when e == E.A && x <= 0 => out == 0
  rule when e == E.B => out == 7
{
  match e {
    E.A => {
      let y = if x > 0 { x } else { 0 };
      return y;
    }
    E.B => {
      return 7;
    }
  }
}
"#;

#[test]
fn if_expression_inside_match_arm_desugars_and_builds() {
    let dir = TempDir::new("match_arm_if");
    fs::write(dir.path().join("mi.ca"), MATCH_ARM_IF_CA).unwrap();
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "mi.ca",
            "--out",
            "out",
            "--emit-all",
            "--fast",
        ],
    );
    assert_eq!(build.status.code(), Some(0), "{}", combined(&build));
    for artifact in [
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
    ] {
        assert!(
            dir.path().join("out").join(artifact).is_file(),
            "missing {artifact}"
        );
    }
    let unit = parse_unit(MATCH_ARM_IF_CA).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    for unit in &prog.units {
        for op in &unit.ops {
            if let OpBody::Native(stmts) = &op.body {
                assert_let_types_concrete(stmts);
                assert!(
                    matches!(stmts.first(), Some(Stmt::Match { arms, .. }) if matches!(
                        arms[0].body.first(),
                        Some(Stmt::Let { expr: Expr::Int(0), .. })
                    )),
                    "match arm if-expression must desugar to zero-init let"
                );
            }
        }
    }
}

#[test]
fn if_expression_error_cases_are_crisp() {
    let dir = TempDir::new("if_errors");
    fs::write(dir.path().join("mismatch.ca"), MISMATCH_CA).unwrap();
    fs::write(dir.path().join("nonbool.ca"), NONBOOL_COND_CA).unwrap();
    fs::write(dir.path().join("rule_if.ca"), RULE_IF_CA).unwrap();
    fs::write(dir.path().join("reserved.ca"), RESERVED_CA).unwrap();

    let out = run_cairnc(dir.path(), &["lint", "mismatch.ca", "--json"]);
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        (msg.contains("mismatched types") || msg.contains("expects"))
            && msg.contains("I64")
            && msg.contains("I32")
            && msg.contains(':'),
        "unexpected mismatch diagnostic: {msg}"
    );
    assert!(
        msg.split(':')
            .next()
            .unwrap()
            .chars()
            .all(|c| c.is_ascii_digit())
    );

    let out = run_cairnc(dir.path(), &["lint", "nonbool.ca", "--json"]);
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("`if` condition must be `bool`"),
        "unexpected cond diagnostic: {msg}"
    );

    let out = run_cairnc(dir.path(), &["lint", "rule_if.ca", "--json"]);
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("if-expression is only allowed inside op bodies; use when/=> in rules"),
        "unexpected rule diagnostic: {msg}"
    );

    let out = run_cairnc(dir.path(), &["lint", "reserved.ca", "--json"]);
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("reserved compiler intrinsic"),
        "unexpected reserved diagnostic: {msg}"
    );
}

#[test]
fn emit_all_parity_for_if_expressions_across_four_backends() {
    let dir = TempDir::new("emit_all");
    fs::write(dir.path().join("ergo.ca"), ERGO_CA).unwrap();
    let build = run_cairnc(
        dir.path(),
        &[
            "build",
            "ergo.ca",
            "--out",
            "out",
            "--emit-all",
            "--require-strong-contracts",
            "--json",
        ],
    );
    assert_eq!(build.status.code(), Some(0), "{}", combined(&build));
    for artifact in [
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
    ] {
        assert!(
            dir.path().join("out").join(artifact).is_file(),
            "missing {artifact}"
        );
    }

    let expected = [
        "pick:1:7:3=7",
        "mid:1:7:3=10",
        "sdiv:1:7:3=2",
        "assign:1:7:3=3",
        "pick:0:-5:2=2",
        "mid:0:-5:2=-7",
        "sdiv:0:-5:2=-1",
        "assign:0:-5:2=-5",
        "pick:1:-5:0=-5",
        "mid:1:-5:0=-5",
        "sdiv:1:-5:0=0",
        "assign:1:-5:0=0",
        "make:1:7=7:1",
        "make:0:7=0:0",
    ]
    .join("\n")
        + "\n";

    let rust_harness = r#"
#[path = "out/cairn_verified.rs"]
pub mod gen;
use gen::{ergo_assign_if, ergo_make, ergo_mid, ergo_pick, ergo_sdiv};
fn main() {
    for (c, a, b) in [(true, 7i64, 3i64), (false, -5, 2), (true, -5, 0)] {
        let flag = c as i32;
        println!("pick:{}:{}:{}={}", flag, a, b, ergo_pick(c, a, b));
        println!("mid:{}:{}:{}={}", flag, a, b, ergo_mid(c, a, b));
        println!("sdiv:{}:{}:{}={}", flag, a, b, ergo_sdiv(c, a, b));
        println!("assign:{}:{}:{}={}", flag, a, b, ergo_assign_if(c, a, b));
    }
    let m1 = ergo_make(true, 7);
    let m0 = ergo_make(false, 7);
    println!("make:1:7={}:{}", m1.v, m1.ok as i32);
    println!("make:0:7={}:{}", m0.v, m0.ok as i32);
}
"#;
    fs::write(dir.path().join("harness.rs"), rust_harness).unwrap();
    let rust_bin = dir.path().join("run_rust");
    run_ok(
        Command::new(find_tool("rustc"))
            .current_dir(dir.path())
            .args([
                "--edition",
                "2021",
                "-D",
                "warnings",
                "-O",
                "harness.rs",
                "-o",
            ])
            .arg(&rust_bin),
        "rustc -D warnings zero-unsafe harness",
    );
    let rust_out = run_ok(&mut Command::new(&rust_bin), "run Rust parity harness");

    let py_harness = r#"
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "out"))
from cairn_verified import ergo_assign_if, ergo_make, ergo_mid, ergo_pick, ergo_sdiv

for c, a, b in [(True, 7, 3), (False, -5, 2), (True, -5, 0)]:
    flag = int(c)
    print(f"pick:{flag}:{a}:{b}={ergo_pick(c, a, b)}")
    print(f"mid:{flag}:{a}:{b}={ergo_mid(c, a, b)}")
    print(f"sdiv:{flag}:{a}:{b}={ergo_sdiv(c, a, b)}")
    print(f"assign:{flag}:{a}:{b}={ergo_assign_if(c, a, b)}")
m1 = ergo_make(True, 7)
m0 = ergo_make(False, 7)
print(f"make:1:7={m1.v}:{int(m1.ok)}")
print(f"make:0:7={m0.v}:{int(m0.ok)}")
"#;
    fs::write(dir.path().join("harness.py"), py_harness).unwrap();
    let py_out = run_ok(
        Command::new(find_tool("python3"))
            .current_dir(dir.path())
            .args(["-I", "harness.py"]),
        "python3 parity harness",
    );

    let ts_harness = r#"
import { ergo_assign_if, ergo_make, ergo_mid, ergo_pick, ergo_sdiv } from "./out/cairn_verified.ts";
const cases: Array<[boolean, bigint, bigint]> = [[true, 7n, 3n], [false, -5n, 2n], [true, -5n, 0n]];
for (const [c, a, b] of cases) {
    const flag = c ? 1 : 0;
    console.log(`pick:${flag}:${a}:${b}=${ergo_pick(c, a, b)}`);
    console.log(`mid:${flag}:${a}:${b}=${ergo_mid(c, a, b)}`);
    console.log(`sdiv:${flag}:${a}:${b}=${ergo_sdiv(c, a, b)}`);
    console.log(`assign:${flag}:${a}:${b}=${ergo_assign_if(c, a, b)}`);
}
const m1 = ergo_make(true, 7n);
const m0 = ergo_make(false, 7n);
console.log(`make:1:7=${m1.v}:${m1.ok ? 1 : 0}`);
console.log(`make:0:7=${m0.v}:${m0.ok ? 1 : 0}`);
"#;
    fs::write(dir.path().join("harness.ts"), ts_harness).unwrap();
    let ts_out = run_ok(
        Command::new(find_tool("node"))
            .current_dir(dir.path())
            .arg("harness.ts"),
        "node native TypeScript parity harness",
    );

    let go_root = dir.path().join("go");
    fs::create_dir_all(go_root.join("cairn")).unwrap();
    fs::copy(
        dir.path().join("out/cairn_verified.go"),
        go_root.join("cairn/verified.go"),
    )
    .unwrap();
    fs::write(go_root.join("go.mod"), "module parity\n\ngo 1.20\n").unwrap();
    let go_harness = r#"package main

import (
	"fmt"
	"parity/cairn"
)

func flag(b bool) int {
	if b {
		return 1
	}
	return 0
}

func main() {
	for _, tc := range []struct {
		c    bool
		a, b int64
	}{{true, 7, 3}, {false, -5, 2}, {true, -5, 0}} {
		fmt.Printf("pick:%d:%d:%d=%d\n", flag(tc.c), tc.a, tc.b, cairn.ErgoPick(tc.c, tc.a, tc.b))
		fmt.Printf("mid:%d:%d:%d=%d\n", flag(tc.c), tc.a, tc.b, cairn.ErgoMid(tc.c, tc.a, tc.b))
		fmt.Printf("sdiv:%d:%d:%d=%d\n", flag(tc.c), tc.a, tc.b, cairn.ErgoSdiv(tc.c, tc.a, tc.b))
		fmt.Printf("assign:%d:%d:%d=%d\n", flag(tc.c), tc.a, tc.b, cairn.ErgoAssignIf(tc.c, tc.a, tc.b))
	}
	m1 := cairn.ErgoMake(true, 7)
	m0 := cairn.ErgoMake(false, 7)
	fmt.Printf("make:1:7=%d:%d\n", m1.V, flag(m1.Ok))
	fmt.Printf("make:0:7=%d:%d\n", m0.V, flag(m0.Ok))
}
"#;
    fs::write(go_root.join("main.go"), go_harness).unwrap();
    let go_bin = dir.path().join("run_go");
    let configure_go = |cmd: &mut Command| {
        cmd.current_dir(&go_root)
            .env("CGO_ENABLED", "0")
            .env("GOTOOLCHAIN", "local")
            .env("GOCACHE", dir.path().join("gocache"))
            .env("GOMODCACHE", dir.path().join("gomodcache"));
    };
    let mut vet = Command::new(find_tool("go"));
    configure_go(&mut vet);
    run_ok(vet.args(["vet", "./..."]), "go vet parity module");
    let mut go_run = Command::new(find_tool("go"));
    configure_go(&mut go_run);
    run_ok(
        go_run.args(["build", "-o"]).arg(&go_bin).arg("."),
        "go build parity",
    );
    let go_out = run_ok(&mut Command::new(&go_bin), "run Go parity harness");

    for (label, out) in [
        ("Rust", &rust_out),
        ("Python", &py_out),
        ("TypeScript", &ts_out),
        ("Go", &go_out),
    ] {
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            text, expected,
            "{label} diverged from expected parity matrix"
        );
    }
}

#[test]
fn contract_strength_catches_loose_settlement_and_vault_and_passes_tight() {
    if cairn::smt::find_smt_solver().is_none() {
        eprintln!("skipping contract strength CLI test: no SMT solver on PATH");
        return;
    }
    let dir = TempDir::new("contracts");
    fs::write(
        dir.path().join("settlement.contract.ca"),
        LOOSE_SETTLEMENT_CA,
    )
    .unwrap();
    fs::write(dir.path().join("vault.contract.ca"), LOOSE_VAULT_CA).unwrap();
    fs::write(dir.path().join("tight.contract.ca"), TIGHT_CA).unwrap();

    let out = run_cairnc(
        dir.path(),
        &[
            "lint",
            "--contract",
            "settlement.contract.ca",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ],
    );
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(report.get("ok"), Some(&Json::Bool(false)));
    let warnings = report.get("warnings").and_then(Json::as_array).unwrap();
    let settlement_warning = warnings
        .iter()
        .find(|w| w.get("code").and_then(Json::as_str) == Some("underconstrained_contract"))
        .expect("underconstrained_contract warning");
    let msg = settlement_warning
        .get("message")
        .and_then(Json::as_str)
        .unwrap();
    assert!(
        msg.contains("differing outputs:")
            && msg.contains("out.status (")
            && msg.contains("out.used_qty ("),
        "expected status+used_qty witness, got:\n{msg}"
    );
    assert!(
        msg.contains("input witness:"),
        "missing input witness:\n{msg}"
    );
    assert!(
        msg.contains("out_a:") && msg.contains("out_b:"),
        "missing outputs:\n{msg}"
    );
    let op = settlement_warning.get("op").and_then(Json::as_str).unwrap();
    assert!(op.ends_with(".settle"), "unexpected op: {op}");

    let out = run_cairnc(
        dir.path(),
        &[
            "lint",
            "--contract",
            "vault.contract.ca",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ],
    );
    assert_eq!(out.status.code(), Some(3), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let warnings = report.get("warnings").and_then(Json::as_array).unwrap();
    let vault_warning = warnings
        .iter()
        .find(|w| w.get("op").and_then(Json::as_str) == Some("bench.vault_loose.preview_deposit"))
        .expect("preview_deposit warning");
    assert_eq!(
        vault_warning.get("code").and_then(Json::as_str),
        Some("underconstrained_contract")
    );
    let msg = vault_warning.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("differing outputs: out ("),
        "expected scalar preview_deposit witness, got:\n{msg}"
    );

    let out = run_cairnc(
        dir.path(),
        &[
            "lint",
            "--contract",
            "tight.contract.ca",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ],
    );
    assert_eq!(out.status.code(), Some(0), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(report.get("warnings"), Some(&Json::Array(Vec::new())));
}

#[test]
fn require_strong_contracts_fails_closed_with_exit_4() {
    if cairn::smt::find_smt_solver().is_none() {
        eprintln!("skipping strong contract CLI test: no SMT solver on PATH");
        return;
    }
    let dir = TempDir::new("require_strong");
    fs::write(dir.path().join("impl.ca"), STRONG_IMPL_CA).unwrap();
    fs::write(dir.path().join("strong.contract.ca"), STRONG_CONTRACT_CA).unwrap();

    let out = run_cairnc(
        dir.path(),
        &[
            "build",
            "impl.ca",
            "--contract",
            "strong.contract.ca",
            "--out",
            "out",
            "--fast",
            "--require-strong-contracts",
            "--json",
        ],
    );
    assert_eq!(out.status.code(), Some(4), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(report.get("ok"), Some(&Json::Bool(false)));
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("UNDERCONSTRAINED CONTRACT:")
            && msg.contains("strong.impl.f")
            && msg.contains("differing outputs:"),
        "unexpected strong-contract failure:\n{msg}"
    );

    let out = run_cairnc(
        dir.path(),
        &[
            "verify",
            "impl.ca",
            "--contract",
            "strong.contract.ca",
            "--out",
            "out2",
            "--require-strong-contracts",
            "--json",
        ],
    );
    assert_eq!(out.status.code(), Some(4), "{}", combined(&out));
    let report: Json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    let msg = report.get("message").and_then(Json::as_str).unwrap();
    assert!(
        msg.contains("UNDERCONSTRAINED CONTRACT:"),
        "unexpected verify require-strong-contracts failure:\n{msg}"
    );
}

#[cfg(unix)]
#[test]
fn nonlinear_totality_and_contract_strength_race_z3_and_bitwuzla_with_cancellation() {
    use std::os::unix::fs::PermissionsExt;
    use std::time::{Duration, Instant};

    let write_script = |path: &Path, body: &str| {
        fs::write(path, body).unwrap();
        let mut perms = fs::metadata(path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms).unwrap();
    };
    let assert_pid_terminated = |pid_file: &Path, label: &str| {
        let raw = fs::read_to_string(pid_file).expect(label);
        let pid: i32 = raw.trim().parse().expect("valid pid");
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            match fs::read_to_string(format!("/proc/{pid}/stat")) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
                Ok(s) if s.contains(") Z ") => return,
                _ => std::thread::sleep(Duration::from_millis(20)),
            }
        }
        panic!("{label} (pid {pid}) was not terminated promptly");
    };
    let slow_solver = |name: &str, pid_file: &Path| {
        format!(
            "#!/bin/sh\n\
             if [ \"${{1:-}}\" = \"--version\" ]; then echo \"{name} 1.0\"; exit 0; fi\n\
             printf '%s\\n' \"$$\" > \"{p}.tmp\" && mv \"{p}.tmp\" \"{p}\"\n\
             cat > /dev/null\n\
             sleep 10\n\
             printf 'unknown\\n'\n",
            p = pid_file.display()
        )
    };
    let fast_unsat = |name: &str, wait_pid: &Path| {
        format!(
            "#!/bin/sh\n\
             if [ \"${{1:-}}\" = \"--version\" ]; then echo \"{name} 1.0\"; exit 0; fi\n\
             cat > /dev/null\n\
             i=0; while [ ! -f \"{p}\" ] && [ \"$i\" -lt 50 ]; do i=$((i + 1)); sleep 0.01; done\n\
             printf 'unsat\\n'\n",
            p = wait_pid.display()
        )
    };

    let nl_ca = r#"unit nl_race_lint v1
op prod_rule(a: i64, b: i64) -> i64
  budget auto
  rule when a * b >= 0i64 => out == a * b
  rule when a * b < 0i64 => out == a * b
{
  return a * b;
}
"#;

    // 1. Slow Z3 vs fast Bitwuzla on --check-total-rules + --check-contract-strength
    let dir1 = TempDir::new("nl_lint_race_bv");
    let bin1 = dir1.path().join("bin");
    let cache1 = dir1.path().join("cache");
    fs::create_dir_all(&bin1).unwrap();
    fs::write(dir1.path().join("nl.ca"), nl_ca).unwrap();
    let z3_pid1 = dir1.path().join("z3.pid");
    let z3_1 = bin1.join("z3");
    let bv_1 = dir1.path().join("bitwuzla");
    write_script(&z3_1, &slow_solver("slow-z3", &z3_pid1));
    write_script(&bv_1, &fast_unsat("fast-bv", &z3_pid1));

    let old_path = std::env::var("PATH").unwrap_or_default();
    let t0 = Instant::now();
    let out1 = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(dir1.path())
        .env("PATH", format!("{}:{old_path}", bin1.display()))
        .env("CAIRN_BV_SMT_BIN", &bv_1)
        .env("CAIRN_SMT_CACHE_DIR", &cache1)
        .env_remove("CAIRN_SMT_BIN")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_DISABLE_SMT")
        .args([
            "lint",
            "nl.ca",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ])
        .output()
        .expect("spawn cairnc");
    assert!(
        t0.elapsed() < Duration::from_secs(3),
        "slow Z3 vs fast BV lint race took {:?}",
        t0.elapsed()
    );
    assert_eq!(out1.status.code(), Some(0), "{}", combined(&out1));
    let j1: Json = parse_json(String::from_utf8_lossy(&out1.stdout).trim()).unwrap();
    assert_eq!(j1.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j1.get("warnings"), Some(&Json::Array(Vec::new())));
    assert_pid_terminated(&z3_pid1, "slow z3 in lint race");

    // 2. Fast Z3 vs slow Bitwuzla on --check-total-rules + --check-contract-strength
    let dir2 = TempDir::new("nl_lint_race_z3");
    let bin2 = dir2.path().join("bin");
    let cache2 = dir2.path().join("cache");
    fs::create_dir_all(&bin2).unwrap();
    fs::write(dir2.path().join("nl.ca"), nl_ca).unwrap();
    let bv_pid2 = dir2.path().join("bv.pid");
    let z3_2 = bin2.join("z3");
    let bv_2 = dir2.path().join("bitwuzla");
    write_script(&z3_2, &fast_unsat("fast-z3", &bv_pid2));
    write_script(&bv_2, &slow_solver("slow-bv", &bv_pid2));

    let t1 = Instant::now();
    let out2 = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(dir2.path())
        .env("PATH", format!("{}:{old_path}", bin2.display()))
        .env("CAIRN_BV_SMT_BIN", &bv_2)
        .env("CAIRN_SMT_CACHE_DIR", &cache2)
        .env_remove("CAIRN_SMT_BIN")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_DISABLE_SMT")
        .args([
            "lint",
            "nl.ca",
            "--check-total-rules",
            "--check-contract-strength",
            "--json",
        ])
        .output()
        .expect("spawn cairnc");
    assert!(
        t1.elapsed() < Duration::from_secs(3),
        "fast Z3 vs slow BV lint race took {:?}",
        t1.elapsed()
    );
    assert_eq!(out2.status.code(), Some(0), "{}", combined(&out2));
    assert_pid_terminated(&bv_pid2, "slow bitwuzla in lint race");
}
