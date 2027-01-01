//! End-to-end coverage for built-in exact 128-bit safe `i64_mul_div_floor` /
//! `i64_mul_div_ceil`: checker/budget typing, `proof_semantics`/`--fast`
//! interpreter parity, Z3 QF_NIA + Bitwuzla QF_BV proofs, LLVM/C99 native
//! archives (including the portable C99 fallback), and Rust/Go/TS/Python
//! emitters against a Rust `i128` oracle.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use cairn::check::check_program;
use cairn::go_emit::emit_go_module;
use cairn::json::{Json, parse as parse_json};
use cairn::llvm::{EmitMode, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::smt::{find_bv_solver, find_smt_solver, verify_op_smt};
use cairn::ts_emit::emit_ts_module;
use cairn::verify::{CCodeMode, emit_native_c};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("cairn_muldiv_core_{label}_{}_{id}", std::process::id());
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

const VAULT_CA: &str = r#"unit vault v1

op preview_deposit(amount: i64, price: i64, denominator: i64) -> i64
  budget auto
  rule when denominator > 0i64 && amount >= 0i64 && price >= 0i64 => out >= 0i64
{
  return i64_mul_div_floor(amount, price, denominator);
}

op preview_withdraw(amount: i64, price: i64, denominator: i64) -> i64
  budget auto
  rule when denominator > 0i64 && amount >= 0i64 && price >= 0i64 => out >= 0i64
{
  return i64_mul_div_ceil(amount, price, denominator);
}

op mul_div_floor_signed(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when c != 0i64 => out == i64_mul_div_floor(a, b, c)
{
  return i64_mul_div_floor(a, b, c);
}

op mul_div_ceil_signed(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when c != 0i64 => out == i64_mul_div_ceil(a, b, c)
{
  return i64_mul_div_ceil(a, b, c);
}
"#;

const BUGGY_CA: &str = r#"unit buggy v1

op floor_not_ceil(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when c != 0i64 => out == i64_mul_div_ceil(a, b, c)
{
  return i64_mul_div_floor(a, b, c);
}

op bad_saturation(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when a == 9223372036854775807i64 && b == 2i64 && c == 1i64 => out == -2i64
{
  return i64_mul_div_floor(a, b, c);
}

op bad_ceil_round(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when a == -1i64 && b == 1i64 && c == 2i64 => out == -1i64
{
  return i64_mul_div_ceil(a, b, c);
}
"#;

fn tool(name: &str) -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for sub in [".local/bin", ".cargo/bin"] {
            let cand = PathBuf::from(&home).join(sub).join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for dir in ["/usr/local/go/bin", "/usr/bin"] {
        let cand = Path::new(dir).join(name);
        if cand.is_file() {
            return cand;
        }
    }
    panic!("required tool `{name}` not found");
}

fn run_cairnc(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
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

fn run_with_input(mut cmd: Command, input: &Path, label: &str) -> String {
    let file = fs::File::open(input).unwrap_or_else(|e| panic!("open {label} input: {e}"));
    let out = cmd
        .stdin(Stdio::from(file))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
    assert!(
        out.status.success(),
        "{label} failed:\nstdout:{}\nstderr:{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf8 driver output")
}

fn oracle(a: i64, b: i64, c: i64, ceil: bool) -> i64 {
    if c == 0 {
        return 0;
    }
    let mut num = i128::from(a) * i128::from(b);
    let mut den = i128::from(c);
    if den < 0 {
        num = -num;
        den = -den;
    }
    let q = if ceil {
        -((-num).div_euclid(den))
    } else {
        num.div_euclid(den)
    };
    i64::try_from(q.clamp(i128::from(i64::MIN), i128::from(i64::MAX))).unwrap_or_default()
}

fn edge_vectors() -> Vec<(i64, i64, i64)> {
    let mut out = vec![
        (0, 0, 1),
        (0, 1, 1),
        (1, 0, 1),
        (1, 1, 2),
        (-1, 1, 2),
        (1, -1, 2),
        (-1, -1, 2),
        (1, 1, -2),
        (-1, 1, -2),
        (5, 3, 2),
        (-5, 3, 2),
        (5, -3, 2),
        (-5, -3, 2),
        (3_037_000_500, 1_000, 10_000),
        (3_037_000_500, -1_000, 10_000),
        (-3_037_000_500, 1_000, -10_000),
        (30, 70, 100),
        (-30, 70, 100),
        (i64::MAX, i64::MAX, 1),
        (i64::MAX, i64::MAX, -1),
        (i64::MAX, i64::MAX, i64::MAX),
        (i64::MIN, i64::MIN, 1),
        (i64::MIN, i64::MIN, -1),
        (i64::MIN, i64::MIN, i64::MIN),
        (i64::MIN, -1, 1),
        (i64::MIN, -1, -1),
        (i64::MAX, i64::MIN, 2),
        (i64::MAX, 1, 2),
        (i64::MIN, 1, 2),
        (i64::MAX, 1, -2),
        (i64::MIN, 1, -2),
        (i64::MAX, 2, 1),
        (i64::MIN, 1, 1),
        (7, 1, 0),
    ];
    let as_ = [
        0,
        1,
        -1,
        2,
        -7,
        3_037_000_500,
        -3_037_000_500,
        i64::MIN,
        i64::MAX,
    ];
    let bs = [0, 1, -1, 3, -6, i64::MIN, i64::MAX];
    let cs = [0, 1, -1, 2, -2, 3, -3, 7, -7, i64::MIN, i64::MAX];
    for a in as_ {
        for b in bs {
            for c in cs {
                out.push((a, b, c));
            }
        }
    }
    out
}

const C_DRIVER: &str = r#"#include <stdio.h>
#include <stdint.h>
#include "cairn.h"
int main(void) {
  long long a, b, c;
  while (scanf("%lld,%lld,%lld", &a, &b, &c) == 3) {
    int64_t x = (int64_t)a, y = (int64_t)b, z = (int64_t)c;
    printf("%lld:%lld:%lld:%lld\n",
      (long long)cairn_vault__preview_deposit(x, y, z),
      (long long)cairn_vault__preview_withdraw(x, y, z),
      (long long)cairn_vault__mul_div_floor_signed(x, y, z),
      (long long)cairn_vault__mul_div_ceil_signed(x, y, z));
  }
  return 0;
}
"#;

const RUST_DRIVER: &str = r#"
fn main() {
    let mut s = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap();
    for line in s.lines() {
        let v: Vec<i64> = line
            .split(',')
            .map(|x| x.parse::<i64>().unwrap())
            .collect();
        println!(
            "{}:{}:{}:{}",
            vault_preview_deposit(v[0], v[1], v[2]),
            vault_preview_withdraw(v[0], v[1], v[2]),
            vault_mul_div_floor_signed(v[0], v[1], v[2]),
            vault_mul_div_ceil_signed(v[0], v[1], v[2])
        );
    }
}
"#;

const GO_DRIVER: &str = r#"package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"

	m "cairn.md/cairn"
)

func main() {
	sc := bufio.NewScanner(os.Stdin)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var a, b, c int64
		_, _ = fmt.Sscanf(line, "%d,%d,%d", &a, &b, &c)
		fmt.Printf(
			"%d:%d:%d:%d\n",
			m.VaultPreviewDeposit(a, b, c),
			m.VaultPreviewWithdraw(a, b, c),
			m.VaultMulDivFloorSigned(a, b, c),
			m.VaultMulDivCeilSigned(a, b, c),
		)
	}
}
"#;

const TS_DRIVER: &str = r#"import { readFileSync } from "node:fs";
import {
  vault_preview_deposit,
  vault_preview_withdraw,
  vault_mul_div_floor_signed,
  vault_mul_div_ceil_signed,
} from "./cairn_verified.ts";
const data = readFileSync(0, "utf8");
for (const line of data.split("\n")) {
  if (line.trim() === "") continue;
  const p = line.split(",");
  const a = BigInt(p[0]);
  const b = BigInt(p[1]);
  const c = BigInt(p[2]);
  console.log(
    `${vault_preview_deposit(a, b, c)}:${vault_preview_withdraw(a, b, c)}:` +
      `${vault_mul_div_floor_signed(a, b, c)}:${vault_mul_div_ceil_signed(a, b, c)}`,
  );
}
"#;

const PY_DRIVER: &str = r#"import sys
from cairn_verified import (
    vault_preview_deposit,
    vault_preview_withdraw,
    vault_mul_div_floor_signed,
    vault_mul_div_ceil_signed,
)
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    a, b, c = (int(x) for x in line.split(","))
    print(
        f"{vault_preview_deposit(a, b, c)}:{vault_preview_withdraw(a, b, c)}:"
        f"{vault_mul_div_floor_signed(a, b, c)}:{vault_mul_div_ceil_signed(a, b, c)}"
    )
"#;

fn build_native_backend(
    out_dir: &Path,
    driver_c: &Path,
    bin: &Path,
    label: &str,
    portable: bool,
) {
    let mut cmd = Command::new(tool("clang"));
    if portable {
        cmd.args(["-std=c99", "-O1", "-U__SIZEOF_INT128__", "-I"])
            .arg(out_dir)
            .arg(driver_c)
            .arg(out_dir.join("cairn_native_release.c"));
    } else {
        cmd.args(["-O1", "-I"])
            .arg(out_dir)
            .arg(driver_c)
            .arg(out_dir.join("libcairn.a"));
    }
    let out = cmd
        .arg("-o")
        .arg(bin)
        .output()
        .unwrap_or_else(|e| panic!("spawn clang for {label}: {e}"));
    assert!(
        out.status.success(),
        "{label} compile failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn all_backends_match_oracle_on_edge_vectors() {
    let root = TempDir::new("backends");
    let src = root.path().join("vault.ca");
    fs::write(&src, VAULT_CA).expect("write vault.ca");
    let out_llvm = root.path().join("out_llvm");
    let out_c99 = root.path().join("out_c99");
    let cold = [("CAIRN_SMT_CACHE", "0"), ("CAIRN_EVAL_CACHE", "0")];

    let build_llvm = run_cairnc(
        root.path(),
        &[
            "build",
            "vault.ca",
            "--out",
            out_llvm.to_str().unwrap(),
            "--emit-all",
            "--verify-emitted",
            "--json",
        ],
        &cold,
    );
    assert_ok(&build_llvm, "llvm build --emit-all --verify-emitted");

    let mut env_c99 = cold.to_vec();
    env_c99.push(("CAIRN_FORCE_C99_FALLBACK", "1"));
    let build_c99 = run_cairnc(
        root.path(),
        &[
            "build",
            "vault.ca",
            "--out",
            out_c99.to_str().unwrap(),
            "--emit-all",
            "--verify-emitted",
            "--json",
        ],
        &env_c99,
    );
    assert_ok(&build_c99, "c99 build --emit-all --verify-emitted");
    assert_eq!(
        json_of(&build_llvm).get("verified_cases").and_then(Json::as_u64),
        Some(500)
    );

    let release_ll = fs::read_to_string(out_llvm.join("release.ll")).unwrap();
    assert!(release_ll.contains("define internal i64 @__cairn_i64_mul_div_floor("));
    assert!(release_ll.contains("define internal i64 @__cairn_i64_mul_div_ceil("));

    let vecs = edge_vectors();
    assert!(vecs.len() >= 100);
    let input_path = root.path().join("vectors.txt");
    let mut input = String::new();
    let mut expected = String::new();
    for (a, b, c) in &vecs {
        input.push_str(&format!("{a},{b},{c}\n"));
        let floor = oracle(*a, *b, *c, false);
        let ceil = oracle(*a, *b, *c, true);
        expected.push_str(&format!("{floor}:{ceil}:{floor}:{ceil}\n"));
    }
    fs::write(&input_path, &input).unwrap();

    let driver_c = root.path().join("driver.c");
    fs::write(&driver_c, C_DRIVER).unwrap();

    for (tag, out_dir, portable) in [
        ("llvm_native", out_llvm.as_path(), false),
        ("c99_fallback", out_c99.as_path(), false),
        ("c99_portable", out_c99.as_path(), true),
    ] {
        let bin = root.path().join(format!("bin_{tag}"));
        build_native_backend(out_dir, &driver_c, &bin, tag, portable);
        assert_eq!(
            run_with_input(Command::new(&bin), &input_path, tag),
            expected,
            "{tag} mismatch against i128 oracle"
        );
    }

    let rs_module = fs::read_to_string(out_llvm.join("cairn_verified.rs")).unwrap();
    assert!(rs_module.contains("fn cairn_i64_mul_div_floor("));
    assert!(rs_module.contains("fn cairn_i64_mul_div_ceil("));
    let rs_src = root.path().join("main.rs");
    fs::write(&rs_src, format!("{rs_module}\n{RUST_DRIVER}")).unwrap();
    let rs_bin = root.path().join("bin_rust");
    let rs_out = Command::new(tool("rustc"))
        .args(["--edition=2024", "-D", "warnings"])
        .arg(&rs_src)
        .arg("-o")
        .arg(&rs_bin)
        .output()
        .expect("spawn rustc");
    assert!(
        rs_out.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&rs_out.stderr)
    );
    assert_eq!(
        run_with_input(Command::new(&rs_bin), &input_path, "rust"),
        expected,
        "Rust emitter mismatch against i128 oracle"
    );

    let go_module = fs::read_to_string(out_llvm.join("cairn_verified.go")).unwrap();
    assert!(go_module.contains("func cairnI64MulDivFloor("));
    assert!(go_module.contains("func cairnI64MulDivCeil("));
    let gdir = root.path().join("go");
    fs::create_dir_all(gdir.join("cairn")).unwrap();
    fs::write(gdir.join("go.mod"), "module cairn.md\n\ngo 1.20\n").unwrap();
    fs::write(gdir.join("cairn/cairn_verified.go"), &go_module).unwrap();
    fs::write(gdir.join("main.go"), GO_DRIVER).unwrap();
    let go_bin = root.path().join("bin_go");
    let go_out = Command::new(tool("go"))
        .current_dir(&gdir)
        .env("CGO_ENABLED", "0")
        .args(["build", "-o"])
        .arg(&go_bin)
        .arg(".")
        .output()
        .expect("spawn go");
    assert!(
        go_out.status.success(),
        "go build failed:\n{}",
        String::from_utf8_lossy(&go_out.stderr)
    );
    assert_eq!(
        run_with_input(Command::new(&go_bin), &input_path, "go"),
        expected,
        "Go emitter mismatch against i128 oracle"
    );

    let ts_module = fs::read_to_string(out_llvm.join("cairn_verified.ts")).unwrap();
    assert!(ts_module.contains("function cairnI64MulDivFloor("));
    assert!(ts_module.contains("function cairnI64MulDivCeil("));
    let tdir = root.path().join("ts");
    fs::create_dir_all(&tdir).unwrap();
    fs::write(tdir.join("cairn_verified.ts"), &ts_module).unwrap();
    fs::write(tdir.join("main.ts"), TS_DRIVER).unwrap();
    let mut node = Command::new(tool("node"));
    node.arg("main.ts").current_dir(&tdir);
    assert_eq!(
        run_with_input(node, &input_path, "node"),
        expected,
        "TypeScript emitter mismatch against i128 oracle"
    );

    let py_module = fs::read_to_string(out_llvm.join("cairn_verified.py")).unwrap();
    assert!(py_module.contains("def _cairn_i64_mul_div_floor("));
    assert!(py_module.contains("def _cairn_i64_mul_div_ceil("));
    let pdir = root.path().join("py");
    fs::create_dir_all(&pdir).unwrap();
    fs::write(pdir.join("cairn_verified.py"), &py_module).unwrap();
    fs::write(pdir.join("main.py"), PY_DRIVER).unwrap();
    let mut py = Command::new(tool("python3"));
    py.arg("main.py").current_dir(&pdir);
    assert_eq!(
        run_with_input(py, &input_path, "python"),
        expected,
        "Python emitter mismatch against i128 oracle"
    );
}

fn oracle_program_source() -> String {
    let vals = [
        i64::MIN,
        -1,
        0,
        1,
        i64::MAX,
        3_037_000_500,
    ];
    let mut src = String::from("unit oracle v1\n\n");
    for (name, ceil) in [("fast_floor", false), ("fast_ceil", true)] {
        src.push_str(&format!(
            "op {name}(a: i64, b: i64, c: i64) -> i64\n  budget auto\n"
        ));
        for a in vals {
            for b in vals {
                for c in vals {
                    let expected = oracle(a, b, c, ceil);
                    src.push_str(&format!(
                        "  rule when a == {a}i64 && b == {b}i64 && c == {c}i64 => out == {expected}i64\n"
                    ));
                }
            }
        }
        let builtin = if ceil {
            "i64_mul_div_ceil"
        } else {
            "i64_mul_div_floor"
        };
        src.push_str(&format!("{{\n  return {builtin}(a, b, c);\n}}\n\n"));
    }
    src
}

#[test]
fn fast_interpreter_matches_oracle_on_216_edge_vectors_and_detects_mutant() {
    let root = TempDir::new("fast");
    let src = oracle_program_source();
    fs::write(root.path().join("oracle.ca"), &src).unwrap();
    let out = root.path().join("out");
    let envs = [("CAIRN_DISABLE_SMT", "1"), ("CAIRN_EVAL_CACHE", "0")];
    let ok = run_cairnc(
        root.path(),
        &[
            "build",
            "oracle.ca",
            "--out",
            out.to_str().unwrap(),
            "--fast",
            "--emit-rust",
            "--json",
        ],
        &envs,
    );
    assert_ok(&ok, "fast interpreter oracle build");
    let j = json_of(&ok);
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert!(
        j.get("verified_cases")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            >= 216
    );

    let needle = "rule when a == -1i64 && b == 1i64 && c == 1i64 => out == -1i64";
    let mutant = src.replacen(
        needle,
        "rule when a == -1i64 && b == 1i64 && c == 1i64 => out == 0i64",
        1,
    );
    assert_ne!(mutant, src);
    fs::write(root.path().join("mutant.ca"), &mutant).unwrap();
    let bad_out = root.path().join("bad_out");
    let bad = run_cairnc(
        root.path(),
        &[
            "build",
            "mutant.ca",
            "--out",
            bad_out.to_str().unwrap(),
            "--fast",
            "--emit-rust",
            "--json",
        ],
        &envs,
    );
    assert_eq!(bad.status.code(), Some(4), "mutant build: {}", combined(&bad));
    assert!(
        combined(&bad).contains("COUNTEREXAMPLE:"),
        "mutant must fail with COUNTEREXAMPLE: {}",
        combined(&bad)
    );
}

fn cold_only_op(
    cwd: &Path,
    file: &str,
    op: &str,
    solver_env: Option<&str>,
) -> (Output, f64) {
    let mut envs = vec![
        ("CAIRN_SMT_CACHE", "0"),
        ("CAIRN_EVAL_CACHE", "0"),
        ("CAIRN_SMT_TIMEOUT_MS", "5000"),
    ];
    if let Some(bin) = solver_env {
        envs.push(("CAIRN_SMT_BIN", bin));
    }
    let start = Instant::now();
    let out = run_cairnc(
        cwd,
        &["verify", file, "--only-op", op, "--json"],
        &envs,
    );
    (out, start.elapsed().as_secs_f64() * 1000.0)
}

#[test]
fn z3_proves_vault_rules_cold_under_500ms_and_both_solvers_reject_buggy_rules() {
    let root = TempDir::new("smt");
    fs::write(root.path().join("vault.ca"), VAULT_CA).unwrap();
    let buggy_root = TempDir::new("smtbuggy");
    fs::write(buggy_root.path().join("buggy.ca"), BUGGY_CA).unwrap();

    let Some(z3) = find_smt_solver() else {
        eprintln!("skipping SMT proof timing: no SMT solver on PATH");
        return;
    };
    let proof_ops = [
        "vault.preview_deposit",
        "vault.preview_withdraw",
        "vault.mul_div_floor_signed",
    ];
    for op in proof_ops {
        let (out, ms) = cold_only_op(root.path(), "vault.ca", op, None);
        assert_ok(&out, op);
        println!("cold z3 {op}: {ms:.1} ms");
        assert!(ms < 500.0, "cold Z3 `{op}` proof took {ms:.1} ms (>500 ms)");
    }

    let bitwuzla = find_bv_solver(&z3);
    if let Some(bv) = &bitwuzla {
        let bv_bin = bv.path.to_string_lossy().into_owned();
        for op in proof_ops {
            let (out, ms) = cold_only_op(root.path(), "vault.ca", op, Some(&bv_bin));
            assert_ok(&out, op);
            println!("cold bitwuzla {op}: {ms:.1} ms");
        }
    }

    let buggy_ops = [
        "buggy.floor_not_ceil",
        "buggy.bad_saturation",
        "buggy.bad_ceil_round",
    ];
    for op in buggy_ops {
        let (z3_out, _) = cold_only_op(buggy_root.path(), "buggy.ca", op, None);
        assert_eq!(
            z3_out.status.code(),
            Some(4),
            "z3 must reject `{op}`: {}",
            combined(&z3_out)
        );
        let z3_text = combined(&z3_out);
        assert!(
            z3_text.contains("COUNTEREXAMPLE:") && z3_text.contains("SMT QF_NIA / z3"),
            "z3 must reject `{op}` via SMT COUNTEREXAMPLE: {z3_text}"
        );
        if let Some(bv) = &bitwuzla {
            let bv_bin = bv.path.to_string_lossy().into_owned();
            let (bv_out, _) = cold_only_op(buggy_root.path(), "buggy.ca", op, Some(&bv_bin));
            assert_eq!(
                bv_out.status.code(),
                Some(4),
                "bitwuzla must reject `{op}`: {}",
                combined(&bv_out)
            );
            let bv_text = combined(&bv_out);
            assert!(
                bv_text.contains("COUNTEREXAMPLE:") && bv_text.contains("SMT QF_BV / bitwuzla"),
                "bitwuzla must reject `{op}` via SMT COUNTEREXAMPLE: {bv_text}"
            );
        }
    }
}

fn agree_program_source() -> String {
    let vecs = [
        (0, 0, 1),
        (1, 1, 2),
        (-1, 1, 2),
        (1, -1, 2),
        (-1, -1, 2),
        (1, 1, -2),
        (-1, 1, -2),
        (5, 3, 2),
        (-5, 3, 2),
        (5, -3, 2),
        (-5, -3, 2),
        (3_037_000_500, 1_000, 10_000),
        (3_037_000_500, -1_000, 10_000),
        (i64::MAX, 2, 1),
        (i64::MAX, i64::MAX, 1),
        (i64::MIN, i64::MIN, 1),
        (i64::MIN, -1, -1),
        (i64::MIN, 1, 2),
        (i64::MAX, 1, -2),
        (30, 70, 100),
        (-30, 70, 100),
        (7, 0, 3),
    ];
    let pid = std::process::id();
    let mut src = format!("unit agree{pid} v1\n\n");
    for (name, ceil) in [("edge_floor", false), ("edge_ceil", true)] {
        src.push_str(&format!(
            "op {name}(a: i64, b: i64, c: i64) -> i64\n  budget auto\n"
        ));
        for (a, b, c) in vecs {
            let expected = oracle(a, b, c, ceil);
            src.push_str(&format!(
                "  rule when a == {a}i64 && b == {b}i64 && c == {c}i64 => out == {expected}i64\n"
            ));
        }
        let builtin = if ceil {
            "i64_mul_div_ceil"
        } else {
            "i64_mul_div_floor"
        };
        src.push_str(&format!(
            "  rule when c != 0i64 => out == {builtin}(a, b, c)\n{{\n  return {builtin}(a, b, c);\n}}\n\n"
        ));
    }
    src
}

#[test]
fn qf_bv_and_qf_nia_agree_on_builtins_for_good_and_buggy_rules() {
    let Some(z3) = find_smt_solver() else {
        eprintln!("skipping SMT agreement: no SMT solver on PATH");
        return;
    };
    let Some(bv) = find_bv_solver(&z3) else {
        eprintln!("skipping QF_BV agreement: no bit-vector solver on PATH");
        return;
    };

    let good_src = agree_program_source();
    let good = check_program(vec![parse_unit(&good_src).unwrap()]).unwrap();
    let unit = &good.units[0];
    for op in &unit.ops {
        assert!(
            verify_op_smt(&good, unit, op, &z3).is_ok(),
            "QF_NIA z3 rejected valid op `{}`",
            op.name
        );
        assert!(
            verify_op_smt(&good, unit, op, &bv).is_ok(),
            "QF_BV bitwuzla rejected valid op `{}`",
            op.name
        );
    }

    let buggy_src = BUGGY_CA.replace("unit buggy v1", &format!("unit buggy{} v1", std::process::id()));
    let buggy = check_program(vec![parse_unit(&buggy_src).unwrap()]).unwrap();
    let bunit = &buggy.units[0];
    for op in &bunit.ops {
        let z3_err = verify_op_smt(&buggy, bunit, op, &z3)
            .expect_err("z3 must reject buggy rule");
        assert!(
            z3_err.contains("COUNTEREXAMPLE:"),
            "z3 buggy op `{}` error missing COUNTEREXAMPLE: {z3_err}",
            op.name
        );
        let bv_err = verify_op_smt(&buggy, bunit, op, &bv)
            .expect_err("bitwuzla must reject buggy rule");
        assert!(
            bv_err.contains("COUNTEREXAMPLE:"),
            "bitwuzla buggy op `{}` error missing COUNTEREXAMPLE: {bv_err}",
            op.name
        );
    }
}

#[test]
fn shadowing_and_type_errors_and_trace_rule_predicates() {
    let root = TempDir::new("shadow");

    let bad_arity = "unit tbad v1\n\nop f(a: i64, b: i64, c: i64) -> i64\n  budget auto\n{\n  return i64_mul_div_floor(a, b);\n}\n";
    fs::write(root.path().join("arity.ca"), bad_arity).unwrap();
    let arity = run_cairnc(
        root.path(),
        &["check", "arity.ca", "--json"],
        &[],
    );
    assert_eq!(arity.status.code(), Some(3), "wrong arity: {}", combined(&arity));
    assert!(
        combined(&arity).contains("expected 3 args"),
        "arity diagnostic: {}",
        combined(&arity)
    );

    let bad_type = "unit ttype v1\n\nop f(a: i64, b: i64, c: i32) -> i64\n  budget auto\n{\n  return i64_mul_div_ceil(a, b, c);\n}\n";
    fs::write(root.path().join("type.ca"), bad_type).unwrap();
    let ty = run_cairnc(
        root.path(),
        &["check", "type.ca", "--json"],
        &[],
    );
    assert_eq!(ty.status.code(), Some(3), "wrong type: {}", combined(&ty));
    assert!(
        combined(&ty).contains("expected `I64`"),
        "type diagnostic: {}",
        combined(&ty)
    );

    let preds = r#"unit preds v1

op with_preds(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when c > 0i64 => out == i64_mul_div_floor(a, b, c)
  trace when i64_mul_div_floor(a, b, c) >= 0i64 => forbid io
{
  return i64_mul_div_floor(a, b, c);
}
"#;
    fs::write(root.path().join("preds.ca"), preds).unwrap();
    let pred_check = run_cairnc(
        root.path(),
        &["verify", "preds.ca", "--only-op", "preds.with_preds", "--json"],
        &[
            ("CAIRN_SMT_CACHE", "0"),
            ("CAIRN_EVAL_CACHE", "0"),
        ],
    );
    assert_ok(&pred_check, "rule/trace predicate builtins");

    let shadow_src = r#"unit shadow v1

op i64_mul_div_floor(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return 42i64;
}

op use_user(a: i64, b: i64, c: i64) -> i64
  budget auto
  rule when true => out == 42i64
{
  return i64_mul_div_floor(a, b, c);
}
"#;
    fs::write(root.path().join("shadow.ca"), shadow_src).unwrap();
    let shadow_verify = run_cairnc(
        root.path(),
        &["verify", "shadow.ca", "--only-op", "shadow.use_user", "--json"],
        &[
            ("CAIRN_SMT_CACHE", "0"),
            ("CAIRN_EVAL_CACHE", "0"),
            ("CAIRN_DISABLE_SMT", "1"),
        ],
    );
    assert_ok(&shadow_verify, "shadowed user op verify");

    let prog = check_program(vec![parse_unit(shadow_src).unwrap()]).unwrap();
    let llvm = emit_llvm_ir(&prog, EmitMode::Release);
    assert!(!llvm.contains("__cairn_i64_mul_div_floor"));
    assert!(!llvm.contains("__cairn_i64_mul_div_ceil"));
    let c_src = emit_native_c(&prog, CCodeMode::Release);
    assert!(!c_src.contains("cairn_i64_mul_div_floor("));
    assert!(!c_src.contains("cairn_i64_mul_div_ceil("));
    assert!(!c_src.contains("cairn_mul_u64"));
    let rs = emit_rust_module(&prog).unwrap();
    assert!(!rs.contains("fn cairn_i64_mul_div_floor("));
    assert!(!rs.contains("fn cairn_i64_mul_div_ceil("));
    let go = emit_go_module(&prog, "shadowpkg").unwrap();
    assert!(!go.contains("cairnI64MulDivFloor"));
    assert!(!go.contains("cairnI64MulDivCeil"));
    let ts = emit_ts_module(&prog).unwrap();
    assert!(!ts.contains("cairnI64MulDivFloor"));
    assert!(!ts.contains("cairnI64MulDivCeil"));
    let py = emit_py_module(&prog).unwrap();
    assert!(!py.contains("_cairn_i64_mul_div_floor"));
    assert!(!py.contains("_cairn_i64_mul_div_ceil"));

    let plain_src = "unit plain v1\n\nop id(a: i64) -> i64\n  budget auto\n{\n  return a;\n}\n";
    let plain = check_program(vec![parse_unit(plain_src).unwrap()]).unwrap();
    let plain_llvm = emit_llvm_ir(&plain, EmitMode::Release);
    assert!(!plain_llvm.contains("__cairn_i64_mul_div_floor"));
    assert!(!plain_llvm.contains("__cairn_i64_mul_div_ceil"));
    let plain_c = emit_native_c(&plain, CCodeMode::Release);
    assert!(!plain_c.contains("cairn_i64_mul_div_floor"));
    assert!(!plain_c.contains("cairn_i64_mul_div_ceil"));
}
