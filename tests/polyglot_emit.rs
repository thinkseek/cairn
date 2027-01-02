//! Five-backend zero-FFI differential and proof-chain integration suite.
//!
//! Every execution backend prints the same deterministic matrix. Comparisons use
//! raw stdout bytes (including labels and the final newline), never parsed or
//! host-normalized values.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::go_emit::{
    DEFAULT_GO_PACKAGE, emit_go_module, go_field_name, go_op_name, go_type_name, go_variant_name,
    validate_go_package_name,
};
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::{ProofField, ProofStatus, verify_proof_with_policy};
use cairn::py_emit::{emit_py_module, py_op_name, py_type_name};
use cairn::sha256::sha256_hex;
use cairn::ts_emit::{emit_ts_module, ts_op_name, ts_type_name};
use cairn::verify::{
    BuildOptions, BuildReport, EmitTargets, ExternPolicy, verify_and_build_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug)]
struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_polyglot_emit_{label}_{}_{id}",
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
            let candidate = dir.join(name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    for dir in fallback_dirs {
        let candidate = PathBuf::from(dir).join(name);
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for dir in [".local/bin", ".cargo/bin"] {
            let candidate = PathBuf::from(&home).join(dir).join(name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    panic!("required binary `{name}` not found on PATH or in fallback locations");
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

fn run_ok(command: &mut Command, label: &str) -> Output {
    let out = command
        .output()
        .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
    assert_ok(&out, label);
    out
}

fn assert_naming_contract() {
    assert_eq!(DEFAULT_GO_PACKAGE, "cairn");
    assert!(validate_go_package_name("policy").is_ok());
    assert!(validate_go_package_name("not-a-package").is_err());
    assert_eq!(
        go_op_name("foo.bar", "complex_policy"),
        "FooBarComplexPolicy"
    );
    assert_eq!(go_type_name("foo.bar", "Grant"), "FooBarGrant");
    assert_eq!(go_field_name("grant_mb"), "GrantMb");
    assert_eq!(go_variant_name("foo.bar", "Tier", "L0"), "FooBarTierL0");
    assert_eq!(ts_type_name("foo.bar", "Tier"), "FooBarTier");
    assert_eq!(
        ts_op_name("foo.bar", "complex_policy"),
        "foo_bar_complex_policy"
    );
    assert_eq!(py_type_name("foo.bar", "Tier"), "FooBarTier");
    assert_eq!(
        py_op_name("foo.bar", "complex_policy"),
        "foo_bar_complex_policy"
    );
}

fn build_all(label: &str, src: &str) -> (TempDir, BuildReport) {
    let tmp = TempDir::new(label);
    let source = tmp.path().join("program.ca");
    let out_dir = tmp.path().join("out");
    fs::write(&source, src).expect("write Cairn source");
    let unit = parse_unit(src).expect("parse Cairn source");
    let prog = check_program(vec![unit]).expect("check Cairn source");
    let targets = EmitTargets {
        rust: true,
        go: true,
        go_package: Some("policy".into()),
        ts: true,
        py: true,
        ..EmitTargets::default()
    };
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            source_digests: vec![("program.ca".into(), sha256_hex(src.as_bytes()))],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &targets,
    )
    .expect("verify and build all four zero-FFI targets");

    for artifact in [
        "libcairn.a",
        "cairn.h",
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
    ] {
        assert!(out_dir.join(artifact).is_file(), "missing {artifact}");
    }
    assert_eq!(
        fs::read_to_string(out_dir.join("cairn_verified.go")).unwrap(),
        emit_go_module(&prog, "policy").unwrap()
    );
    assert_eq!(
        fs::read_to_string(out_dir.join("cairn_verified.ts")).unwrap(),
        emit_ts_module(&prog).unwrap()
    );
    assert_eq!(
        fs::read_to_string(out_dir.join("cairn_verified.py")).unwrap(),
        emit_py_module(&prog).unwrap()
    );
    assert!(matches!(
        verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            tmp.path(),
            ExternPolicy::RequireReal,
        )
        .unwrap(),
        ProofStatus::Valid { .. }
    ));
    (tmp, report)
}

fn first_difference(reference: &[u8], candidate: &[u8]) -> String {
    let byte = reference
        .iter()
        .zip(candidate)
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| reference.len().min(candidate.len()));
    let line = reference[..byte].iter().filter(|&&b| b == b'\n').count() + 1;
    let expected_text = String::from_utf8_lossy(reference);
    let actual_text = String::from_utf8_lossy(candidate);
    let expected = expected_text.lines().nth(line - 1);
    let actual = actual_text.lines().nth(line - 1);
    format!(
        "first difference at byte {byte}, line {line}; expected {:?}, actual {:?}; lengths {} vs {}",
        expected,
        actual,
        reference.len(),
        candidate.len()
    )
}

fn assert_bit_exact(reference: &[u8], candidates: &[(&str, Vec<u8>)], expected_lines: usize) {
    let text = std::str::from_utf8(reference).expect("native stdout must be UTF-8");
    assert_eq!(
        text.lines().count(),
        expected_lines,
        "incomplete native matrix"
    );
    assert!(
        text.ends_with('\n'),
        "native matrix must have a final newline"
    );
    for (backend, candidate) in candidates {
        if candidate != reference {
            panic!(
                "expected 0 mismatches across 5 backends; {backend} diverged: {}",
                first_difference(reference, candidate)
            );
        }
    }
}

fn run_go_matrix(tmp: &Path, out_dir: &Path, harness: &str) -> Vec<u8> {
    let go = find_tool("go", &["/opt/homebrew/bin"]);
    let module = tmp.join("go_module");
    fs::create_dir_all(&module).unwrap();
    fs::write(
        module.join("go.mod"),
        "module cairn.test/polyglot\n\ngo 1.20\n",
    )
    .unwrap();
    fs::copy(
        out_dir.join("cairn_verified.go"),
        module.join("cairn_verified.go"),
    )
    .unwrap();
    fs::write(module.join("polyglot_test.go"), harness).unwrap();

    let configure = |command: &mut Command| {
        command
            .current_dir(&module)
            .env("CGO_ENABLED", "0")
            .env("GOTOOLCHAIN", "local")
            .env("GOCACHE", tmp.join("go_build_cache"))
            .env("GOMODCACHE", tmp.join("go_module_cache"));
    };
    let mut vet = Command::new(&go);
    configure(&mut vet);
    run_ok(vet.args(["vet", "./..."]), "CGO_ENABLED=0 go vet");

    let mut test = Command::new(&go);
    configure(&mut test);
    run_ok(test.args(["test", "./..."]), "CGO_ENABLED=0 go test");

    let test_bin = module.join("polyglot.test");
    let mut compile = Command::new(&go);
    configure(&mut compile);
    run_ok(
        compile.args(["test", "-c", "-o"]).arg(&test_bin).arg("."),
        "compile pure-Go test harness",
    );
    run_ok(
        Command::new(&test_bin).env("CAIRN_MATRIX_ONLY", "1"),
        "run pure-Go matrix",
    )
    .stdout
}

#[allow(clippy::too_many_arguments)]
fn run_five_backend_matrix(
    tmp: &TempDir,
    out_dir: &Path,
    c_harness: &str,
    rust_harness: &str,
    go_harness: &str,
    ts_harness: &str,
    py_harness: &str,
    expected_lines: usize,
) {
    let root = tmp.path();
    let c_path = root.join("harness.c");
    let c_bin = root.join("run_native");
    fs::write(&c_path, c_harness).unwrap();
    run_ok(
        Command::new(find_tool("clang", &["/usr/bin"]))
            .args(["-O2", "-std=c99", "-I"])
            .arg(out_dir)
            .arg(&c_path)
            .arg(out_dir.join("libcairn.a"))
            .arg("-o")
            .arg(&c_bin),
        "clang native C ABI harness",
    );
    let native = run_ok(&mut Command::new(&c_bin), "run native LLVM matrix").stdout;

    let rust_path = root.join("harness.rs");
    let rust_bin = root.join("run_rust");
    fs::write(&rust_path, rust_harness).unwrap();
    run_ok(
        Command::new(find_tool("rustc", &[]))
            .args(["--edition", "2021", "-D", "warnings", "-O"])
            .arg(&rust_path)
            .arg("-o")
            .arg(&rust_bin),
        "rustc -D warnings zero-unsafe harness",
    );
    let rust = run_ok(&mut Command::new(&rust_bin), "run Rust matrix").stdout;

    let go = run_go_matrix(root, out_dir, go_harness);

    let ts_path = root.join("harness.ts");
    fs::write(&ts_path, ts_harness).unwrap();
    let ts = run_ok(
        Command::new(find_tool("node", &[])).arg(&ts_path),
        "node native TypeScript matrix",
    )
    .stdout;

    let py_path = root.join("harness.py");
    fs::write(&py_path, py_harness).unwrap();
    let py = run_ok(
        Command::new(find_tool("python3", &["/usr/bin"]))
            .arg("-I")
            .arg(&py_path),
        "python3 zero-dependency matrix",
    )
    .stdout;

    assert_bit_exact(
        &native,
        &[
            ("Rust", rust),
            ("Go", go),
            ("TypeScript", ts),
            ("Python", py),
        ],
        expected_lines,
    );
}

#[test]
fn polyglot_all_5_backends_bit_exact_on_complex_policy() {
    assert_naming_contract();
    let src = r#"
unit foo.bar v1

type Tier = L0 | L1 | L2
type Grant = { grant_mb: i32, tier: Tier, active: bool }

op helper_mix(x: i32, y: i32) -> i32
  budget mem <= 32B, steps <= 32
  trace forbid io
{
  let q: i32 = x / y;
  let r: i32 = x % y;
  return (q * 31 + r * 17) - (x * y);
}

op complex_policy(type: i32, class: i32, in: i32, default: i32) -> i32
  budget mem <= 256B, steps <= 512
  trace forbid io
{
  let acc: i32 = type + class + (-2147483647 - 1) + 2147483647;
  let dead: i32 = in * default;
  dead = (-2147483647 - 1) / -1;
  dead = 2147483647;
  if in < 0 {
    let acc: i32 = (type / class) - (in % default);
    if acc >= 0 {
      let acc: i32 = -acc;
      if acc == (-2147483647 - 1) {
        return acc;
      }
    } else {
      let acc: i32 = acc * 3;
      if acc != 0 {
        return helper_mix(acc, default);
      }
    }
  } else {
    let acc: i32 = type * class + in;
    if acc > default {
      let acc: i32 = acc / 3;
      if acc <= 7 {
        return acc;
      }
    } else {
      let acc: i32 = acc % 4096;
      if acc == 0 {
        return -2147483647;
      }
    }
  }
  acc = helper_mix(acc, in);
  repeat 3 {
    acc = acc + class;
    if default < 0 {
      let acc: i32 = -acc;
      if acc == 2147483647 {
        return acc;
      }
    } else {
      let acc: i32 = acc / 2;
      if acc == 0 {
        return -acc;
      }
    }
  }
  return helper_mix(acc, default);
}

op nested_struct_policy(
  grant_mb: i32,
  tier: Tier,
  other_mb: i32,
  other_tier: Tier,
  active: bool,
  other_active: bool
) -> i32
  budget mem <= 128B, steps <= 128
  trace forbid io
{
  let left: Grant = Grant { grant_mb: grant_mb, tier: tier, active: active };
  let right: Grant = Grant { grant_mb: other_mb, tier: other_tier, active: other_active };
  let bits: i32 = 0;
  if left == right {
    if left != right {
      return -1;
    }
    bits = 1;
  } else {
    if left != right {
      bits = 2;
    }
  }
  if left.tier == Tier.L0 {
    bits = bits + 4;
  } else {
    if left.tier == Tier.L1 {
      bits = bits + 8;
    } else {
      bits = bits + 16;
    }
  }
  if left.active {
    bits = bits + 32;
  }
  if right.active {
    bits = bits + 64;
  }
  if left.grant_mb == right.grant_mb {
    bits = bits + 128;
  }
  return bits;
}
"#;
    let (tmp, report) = build_all("complex_policy", src);

    let c = r#"
#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include "cairn.h"
int main(void) {
    const int32_t v[9] = {INT32_MIN, -2147483647, -7, -1, 0, 1, 7, 4096, INT32_MAX};
    for (int i = 0; i < 9; i++) {
        for (int j = 0; j < 9; j++) {
            int32_t a = v[i], b = v[j], c = v[(i + j + 3) % 9], d = v[(i * 2 + j + 5) % 9];
            printf("complex:%d:%d=%d\n", i, j,
                (int)cairn_foo_bar__complex_policy(a, b, c, d));
        }
    }
    for (int i = 0; i < 9; i++) {
        for (int tier = 0; tier < 3; tier++) {
            for (int ai = 0; ai < 2; ai++) {
                for (int mode = 0; mode < 4; mode++) {
                    bool active = ai != 0;
                    int32_t other_mb = v[i], other_tier = tier;
                    bool other_active = active;
                    if (mode == 1) other_mb = v[(i + 1) % 9];
                    if (mode == 2) other_tier = (tier + 1) % 3;
                    if (mode == 3) other_active = !active;
                    printf("struct:%d:%d:%d:%d=%d\n", i, tier, ai, mode,
                        (int)cairn_foo_bar__nested_struct_policy(
                            v[i], tier, other_mb, other_tier, active, other_active));
                }
            }
        }
    }
    return 0;
}
"#;
    let rust = r#"
#[path = "out/cairn_verified.rs"]
pub mod gen;
use gen::{FooBarTier, foo_bar_complex_policy, foo_bar_nested_struct_policy};
fn main() {
    let v = [i32::MIN, -2147483647, -7, -1, 0, 1, 7, 4096, i32::MAX];
    let tiers = [FooBarTier::L0, FooBarTier::L1, FooBarTier::L2];
    for (idx, &t) in tiers.iter().enumerate() {
        assert_eq!(FooBarTier::from_i32(idx as i32), Some(t));
        assert_eq!(t.as_i32(), idx as i32);
    }
    for (i, &a) in v.iter().enumerate() {
        for (j, &b) in v.iter().enumerate() {
            let c = v[(i + j + 3) % 9];
            let d = v[(i * 2 + j + 5) % 9];
            println!("complex:{i}:{j}={}", foo_bar_complex_policy(a, b, c, d));
        }
    }
    for (i, &x) in v.iter().enumerate() {
        for (ti, &tier) in tiers.iter().enumerate() {
            for active in [false, true] {
                for mode in 0..4 {
                    let mut other_mb = x;
                    let mut other_tier = tier;
                    let mut other_active = active;
                    if mode == 1 { other_mb = v[(i + 1) % 9]; }
                    if mode == 2 { other_tier = tiers[(ti + 1) % 3]; }
                    if mode == 3 { other_active = !active; }
                    println!("struct:{i}:{ti}:{}:{mode}={}", i32::from(active),
                        foo_bar_nested_struct_policy(
                            x, tier, other_mb, other_tier, active, other_active));
                }
            }
        }
    }
}
"#;
    let go = r#"
package policy

import (
    "fmt"
    "os"
    "strings"
    "testing"
)

func matrix() string {
    var out strings.Builder
    v := [...]int32{-2147483648, -2147483647, -7, -1, 0, 1, 7, 4096, 2147483647}
    tiers := [...]FooBarTier{FooBarTierL0, FooBarTierL1, FooBarTierL2}
    for i, a := range v {
        for j, b := range v {
            c, d := v[(i+j+3)%9], v[(i*2+j+5)%9]
            fmt.Fprintf(&out, "complex:%d:%d=%d\n", i, j, FooBarComplexPolicy(a, b, c, d))
        }
    }
    for i, x := range v {
        for ti, tier := range tiers {
            for _, active := range []bool{false, true} {
                ai := 0
                if active { ai = 1 }
                for mode := 0; mode < 4; mode++ {
                    otherMb, otherTier, otherActive := x, tier, active
                    if mode == 1 { otherMb = v[(i+1)%9] }
                    if mode == 2 { otherTier = tiers[(ti+1)%3] }
                    if mode == 3 { otherActive = !active }
                    fmt.Fprintf(&out, "struct:%d:%d:%d:%d=%d\n", i, ti, ai, mode,
                        FooBarNestedStructPolicy(x, tier, otherMb, otherTier, active, otherActive))
                }
            }
        }
    }
    return out.String()
}

func TestMatrix(t *testing.T) {
    if matrix() == "" { t.Fatal("empty matrix") }
}

func TestMain(m *testing.M) {
    if os.Getenv("CAIRN_MATRIX_ONLY") == "1" {
        fmt.Print(matrix())
        os.Exit(0)
    }
    os.Exit(m.Run())
}
"#;
    let ts = r#"
import { FooBarTier, foo_bar_complex_policy, foo_bar_nested_struct_policy } from "./out/cairn_verified.ts";
const lines: string[] = [];
const v = [-2147483648, -2147483647, -7, -1, 0, 1, 7, 4096, 2147483647];
const tiers = [FooBarTier.L0, FooBarTier.L1, FooBarTier.L2];
for (const [i, a] of v.entries()) {
    for (const [j, b] of v.entries()) {
        const c = v[(i + j + 3) % 9], d = v[(i * 2 + j + 5) % 9];
        lines.push(`complex:${i}:${j}=${foo_bar_complex_policy(a, b, c, d)}`);
    }
}
for (const [i, x] of v.entries()) {
    for (const [ti, tier] of tiers.entries()) {
        for (const active of [false, true]) {
            for (let mode = 0; mode < 4; mode++) {
                let otherMb = x, otherTier = tier, otherActive = active;
                if (mode === 1) otherMb = v[(i + 1) % 9];
                if (mode === 2) otherTier = tiers[(ti + 1) % 3];
                if (mode === 3) otherActive = !active;
                const result = foo_bar_nested_struct_policy(
                    x, tier, otherMb, otherTier, active, otherActive);
                lines.push(`struct:${i}:${ti}:${Number(active)}:${mode}=${result}`);
            }
        }
    }
}
process.stdout.write(lines.join("\n") + "\n");
"#;
    let py = r#"
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "out"))
from cairn_verified import FooBarTier, foo_bar_complex_policy, foo_bar_nested_struct_policy

lines = []
v = [-2147483648, -2147483647, -7, -1, 0, 1, 7, 4096, 2147483647]
tiers = [FooBarTier.L0, FooBarTier.L1, FooBarTier.L2]
for i, a in enumerate(v):
    for j, b in enumerate(v):
        c, d = v[(i + j + 3) % 9], v[(i * 2 + j + 5) % 9]
        lines.append(f"complex:{i}:{j}={foo_bar_complex_policy(a, b, c, d)}")
for i, x in enumerate(v):
    for ti, tier in enumerate(tiers):
        for active in [False, True]:
            for mode in range(4):
                other_mb, other_tier, other_active = x, tier, active
                if mode == 1:
                    other_mb = v[(i + 1) % 9]
                if mode == 2:
                    other_tier = tiers[(ti + 1) % 3]
                if mode == 3:
                    other_active = not active
                result = foo_bar_nested_struct_policy(
                    x, tier, other_mb, other_tier, active, other_active)
                lines.append(f"struct:{i}:{ti}:{int(active)}:{mode}={result}")
sys.stdout.write("\n".join(lines) + "\n")
"#;
    run_five_backend_matrix(
        &tmp,
        report.archive_path.parent().unwrap(),
        c,
        rust,
        go,
        ts,
        py,
        297,
    );
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn pick(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn gen_arith_expr(rng: &mut Rng, depth: usize) -> String {
    const VARS: [&str; 4] = ["a", "b", "acc", "t"];
    const LITS: [&str; 9] = [
        "0",
        "1",
        "-1",
        "2",
        "3",
        "7",
        "4096",
        "2147483647",
        "(-2147483647 - 1)",
    ];
    const OPS: [&str; 5] = ["+", "-", "*", "/", "%"];
    if depth == 0 || rng.pick(4) == 0 {
        if rng.pick(3) == 0 {
            LITS[rng.pick(LITS.len())].to_string()
        } else {
            VARS[rng.pick(VARS.len())].to_string()
        }
    } else if rng.pick(6) == 0 {
        format!("(-({}))", gen_arith_expr(rng, depth - 1))
    } else {
        let lhs = gen_arith_expr(rng, depth - 1);
        let rhs = gen_arith_expr(rng, depth - 1);
        let op = OPS[rng.pick(OPS.len())];
        format!("(({lhs}) {op} ({rhs}))")
    }
}

fn gen_condition(rng: &mut Rng, depth: usize) -> String {
    const CMPS: [&str; 6] = ["<", "<=", ">", ">=", "==", "!="];
    if depth == 0 {
        let lhs = gen_arith_expr(rng, 1);
        let rhs = gen_arith_expr(rng, 1);
        return format!("(({lhs}) {} ({rhs}))", CMPS[rng.pick(CMPS.len())]);
    }
    match rng.pick(4) {
        0 => format!("(!({}))", gen_condition(rng, depth - 1)),
        1 | 2 => format!(
            "(({}) && ({}))",
            gen_condition(rng, depth - 1),
            gen_condition(rng, depth - 1)
        ),
        _ => format!(
            "(({}) || ({}))",
            gen_condition(rng, depth - 1),
            gen_condition(rng, depth - 1)
        ),
    }
}

fn gen_fuzz_program(count: usize) -> String {
    let mut rng = Rng(0xC412_F022_2026_1223);
    let mut src = String::from("unit fuzz.diff v1\ntype Pair = { left: i32, right: i32 }\n\n");
    for i in 0..count {
        let e1 = gen_arith_expr(&mut rng, 2);
        let e2 = gen_arith_expr(&mut rng, 2);
        let e3 = gen_arith_expr(&mut rng, 1);
        let e4 = gen_arith_expr(&mut rng, 1);
        let cond = gen_condition(&mut rng, 1);
        let cmp = ["<", "<=", ">", ">=", "==", "!="][rng.pick(6)];
        let reps = 1 + rng.pick(3);
        src.push_str(&format!(
            "op f{i}(a: i32, b: i32) -> i32\n  budget mem <= 64B, steps <= 512\n  trace forbid io\n{{\n  let acc: i32 = a;\n  let t: i32 = b;\n  let p: Pair = Pair {{ left: a, right: b }};\n  let flag: bool = a != b;\n  repeat {reps} {{\n    if ({cond} && (p == Pair {{ left: acc, right: t }})) || (!flag) {{\n      acc = {e1};\n      flag = (acc {cmp} t) || flag;\n    }} else {{\n      let acc: i32 = {e2};\n      t = {e3};\n      flag = !(p != Pair {{ left: acc, right: t }});\n    }}\n    p = Pair {{ left: t, right: acc }};\n    acc = acc + p.left - p.right;\n  }}\n  return {e4} + p.left - p.right;\n}}\n\n"
        ));
    }
    src
}

fn fuzz_harnesses(count: usize) -> (String, String, String, String, String) {
    let mut c = String::from(
        r#"#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include "cairn.h"
int main(void) {
    const int32_t a[12] = {0,0,1,-1,INT32_MIN,INT32_MIN,INT32_MIN,INT32_MAX,INT32_MAX,-4097,123456,-999999};
    const int32_t b[12] = {0,1,0,-1,-1,0,2,-1,INT32_MAX,4096,-7,13};
"#,
    );
    let mut rust = String::from(
        r#"#[allow(unused_comparisons)]
#[path = "out/cairn_verified.rs"]
mod gen;
fn main() {
    let inputs: [(i32, i32); 12] = [(0,0),(0,1),(1,0),(-1,-1),(i32::MIN,-1),(i32::MIN,0),(i32::MIN,2),(i32::MAX,-1),(i32::MAX,i32::MAX),(-4097,4096),(123456,-7),(-999999,13)];
"#,
    );
    let mut go = String::from(
        r#"package policy

import (
    "fmt"
    "os"
    "strings"
    "testing"
)

func matrix() string {
    var out strings.Builder
    a := [...]int32{0,0,1,-1,-2147483648,-2147483648,-2147483648,2147483647,2147483647,-4097,123456,-999999}
    b := [...]int32{0,1,0,-1,-1,0,2,-1,2147483647,4096,-7,13}
"#,
    );
    let mut ts = String::from(
        r#"import * as gen from "./out/cairn_verified.ts";
const lines: string[] = [];
const a = [0,0,1,-1,-2147483648,-2147483648,-2147483648,2147483647,2147483647,-4097,123456,-999999];
const b = [0,1,0,-1,-1,0,2,-1,2147483647,4096,-7,13];
"#,
    );
    let mut py = String::from(
        r#"import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "out"))
import cairn_verified as gen
lines = []
a = [0,0,1,-1,-2147483648,-2147483648,-2147483648,2147483647,2147483647,-4097,123456,-999999]
b = [0,1,0,-1,-1,0,2,-1,2147483647,4096,-7,13]
"#,
    );
    for i in 0..count {
        c.push_str(&format!(
            "    for (int k = 0; k < 12; k++) printf(\"f{i}:%d=%d\\n\", k, (int)cairn_fuzz_diff__f{i}(a[k], b[k]));\n"
        ));
        rust.push_str(&format!(
            "    for (k, &(a, b)) in inputs.iter().enumerate() {{ println!(\"f{i}:{{k}}={{}}\", gen::fuzz_diff_f{i}(a, b)); }}\n"
        ));
        go.push_str(&format!(
            "    for k := 0; k < 12; k++ {{\n        fmt.Fprintf(&out, \"f{i}:%d=%d\\n\", k, FuzzDiffF{i}(a[k], b[k]))\n    }}\n"
        ));
        ts.push_str(&format!(
            "for (let k = 0; k < 12; k++) lines.push(`f{i}:${{k}}=${{gen.fuzz_diff_f{i}(a[k], b[k])}}`);\n"
        ));
        py.push_str(&format!(
            "for k in range(12):\n    lines.append(f\"f{i}:{{k}}={{gen.fuzz_diff_f{i}(a[k], b[k])}}\")\n"
        ));
    }
    c.push_str("    return 0;\n}\n");
    rust.push_str("}\n");
    go.push_str(
        r#"    return out.String()
}

func TestMatrix(t *testing.T) {
    if matrix() == "" { t.Fatal("empty matrix") }
}

func TestMain(m *testing.M) {
    if os.Getenv("CAIRN_MATRIX_ONLY") == "1" {
        fmt.Print(matrix())
        os.Exit(0)
    }
    os.Exit(m.Run())
}
"#,
    );
    ts.push_str("process.stdout.write(lines.join(\"\\n\") + \"\\n\");\n");
    py.push_str("sys.stdout.write(\"\\n\".join(lines) + \"\\n\")\n");
    (c, rust, go, ts, py)
}

#[test]
fn polyglot_200_op_random_differential_fuzz_5_backends() {
    const N_OPS: usize = 200;
    const INPUTS: usize = 12;
    let src = gen_fuzz_program(N_OPS);
    let (tmp, report) = build_all("fuzz_200", &src);
    let (c, rust, go, ts, py) = fuzz_harnesses(N_OPS);
    run_five_backend_matrix(
        &tmp,
        report.archive_path.parent().unwrap(),
        &c,
        &rust,
        &go,
        &ts,
        &py,
        N_OPS * INPUTS,
    );
}

fn run_cairnc(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn cairnc")
}

fn parse_single_json_line(out: &Output) -> Json {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 1, "expected one JSON line, got {stdout:?}");
    parse_json(lines[0]).expect("valid CLI JSON")
}

#[test]
fn polyglot_proof_and_lock_tamper_detection() {
    let tmp = TempDir::new("proof_lock");
    fs::write(
        tmp.path().join("program.ca"),
        r#"
unit lock.policy v1
op identity(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
{
  return x;
}
"#,
    )
    .unwrap();

    let build_args = [
        "build",
        "program.ca",
        "--out",
        "out",
        "--lock",
        "cairn.lock.json",
        "--emit-all",
        "--go-package=policy",
        "--json",
    ];
    let build = run_cairnc(tmp.path(), &build_args);
    assert_ok(&build, "cairnc build --emit-all --lock");
    let build_json = parse_single_json_line(&build);
    assert_eq!(build_json.get("cache_hit"), Some(&Json::Bool(false)));
    for (field, artifact) in [
        ("rust_sha256", "cairn_verified.rs"),
        ("go_sha256", "cairn_verified.go"),
        ("ts_sha256", "cairn_verified.ts"),
        ("py_sha256", "cairn_verified.py"),
    ] {
        let actual = sha256_hex(&fs::read(tmp.path().join("out").join(artifact)).unwrap());
        assert_eq!(
            build_json.get(field).and_then(Json::as_str),
            Some(actual.as_str())
        );
    }

    let out_dir = tmp.path().join("out");
    let proof_path = out_dir.join("cairn.proof.json");
    let verified = run_cairnc(
        tmp.path(),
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
    assert_ok(&verified, "cairnc proof verify all emitters");
    assert_eq!(
        parse_single_json_line(&verified).get("ok"),
        Some(&Json::Bool(true))
    );
    assert!(matches!(
        verify_proof_with_policy(&proof_path, &out_dir, tmp.path(), ExternPolicy::RequireReal)
            .unwrap(),
        ProofStatus::Valid { .. }
    ));

    let hit = run_cairnc(tmp.path(), &build_args);
    assert_ok(&hit, "cairnc build lock cache hit");
    assert_eq!(
        parse_single_json_line(&hit).get("cache_hit"),
        Some(&Json::Bool(true))
    );

    let miss = run_cairnc(
        tmp.path(),
        &[
            "build",
            "program.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--emit-all",
            "--go-package=other",
            "--json",
        ],
    );
    assert_ok(&miss, "changed Go package must rebuild");
    let miss_json = parse_single_json_line(&miss);
    assert_eq!(miss_json.get("cache_hit"), Some(&Json::Bool(false)));
    assert_ne!(miss_json.get("go_sha256"), build_json.get("go_sha256"));
    assert!(
        fs::read_to_string(out_dir.join("cairn_verified.go"))
            .unwrap()
            .contains("package other\n")
    );

    for (artifact, expected_field) in [
        ("cairn_verified.go", ProofField::GoModule),
        ("cairn_verified.ts", ProofField::TsModule),
        ("cairn_verified.py", ProofField::PyModule),
    ] {
        let path = out_dir.join(artifact);
        let original = fs::read(&path).unwrap();
        let mut tampered = original.clone();
        tampered[0] ^= 1;
        fs::write(&path, tampered).unwrap();
        assert!(matches!(
            verify_proof_with_policy(
                &proof_path,
                &out_dir,
                tmp.path(),
                ExternPolicy::RequireReal,
            )
            .unwrap(),
            ProofStatus::DigestMismatch { field, .. } if field == expected_field
        ));
        fs::write(&path, original).unwrap();
    }

    fs::write(
        tmp.path().join("extern.ca"),
        r#"
unit ext.polyglot v1
op extern "c" ext_fn as "c_ext_fn"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
"#,
    )
    .unwrap();
    for (flag, artifact) in [
        ("--emit-go", "cairn_verified.go"),
        ("--emit-ts", "cairn_verified.ts"),
        ("--emit-py", "cairn_verified.py"),
    ] {
        let out_name = flag.trim_start_matches("--emit-");
        let out = run_cairnc(
            tmp.path(),
            &[
                "build",
                "extern.ca",
                "--out",
                out_name,
                "--allow-extern-stubs",
                flag,
                "--json",
            ],
        );
        assert_eq!(out.status.code(), Some(4), "{flag} must reject extern C");
        let json = parse_single_json_line(&out);
        assert_eq!(json.get("kind").and_then(Json::as_str), Some("verify"));
        assert!(
            json.get("message")
                .and_then(Json::as_str)
                .is_some_and(|message| message.contains("extern \"c\""))
        );
        assert!(!tmp.path().join(out_name).join(artifact).exists());
        assert!(!tmp.path().join(out_name).join("cairn.proof.json").exists());
    }
}

#[test]
fn python_emitter_escapes_reserved_identifiers_and_matches_native_c() {
    let src = r#"
unit py.ident v1
type Mode = A | B

op tricky(_: i32, m: Mode) -> i32
  budget mem <= 64B, steps <= 128
  trace forbid io
{
  let _cairn_m_1: i32 = _;
  repeat 2 {
    _ = _ + 1;
  }
  match m {
    Mode.A => { _cairn_m_1 = _cairn_m_1 + 10; }
    _ => { _cairn_m_1 = _cairn_m_1 - 5; }
  }
  return _cairn_m_1;
}
"#;
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");

    let tmp = TempDir::new("py_reserved_idents");
    let out = tmp.path();
    fs::write(
        out.join("cairn_verified.py"),
        emit_py_module(&prog).unwrap(),
    )
    .unwrap();
    fs::write(out.join("cairn.h"), cairn::llvm::emit_c_header(&prog)).unwrap();
    fs::write(
        out.join("native.c"),
        cairn::verify::emit_native_c(&prog, cairn::verify::CCodeMode::Release),
    )
    .unwrap();
    fs::write(
        out.join("harness.c"),
        r#"#include <stdio.h>
#include "cairn.h"
int main(void) {
  int32_t vals[] = {-10, -1, 0, 1, 2147483647};
  for (int i = 0; i < 5; i++) {
    for (int m = 0; m < 2; m++) {
      printf("%d\n", (int)cairn_py_ident__tricky(vals[i], (cairn_py_ident_Mode)m));
    }
  }
  return 0;
}
"#,
    )
    .unwrap();

    let cc = find_tool("cc", &["/usr/bin", "/opt/homebrew/bin"]);
    let native_bin = out.join("native_runner");
    let compile = Command::new(&cc)
        .args(["-O2", "-fwrapv", "-I"])
        .arg(out)
        .arg(out.join("native.c"))
        .arg(out.join("harness.c"))
        .arg("-o")
        .arg(&native_bin)
        .output()
        .expect("compile native harness");
    assert!(
        compile.status.success(),
        "native harness compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let native_run = Command::new(&native_bin)
        .output()
        .expect("run native harness");
    assert!(native_run.status.success());

    fs::write(
        out.join("runner.py"),
        r#"import cairn_verified as k
for v in [-10, -1, 0, 1, 2147483647]:
    for m in (k.PyIdentMode.A, k.PyIdentMode.B):
        print(k.py_ident_tricky(v, m))
"#,
    )
    .unwrap();
    let py = find_tool("python3", &["/usr/bin", "/opt/homebrew/bin"]);
    let py_run = Command::new(&py)
        .arg(out.join("runner.py"))
        .current_dir(out)
        .output()
        .expect("run python harness");
    assert!(
        py_run.status.success(),
        "python harness failed:\n{}",
        String::from_utf8_lossy(&py_run.stderr)
    );
    assert_eq!(
        String::from_utf8(py_run.stdout).unwrap(),
        String::from_utf8(native_run.stdout).unwrap(),
        "Python emitter output must match native C for reserved `_`/`_cairn_m_1` identifiers"
    );
}

#[test]
fn inproc_oracle_matches_native_oracle_across_all_4_backends_on_64bit_corners() {
    let src = r#"
unit parity.corners v1

type Kind = Alpha | Beta | Gamma
type Packet = { z_flag: bool, kind: Kind, amount: i64, code: i32 }

op mul_div_pair(a: i64, b: i64, c: i64) -> Packet
  budget auto
{
  let fl: i64 = i64_mul_div_floor(a, b, c);
  let cl: i64 = i64_mul_div_ceil(a, b, c);
  let k: Kind = Kind.Alpha;
  if fl != cl {
    k = Kind.Beta;
  } else {
    if fl < 0i64 {
      k = Kind.Gamma;
    }
  }
  return Packet { z_flag: c < 0i64, kind: k, amount: fl + cl, code: i32(a / c) };
}

op div_rem_i32(x: i32, d: i32) -> i32
  budget auto
{
  let acc: i32 = x / d;
  repeat 2 {
    acc = acc + (x % d);
  }
  return acc;
}

op id_kind(k: Kind, p: Packet) -> Packet
  budget auto
{
  let bonus: i64 = 0i64;
  match k {
    Kind.Alpha => { bonus = p.amount % 7i64; }
    Kind.Beta => { bonus = p.amount / -3i64; }
    _ => { bonus = i64(p.code); }
  }
  return Packet { amount: p.amount + bonus, ..p };
}
"#;
    let (tmp, report) = build_all("inproc_vs_native_corners", src);
    let out_dir = tmp.path().join("out");
    let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
    let rs_src = fs::read_to_string(out_dir.join("cairn_verified.rs")).expect("read rs");
    let go_src = fs::read_to_string(out_dir.join("cairn_verified.go")).expect("read go");
    let ts_src = fs::read_to_string(out_dir.join("cairn_verified.ts")).expect("read ts");
    let py_src = fs::read_to_string(out_dir.join("cairn_verified.py")).expect("read py");
    let sources = cairn::diff_oracle::EmittedSources {
        rust: Some(&rs_src),
        go: Some(("policy", &go_src)),
        ts: Some(&ts_src),
        py: Some(&py_src),
    };
    let native_report = cairn::diff_oracle::verify_emitted_parity_with_sources(
        &prog,
        &out_dir,
        &report.archive_path,
        &report.header_path,
        &sources,
    )
    .expect("native oracle parity across all 4 backends");
    let inproc_dir = TempDir::new("inproc_only_corners");
    let inproc_report =
        cairn::diff_oracle::verify_emitted_parity_inproc(&prog, inproc_dir.path(), &sources)
            .expect("inproc oracle parity across all 4 backends");
    assert_eq!(native_report.ops_checked, inproc_report.ops_checked);
    assert_eq!(
        native_report.vectors_per_backend,
        inproc_report.vectors_per_backend
    );
    assert!(
        inproc_report.checked_rust
            && inproc_report.checked_go
            && inproc_report.checked_ts
            && inproc_report.checked_py
    );

    // Prove the new i64 and i32 corner anchors are actually exercised.
    let anchor_src = r#"
unit anchor.probe v1
op echo64(x: i64) -> i64
  budget auto
{
  return x;
}
op div32(x: i32) -> i32
  budget auto
{
  return x / 1;
}
"#;
    let anchor_prog = check_program(vec![parse_unit(anchor_src).expect("parse")]).expect("check");
    let anchor_py = emit_py_module(&anchor_prog).expect("emit py");
    let probe_dir = TempDir::new("anchor_probe");
    for val in [
        -2i64,
        2,
        i64::MIN / 2,
        i64::MAX / 2,
        1_000_000_000i64,
        -1_000_000_000i64,
    ] {
        let mutated =
            anchor_py.replacen("return x\n", &format!("return 0 if x == {val} else x\n"), 1);
        assert_ne!(mutated, anchor_py);
        let err = cairn::diff_oracle::verify_emitted_parity_inproc(
            &anchor_prog,
            probe_dir.path(),
            &cairn::diff_oracle::EmittedSources {
                rust: None,
                go: None,
                ts: None,
                py: Some(&mutated),
            },
        )
        .expect_err(&format!("i64 anchor {val} must be tested"));
        assert!(err.contains("DIFFERENTIAL ORACLE FAILED") && err.contains("backend: py"));
    }
    for val in [-2i32, 2, i32::MIN / 2, i32::MAX / 2] {
        let mutated = anchor_py.replacen(
            "return _cairn_i32_div(x, 1)",
            &format!("return 0 if x == {val} else _cairn_i32_div(x, 1)"),
            1,
        );
        assert_ne!(mutated, anchor_py);
        let err = cairn::diff_oracle::verify_emitted_parity_inproc(
            &anchor_prog,
            probe_dir.path(),
            &cairn::diff_oracle::EmittedSources {
                rust: None,
                go: None,
                ts: None,
                py: Some(&mutated),
            },
        )
        .expect_err(&format!("i32 anchor {val} must be tested"));
        assert!(err.contains("DIFFERENTIAL ORACLE FAILED") && err.contains("backend: py"));
    }
}

#[test]
fn go_emit_operator_spacing_is_gofmt_exact() {
    let src = r#"unit gofmt_spacing v1

type Pair = { sum: i64, prod: i64 }

op helper2(x: i64, y: i64) -> i64
  budget auto
{
  return x + y;
}

op helper1(x: i64) -> i64
  budget auto
{
  return x;
}

op helper_bool(ok: bool, x: i64) -> i64
  budget auto
{
  if ok { return x; }
  return 0i64;
}

op spacing_cases(a: i64, b: i64, c: i64, d: i32, e: i32) -> Pair
  budget auto
{
  let div64: i64 = (9223372036854775807i64 - a) / 1000i64;
  let rem32: i32 = (d + e) % (e + 1);
  let nested: i64 = helper2(a + b, c * a);
  let grouped: i64 = helper2((a + b) * c, helper1(a - b));
  let unary_sub: i64 = helper2(a - -b, a + -b);
  let bool_arg: i64 = helper_bool(a == b && c < a, a + b);
  let chain: i64 = a * b * c;
  let top_grouped: i64 = (a + b) * c;
  let embedded: i64 = helper1(a + b) + chain;
  let single_call: i64 = helper1(a + b);
  let negated: i64 = -helper1(a + b);
  let paren_neg: i64 = helper2(-(a + b), a * -b);
  let minus_compact: i64 = helper2(a - -b * c, a + -b);
  let nested_call: i64 = helper1(helper2(a + b, c * a));
  let grouped_call: i64 = helper1((a + b) * c);
  if (a + b) * c == div64 {
    return Pair { sum: nested + grouped + unary_sub + bool_arg + i64(rem32) + paren_neg + minus_compact + nested_call + grouped_call, prod: negated + embedded + top_grouped + single_call };
  }
  return Pair { sum: div64 + i64(rem32) + paren_neg + minus_compact + nested_call + grouped_call, prod: nested + grouped + unary_sub + bool_arg + top_grouped + single_call };
}
"#;
    let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
    let go_src = cairn::go_emit::emit_go_module(&prog, "spacing").expect("emit go");
    assert!(
        go_src.contains("cairnI64Div(int64(9223372036854775807)-a, int64(1000))"),
        "expected gofmt-exact tight subtraction in cairnI64Div:\n{go_src}"
    );
    assert!(
        go_src.contains("cairnI32Rem(d+e, e+int32(1))"),
        "expected gofmt-exact tight addition in cairnI32Rem:\n{go_src}"
    );
    assert!(
        go_src.contains("a - -b"),
        "must preserve space before unary minus:\n{go_src}"
    );
    assert!(
        go_src.contains("(a+b)*c"),
        "expected tight grouped mul inside multi-arg call / comparison:\n{go_src}"
    );
    assert!(
        go_src.contains("a == b && c < a"),
        "comparison/logical operators stay spaced:\n{go_src}"
    );
    for fragment in [
        "(a+b, c*a)",
        "(a + b) * c",
        "a * b * c",
        "(a+b) + chain",
        "a+-b",
        "a*-b",
        "(-(a + b), a*-b)",
        "(a- -b*c, a+-b)",
        "Helper2(a+b, c*a))",
        "Helper1((a + b) * c)",
    ] {
        assert!(go_src.contains(fragment), "missing {fragment} in {go_src}");
    }
    if let Ok(mut child) = Command::new("gofmt")
        .arg("-d")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
    {
        use std::io::Write;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(go_src.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success(), "gofmt failed: {:?}", out);
        assert!(out.stderr.is_empty(), "gofmt wrote diagnostics: {:?}", out);
        assert!(
            out.stdout.is_empty(),
            "gofmt -d must be empty, got:\n{}\nsource:\n{go_src}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}
