//! Proof-soundness hardening tests:
//! 1. SMT Vacuity Check: contradictory / unreachable `when` preconditions MUST fail closed.
//! 2. Cross-backend Differential Oracle (`--verify-emitted`): LLVM/C vs Rust vs Go bit-exact parity,
//!    including negative tests proving tampered Rust or Go emitters are caught immediately.
//! 3. Mutation Soundness: injected logic bugs MUST be killed by Z3 with exact counterexamples.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::diff_oracle::verify_emitted_parity;
use cairn::go_emit::emit_go_module;
use cairn::parser::parse_unit;
use cairn::rust_emit::emit_rust_module;
use cairn::verify::{BuildOptions, EmitTargets, ExternPolicy, verify_and_build_with_targets};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p =
            std::env::temp_dir().join(format!("cairn_soundness_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

#[test]
fn smt_rejects_vacuous_contradictory_and_false_preconditions() {
    let dir = Scratch::new("vacuity");
    let cases = [
        (
            "contradictory.ca",
            r#"
unit demo.vacuous v1
op clamp(x: i64) -> i64
  budget mem <= 0B, steps <= 12
  trace  forbid io
  rule   when x > 10i64 && x < 5i64 => out == 999i64
{
  return x;
}
"#,
        ),
        (
            "literal_false.ca",
            r#"
unit demo.vacuous2 v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 12
  trace  forbid io
  rule   when false => out == 42
{
  return x;
}
"#,
        ),
    ];

    for (fname, src) in cases {
        let ca_path = dir.path().join(fname);
        let out_dir = dir.path().join(format!("out_{fname}"));
        fs::write(&ca_path, src).expect("write .ca");
        let out = Command::new(cairnc_bin())
            .env("CAIRN_REQUIRE_SMT", "1")
            .args([
                "build",
                ca_path.to_str().unwrap(),
                "--out",
                out_dir.to_str().unwrap(),
            ])
            .output()
            .expect("spawn cairnc");
        assert!(
            !out.status.success(),
            "{fname} unexpectedly passed vacuity check"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("VACUOUS RULE:"),
            "{fname} missing VACUOUS RULE diagnostic:\n{stderr}"
        );
        assert!(
            !out_dir.join("cairn.proof.json").exists(),
            "{fname} must not emit proof on vacuous rule"
        );
    }
}

const RICH_SRC: &str = r#"
unit demo.oracle v1

type Mode = Low | Mid | High
type Req = { mode: Mode, val: i64, flag: bool }
type Resp = { code: i32, adjusted: i64, capped: bool }

op eval(req: Req) -> Resp
  budget mem <= 0B, steps <= 32
  trace  forbid io
  rule   when req.mode == Mode.Low && req.val < 0i64 => out.adjusted == 0i64 && out.capped == true
  rule   when req.mode == Mode.High && req.val >= 100i64 => out.adjusted == 100i64 && out.capped == true
  rule   when req.mode == Mode.Mid => out.code == 2
{
  match req.mode {
    Mode.Low => {
      if req.val < 0i64 {
        return Resp { code: 1, adjusted: 0i64, capped: true };
      }
      return Resp { code: 1, adjusted: req.val, capped: false };
    }
    Mode.Mid => {
      let adj: i64 = req.val;
      if req.flag { adj = req.val / 2i64; }
      return Resp { code: 2, adjusted: adj, capped: false };
    }
    Mode.High => {
      if req.val >= 100i64 {
        return Resp { code: 3, adjusted: 100i64, capped: true };
      }
      return Resp { code: 3, adjusted: req.val, capped: false };
    }
  }
}
"#;

#[test]
fn verify_emitted_large_struct_vector_tables_match_rust_and_go() {
    let dir = Scratch::new("large_oracle");
    let mut src = String::from(
        "unit demo.stress v1
type Mode = Low | Mid | High
type Frame = { mode: Mode, value: i64, active: bool }
",
    );
    // 3 modes × 7 values × 2 flags × 7 deltas exceeds the boundary cap.
    // Each backend compares 12 × (96 boundary + 128 random) = 2,688 vectors.
    for i in 0..12 {
        src.push_str(&format!(
            r#"
op adjust_{i}(frame: Frame, delta: i64) -> Frame
  budget mem <= 32, steps <= 16
{{
  if frame.active && frame.mode != Mode.Low {{
    return Frame {{ value: frame.value + delta + {i}i64, ..frame }};
  }}
  return frame;
}}
"#
        ));
    }
    fs::write(dir.path().join("stress.ca"), src).unwrap();
    let out = Command::new(cairnc_bin())
        .current_dir(dir.path())
        .args([
            "build",
            "stress.ca",
            "--out",
            "out",
            "--emit-rust",
            "--emit-go",
            "--verify-emitted",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    for file in ["cairn_verified.rs", "cairn_verified.go", "cairn.proof.json"] {
        assert!(dir.path().join("out").join(file).is_file());
    }
}

#[test]
fn differential_oracle_passes_valid_and_catches_tampered_rust_and_go_emitters() {
    let dir = Scratch::new("diff_oracle");
    let ca_path = dir.path().join("oracle.ca");
    let out_dir = dir.path().join("out");
    fs::write(&ca_path, RICH_SRC).expect("write .ca");

    // 1. Clean CLI run with --verify-emitted must pass LLVM == Rust == Go.
    let cli = Command::new(cairnc_bin())
        .env("CAIRN_REQUIRE_SMT", "1")
        .args([
            "build",
            ca_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--emit-go",
            "--go-package",
            "oraclepkg",
            "--verify-emitted",
            "--json",
        ])
        .output()
        .expect("spawn cairnc");
    assert!(
        cli.status.success(),
        "valid --verify-emitted build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cli.stdout),
        String::from_utf8_lossy(&cli.stderr)
    );
    assert!(out_dir.join("cairn.proof.json").exists());
    assert!(out_dir.join("cairn_verified.rs").exists());
    assert!(out_dir.join("cairn_verified.go").exists());

    // 2. Programmatic tamper injection: corrupt Rust & Go emitted code (`>=` -> `>`)
    //    and prove the differential oracle catches BOTH immediately!
    let unit = parse_unit(RICH_SRC).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let tam_out = dir.path().join("tamper_base");
    let report = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: tam_out.clone(),
            extern_inputs: vec![],
            source_digests: vec![],
        },
        ExternPolicy::RequireReal,
        &EmitTargets {
            rust: true,
            go: true,
            go_package: Some("oraclepkg".into()),
            ..EmitTargets::default()
        },
    )
    .expect("base build");

    let clean_rs = emit_rust_module(&prog).expect("emit rust");
    let clean_go = emit_go_module(&prog, "oraclepkg").expect("emit go");

    let tampered_rs = clean_rs.replacen(">= 100i64", "> 100i64", 1);
    assert_ne!(tampered_rs, clean_rs, "must mutate rust artifact");
    let err_rs = verify_emitted_parity(
        &prog,
        &tam_out,
        &report.archive_path,
        &report.header_path,
        Some(&tampered_rs),
        None,
    )
    .expect_err("tampered rust must fail differential oracle");
    assert!(
        err_rs.contains("DIFFERENTIAL ORACLE FAILED") && err_rs.contains("backend: rust"),
        "unexpected rust error:\n{err_rs}"
    );

    let tampered_go = clean_go.replacen(">= int64(100)", "> int64(100)", 1);
    assert_ne!(tampered_go, clean_go, "must mutate go artifact");
    let err_go = verify_emitted_parity(
        &prog,
        &tam_out,
        &report.archive_path,
        &report.header_path,
        None,
        Some(("oraclepkg", &tampered_go)),
    )
    .expect_err("tampered go must fail differential oracle");
    assert!(
        err_go.contains("DIFFERENTIAL ORACLE FAILED") && err_go.contains("backend: go"),
        "unexpected go error:\n{err_go}"
    );
}

#[test]
fn mutation_soundness_kills_100_percent_of_injected_logic_bugs() {
    let dir = Scratch::new("mutation");
    let base = r#"
unit demo.mut v1

op clamp_margin(ttl: i64) -> i64
  budget mem <= 0B, steps <= 12
  trace  forbid io
  rule   when ttl <= 0i64 => out == 0i64
  rule   when ttl > 0i64 && ttl < 30000i64 => out == ttl / 3i64
  rule   when ttl >= 30000i64 => out == 10000i64
{
  if ttl <= 0i64 { return 0i64; }
  let m: i64 = ttl / 3i64;
  if m > 10000i64 { return 10000i64; }
  return m;
}
"#;
    let mutations = [
        ("neg_guard_off", "if ttl <= 0i64", "if ttl < -3i64"),
        ("cap_gt_to_ge", "if m > 10000i64", "if m > 10001i64"),
        ("div_3_to_4", "ttl / 3i64;", "ttl / 4i64;"),
        ("cap_val_off_by_1", "return 10000i64;", "return 9999i64;"),
    ];
    for (name, from, to) in mutations {
        let mutated = base.replacen(from, to, 1);
        assert_ne!(mutated, base, "mutation {name} had no effect");
        let ca = dir.path().join(format!("{name}.ca"));
        let out_dir = dir.path().join(format!("out_{name}"));
        fs::write(&ca, mutated).expect("write mutant");
        let out = Command::new(cairnc_bin())
            .env("CAIRN_REQUIRE_SMT", "1")
            .args([
                "build",
                ca.to_str().unwrap(),
                "--out",
                out_dir.to_str().unwrap(),
            ])
            .output()
            .expect("spawn cairnc");
        assert!(
            !out.status.success(),
            "SURVIVING MUTANT `{name}`: verifier failed to reject buggy implementation!"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("COUNTEREXAMPLE:"),
            "mutant `{name}` failed without COUNTEREXAMPLE:\n{stderr}"
        );
    }
}

#[test]
fn agent_ergonomics_tautology_go_collision_rule_calls_and_struct_spread() {
    let dir = Scratch::new("ergo");

    // 1. Tautological rules (`when out == ... => true` and `when out == ... => x == x`) must fail closed.
    for (tag, bad_assert, want_msg) in [
        ("lit_true", "true", "tautological rule"),
        ("sym_taut", "x == x", "TAUTOLOGICAL RULE:"),
    ] {
        let src = format!(
            r#"unit demo.{tag} v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when out == x => {bad_assert}
{{
  return x;
}}
"#
        );
        let ca = dir.path().join(format!("{tag}.ca"));
        let out_dir = dir.path().join(format!("out_{tag}"));
        fs::write(&ca, src).expect("write");
        let out = Command::new(cairnc_bin())
            .env("CAIRN_REQUIRE_SMT", "1")
            .args([
                "build",
                ca.to_str().unwrap(),
                "--out",
                out_dir.to_str().unwrap(),
            ])
            .output()
            .expect("spawn cairnc");
        assert!(!out.status.success(), "{tag} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(want_msg),
            "expected `{want_msg}` for {tag}, got:\n{stderr}"
        );
    }

    // 2. Combined test:
    //    - `op place_cost -> PlaceCost` collides in Go namespace -> disambiguated (`PlaceCostOp`)
    //    - `rule` calls pure helper op `effective_cap(req, cap)` -> works in both Z3 SMT & C verifier
    //    - `PlaceCost { charged: c, ..s }` struct update syntax -> works across LLVM, Rust, Go + diff oracle!
    let src = r#"unit demo.place v1

type PlaceCost = {
  charged: i64,
  spilled: bool,
  tag: i32
}

op effective_cap(req: i64, cap: i64) -> i64
  budget mem <= 0B, steps <= 8
  rule when cap <= 0i64 => out == req
  rule when cap > 0i64 && req > cap => out == cap
  rule when cap > 0i64 && req <= cap => out == req
{
  if cap <= 0i64 { return req; }
  if req > cap { return cap; }
  return req;
}

op place_cost(base: PlaceCost, req: i64, cap: i64) -> PlaceCost
  budget mem <= 64B, steps <= 32
  rule when req >= 0i64 => out.charged == effective_cap(req, cap)
  rule when req >= 0i64 => out.tag == base.tag
{
  let eff: i64 = effective_cap(req, cap);
  let sp: bool = cap > 0i64 && req > cap;
  return PlaceCost { charged: eff, spilled: sp, ..base };
}
"#;
    let ca = dir.path().join("place.ca");
    let out_dir = dir.path().join("out_place");
    fs::write(&ca, src).expect("write");
    let out = Command::new(cairnc_bin())
        .env("CAIRN_REQUIRE_SMT", "1")
        .args([
            "build",
            ca.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--emit-go",
            "--go-package",
            "placekernel",
            "--verify-emitted",
        ])
        .output()
        .expect("spawn cairnc");
    assert!(
        out.status.success(),
        "combined ergonomics test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let go_src = fs::read_to_string(out_dir.join("cairn_verified.go")).expect("read go");
    assert!(
        go_src.contains("type DemoPlacePlaceCost struct")
            && go_src.contains("func DemoPlacePlaceCostOp("),
        "expected Go type/op collision disambiguation:\n{go_src}"
    );
}
