//! Regression suite for Audit 143 PR 8A:
//! - P1-Sound-1: `c_typed_dummy` recursive struct population + unevaluated
//!   `.field` validation in `proof_semantics::Cx::parse_postfix`
//! - P2-Sound-3b: C99 `LL`/`ll` integer suffixes (while keeping unsigned
//!   suffixes fail-closed and rejecting `LLL`/malformed suffixes)
//! - P1-Sound-2 + P2-Perf-5: TypeScript shadowing liveness (no dead
//!   uninitialized `let x_1!: T;`, while preserving outer-live writes) and
//!   zero-clone `expr_is_i64_with`
//! - P2-Sound-3a + S7: SMT NIA->BV short-circuit on `TAUTOLOGICAL RULE:` and
//!   `SMT ENCODING ERROR:` and `format_witness` deduplication
//! - S8 + S9 + P2-Perf-5: shared `C_RESERVED_KEYWORDS`, struct equality LLVM
//!   lowering, and clone-free struct-spread desugaring.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use std::time::Instant;

use cairn::check::{ResolvedProgram, check_program};
use cairn::go_emit::emit_go_module;
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof_semantics::verify_proof_semantics;
use cairn::py_emit::emit_py_module;
use cairn::rust_emit::emit_rust_module;
use cairn::smt::{SmtSolver, verify_program_smt};
use cairn::ts_emit::emit_ts_module;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_audit143_{label}_{}_{id}",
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

fn parse_check(src: &str) -> ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

fn verify_one_c(ca: &str, c_source: &str) -> Result<(), String> {
    let prog = parse_check(ca);
    verify_proof_semantics(&prog, &BTreeSet::new(), &[c_source.as_bytes().to_vec()])
}

#[test]
fn p1_sound_1_unevaluated_struct_field_projection_valid_and_invalid() {
    let ca_cond_i64 = r#"unit sproj v1
type Pair = { a: i32, big: i64 }
op extern "c" pick as "ext_pick"(cond: bool, s: Pair, x: i32) -> i64
  budget mem <= 64B, steps <= 16
  rule when cond && s.big < 9223372036854775807i64 => out == s.big + 1i64
  rule when !cond => out == i64(x) + 1i64
"#;
    // Valid unevaluated struct field projection: when `cond == false` and
    // `x == INT32_MAX`, `s.big` is not evaluated, yet must project to `CType::I64`
    // so the conditional's usual-arithmetic common type is `int64_t` and `+ 1`
    // evaluates in 64-bit without 32-bit signed overflow or struct-vs-scalar error.
    let valid_ternary = r#"#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_sproj_Pair {
  int32_t a;
  int64_t big;
} cairn_sproj_Pair;
int64_t ext_pick(bool cond, cairn_sproj_Pair s, int32_t x) {
  if (cond && s.big == 9223372036854775807LL) return s.big;
  return (cond ? s.big : x) + 1;
}
"#;
    verify_one_c(ca_cond_i64, valid_ternary)
        .expect("valid unevaluated `cond ? s.big : x` must verify cleanly");

    // Valid unevaluated struct field projection inside short-circuited `&&` / `||`
    // and struct-returning C helper call.
    let ca_short_circuit = r#"unit sproj2 v1
type Boxed = { a: i32, ok: bool }
op extern "c" check_sc as "ext_sc"(s: Boxed) -> i32
  budget mem <= 64B, steps <= 16
  rule when true => out == s.a
"#;
    let valid_sc = r#"#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_sproj2_Boxed {
  int32_t a;
  bool ok;
} cairn_sproj2_Boxed;
static cairn_sproj2_Boxed id_box(cairn_sproj2_Boxed s) { return s; }
int32_t ext_sc(cairn_sproj2_Boxed s) {
  bool b1 = false && (s.a + 1 > 0);
  bool b2 = true || (id_box(s).a + 1 > 0);
  return (!b1 && b2) ? s.a : 0;
}
"#;
    verify_one_c(ca_short_circuit, valid_sc)
        .expect("valid short-circuited struct projections must verify cleanly");

    // Fail-closed: `.ghost_field` on a scalar in an unevaluated `&&` RHS.
    let bad_scalar_and = r#"#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_sproj2_Boxed {
  int32_t a;
  bool ok;
} cairn_sproj2_Boxed;
int32_t ext_sc(cairn_sproj2_Boxed s) {
  bool b = false && (123).ghost_field;
  return b ? 0 : s.a;
}
"#;
    let err = verify_one_c(ca_short_circuit, bad_scalar_and)
        .expect_err("unevaluated `(123).ghost_field` must fail closed");
    assert!(
        err.contains("non-struct"),
        "expected non-struct error, got: {err}"
    );

    // Fail-closed: nonexistent field in unevaluated ternary branch.
    let bad_ternary_field = r#"#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_sproj2_Boxed {
  int32_t a;
  bool ok;
} cairn_sproj2_Boxed;
int32_t ext_sc(cairn_sproj2_Boxed s) {
  return true ? s.a : s.nonexistent;
}
"#;
    let err = verify_one_c(ca_short_circuit, bad_ternary_field)
        .expect_err("unevaluated `s.nonexistent` must fail closed");
    assert!(
        err.contains("unknown C struct field `nonexistent`"),
        "expected unknown field error, got: {err}"
    );

    // Fail-closed: nonexistent field on struct returned by helper in unevaluated `||`.
    let bad_helper_or = r#"#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_sproj2_Boxed {
  int32_t a;
  bool ok;
} cairn_sproj2_Boxed;
static cairn_sproj2_Boxed id_box(cairn_sproj2_Boxed s) { return s; }
int32_t ext_sc(cairn_sproj2_Boxed s) {
  bool b = true || (id_box(s).missing > 0);
  return b ? s.a : 0;
}
"#;
    let err = verify_one_c(ca_short_circuit, bad_helper_or)
        .expect_err("unevaluated `id_box(s).missing` must fail closed");
    assert!(
        err.contains("unknown C struct field `missing`"),
        "expected unknown field error, got: {err}"
    );
}

#[test]
fn p2_sound_3b_c99_integer_suffixes() {
    let ca_i64 = r#"unit csuffix v1
op extern "c" f as "ext_ll"(x: i32) -> i64
  budget mem <= 64B, steps <= 16
  rule when x == 0 => out == 1000000000000i64
  rule when x == 1 => out == -9223372036854775808i64
  rule when x == 2 => out == 9223372036854775807i64
"#;
    // Standard C99 signed `LL` and `ll` suffixes (including hex and INT64_MIN
    // spelling emitted by Cairn's own verify.rs) must be accepted.
    let valid_ll = r#"#include <stdint.h>
int64_t ext_ll(int32_t x) {
  if (x == 0) return 1000000000000ll;
  if (x == 1) return (-9223372036854775807LL - 1LL);
  if (x == 2) return 0x7FFFFFFFFFFFFFFFLL;
  return 0LL;
}
"#;
    verify_one_c(ca_i64, valid_ll).expect("standard C99 LL/ll suffixes must verify");

    // Malformed / invalid suffixes must fail closed.
    for bad_lit in ["1LLL", "1lll", "1lL", "1Ll", "1LLx"] {
        let src =
            format!("#include <stdint.h>\nint64_t ext_ll(int32_t x) {{ return {bad_lit}; }}\n");
        let err = verify_one_c(ca_i64, &src)
            .expect_err(&format!("malformed suffix `{bad_lit}` must fail closed"));
        assert!(
            err.contains("invalid C integer suffix"),
            "expected invalid suffix diagnostic for `{bad_lit}`, got: {err}"
        );
    }

    // Unsigned suffixes (including `ULL` / `LLU`) must remain fail-closed because
    // the C semantic interpreter models signed i32/i64 only (`-1 < 0ULL` is false in C).
    for uns_lit in ["0u", "0U", "0UL", "0ULL", "0LLU", "0ull", "0llu"] {
        let src = format!(
            "#include <stdint.h>\nint64_t ext_ll(int32_t x) {{ return (-1 < {uns_lit}) ? 1LL : 0LL; }}\n"
        );
        let err = verify_one_c(ca_i64, &src)
            .expect_err(&format!("unsigned suffix `{uns_lit}` must fail closed"));
        assert!(
            err.contains("unsigned C integer suffix"),
            "expected unsigned suffix diagnostic for `{uns_lit}`, got: {err}"
        );
    }
}

#[test]
fn p1_sound_2_ts_shadowing_liveness_and_i64_field_emit() {
    let src = r#"unit tsshadow v1
type Acc = { v: i64, tag: i32 }

op dead_shadow(cond: bool, x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when true => out == x
{
  if cond {
    let x: i32 = 2;
    x = 3;
  }
  return x;
}

op live_inner_to_outer(cond: bool, c2: bool) -> i32
  budget mem <= 0B, steps <= 16
  rule when cond && c2 => out == 1
  rule when cond && !c2 => out == 2
  rule when !cond => out == 9
{
  let y: i32 = 9;
  if cond {
    let x: i32 = 0;
    if c2 {
      x = 1;
    } else {
      x = 2;
    }
    y = x;
  }
  return y;
}

op bump_i64_field(a: Acc, delta: i64) -> Acc
  budget mem <= 0B, steps <= 16
  rule when delta == 0i64 => out == a
{
  return Acc { v: a.v + delta, ..a };
}
"#;
    let prog = parse_check(src);
    let ts = emit_ts_module(&prog).expect("emit_ts_module");

    // 1. `dead_shadow` must NOT emit a dead uninitialized `let x_1!: number;`.
    let dead_fn_start = ts
        .find("export function tsshadow_dead_shadow")
        .expect("dead_shadow fn");
    let live_fn_start = ts
        .find("export function tsshadow_live_inner_to_outer")
        .expect("live_inner_to_outer fn");
    let dead_fn_body = &ts[dead_fn_start..live_fn_start];
    assert!(
        !dead_fn_body.contains("!:"),
        "dead shadowed local must not emit uninitialized `let ...!:`:\n{dead_fn_body}"
    );
    assert!(
        !dead_fn_body.contains("let x_1"),
        "dead shadowed local must be completely elided:\n{dead_fn_body}"
    );

    // 2. `live_inner_to_outer` MUST still declare `let x!: number;` so the
    //    inner branch writes feeding outer `y` remain valid TypeScript.
    let bump_fn_start = ts
        .find("export function tsshadow_bump_i64_field")
        .expect("bump_i64_field fn");
    let live_fn_body = &ts[live_fn_start..bump_fn_start];
    assert!(
        live_fn_body.contains("let x!: number;"),
        "live inner local written in branches and read into outer `y` must keep declaration:\n{live_fn_body}"
    );

    // 3. `bump_i64_field` must recognize `a.v` as i64 via `expr_is_i64_with`.
    let bump_fn_body = &ts[bump_fn_start..];
    assert!(
        bump_fn_body.contains("BigInt.asIntN(64,"),
        "i64 struct field arithmetic must lower to 64-bit BigInt:\n{bump_fn_body}"
    );

    // 4. If Node with native TS execution is available, execute all three ops.
    if let Ok(ver) = Command::new("node").arg("--version").output()
        && ver.status.success()
    {
        let tmp = TempDir::new("ts_shadow");
        let ts_path = tmp.path().join("mod.ts");
        let runner_path = tmp.path().join("run.mjs");
        fs::write(&ts_path, &ts).expect("write ts");
        fs::write(
            &runner_path,
            "import * as m from './mod.ts';\n\
             if (m.tsshadow_dead_shadow(true, 42) !== 42) throw new Error('dead_shadow');\n\
             if (m.tsshadow_live_inner_to_outer(true, true) !== 1) throw new Error('live tt');\n\
             if (m.tsshadow_live_inner_to_outer(true, false) !== 2) throw new Error('live tf');\n\
             if (m.tsshadow_live_inner_to_outer(false, true) !== 9) throw new Error('live ft');\n\
             const r = m.tsshadow_bump_i64_field({ v: 10n, tag: 7 }, 5n);\n\
             if (r.v !== 15n || r.tag !== 7) throw new Error('bump_i64_field');\n",
        )
        .expect("write runner");
        let out = Command::new("node")
            .arg(&runner_path)
            .output()
            .expect("run node");
        assert!(
            out.status.success(),
            "generated TS failed under node:\nstdout: {}\nstderr: {}\nTS:\n{ts}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[cfg(unix)]
#[test]
fn p2_sound_3a_smt_nia_short_circuits_tautology_and_encoding_error() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new("smt_shortcircuit");
    let count_path = tmp.path().join("calls.log");
    let solver_path = tmp.path().join("z3");
    // Fake z3 records every invocation and returns:
    //   soundness = unsat, vacuity = sat, tautology = unsat -> TAUTOLOGICAL RULE
    let script = format!(
        "#!/bin/sh\nif [ \"$1\" != \"--version\" ]; then echo call >> '{}'; fi\ncat >/dev/null\nprintf 'unsat\\nsat\\nunsat\\n'\n",
        count_path.display()
    );
    fs::write(&solver_path, script).expect("write fake z3");
    let mut perms = fs::metadata(&solver_path).expect("stat").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&solver_path, perms).expect("chmod");
    let solver = SmtSolver {
        name: "z3",
        path: solver_path,
    };

    // Non-LIA op (variable multiplication `a * b`) with a rule that our fake z3
    // classifies as TAUTOLOGICAL RULE. NIA must short-circuit without retrying BV.
    let taut_prog = parse_check(
        r#"unit nia_taut v1
op mul_taut(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when a > 0 => (out + 1) - 1 == out
{
  return a * b;
}
"#,
    );
    let err = verify_program_smt(&taut_prog, &solver).expect_err("tautological NIA rule must fail");
    assert!(
        err.contains("TAUTOLOGICAL RULE:"),
        "expected TAUTOLOGICAL RULE error, got: {err}"
    );
    let calls = fs::read_to_string(&count_path)
        .expect("read call log")
        .lines()
        .count();
    assert_eq!(
        calls, 1,
        "TAUTOLOGICAL RULE in NIA must NOT fall back to QF_BV (expected 1 z3 call, got {calls})"
    );

    // Non-LIA op that hits MAX_SMT_REPEAT_UNROLL -> SMT ENCODING ERROR.
    // NIA must short-circuit immediately with 0 additional z3 calls.
    let _ = fs::remove_file(&count_path);
    let enc_prog = parse_check(
        r#"unit nia_enc v1
op big_loop(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 5000
  rule when a == 0 => out == 0
{
  let acc: i32 = a * b;
  repeat 1025 {
    acc = acc + 0;
  }
  return acc;
}
"#,
    );
    let err = verify_program_smt(&enc_prog, &solver)
        .expect_err("over-bound repeat must fail with SMT ENCODING ERROR");
    assert!(
        err.contains("SMT ENCODING ERROR:"),
        "expected SMT ENCODING ERROR, got: {err}"
    );
    assert!(
        !count_path.exists(),
        "SMT ENCODING ERROR in NIA must NOT invoke z3 or fall back to QF_BV"
    );
}

#[test]
fn s8_s9_llvm_struct_eq_and_shared_c_keywords() {
    let prog = parse_check(
        r#"unit kwstruct v1
type Kw = { int: i32, _Alignas: bool, NULL: i64 }
op same(a: Kw, b: Kw) -> bool
  budget mem <= 0B, steps <= 16
  rule when a == b => out == true
{
  let c: Kw = Kw { int: a.int, ..a };
  return (a == c) && (a == b || b != c);
}
"#,
    );
    let hdr = emit_c_header(&prog);
    for escaped in ["cairn_k_int", "cairn_k__Alignas", "cairn_k_NULL"] {
        assert!(
            hdr.contains(escaped),
            "expected shared C_RESERVED_KEYWORDS escaping `{escaped}` in header:\n{hdr}"
        );
    }
    let ir = emit_llvm_ir(&prog, EmitMode::Release);
    assert!(
        ir.contains("extractvalue") && ir.contains("phi i1"),
        "expected struct equality extractvalue and short-circuit phi i1 in LLVM IR:\n{ir}"
    );
}

#[test]
fn pr8b_all_four_emitters_shadowing_liveness_and_no_unused_mut() {
    let src = r#"unit shadow4 v1

op dead_shadow(cond: bool, x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when true => out == x
{
  if cond {
    let x: i32 = 2;
    x = 3;
  }
  return x;
}

op live_inner_to_outer(cond: bool, c2: bool) -> i32
  budget mem <= 0B, steps <= 16
  rule when cond && c2 => out == 1
  rule when cond && !c2 => out == 2
  rule when !cond => out == 9
{
  let y: i32 = 9;
  if cond {
    let x: i32 = 0;
    if c2 {
      x = 1;
    } else {
      x = 2;
    }
    y = x;
  }
  return y;
}

op outer_write_before_dead_shadow(cond: bool) -> i32
  budget mem <= 0B, steps <= 16
  rule when cond => out == 7
  rule when !cond => out == 5
{
  let x: i32 = 5;
  if cond {
    x = 7;
    let x: i32 = 99;
    x = 100;
  }
  return x;
}

op early_return_branch(cond: bool) -> i32
  budget mem <= 0B, steps <= 16
  rule when cond => out == 1
  rule when !cond => out == 2
{
  let x: i32 = 0;
  if cond {
    x = 1;
    return x;
  }
  x = 2;
  return x;
}

op same_block_shadow(c: bool) -> i32
  budget mem <= 0B, steps <= 16
  rule when c => out == 21
  rule when !c => out == 22
{
  let x: i32 = 0;
  if c {
    x = 1;
  } else {
    x = 2;
  }
  let y: i32 = x;
  let x: i32 = 10;
  x = 20;
  return y + x;
}
"#;
    let prog = parse_check(src);
    let rs = emit_rust_module(&prog).expect("emit_rust_module");
    let go = emit_go_module(&prog, "shadow4").expect("emit_go_module");
    let py = emit_py_module(&prog).expect("emit_py_module");
    let ts = emit_ts_module(&prog).expect("emit_ts_module");

    // `dead_shadow` must elide the dead shadowed local in Rust and Go too.
    let rs_dead_start = rs
        .find("pub fn shadow4_dead_shadow")
        .expect("rust dead_shadow");
    let rs_live_start = rs
        .find("pub fn shadow4_live_inner_to_outer")
        .expect("rust live_inner_to_outer");
    assert!(
        !rs[rs_dead_start..rs_live_start].contains("let "),
        "Rust dead_shadow must elide dead shadowed `let`:\n{}",
        &rs[rs_dead_start..rs_live_start]
    );
    let go_dead_start = go.find("func Shadow4DeadShadow").expect("go dead_shadow");
    let go_live_start = go
        .find("func Shadow4LiveInnerToOuter")
        .expect("go live_inner_to_outer");
    assert!(
        !go[go_dead_start..go_live_start].contains("var "),
        "Go dead_shadow must elide dead shadowed `var`:\n{}",
        &go[go_dead_start..go_live_start]
    );

    // Compile and execute Rust under `-D warnings` (proves both soundness of
    // `live_inner_to_outer` and zero `unused_mut` on `early_return_branch`).
    let tmp = TempDir::new("shadow4");
    let rs_mod = tmp.path().join("shadow4.rs");
    let rs_main = tmp.path().join("main.rs");
    let rs_bin = tmp.path().join("runner");
    fs::write(&rs_mod, &rs).expect("write rs mod");
    fs::write(
        &rs_main,
        "mod shadow4;\nfn main() {\n\
         assert_eq!(shadow4::shadow4_dead_shadow(true, 42), 42);\n\
         assert_eq!(shadow4::shadow4_live_inner_to_outer(true, true), 1);\n\
         assert_eq!(shadow4::shadow4_live_inner_to_outer(true, false), 2);\n\
         assert_eq!(shadow4::shadow4_live_inner_to_outer(false, true), 9);\n\
         assert_eq!(shadow4::shadow4_outer_write_before_dead_shadow(true), 7);\n\
         assert_eq!(shadow4::shadow4_outer_write_before_dead_shadow(false), 5);\n\
         assert_eq!(shadow4::shadow4_early_return_branch(true), 1);\n\
         assert_eq!(shadow4::shadow4_early_return_branch(false), 2);\n\
         assert_eq!(shadow4::shadow4_same_block_shadow(true), 21);\n\
         assert_eq!(shadow4::shadow4_same_block_shadow(false), 22);\n\
         }\n",
    )
    .expect("write rs main");
    let compile = Command::new("rustc")
        .args(["--edition=2024", "-D", "warnings", "-o"])
        .arg(&rs_bin)
        .arg(&rs_main)
        .output()
        .expect("run rustc");
    assert!(
        compile.status.success(),
        "rustc -D warnings failed:\n{}\nRS:\n{rs}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(&rs_bin).output().expect("run rs bin");
    assert!(run.status.success(), "rust runner failed");

    // Compile and execute Go if available.
    if let Ok(ver) = Command::new("go").arg("version").output()
        && ver.status.success()
    {
        let go_dir = tmp.path().join("gomod");
        fs::create_dir_all(&go_dir).expect("mkdir go_dir");
        fs::write(go_dir.join("go.mod"), "module shadow4\n\ngo 1.21\n").expect("write go.mod");
        fs::write(go_dir.join("shadow4.go"), &go).expect("write shadow4.go");
        fs::write(
            go_dir.join("shadow4_test.go"),
            "package shadow4\nimport \"testing\"\nfunc TestShadow4(t *testing.T) {\n\
             if Shadow4DeadShadow(true, 42) != 42 { t.Fatal(\"dead\") }\n\
             if Shadow4LiveInnerToOuter(true, true) != 1 { t.Fatal(\"live_tt\") }\n\
             if Shadow4LiveInnerToOuter(true, false) != 2 { t.Fatal(\"live_tf\") }\n\
             if Shadow4LiveInnerToOuter(false, true) != 9 { t.Fatal(\"live_ft\") }\n\
             if Shadow4OuterWriteBeforeDeadShadow(true) != 7 { t.Fatal(\"ow_t\") }\n\
             if Shadow4OuterWriteBeforeDeadShadow(false) != 5 { t.Fatal(\"ow_f\") }\n\
             if Shadow4EarlyReturnBranch(true) != 1 { t.Fatal(\"er_t\") }\n\
             if Shadow4EarlyReturnBranch(false) != 2 { t.Fatal(\"er_f\") }\n\
             if Shadow4SameBlockShadow(true) != 21 { t.Fatal(\"sb_t\") }\n\
             if Shadow4SameBlockShadow(false) != 22 { t.Fatal(\"sb_f\") }\n\
             }\n",
        )
        .expect("write go test");
        let go_run = Command::new("go")
            .args(["test", "."])
            .env("CGO_ENABLED", "0")
            .current_dir(&go_dir)
            .output()
            .expect("run go test");
        assert!(
            go_run.status.success(),
            "go test failed:\nstdout: {}\nstderr: {}\nGO:\n{go}",
            String::from_utf8_lossy(&go_run.stdout),
            String::from_utf8_lossy(&go_run.stderr)
        );
    }

    // Execute Python if available.
    if let Ok(ver) = Command::new("python3").arg("--version").output()
        && ver.status.success()
    {
        let py_path = tmp.path().join("shadow4.py");
        fs::write(&py_path, &py).expect("write py");
        let py_run = Command::new("python3")
            .args([
                "-c",
                "import sys; sys.path.insert(0, sys.argv[1]); import shadow4 as m; \
                 assert m.shadow4_dead_shadow(True, 42) == 42; \
                 assert m.shadow4_live_inner_to_outer(True, True) == 1; \
                 assert m.shadow4_live_inner_to_outer(True, False) == 2; \
                 assert m.shadow4_live_inner_to_outer(False, True) == 9; \
                 assert m.shadow4_outer_write_before_dead_shadow(True) == 7; \
                 assert m.shadow4_outer_write_before_dead_shadow(False) == 5; \
                 assert m.shadow4_early_return_branch(True) == 1; \
                 assert m.shadow4_early_return_branch(False) == 2; \
                 assert m.shadow4_same_block_shadow(True) == 21; \
                 assert m.shadow4_same_block_shadow(False) == 22",
            ])
            .arg(tmp.path())
            .output()
            .expect("run python3");
        assert!(
            py_run.status.success(),
            "python3 failed:\n{}\nPY:\n{py}",
            String::from_utf8_lossy(&py_run.stderr)
        );
    }

    // Execute TS if node is available.
    if let Ok(ver) = Command::new("node").arg("--version").output()
        && ver.status.success()
    {
        let ts_path = tmp.path().join("shadow4.ts");
        let js_path = tmp.path().join("check.mjs");
        fs::write(&ts_path, &ts).expect("write ts");
        fs::write(
            &js_path,
            "import * as m from './shadow4.ts';\n\
             const eq = (a, b, k) => { if (a !== b) throw new Error(`${k}: ${a} !== ${b}`); };\n\
             eq(m.shadow4_dead_shadow(true, 42), 42, 'dead');\n\
             eq(m.shadow4_live_inner_to_outer(true, true), 1, 'live_tt');\n\
             eq(m.shadow4_live_inner_to_outer(true, false), 2, 'live_tf');\n\
             eq(m.shadow4_live_inner_to_outer(false, true), 9, 'live_ft');\n\
             eq(m.shadow4_outer_write_before_dead_shadow(true), 7, 'ow_t');\n\
             eq(m.shadow4_outer_write_before_dead_shadow(false), 5, 'ow_f');\n\
             eq(m.shadow4_early_return_branch(true), 1, 'er_t');\n\
             eq(m.shadow4_early_return_branch(false), 2, 'er_f');\n\
             eq(m.shadow4_same_block_shadow(true), 21, 'sb_t');\n\
             eq(m.shadow4_same_block_shadow(false), 22, 'sb_f');\n",
        )
        .expect("write ts runner");
        let ts_run = Command::new("node")
            .arg(&js_path)
            .output()
            .expect("run node");
        assert!(
            ts_run.status.success(),
            "node failed:\n{}\nTS:\n{ts}",
            String::from_utf8_lossy(&ts_run.stderr)
        );
    }
}

#[test]
fn pr8b_deep_nested_if_liveness_is_linear_across_all_emitters() {
    // Depth-20 nested `if`/`else` with `let` bindings at every level:
    // under the old O(K^2 * 2^D) `compute_stmts_liveness` + `max_live_writes`,
    // this would blow up into millions of redundant AST traversals.
    let mut src = String::from(
        "unit deep_live v1\nop nested(x: i32) -> i32\n  budget mem <= 0B, steps <= 1000\n  rule when x == 0 => out == 20\n{\n  let acc: i32 = 0;\n",
    );
    let depth = 20usize;
    for d in 0..depth {
        src.push_str(&format!(
            "  let t{d}: i32 = x + {d};\n  if t{d} >= 0 {{\n    acc = acc + 1;\n"
        ));
    }
    src.push_str("    return acc;\n");
    for _ in 0..depth {
        src.push_str("  } else {\n    acc = acc + 2;\n  }\n");
    }
    src.push_str("  return acc;\n}\n");

    let prog = parse_check(&src);
    let start = Instant::now();
    let rs = emit_rust_module(&prog).expect("emit rust");
    let go = emit_go_module(&prog, "deeplive").expect("emit go");
    let py = emit_py_module(&prog).expect("emit py");
    let ts = emit_ts_module(&prog).expect("emit ts");
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 2,
        "all 4 emitters on depth-{depth} nested if must stay linear (took {elapsed:?})"
    );
    assert!(rs.contains("deep_live_nested"));
    assert!(go.contains("DeepLiveNested"));
    assert!(py.contains("deep_live_nested"));
    assert!(ts.contains("deep_live_nested"));
}
