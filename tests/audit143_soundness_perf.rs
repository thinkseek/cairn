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

use cairn::check::{ResolvedProgram, check_program};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof_semantics::verify_proof_semantics;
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
        "#!/bin/sh\necho call >> '{}'\ncat >/dev/null\nprintf 'unsat\\nsat\\nunsat\\n'\n",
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
