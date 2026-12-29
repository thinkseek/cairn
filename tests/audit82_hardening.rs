//! Regression suite for Audit 82 core C proof-soundness findings (C proof
//! semantics, preprocessor fail-closed scanning, init scope, body validation,
//! and enum discriminant bounds).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, extern_symbol_defined_in_input, verify_proof_with_policy};
use cairn::proof_semantics::verify_proof_semantics;
use cairn::sha256::sha256_hex;
use cairn::verify::{BuildOptions, ExternPolicy, verify_and_build_with_policy};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            env::temp_dir().join(format!("cairn_audit82_{label}_{}_{id}", std::process::id()));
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

fn verify_c_inputs(ca: &str, inputs: &[&str]) -> Result<(), String> {
    let prog = parse_check(ca);
    let bytes: Vec<Vec<u8>> = inputs.iter().map(|s| s.as_bytes().to_vec()).collect();
    verify_proof_semantics(&prog, &BTreeSet::new(), &bytes)
}

fn verify_one(ca: &str, c_source: &str) -> Result<(), String> {
    verify_c_inputs(ca, &[c_source])
}

fn set_json_field(text: &str, key: &str, val: Json) -> String {
    let mut entries = parse_json(text).unwrap().as_object().unwrap().to_vec();
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.to_string(), val));
    }
    Json::Object(entries).to_json()
}

// ---------------------------------------------------------------------------
// P0-1: C typedef / struct / union / enum layouts are parsed and validated
// ---------------------------------------------------------------------------

#[test]
fn p0_1_c_typedef_struct_union_enum_layout_validation() {
    let struct_ca = r#"unit structcmp v1
type S = { a: i32, b: bool }
op extern "c" f as "ext_f"(s: S) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == s.a
"#;
    // Matching canonical C typedef struct layout is accepted.
    verify_one(
        struct_ca,
        r#"#include <stdint.h>
#include <stdbool.h>
typedef struct { int32_t a; bool b; } cairn_structcmp_S;
int32_t ext_f(cairn_structcmp_S s) { return s.a; }
"#,
    )
    .expect("matching C struct layout must verify");

    // Wrong scalar type, field order, and field name are rejected.
    for bad_body in [
        "typedef struct { int64_t a; bool b; } cairn_structcmp_S;",
        "typedef struct { int32_t b_field; bool b; } cairn_structcmp_S;",
        "typedef struct { bool b; int32_t a; } cairn_structcmp_S;",
        "typedef union { int32_t a; bool b; } cairn_structcmp_S;",
        "typedef enum { Low = 0 } cairn_structcmp_S;",
        "typedef int32_t cairn_structcmp_S;",
        "typedef struct { int64_t a; bool b; } RawBad; typedef RawBad cairn_structcmp_S;",
    ] {
        let src = format!(
            "#include <stdint.h>\n#include <stdbool.h>\n{bad_body}\nint32_t ext_f(cairn_structcmp_S s) {{ return s.a; }}\n"
        );
        verify_one(struct_ca, &src).expect_err(&format!(
            "incompatible C struct definition must fail: {bad_body}"
        ));
    }
    verify_one(
        struct_ca,
        "#include <stdint.h>\n#include <stdbool.h>\ntypedef struct { int32_t a; bool b; } RawS; typedef RawS cairn_structcmp_S;\nint32_t ext_f(cairn_structcmp_S s) { return s.a; }\n",
    )
    .expect("compatible raw struct alias must verify");
    // Direct `struct cairn_*` definition with a wrong layout is rejected even
    // if the typedef alias is omitted.
    let err = verify_one(
        struct_ca,
        "#include <stdint.h>\nstruct cairn_structcmp_S { int64_t a; bool b; };\nint32_t ext_f(cairn_structcmp_S s) { return s.a; }\n",
    )
    .expect_err("wrong direct struct tag layout must fail");
    assert!(
        err.contains("does not match") || err.contains("incompatible"),
        "unexpected error: {err}"
    );

    // Builtin type spellings cannot be rebound by typedef.
    for bad in [
        "typedef int64_t int32_t;",
        "typedef int64_t int64;",
        "typedef int64_t bool;",
        "typedef int32_t signed;",
        "typedef int32_t long;",
    ] {
        let src = format!(
            "#include <stdint.h>\n{bad}\nint32_t ext_f(cairn_structcmp_S s) {{ return s.a; }}\n"
        );
        let err = verify_one(struct_ca, &src).expect_err("builtin typedef rebind must fail");
        assert!(err.contains("builtin"), "unexpected error: {err}");
    }

    // Cairn enum definitions must be int32/enum-compatible, never struct/union/int64.
    let enum_ca = r#"unit enumcmp v1
type Mode = Low | High
op extern "c" f as "ext_f"(m: Mode) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0 || out == 1
"#;
    verify_one(
        enum_ca,
        "#include <stdint.h>\ntypedef enum { Low = 0, High = 1 } cairn_enumcmp_Mode;\nint32_t ext_f(cairn_enumcmp_Mode m) { return (int32_t)m; }\n",
    )
    .expect("matching C enum must verify");
    verify_one(
        enum_ca,
        "#include <stdint.h>\ntypedef int32_t cairn_enumcmp_Mode;\nint32_t ext_f(cairn_enumcmp_Mode m) { return m; }\n",
    )
    .expect("int32 typedef matching enum ABI must verify");
    for bad in [
        "typedef struct { int32_t x; } cairn_enumcmp_Mode;",
        "typedef union { int32_t x; } cairn_enumcmp_Mode;",
        "typedef int64_t cairn_enumcmp_Mode;",
        "typedef enum { Only = 0 } cairn_enumcmp_Mode;",
        "typedef enum { Low = 0, High = 9 } cairn_enumcmp_Mode;",
    ] {
        let src = format!(
            "#include <stdint.h>\n{bad}\nint32_t ext_f(cairn_enumcmp_Mode m) {{ return (int32_t)m; }}\n"
        );
        verify_one(enum_ca, &src)
            .expect_err(&format!("incompatible C enum definition must fail: {bad}"));
    }

    // C typedef aliases resolve to their underlying scalar ABI type.
    let alias_ca = r#"unit aliascmp v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    verify_one(
        alias_ca,
        "#include <stdint.h>\ntypedef int32_t myint;\nint32_t ext_f(myint x) { return x; }\n",
    )
    .expect("typedef alias for int32_t must verify");
}

// ---------------------------------------------------------------------------
// P0-2: C-to-C call-site prototypes are visible and compatible across TUs
// ---------------------------------------------------------------------------

#[test]
fn p0_2_c_call_site_prototypes_across_tus() {
    let ca = r#"unit prototest v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    // Old-style declaration `int64_t h();` is rejected.
    let err = verify_one(
        ca,
        "#include <stdint.h>\nint64_t h();\nint32_t ext_f(int32_t x) { return (int32_t)h() + 1; }\n",
    )
    .expect_err("old-style declaration must be rejected");
    assert!(err.contains("old-style"), "unexpected error: {err}");

    // Missing visible prototype for a call before the definition is rejected.
    let err = verify_one(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { return h(x) + 1; }\nstatic int32_t h(int32_t x) { return x; }\n",
    )
    .expect_err("missing visible prototype must be rejected");
    assert!(
        err.contains("prototype") || err.contains("unresolved"),
        "unexpected error: {err}"
    );

    // Compatible prototype + cross-TU definition verifies.
    verify_c_inputs(
        ca,
        &[
            "#include <stdint.h>\nint32_t h(int32_t);\nint32_t ext_f(int32_t x) { return h(x); }\n",
            "#include <stdint.h>\nint32_t h(int32_t x) { return x; }\n",
        ],
    )
    .expect("compatible cross-TU prototype/definition must verify");

    // Incompatible cross-TU prototype vs definition is rejected globally.
    let err = verify_c_inputs(
        ca,
        &[
            "#include <stdint.h>\nint32_t h(int32_t);\nint32_t ext_f(int32_t x) { return h(x) + 1; }\n",
            "#include <stdint.h>\nint64_t h(int32_t x) { return (int64_t)x; }\n",
        ],
    )
    .expect_err("incompatible cross-TU prototype/definition must fail");
    assert!(
        err.contains("incompatible") || err.contains("prototype"),
        "unexpected error: {err}"
    );

    // Prototype-driven argument/return conversion for i64 -> i32 works.
    let conv_ca = r#"unit protoconv v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x / 2
"#;
    verify_c_inputs(
        conv_ca,
        &[
            "#include <stdint.h>\nint32_t h(int64_t);\nint32_t ext_f(int32_t x) { return h(x); }\n",
            "#include <stdint.h>\nint32_t h(int64_t v) { return (int32_t)(v / 2); }\n",
        ],
    )
    .expect("prototype conversion must verify");

    // Calls to a declared-but-undefined external helper fail closed.
    let err = verify_one(
        ca,
        "#include <stdint.h>\nint32_t h(int32_t);\nint32_t ext_f(int32_t x) { return h(x) + 1; }\n",
    )
    .expect_err("undefined C call target must fail");
    assert!(
        err.contains("cannot find C definition") || err.contains("unresolved"),
        "unexpected error: {err}"
    );
}

// ---------------------------------------------------------------------------
// P0-3: local variables shadow type names in cast lookahead
// ---------------------------------------------------------------------------

#[test]
fn p0_3_local_shadowing_in_cast_lookahead() {
    let ca = r#"unit castshadow v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 6
"#;
    verify_one(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { int32_t bool = 5; return (bool) + 1; }\n",
    )
    .expect("local `bool` must shadow cast lookahead and evaluate to 6");
    verify_one(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { int32_t int32_t = 4; return (int32_t) + 2; }\n",
    )
    .expect("local named like a typedef must shadow cast lookahead");
}

// ---------------------------------------------------------------------------
// P0-4 / P2-4: unified preprocessor scanner rejects digraphs and all
// non-allowlisted / comment-adjacent / spliced directives
// ---------------------------------------------------------------------------

#[test]
fn p0_4_unified_directive_scanner_fail_closed() {
    let ca = r#"unit preproc v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    let good_body = "int32_t ext_f(int32_t x) { return 0; }\n";
    // Allowed includes remain accepted, including form-feed/vertical-tab/CRLF prefixes.
    for header in [
        "#include <stdint.h>\n",
        "\x0c#include <stdint.h>\n",
        "\x0b#include <stdint.h>\n",
        "#include <stdint.h>\r\n",
        "#include <stdint.h>\r",
        "/* leading comment */\n#include <stdint.h>\n",
        "#include <stdint.h> /* trailing */\n",
    ] {
        let src = format!("{header}{good_body}");
        verify_one(ca, &src).unwrap_or_else(|e| panic!("valid include must pass: {e}"));
    }
    let bad_directives = [
        "%:include <stdint.h>\n",
        "%:%:include <stdint.h>\n",
        "#define X 1\n",
        "#pragma once\n",
        "#undef X\n",
        "#/*x*/include <stdint.h>\n",
        "# /*x*/ include <stdint.h>\n",
        "\\\n#include <stdint.h>\n",
        "#\\\ninclude <stdint.h>\n",
        "#include \\\n<stdint.h>\n",
        "#if 0\nint32_t ext_g(int32_t x) { return 1; }\n#endif\n",
        "#include \"rename.h\"\n",
        "#include <stdlib.h>\n",
        "\x0c#define X 1\n",
        "int32_t ext_f(int32_t x) { return x %: 2; }\n",
        "int32_t ext_f(int32_t x) { /*\n*/ #include <stdint.h>\nreturn 0; }\n",
    ];
    for body in bad_directives {
        let src = format!("{body}{good_body}");
        verify_one(ca, &src).expect_err(&format!("directive/digraph must fail closed: {body:?}"));
        assert!(
            !extern_symbol_defined_in_input(src.as_bytes(), "ext_f"),
            "symbol scanner must reject: {body:?}"
        );
    }
    // `strip_preprocessor_inactive` path (used by symbol scanner) rejects digraphs too.
    let digraph_src = b"%:include <stdint.h>\nint32_t ext_f(int32_t x) { return 0; }\n";
    assert!(!extern_symbol_defined_in_input(digraph_src, "ext_f"));
    // Comments may contain directive-looking text and digraph text safely.
    let commented =
        b"/* #include <stdlib.h> %:include */\nint32_t ext_f(int32_t x) { return 0; }\n";
    assert!(extern_symbol_defined_in_input(commented, "ext_f"));
}

// ---------------------------------------------------------------------------
// P0-5 / P0-7 / P0-8: sound static traces + unconditional extern validation
// ---------------------------------------------------------------------------

#[test]
fn p0_5_extern_c_validation_unconditional_and_static_trace_soundness() {
    // P0-7/P0-5: rule-less, trace-less ExternC op still validates C body and
    // signature; putchar is rejected as an unresolved external call.
    let ruleless_ca = r#"unit extruleless v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
"#;
    let err = verify_one(
        ruleless_ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { return putchar(65) + x; }\n",
    )
    .expect_err("unresolved external C call must fail closed even without rules/traces");
    assert!(err.contains("putchar"), "unexpected error: {err}");

    // P0-7: wrong signature rejected even without rules/traces.
    let err = verify_one(
        ruleless_ca,
        "#include <stdint.h>\nint64_t ext_f(int32_t x) { return (int64_t)x; }\n",
    )
    .expect_err("rule-less extern op must still check C signature");
    assert!(
        err.contains("signature mismatch"),
        "unexpected error: {err}"
    );

    // P0-5: top-level `trace forbid io` on an ExternC op must not cause the
    // semantic/body validation to be skipped.
    let pure_ca = r#"unit extpure v1
op extern "c" pure_c as "c_pure"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
"#;
    let err = verify_one(
        pure_ca,
        "#include <stdint.h>\nint32_t c_pure(void) { return putchar(65); }\n",
    )
    .expect_err("forbid io ExternC op body with putchar must fail closed");
    assert!(err.contains("putchar"), "unexpected error: {err}");
    verify_one(
        pure_ca,
        "#include <stdint.h>\nint32_t c_pure(void) { return 0; }\n",
    )
    .expect("clean forbids-io ExternC body verifies");

    // Static trace proof must not accept a native caller of ExternC when the
    // callee self-exempts `forbid io`; semantic C validation must catch it.
    let caller_ca = r#"unit extcaller v1
op extern "c" pure_c as "c_pure"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
op run(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when x >= 0 => out >= 0
{
  return pure_c();
}
"#;
    let err = verify_one(
        caller_ca,
        "#include <stdint.h>\nint32_t c_pure(void) { return putchar(65); }\n",
    )
    .expect_err("native forbid io caller of ExternC must validate C body");
    assert!(err.contains("putchar"), "unexpected error: {err}");

    // ExternExec/ExternC reachable ops never get statically proven even when
    // rule-only for a huge compacted domain: fail closed rather than skip.
    let compact_caller = r#"unit extcompact v1
op extern "c" pure_c as "c_pure"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
op run(a: i32, b: i32, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32, i: i32, j: i32) -> i32
  budget mem <= 0B, steps <= 32
  trace forbid io
{
  return pure_c() + a + b + c + d + e + f + g + h + i + j;
}
"#;
    let err = verify_one(
        compact_caller,
        "#include <stdint.h>\nint32_t c_pure(void) { return 0; }\n",
    )
    .expect_err(
        "compacted trace contract with reachable ExternC must fail closed, not statically prove",
    );
    assert!(err.contains("compacted domain"), "unexpected error: {err}");

    // P0-8: a lex/parse error in any bound TU fails closed regardless of the
    // requested symbol.
    let ca = r#"unit extmulti v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    let err = verify_c_inputs(
        ca,
        &[
            "#include <stdint.h>\nint32_t ext_f(int32_t x) { return 0; }\n",
            "static int32_t broken( { ; @@@\n",
        ],
    )
    .expect_err("parse error in any bound C TU must fail closed");
    assert!(
        err.contains("semantic") || err.contains("unsupported") || err.contains("unterminated"),
        "unexpected error: {err}"
    );
    // Duplicate global definitions also fail closed via c_name_errors.
    let err = verify_c_inputs(
        ca,
        &[
            "#include <stdint.h>\nint32_t ext_f(int32_t x) { return 0; }\n",
            "#include <stdint.h>\nint32_t ext_f(int32_t x) { return 1; }\n",
        ],
    )
    .expect_err("duplicate C definition across TUs must fail closed");
    assert!(err.contains("duplicate"), "unexpected error: {err}");
}

// ---------------------------------------------------------------------------
// P0-6: extern_stubbed symbol defined in a bound extern input fails closed
// ---------------------------------------------------------------------------

#[test]
fn p0_6_stubbed_symbol_defined_in_bound_input_rejected() {
    let ca_src = r#"unit stubbedef v1
op extern "c" f as "stub_sym"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#;
    let tmp = TempDir::new("stubbedef");
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("stubbedef.ca");
    fs::write(&ca_path, ca_src).unwrap();
    let prog = parse_check(ca_src);
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("stubbedef.ca".into(), sha256_hex(ca_src.as_bytes()))],
        },
        ExternPolicy::AllowStubs,
    )
    .expect("stubbed proof must build");
    let c_src = "#include <stdint.h>\nint32_t stub_sym(int32_t x) { return x; }\n";
    fs::write(src_dir.join("stub_impl.c"), c_src).unwrap();
    let digest = sha256_hex(c_src.as_bytes());
    let mut proof = fs::read_to_string(&report.proof_path).unwrap();
    proof = set_json_field(
        &proof,
        "extern_inputs",
        Json::Array(vec![Json::Object(vec![
            ("path".into(), Json::String("stub_impl.c".into())),
            ("sha256".into(), Json::String(digest)),
        ])]),
    );
    fs::write(&report.proof_path, proof).unwrap();
    match verify_proof_with_policy(
        &report.proof_path,
        &out_dir,
        &src_dir,
        ExternPolicy::AllowStubs,
    )
    .unwrap()
    {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("stubbed symbol") && reason.contains("stub_sym"),
                "unexpected malformed reason: {reason}"
            );
        }
        other => panic!("stubbed symbol defined in input must fail closed, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// P1-6: local scope begins before initializer evaluation
// ---------------------------------------------------------------------------

#[test]
fn p1_6_local_shadow_initializer_fails_closed_uninitialized() {
    let ca = r#"unit initorder v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    let err = verify_one(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { int32_t y = 1; { int32_t y = y; return y; } }\n",
    )
    .expect_err("`int32_t y = y;` in inner scope must read uninitialized inner y");
    assert!(err.contains("uninitialized"), "unexpected error: {err}");
    verify_one(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { int32_t y = 1; { int32_t y = 2; return y - 2; } }\n",
    )
    .expect("valid inner shadow initializer must verify");
}

// ---------------------------------------------------------------------------
// P1-7: C function bodies are shared via Rc (no per-call 100k-token cloning)
// ---------------------------------------------------------------------------

#[test]
fn p1_7_large_c_body_no_per_call_clone() {
    let ca = r#"unit largec v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    let mut c_src = String::from("#include <stdint.h>\nint32_t ext_f(int32_t x) {\n");
    for i in 0..14_000 {
        c_src.push_str(&format!("  int32_t v{i} = x;\n"));
    }
    c_src.push_str("  return x;\n}\n");
    let start = std::time::Instant::now();
    verify_one(ca, &c_src).expect("large C body must still verify");
    assert!(
        start.elapsed().as_secs() < 20,
        "large C body verification took too long (per-call body cloning?)"
    );
}

// ---------------------------------------------------------------------------
// P1-8: unsupported C constructs rejected across entire body (untaken branches)
// ---------------------------------------------------------------------------

#[test]
fn p1_8_unsupported_c_constructs_rejected_in_untaken_branches() {
    let ca = r#"unit cconstructs v1
op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    for body in [
        "if (x == 1234567) { goto done; } return x;",
        "if (x == 1234567) { for (int32_t i = 0; i < 1; i = i + 1) { x = 1; } } return x;",
        "if (x == 1234567) { switch (x) { default: x = 1; } } return x;",
        "if (x == 1234567) { do { x = 1; } while (0); } return x;",
    ] {
        let src = format!("#include <stdint.h>\nint32_t ext_f(int32_t x) {{ {body} }}\n");
        let err = verify_one(ca, &src)
            .expect_err(&format!("unsupported construct must fail closed: {body}"));
        assert!(
            err.contains("cannot cover") || err.contains("unsupported"),
            "unexpected error: {err}"
        );
    }
}

// ---------------------------------------------------------------------------
// P2-3: C enum return discriminants validated against 0..variants.len()
// ---------------------------------------------------------------------------

#[test]
fn p2_3_c_enum_return_discriminant_out_of_range_rejected() {
    let ca = r#"unit enumrange v1
type Mode = Low | High
op extern "c" f as "ext_f"(x: i32) -> Mode
  budget mem <= 64B, steps <= 8
  rule when true => out == Low || out == High
"#;
    let err = verify_one(
        ca,
        "#include <stdint.h>\ntypedef int32_t cairn_enumrange_Mode;\ncairn_enumrange_Mode ext_f(int32_t x) { return 7; }\n",
    )
    .expect_err("out-of-range C enum discriminant must fail closed");
    assert!(
        err.contains("out-of-range") && err.contains("Mode"),
        "unexpected error: {err}"
    );
    verify_one(
        ca,
        "#include <stdint.h>\ntypedef int32_t cairn_enumrange_Mode;\ncairn_enumrange_Mode ext_f(int32_t x) { return x == 0 ? 0 : 1; }\n",
    )
    .expect("in-range C enum discriminants verify");
}
