//! Regression suite for Deep-4 Audit 46 and Deep-5 Audit 48 findings.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::ast::OpBody;
use cairn::check::{check_program, validate_extern_c_symbol};
use cairn::go_emit::{emit_go_module, go_variant_name};
use cairn::json::{Json, parse as parse_json};
use cairn::lexer::{TokenKind, lex};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, extern_symbol_defined_in_input, verify_proof_with_policy};
use cairn::proof_semantics::verify_proof_semantics;
use cairn::py_emit::{emit_py_module, py_op_name_in_program};
use cairn::rust_emit::{emit_rust_module, rust_op_name_in_program};
use cairn::sha256::sha256_hex;
use cairn::smt::{SmtSolver, find_smt_solver, verify_program_smt};
use cairn::ts_emit::{emit_ts_module, ts_op_name_in_program};
use cairn::verify::{
    BuildOptions, EmitTargets, ExternPolicy, evaluate_extern_coverage, hash_extern_inputs,
    load_units_from_paths, read_lock_file, tool_path_arg, validate_safe_path,
    verify_and_build_with_policy, verify_and_build_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("cairn_deep45_{label}_{}_{id}", std::process::id()));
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

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn run_cairnc(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(cairnc_bin());
    cmd.current_dir(cwd).args(args);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn cairnc")
}

fn combined(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_check(src: &str) -> cairn::check::ResolvedProgram {
    check_program(vec![parse_unit(src).expect("parse")]).expect("check")
}

fn install_failing_shims(bin_dir: &Path) {
    fs::create_dir_all(bin_dir).unwrap();
    for tool in ["clang", "zig", "cc", "gcc", "ar"] {
        let shim = bin_dir.join(tool);
        fs::write(
            &shim,
            format!("#!/bin/sh\necho {tool}-invoked >> \"$CAIRN_FAKE_LOG\"\nexit 97\n"),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

fn with_path_prefixed(bin: &Path, out: &Path) -> Vec<(String, String)> {
    let old = env::var("PATH").unwrap_or_default();
    vec![
        ("PATH".to_string(), format!("{}:{old}", bin.display())),
        (
            "CAIRN_FAKE_LOG".to_string(),
            out.to_string_lossy().into_owned(),
        ),
    ]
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

const EXTERN_RULE_CA: &str = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;

fn semantic_check_source(c_source: &str, rule: &str) -> Result<(), String> {
    let src = format!(
        r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule {rule}
"#
    );
    let prog = parse_check(&src);
    verify_proof_semantics(&prog, &BTreeSet::new(), &[c_source.as_bytes().to_vec()])
}

#[test]
fn extern_c_symbol_validation_rejects_injection_in_llvm_and_c99_backends() {
    for ok in ["ext_ok", "_ext_ok", "extOk2", "ext_f"] {
        assert!(
            validate_extern_c_symbol(ok).is_ok(),
            "`{ok}` should be a valid extern symbol"
        );
    }
    let bad_symbols = [
        "",
        "foo; system(1)",
        "foo bar",
        "foo\r",
        "foo//comment",
        "foo\nint x",
        "foo\tbar",
        "int",
        "NULL",
        "__cairn",
        "cairn_x",
        "123abc",
        "foo-bar",
        "foo@",
        "foo\0bar",
    ];
    let template = r#"unit extinj v1

op extern "c" bad as "placeholder"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#;
    for sym in bad_symbols {
        assert!(
            validate_extern_c_symbol(sym).is_err(),
            "`{sym:?}` must be rejected"
        );
        let mut unit = parse_unit(template).unwrap();
        if let OpBody::ExternC { symbol } = &mut unit.ops[0].body {
            *symbol = sym.to_string();
        } else {
            panic!("expected extern c op");
        }
        let err = check_program(vec![unit]).expect_err("injected extern symbol must fail check");
        assert!(err.contains("C symbol"), "unexpected error: {err}");
    }

    let tmp = TempDir::new("sym_inject");
    let injection_sources = [
        r#"unit extinj v1
op extern "c" bad as "foo; system(1)"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
        r#"unit extinj v1
op extern "c" bad as "foo bar"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
        r#"unit extinj v1
op extern "c" bad as "foo//comment"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
        r#"unit extinj v1
op extern "c" bad as "cairn_bad"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
        r#"unit extinj v1
op extern "c" bad as "__bad"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
        r#"unit extinj v1
op extern "c" bad as "int"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
"#,
    ];
    for (idx, src) in injection_sources.iter().enumerate() {
        let name = format!("inj{idx}.ca");
        fs::write(tmp.path().join(&name), src).unwrap();
        // Default clang LLVM backend and portable C99 fallback both reject at check.
        for envs in [vec![], vec![("CAIRN_FORCE_C99_FALLBACK", "1")]] {
            let out = run_cairnc(tmp.path(), &["build", &name, "--out", "out"], &envs);
            assert_eq!(
                out.status.code(),
                Some(3),
                "injection #{idx} on {envs:?}: {}",
                combined(&out)
            );
            assert!(
                combined(&out).contains("C symbol"),
                "unexpected diagnostic: {}",
                combined(&out)
            );
            // Neither backend ever receives an artifact for an invalid symbol.
            assert!(!tmp.path().join("out/libcairn.a").exists());
        }
    }
}

#[test]
fn c_unsigned_promotion_and_literal_divergence_fail_closed() {
    let rule0 = "when true => out == 0";
    let cases: Vec<(&str, &str)> = vec![
        (
            "hex overflow unsigned promotion",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return (0xFFFFFFFF + 1 == 0) ? 1 : 0;
}
"#,
        ),
        (
            "unsigned suffix",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return 0u;
}
"#,
        ),
        (
            "unsigned type",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  unsigned int y = 0;
  return y;
}
"#,
        ),
        (
            "uint32_t type",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  uint32_t y = 0;
  return (int32_t)y;
}
"#,
        ),
        (
            "uint64_t type",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  uint64_t y = 0;
  return (int32_t)y;
}
"#,
        ),
        (
            "octal literal",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return (07 == 7) ? 0 : 0;
}
"#,
        ),
        (
            "unknown char escape",
            r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  char c = '\a';
  return 0;
}
"#,
        ),
    ];
    for (label, src) in cases {
        let res = semantic_check_source(src, rule0);
        assert!(
            res.is_err(),
            "{label} must fail closed instead of evaluating with wrong C semantics"
        );
    }

    let ok_src = r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return 0;
}
"#;
    semantic_check_source(ok_src, rule0).expect("plain signed C int must verify");

    let ok_hex = r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return (0x7FFFFFFF == 2147483647) ? 0 : 1;
}
"#;
    semantic_check_source(ok_hex, rule0).expect("in-range signed hex literal must verify");
}

#[test]
fn c_hex_unsigned_divergence_cannot_pass_proof_verify_require_real_externs() {
    let tmp = TempDir::new("proof_hex");
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    let ca_path = src_dir.join("extprove.ca");
    fs::write(&ca_path, EXTERN_RULE_CA).unwrap();

    // Build a valid stubbed proof (the zero-returning stub satisfies out == 0).
    let (units, source_digests) = load_units_from_paths(&[ca_path]).unwrap();
    let prog = check_program(units).unwrap();
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out_dir.clone(),
            extern_inputs: Vec::new(),
            source_digests,
        },
        ExternPolicy::AllowStubs,
    )
    .expect("stubbed proof must build");

    // Bind a real C implementation whose clang semantics return 1 for every x.
    let evil_src = r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return (0xFFFFFFFF + 1 == 0) ? 1 : 0;
}
"#;
    fs::write(src_dir.join("evil.c"), evil_src).unwrap();
    let digest = sha256_hex(evil_src.as_bytes());
    let mut proof_text = fs::read_to_string(&report.proof_path).unwrap();
    proof_text = set_json_field(
        &proof_text,
        "extern_policy",
        Json::String("require_real".into()),
    );
    proof_text = set_json_field(&proof_text, "extern_stubbed", Json::Array(vec![]));
    proof_text = set_json_field(
        &proof_text,
        "extern_inputs",
        Json::Array(vec![Json::Object(vec![
            ("path".into(), Json::String("evil.c".into())),
            ("sha256".into(), Json::String(digest)),
        ])]),
    );
    fs::write(&report.proof_path, proof_text).unwrap();

    let status = verify_proof_with_policy(
        &report.proof_path,
        &out_dir,
        &src_dir,
        ExternPolicy::RequireReal,
    )
    .expect("proof verify must not error internally");
    match status {
        ProofStatus::Malformed { reason } => {
            assert!(
                reason.contains("semantic")
                    || reason.contains("hex")
                    || reason.contains("unsigned"),
                "unexpected reason: {reason}"
            );
        }
        other => panic!("unsigned C divergence must not verify, got {other:?}"),
    }

    let cli = run_cairnc(
        tmp.path(),
        &[
            "proof",
            "verify",
            report.proof_path.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            src_dir.to_str().unwrap(),
            "--require-real-externs",
            "--json",
        ],
        &[],
    );
    assert_eq!(
        cli.status.code(),
        Some(5),
        "proof verify --require-real-externs must reject forged C semantics: {}",
        combined(&cli)
    );
    assert!(
        combined(&cli).contains("semantic") || combined(&cli).contains("hex"),
        "unexpected diagnostic: {}",
        combined(&cli)
    );
}

#[test]
fn c_preprocessor_directives_fail_closed() {
    let rule0 = "when true => out == 0";
    let bodies = [
        "#if 0\nint32_t ext_f(int32_t x) { return 1; }\n#endif\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#ifdef FEATURE\nint32_t ext_f(int32_t x) { return 1; }\n#endif\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#ifndef FEATURE\nint32_t ext_f(int32_t x) { return 1; }\n#endif\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#define FEATURE 1\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#undef FEATURE\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#pragma once\nint32_t ext_f(int32_t x) { return 0; }\n",
        "#if 1\nint32_t ext_f(int32_t x) { return 0; }\n#elif 0\nint32_t ext_f(int32_t x) { return 1; }\n#endif\n",
        "#if 0\nint32_t ext_f(int32_t x) { return 1; }\n#else\nint32_t ext_f(int32_t x) { return 0; }\n#endif\n",
        "int32_t ext_f(int32_t x) {\n#endif\n  return 0;\n}\n",
        "int32_t ext_f(int32_t x) { return 0; } \\\nint32_t ext_g(int32_t x) { return 0; }\n",
    ];
    for (idx, body) in bodies.iter().enumerate() {
        let src = format!("#include <stdint.h>\n{body}");
        let res = semantic_check_source(&src, rule0);
        assert!(
            res.is_err(),
            "preprocessor case #{idx} must fail closed, got {res:?}"
        );
    }
    // Quoted includes are always rejected (they could rename macros/symbols).
    let quoted = "#include \"stdint.h\"\nint32_t ext_f(int32_t x) { return 0; }\n";
    assert!(
        semantic_check_source(quoted, rule0).is_err(),
        "quoted #include must fail closed"
    );
    // Only pure standard system allowlist headers are accepted.
    let ok = "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <limits.h>\nint32_t ext_f(int32_t x) { return 0; }\n";
    semantic_check_source(ok, rule0).expect("benign standard includes must be accepted");
}

#[test]
fn c_static_linkage_and_duplicate_definitions() {
    let ca = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    let prog = parse_check(ca);
    let global = r#"#include <stdint.h>
int32_t ext_f(int32_t x) { return 0; }
"#;
    let local_shadow = r#"#include <stdint.h>
static int32_t ext_f(int32_t x) { return x == 0 ? 1 : 0; }
"#;
    let with_static_helper = r#"#include <stdint.h>
static int32_t helper(int32_t x) { return 0; }
int32_t ext_f(int32_t x) { return helper(x); }
"#;
    let static_only = r#"#include <stdint.h>
static int32_t ext_f(int32_t x) { return 0; }
"#;
    let duplicate = r#"#include <stdint.h>
int32_t ext_f(int32_t x) { return 0; }
"#;

    // Global definition always wins over a same-named static definition in
    // another translation unit, regardless of input ordering.
    for inputs in [
        vec![global.as_bytes().to_vec(), local_shadow.as_bytes().to_vec()],
        vec![local_shadow.as_bytes().to_vec(), global.as_bytes().to_vec()],
    ] {
        verify_proof_semantics(&prog, &BTreeSet::new(), &inputs)
            .expect("global definition must bind extern symbol and ignore static duplicate");
    }
    verify_proof_semantics(
        &prog,
        &BTreeSet::new(),
        &[with_static_helper.as_bytes().to_vec()],
    )
    .expect("intra-TU helper calls must resolve static definitions");

    let err = verify_proof_semantics(&prog, &BTreeSet::new(), &[static_only.as_bytes().to_vec()])
        .expect_err("static definition must not bind an extern symbol");
    assert!(
        err.contains("static") || err.contains("internal linkage"),
        "unexpected error: {err}"
    );

    let err = verify_proof_semantics(
        &prog,
        &BTreeSet::new(),
        &[duplicate.as_bytes().to_vec(), duplicate.as_bytes().to_vec()],
    )
    .expect_err("duplicate non-static definitions across inputs must fail closed");
    assert!(err.contains("duplicate"), "unexpected error: {err}");
}

#[test]
fn c_interpreter_recursion_and_token_caps_fail_closed() {
    // 20,000 nested parentheses must return a clean error, never SIGABRT/overflow.
    let src_text = format!(
        "#include <stdint.h>\nint32_t ext_f(int32_t x) {{ return {}1{}; }}\n",
        "(".repeat(20_000),
        ")".repeat(20_000)
    );
    let err = semantic_check_source(&src_text, "when true => out == 0")
        .expect_err("deep parenthesization must fail closed");
    assert!(
        err.contains("depth") || err.contains("recursion"),
        "unexpected error: {err}"
    );

    // Deeply nested blocks also hit the shared executor recursion guard.
    let mut nested_blocks = String::from("#include <stdint.h>\nint32_t ext_f(int32_t x) {\n");
    for _ in 0..2_000 {
        nested_blocks.push_str("if (x == 0) {\n");
    }
    nested_blocks.push_str("return 0;\n");
    for _ in 0..2_000 {
        nested_blocks.push_str("}\n");
    }
    nested_blocks.push_str("return 0;\n}\n");
    let err = semantic_check_source(&nested_blocks, "when true => out == 0")
        .expect_err("deep statement nesting must fail closed");
    assert!(
        err.contains("depth") || err.contains("recursion"),
        "unexpected error: {err}"
    );

    // Deeply nested skipped statements hit the shared skip_stmt guard.
    let mut skipped_chain =
        String::from("#include <stdint.h>\nint32_t ext_f(int32_t x) {\nif (x != 0) {\n");
    for _ in 0..2_000 {
        skipped_chain.push_str("if (x != 0) ");
    }
    skipped_chain.push_str(";\n}\nreturn 0;\n}\n");
    let err = semantic_check_source(&skipped_chain, "when true => out == 0")
        .expect_err("deep skipped if-chain must fail closed");
    assert!(
        err.contains("depth") || err.contains("recursion"),
        "unexpected error: {err}"
    );

    // Token count cap rejects giant inputs cleanly.
    let mut huge = String::from("#include <stdint.h>\nint32_t ext_f(int32_t x) {\n");
    huge.push_str(&";".repeat(100_200));
    huge.push_str("return 0;\n}\n");
    let err = semantic_check_source(&huge, "when true => out == 0")
        .expect_err("oversized token stream must fail closed");
    assert!(
        err.contains("token count") || err.contains("token"),
        "unexpected error: {err}"
    );
}

#[test]
fn c_short_circuit_and_ternary_skip_unselected_arms() {
    let c_src = r#"#include <stdint.h>
int32_t ext_h(int32_t x) {
  return (x == 0) ? 1 : ((10 / x) * 0 + 1);
}
int32_t ext_g(int32_t x) {
  if (x == 0) {
    if (x != 0 && 10 / x > 0) {
      return 1;
    }
    return 1;
  }
  if (x == 0 || 10 / x > 0) {
    return 1;
  }
  return 1;
}
"#;
    let prog = parse_check(
        r#"unit extprove v1

op extern "c" h as "ext_h"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 1

op extern "c" g as "ext_g"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 1
"#,
    );
    verify_proof_semantics(&prog, &BTreeSet::new(), &[c_src.as_bytes().to_vec()])
        .expect("unselected ternary arms and short-circuited RHS must not be evaluated");
}

#[test]
fn extern_symbol_scanner_rejects_if0_static_and_elf_binding() {
    let good = b"int getpid(int x) { return x; }";
    assert!(extern_symbol_defined_in_input(good, "getpid"));
    assert!(extern_symbol_defined_in_input(
        b"int32_t getpid(int32_t x) { return x; }",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"int getpid(int x);",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"static int getpid(int x) { return x; }",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#if 0\nint getpid(int x) { return x; }\n#endif\n",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#if 0\nint getpid(int x) { return x; }\n#else\nint other(int x) { return x; }\n#endif\n",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#if 0\nint getpid(int x) { return x; }\n#else\nint getpid(int x) { return 0; }\n#endif\n",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#ifdef UNKNOWN\nint getpid(int x) { return x; }\n#endif\n",
        "getpid"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"int helper(int x) { return x; } /* int getpid(int x) { return 0; } */",
        "getpid"
    ));

    // Malformed 64-byte ELF with overflowing section-table offsets must return
    // false without panicking.
    let mut elf = vec![0u8; 64];
    elf[..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELF64
    elf[5] = 1; // little-endian
    elf[0x28..0x30].copy_from_slice(&u64::MAX.to_le_bytes());
    elf[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
    elf[0x3c..0x3e].copy_from_slice(&1u16.to_le_bytes());
    assert!(!extern_symbol_defined_in_input(&elf, "getpid"));

    // ELF binding rules: only defined GLOBAL/WEAK symbols count; local/static
    // and undefined symbols do not.
    let tmp = TempDir::new("elf_scan");
    let src = tmp.path().join("sym.c");
    let obj = tmp.path().join("sym.o");
    fs::write(
        &src,
        "static int hidden(int x) { return x; }\n\
         extern int missing(int x);\n\
         int exported(int x) { return hidden(x) + missing(x); }\n",
    )
    .unwrap();
    let cc = ["cc", "gcc", "clang"]
        .into_iter()
        .find(|name| {
            env::var_os("PATH")
                .is_some_and(|p| env::split_paths(&p).any(|d| d.join(name).is_file()))
        })
        .expect("C compiler required for ELF scanner test");
    let cc_out = Command::new(cc)
        .args(["-c", "-o"])
        .arg(&obj)
        .arg(&src)
        .output()
        .expect("spawn C compiler");
    assert!(
        cc_out.status.success(),
        "compile failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let bytes = fs::read(&obj).unwrap();
    assert!(extern_symbol_defined_in_input(&bytes, "exported"));
    assert!(!extern_symbol_defined_in_input(&bytes, "hidden"));
    assert!(!extern_symbol_defined_in_input(&bytes, "missing"));

    // evaluate_extern_coverage(RequireReal) must reject ambient libc names
    // such as getpid when only an empty C translation unit is supplied.
    let prog = parse_check(
        r#"unit getpidprobe v1

op extern "c" probe as "getpid"(x: i32) -> i32
  budget mem <= 16B, steps <= 8
  rule when true => out >= 0
"#,
    );
    let empty_c = tmp.path().join("empty.c");
    fs::write(&empty_c, "#include <stdint.h>\n").unwrap();
    let refusals = evaluate_extern_coverage(
        &prog,
        std::slice::from_ref(&empty_c),
        ExternPolicy::RequireReal,
    )
    .expect_err("empty.c must not satisfy a declared getpid extern");
    assert_eq!(refusals.len(), 1);
    assert!(format!("{}", refusals[0]).contains("getpid"));

    let real_c = tmp.path().join("real.c");
    fs::write(
        &real_c,
        "#include <stdint.h>\nint32_t getpid(int32_t x) { return x < 0 ? 0 : x; }\n",
    )
    .unwrap();
    let coverage = evaluate_extern_coverage(&prog, &[real_c], ExternPolicy::RequireReal).unwrap();
    assert!(coverage.stubbed_symbols.is_empty());
}

#[test]
fn deep_call_chain_and_unit_uses_chain_are_iterative() {
    // 5,000-op call chain would overflow a recursive DFS stack.
    let mut ops_src = String::from("unit deepchain v1\n\n");
    for i in 0..5_000usize {
        let budget = 1_000 + i * 20;
        ops_src.push_str(&format!(
            "op o{i}(x: i32) -> i32\n  budget mem <= {budget}B, steps <= {budget}\n{{\n"
        ));
        if i == 0 {
            ops_src.push_str("  return x;\n}\n");
        } else {
            ops_src.push_str(&format!("  return o{}(x);\n}}\n", i - 1));
        }
    }
    let prog = check_program(vec![parse_unit(&ops_src).unwrap()])
        .expect("deep 5,000-op call chain must check without stack overflow");
    assert_eq!(prog.units[0].ops.len(), 5_000);

    // 5,000-unit `uses` chain would overflow a recursive topo_sort stack.
    let mut units = Vec::with_capacity(5_000);
    for i in 0..5_000usize {
        let src = if i == 0 {
            format!("unit u{i} v1\n")
        } else {
            format!("unit u{i} v1\nuses u{}\n", i - 1)
        };
        units.push(parse_unit(&src).unwrap());
    }
    let prog = check_program(units).expect("deep 5,000-unit uses chain must topologically sort");
    assert_eq!(prog.units.len(), 5_000);
}

#[test]
fn variant_resolution_preserves_owning_unit_in_smt_and_emitters() {
    let d1 = parse_unit(
        r#"unit d1 v1
type E = Y | Only1
"#,
    )
    .unwrap();
    let d2 = parse_unit(
        r#"unit d2 v1
type E = Z | Only2
"#,
    )
    .unwrap();
    let root = parse_unit(
        r#"unit root v1
uses d1, d2

op is_y() -> bool
  budget mem <= 64B, steps <= 16
  rule when true => out == true
{
  return Y == Y;
}

op is_z() -> bool
  budget mem <= 64B, steps <= 16
  rule when true => out == true
{
  return Z == Z;
}
"#,
    )
    .unwrap();
    let prog = check_program(vec![d1, d2, root]).expect("d1/d2 variant program must check");

    let py = emit_py_module(&prog).unwrap();
    assert!(py.contains("D1E.Y"), "py must reference d1.E.Y:\n{py}");
    assert!(py.contains("D2E.Z"), "py must reference d2.E.Z:\n{py}");
    let rs = emit_rust_module(&prog).unwrap();
    assert!(rs.contains("D1E::Y"), "rust must reference d1.E::Y:\n{rs}");
    assert!(rs.contains("D2E::Z"), "rust must reference d2.E::Z:\n{rs}");
    let ts = emit_ts_module(&prog).unwrap();
    assert!(ts.contains("D1E.Y"), "ts must reference d1.E.Y:\n{ts}");
    assert!(ts.contains("D2E.Z"), "ts must reference d2.E.Z:\n{ts}");
    let go = emit_go_module(&prog, "cairn").unwrap();
    assert!(go.contains("D1EY"), "go must reference d1.E.Y:\n{go}");
    assert!(go.contains("D2EZ"), "go must reference d2.E.Z:\n{go}");

    if let Some(solver) = find_smt_solver() {
        verify_program_smt(&prog, &solver)
            .expect("SMT encoder must preserve owning unit for d1::Y and d2::Z");
    }
}

#[test]
fn verify_emitted_bypasses_lock_cache_hit() {
    let tmp = TempDir::new("verify_emitted_lock");
    let src = r#"unit emitlock v1

op id(x: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return x;
}
"#;
    fs::write(tmp.path().join("emitlock.ca"), src).unwrap();
    let fake_bin = tmp.path().join("fakebin");
    install_failing_shims(&fake_bin);

    let build_args = [
        "build",
        "emitlock.ca",
        "--out",
        "out",
        "--lock",
        "lock.json",
        "--emit-rust",
    ];
    let first = run_cairnc(tmp.path(), &build_args, &[]);
    assert!(first.status.success(), "{}", combined(&first));

    // Plain cache hit still short-circuits without spawning a toolchain.
    let log_plain = tmp.path().join("plain.log");
    let envs = with_path_prefixed(&fake_bin, &log_plain);
    let env_refs: Vec<(&str, &str)> = envs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    let hit = run_cairnc(tmp.path(), &build_args, &env_refs);
    assert_eq!(hit.status.code(), Some(0), "{}", combined(&hit));
    assert!(
        !log_plain.exists() || fs::read_to_string(&log_plain).unwrap().is_empty(),
        "plain cache hit must not invoke tools"
    );

    // --verify-emitted must not return CacheHit without running parity.
    let log_flag = tmp.path().join("flag.log");
    let envs = with_path_prefixed(&fake_bin, &log_flag);
    let env_refs: Vec<(&str, &str)> = envs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    let mut flag_args = build_args.to_vec();
    flag_args.push("--verify-emitted");
    let bypass = run_cairnc(tmp.path(), &flag_args, &env_refs);
    assert_eq!(bypass.status.code(), Some(4), "{}", combined(&bypass));
    assert!(
        log_flag.is_file() && !fs::read_to_string(&log_flag).unwrap().is_empty(),
        "--verify-emitted on a lock hit must re-run verification/parity"
    );

    // Restore artifacts, then CAIRN_VERIFY_EMITTED=1 has the same behavior.
    let restored = run_cairnc(tmp.path(), &build_args, &[]);
    assert!(restored.status.success(), "{}", combined(&restored));
    let log_env = tmp.path().join("env.log");
    let envs = with_path_prefixed(&fake_bin, &log_env);
    let env_refs: Vec<(&str, &str)> = envs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    let mut env_args = env_refs.clone();
    env_args.push(("CAIRN_VERIFY_EMITTED", "1"));
    let bypass = run_cairnc(tmp.path(), &build_args, &env_args);
    assert_eq!(bypass.status.code(), Some(4), "{}", combined(&bypass));
    assert!(
        log_env.is_file() && !fs::read_to_string(&log_env).unwrap().is_empty(),
        "CAIRN_VERIFY_EMITTED=1 on a lock hit must re-run verification/parity"
    );
}

#[test]
fn lockfile_records_and_verifies_proof_sha256() {
    let tmp = TempDir::new("lock_proof_sha");
    let src = r#"unit lockproof v1

op id(x: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return x;
}
"#;
    fs::write(tmp.path().join("lockproof.ca"), src).unwrap();
    let build = run_cairnc(
        tmp.path(),
        &[
            "build",
            "lockproof.ca",
            "--out",
            "out",
            "--lock",
            "lock.json",
            "--json",
        ],
        &[],
    );
    assert!(build.status.success(), "{}", combined(&build));

    let proof_path = tmp.path().join("out/cairn.proof.json");
    let proof_bytes = fs::read(&proof_path).unwrap();
    let proof_sha = sha256_hex(&proof_bytes);
    let lock_text = fs::read_to_string(tmp.path().join("lock.json")).unwrap();
    let lock_json = parse_json(&lock_text).unwrap();
    assert_eq!(
        lock_json.get("proof_sha256").and_then(Json::as_str),
        Some(proof_sha.as_str()),
        "lock must record proof_sha256"
    );
    let parsed = read_lock_file(&tmp.path().join("lock.json")).unwrap();
    assert_eq!(parsed.proof_sha256.as_deref(), Some(proof_sha.as_str()));

    let verify_args = [
        "verify",
        "lockproof.ca",
        "--out",
        "out",
        "--lock",
        "lock.json",
    ];
    let ok = run_cairnc(tmp.path(), &verify_args, &[]);
    assert!(ok.status.success(), "{}", combined(&ok));

    // Missing proof must not be a cache hit.
    fs::remove_file(&proof_path).unwrap();
    let missing = run_cairnc(tmp.path(), &verify_args, &[]);
    assert_eq!(missing.status.code(), Some(5), "{}", combined(&missing));
    assert!(
        combined(&missing).contains("proof"),
        "{}",
        combined(&missing)
    );

    // With failing toolchain shims, `build --lock` must miss and try to rebuild.
    let fake_bin = tmp.path().join("fakebin");
    install_failing_shims(&fake_bin);
    let fake_log = tmp.path().join("cc.log");
    let envs = with_path_prefixed(&fake_bin, &fake_log);
    let env_refs: Vec<(&str, &str)> = envs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
    let rebuild = run_cairnc(
        tmp.path(),
        &[
            "build",
            "lockproof.ca",
            "--out",
            "out",
            "--lock",
            "lock.json",
        ],
        &env_refs,
    );
    assert_eq!(rebuild.status.code(), Some(4), "{}", combined(&rebuild));
    assert!(
        fake_log.is_file() && !fs::read_to_string(&fake_log).unwrap().is_empty(),
        "missing proof must be a lock miss"
    );

    // The failed rebuild cleaned out artifacts; run a real build to restore
    // them, then tamper with the freshly sealed proof: lock detects drift.
    let restored = run_cairnc(
        tmp.path(),
        &[
            "build",
            "lockproof.ca",
            "--out",
            "out",
            "--lock",
            "lock.json",
        ],
        &[],
    );
    assert!(restored.status.success(), "{}", combined(&restored));
    let proof_bytes = fs::read(&proof_path).unwrap();
    let mut tampered = proof_bytes.clone();
    tampered.push(b' ');
    fs::write(&proof_path, &tampered).unwrap();
    let drift = run_cairnc(tmp.path(), &verify_args, &[]);
    assert_eq!(drift.status.code(), Some(5), "{}", combined(&drift));
    assert!(
        combined(&drift).contains("cairn.proof.json"),
        "unexpected diagnostic: {}",
        combined(&drift)
    );
    fs::write(&proof_path, &proof_bytes).unwrap();
    let repaired = run_cairnc(tmp.path(), &verify_args, &[]);
    assert!(repaired.status.success(), "{}", combined(&repaired));
}

#[test]
fn out_dir_symlink_and_non_directory_rejected_before_cleanup() {
    let tmp = TempDir::new("bad_out");
    fs::write(
        tmp.path().join("native.ca"),
        "unit nativeout v1\n\nop id(x: i32) -> i32\n  budget mem <= 64B, steps <= 16\n{\n  return x;\n}\n",
    )
    .unwrap();

    let victim = tmp.path().join("victim");
    fs::create_dir_all(&victim).unwrap();
    let sentinel = victim.join("cairn.proof.json");
    fs::write(&sentinel, "keep-me").unwrap();
    #[cfg(unix)]
    let link = {
        use std::os::unix::fs::symlink;
        let link = tmp.path().join("outlink");
        symlink(&victim, &link).unwrap();
        link
    };
    #[cfg(unix)]
    {
        let out = run_cairnc(tmp.path(), &["build", "native.ca", "--out", "outlink"], &[]);
        assert!(!out.status.success(), "symlink out dir must be rejected");
        let text = combined(&out).to_lowercase();
        assert!(
            text.contains("symlink") || text.contains("not a directory"),
            "unexpected diagnostic: {}",
            combined(&out)
        );
        assert_eq!(
            fs::read_to_string(&sentinel).unwrap(),
            "keep-me",
            "cleanup must not touch symlink target"
        );
        assert!(link.symlink_metadata().unwrap().file_type().is_symlink());
    }

    let file_out = tmp.path().join("notdir");
    fs::write(&file_out, "file-content").unwrap();
    let out = run_cairnc(tmp.path(), &["build", "native.ca", "--out", "notdir"], &[]);
    assert!(!out.status.success(), "file --out must be rejected");
    assert!(
        combined(&out).to_lowercase().contains("not a directory"),
        "unexpected diagnostic: {}",
        combined(&out)
    );
    assert_eq!(fs::read_to_string(&file_out).unwrap(), "file-content");
}

#[test]
fn cli_path_validation_and_tool_path_normalization() {
    for bad in ["-out", "@out", "", "a\0b"] {
        assert!(
            validate_safe_path(Path::new(bad), "path").is_err(),
            "`{bad:?}` must be rejected"
        );
    }
    for ok in ["out", "./out", "/tmp/out", "dir/file"] {
        assert!(validate_safe_path(Path::new(ok), "path").is_ok(), "{ok}");
    }
    assert_eq!(
        tool_path_arg(Path::new("out/libcairn.a")),
        "./out/libcairn.a"
    );
    assert_eq!(tool_path_arg(Path::new("./x.o")), "./x.o");
    assert_eq!(tool_path_arg(Path::new("/abs/x.o")), "/abs/x.o");

    let tmp = TempDir::new("cli_paths");
    let cases: Vec<Vec<&str>> = vec![
        vec!["build", "src.ca", "--out", "@bad"],
        vec!["build", "src.ca", "--out", "-bad"],
        vec!["build", "src.ca", "--lock", "@lock"],
        vec!["build", "src.ca", "--lock", "-lock"],
        vec!["build", "src.ca", "--extern", "@ext.c"],
        vec!["build", "src.ca", "--extern", "-ext.c"],
        vec!["verify", "@src.ca", "--out", "out"],
    ];
    for args in cases {
        let out = run_cairnc(tmp.path(), &args, &[]);
        assert_eq!(
            out.status.code(),
            Some(2),
            "args {args:?} must be rejected as usage error: {}",
            combined(&out)
        );
    }

    // Library entry point rejects unsafe out/extern paths before touching disk.
    let prog = parse_check(
        "unit pathlib v1\n\nop id(x: i32) -> i32\n  budget mem <= 64B, steps <= 16\n{\n  return x;\n}\n",
    );
    let err = verify_and_build_with_targets(
        &prog,
        &BuildOptions {
            out_dir: PathBuf::from("-evilout"),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
        ExternPolicy::RequireReal,
        &EmitTargets::default(),
    )
    .expect_err("library must reject option-like out path");
    assert!(err.contains("must not start"), "unexpected error: {err}");
    assert!(!Path::new("-evilout").exists());
}

#[test]
fn bounded_regular_file_readers_reject_symlinks_fifos_and_devices() {
    let tmp = TempDir::new("readers");
    let real = tmp.path().join("real.ca");
    fs::write(
        &real,
        "unit reader v1\n\nop id(x: i32) -> i32\n  budget mem <= 64B, steps <= 16\n{\n  return x;\n}\n",
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym = tmp.path().join("sym.ca");
        symlink(&real, &sym).unwrap();
        let zero = tmp.path().join("zero.ca");
        symlink("/dev/zero", &zero).unwrap();
        let fifo = tmp.path().join("fifo.ca");
        let mk = Command::new("mkfifo").arg(&fifo).status().unwrap();
        assert!(mk.success(), "mkfifo must succeed");

        let cases: [(&Path, &str); 4] = [
            (&sym, "symlink"),
            (&fifo, "non-regular"),
            (&zero, "symlink"),
            (Path::new("/dev/zero"), "non-regular"),
        ];
        for (path, needle) in cases {
            let err = load_units_from_paths(&[path.to_path_buf()])
                .expect_err("load_units_from_paths must reject unsafe inputs");
            assert!(err.contains(needle), "{}: {err}", path.display());

            let err = hash_extern_inputs(&[path.to_path_buf()])
                .expect_err("hash_extern_inputs must reject unsafe inputs");
            assert!(err.contains(needle), "{}: {err}", path.display());

            if path != Path::new("/dev/zero") {
                let err = read_lock_file(path).expect_err("read_lock_file must reject unsafe lock");
                assert!(err.contains(needle), "{}: {err}", path.display());
            }
        }
    }
}

#[test]
fn lexer_preserves_utf8_strings_and_rejects_raw_control_bytes() {
    let tokens = lex("\"héllo ✓\"").expect("UTF-8 string must lex");
    assert_eq!(tokens[0].kind, TokenKind::Str("héllo ✓".to_string()));

    for c in ['\u{0}', '\u{1}', '\t', '\r', '\u{1b}', '\u{7f}'] {
        let src = format!("\"a{c}b\"");
        let err = lex(&src).expect_err("raw ASCII control byte in string must be rejected");
        assert!(
            err.contains("control") || err.contains("unterminated"),
            "unexpected error for {c:?}: {err}"
        );
    }
}

#[test]
fn smt_solver_nonzero_exit_fails_closed_even_with_unsat_stdout() {
    let tmp = TempDir::new("fake_solver");
    let script = tmp.path().join("z3");
    fs::write(&script, "#!/bin/sh\necho unsat\nexit 1\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let prog = parse_check(
        r#"unit smtfake v1

op clamp(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  rule when x < 0 => out == 0
{
  if x < 0 {
    return 0;
  }
  return x;
}
"#,
    );
    let solver = SmtSolver {
        name: "z3",
        path: script,
    };
    let err = verify_program_smt(&prog, &solver)
        .expect_err("non-zero solver exit must fail closed even with `unsat` stdout");
    assert!(
        err.contains("failed") || err.contains("status"),
        "unexpected error: {err}"
    );
}

#[test]
fn c11_keyword_struct_fields_escaped_in_header_and_verifier_driver() {
    let tmp = TempDir::new("ckw");
    let src = r#"unit ckw v1

type Weird = { bool: bool, true: bool, false: bool, NULL: bool, int: i32, _Alignas: i32 }

op proj(w: Weird) -> bool
  budget mem <= 4096B, steps <= 512
{
  if w.bool && w.true && w.false && w.NULL && w.int == w._Alignas {
    return true;
  }
  return false;
}

op make() -> Weird
  budget mem <= 4096B, steps <= 512
{
  return Weird { bool: true, true: true, false: false, NULL: true, int: 0, _Alignas: 0 };
}
"#;
    fs::write(tmp.path().join("ckw.ca"), src).unwrap();
    let build = run_cairnc(tmp.path(), &["build", "ckw.ca", "--out", "out"], &[]);
    assert!(
        build.status.success(),
        "C11 keyword field build failed: {}",
        combined(&build)
    );
    let header = fs::read_to_string(tmp.path().join("out/cairn.h")).unwrap();
    let driver = fs::read_to_string(tmp.path().join("out/verify_driver.c")).unwrap();
    for escaped in [
        "cairn_k_bool",
        "cairn_k_true",
        "cairn_k_false",
        "cairn_k_NULL",
        "cairn_k_int",
        "cairn_k__Alignas",
    ] {
        assert!(
            header.contains(&format!("{escaped};")) || header.contains(escaped),
            "header must escape `{escaped}`:\n{header}"
        );
        assert!(
            driver.contains(escaped),
            "verifier driver must escape `{escaped}`:\n{driver}"
        );
    }
    assert!(
        driver.contains(".cairn_k_bool =") || driver.contains(".cairn_k_bool="),
        "driver struct assignment must escape field name"
    );

    // The portable C99 fallback path must also escape keyword fields.
    let c99 = run_cairnc(
        tmp.path(),
        &["build", "ckw.ca", "--out", "out_c99"],
        &[("CAIRN_FORCE_C99_FALLBACK", "1")],
    );
    assert!(
        c99.status.success(),
        "C11 keyword field C99 fallback build failed: {}",
        combined(&c99)
    );
    let c99_driver = fs::read_to_string(tmp.path().join("out_c99/verify_driver.c")).unwrap();
    for escaped in ["cairn_k_bool", "cairn_k_NULL", "cairn_k__Alignas"] {
        assert!(c99_driver.contains(escaped), "C99 driver missing {escaped}");
    }
}

#[test]
fn injective_op_and_go_variant_names() {
    let units = vec![
        parse_unit(
            r#"unit a.b v1
op c() -> i32
  budget mem <= 16B, steps <= 8
{
  return 1;
}
"#,
        )
        .unwrap(),
        parse_unit(
            r#"unit a v1
op b_c() -> i32
  budget mem <= 16B, steps <= 8
{
  return 2;
}
"#,
        )
        .unwrap(),
        parse_unit(
            r#"unit _cairn v1
op i32() -> i32
  budget mem <= 16B, steps <= 8
{
  return 3;
}
"#,
        )
        .unwrap(),
    ];
    let prog = check_program(units).expect("collision-named units must check");
    let keys = [("a.b", "c"), ("a", "b_c"), ("_cairn", "i32")];

    let py_names: Vec<String> = keys
        .iter()
        .map(|(u, o)| py_op_name_in_program(&prog, u, o))
        .collect();
    assert_eq!(
        py_names.iter().collect::<BTreeSet<_>>().len(),
        3,
        "py op names must be injective: {py_names:?}"
    );
    assert!(py_names.iter().all(|n| n != "_cairn_i32"), "{py_names:?}");

    let rs_names: Vec<String> = keys
        .iter()
        .map(|(u, o)| rust_op_name_in_program(&prog, u, o))
        .collect();
    assert_eq!(
        rs_names.iter().collect::<BTreeSet<_>>().len(),
        3,
        "rust op names must be injective: {rs_names:?}"
    );
    assert!(!rs_names.contains(&"_cairn_i32".to_string()));

    let ts_names: Vec<String> = keys
        .iter()
        .map(|(u, o)| ts_op_name_in_program(&prog, u, o))
        .collect();
    assert_eq!(
        ts_names.iter().collect::<BTreeSet<_>>().len(),
        3,
        "ts op names must be injective: {ts_names:?}"
    );
    assert!(ts_names.iter().all(|n| n != "_cairn_i32"), "{ts_names:?}");

    let py = emit_py_module(&prog).unwrap();
    assert_eq!(
        py.matches("def _cairn_i32(").count(),
        1,
        "helper `_cairn_i32` must not be shadowed:\n{py}"
    );
    assert!(py.contains("def _cairn_i32__2("), "{py}");
    assert!(
        py.contains("def a_b_c(") && py.contains("def a_b_c__2("),
        "{py}"
    );
    let rs = emit_rust_module(&prog).unwrap();
    assert!(rs.contains("pub fn _cairn_i32__2("), "{rs}");
    assert!(
        rs.contains("pub fn a_b_c(") && rs.contains("pub fn a_b_c__2("),
        "{rs}"
    );
    let ts = emit_ts_module(&prog).unwrap();
    assert!(ts.contains("export function _cairn_i32__2("), "{ts}");
    assert!(
        ts.contains("export function a_b_c(") && ts.contains("export function a_b_c__2("),
        "{ts}"
    );

    // Collision-free legacy names stay unchanged.
    let legacy = parse_check(
        r#"unit demo v1

op complex_policy(x: i32) -> i32
  budget mem <= 16B, steps <= 8
{
  return x;
}
"#,
    );
    assert_eq!(
        py_op_name_in_program(&legacy, "demo", "complex_policy"),
        "demo_complex_policy"
    );
    assert_eq!(
        rust_op_name_in_program(&legacy, "demo", "complex_policy"),
        "demo_complex_policy"
    );
    assert_eq!(
        ts_op_name_in_program(&legacy, "demo", "complex_policy"),
        "demo_complex_policy"
    );
    assert!(
        emit_py_module(&legacy)
            .unwrap()
            .contains("def demo_complex_policy(")
    );
    assert!(
        emit_rust_module(&legacy)
            .unwrap()
            .contains("pub fn demo_complex_policy(")
    );
    assert!(
        emit_ts_module(&legacy)
            .unwrap()
            .contains("export function demo_complex_policy(")
    );

    // Go enum variants are allocated injectively per enum while clean names
    // like `L0` stay unchanged.
    assert_eq!(go_variant_name("foo.bar", "Tier", "L0"), "FooBarTierL0");
    assert_ne!(
        go_variant_name("gv", "E", "a_b"),
        go_variant_name("gv", "E", "aB")
    );
    let go_prog = parse_check(
        r#"unit gv v1

type E = a_b | aB | Low | low

op pick(e: E) -> i32
  budget mem <= 16B, steps <= 8
{
  if e == Low {
    return 1;
  }
  if e == low {
    return 2;
  }
  if e == a_b {
    return 3;
  }
  return 4;
}
"#,
    );
    let go = emit_go_module(&go_prog, "cairn").unwrap();
    let mut names = Vec::new();
    for v in ["a_b", "aB", "Low", "low"] {
        let name = cairn::go_emit::go_variant_name_for(&go_prog, "gv", "E", v);
        assert!(go.contains(&name), "missing `{name}` in:\n{go}");
        names.push(name);
    }
    assert_eq!(
        names.iter().collect::<BTreeSet<_>>().len(),
        4,
        "Go enum constants must be unique: {names:?}"
    );
}
