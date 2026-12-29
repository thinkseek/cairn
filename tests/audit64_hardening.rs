//! Regression suite for Audit 64 findings (C ABI signature checking, include
//! allowlist, ternary conversions, C UB fail-closed semantics, shadowing, fuel,
//! atomic lock writes, emitter name collisions, bounded readers, dotted names,
//! and GNU/C11/C23 keyword escaping).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program, validate_extern_c_symbol};
use cairn::go_emit::{emit_go_module, go_type_name_map};
use cairn::json::{Json, parse as parse_json};
use cairn::llvm::emit_c_header;
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, extern_symbol_defined_in_input, verify_proof_with_policy};
use cairn::proof_semantics::verify_proof_semantics;
use cairn::py_emit::{emit_py_module, py_type_name_map};
use cairn::rust_emit::{emit_rust_module, rust_type_name_map};
use cairn::sha256::sha256_hex;
use cairn::ts_emit::{emit_ts_module, ts_type_name_map};
use cairn::verify::{
    BuildOptions, EmitTargets, ExternPolicy, ExternRefusal, LockSpec, LockStatus, artifact_digests,
    evaluate_extern_coverage, evaluate_lock_spec_with_targets, read_regular_file_bounded,
    verify_and_build_with_policy, write_lock_file, write_lock_spec_with_targets,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            env::temp_dir().join(format!("cairn_audit64_{label}_{}_{id}", std::process::id()));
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

fn verify_c_unit(ca: &str, c_source: &str) -> Result<(), String> {
    let prog = parse_check(ca);
    verify_proof_semantics(&prog, &BTreeSet::new(), &[c_source.as_bytes().to_vec()])
}

fn check_i32_source(c_source: &str, rule: &str) -> Result<(), String> {
    let ca = format!(
        r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule {rule}
"#
    );
    verify_c_unit(&ca, c_source)
}

fn run_cairnc(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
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

fn set_json_field(text: &str, key: &str, val: Json) -> String {
    let mut entries = parse_json(text).unwrap().as_object().unwrap().to_vec();
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.to_string(), val));
    }
    Json::Object(entries).to_json()
}

fn find_tool(name: &str) -> Option<PathBuf> {
    if let Some(path) = env::var_os("PATH") {
        for dir in env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Some(home) = env::var_os("HOME") {
        for dir in [".cargo/bin", ".local/bin"] {
            let cand = PathBuf::from(&home).join(dir).join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// P0-1: extern C interpreter validates exact C function signature
// ---------------------------------------------------------------------------

#[test]
fn p0_1_c_signature_mismatches_fail_closed() {
    let ca = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    // Param count mismatch.
    let err = verify_c_unit(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x, int32_t y) { return 0; }\n",
    )
    .expect_err("parameter count mismatch must fail closed");
    assert!(
        err.contains("signature mismatch") && err.contains("parameter"),
        "unexpected error: {err}"
    );

    // Parameter width mismatch: Cairn i32 (C int32_t) vs C int64_t.
    let err = verify_c_unit(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int64_t x) { return 0; }\n",
    )
    .expect_err("parameter type mismatch must fail closed");
    assert!(
        err.contains("signature mismatch") && err.contains("parameter"),
        "unexpected error: {err}"
    );

    // Return width mismatch: Cairn i32 vs C int64_t.
    let err = verify_c_unit(
        ca,
        "#include <stdint.h>\nint64_t ext_f(int32_t x) { return 0L; }\n",
    )
    .expect_err("return type mismatch must fail closed");
    assert!(
        err.contains("signature mismatch") && err.contains("return"),
        "unexpected error: {err}"
    );

    // Exact match still verifies.
    verify_c_unit(
        ca,
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { return 0; }\n",
    )
    .expect("exact signature match must verify");

    // Struct identity/name mismatch is rejected even with identical layout.
    let struct_ca = r#"unit sigstruct v1

type A = { x: i32 }
type B = { x: i32 }

op extern "c" f as "ext_f"(a: A) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == a.x
"#;
    let err = verify_c_unit(
        struct_ca,
        "#include <stdint.h>\nint32_t ext_f(cairn_sigstruct_B a) { return a.x; }\n",
    )
    .expect_err("struct identity mismatch must fail closed");
    assert!(
        err.contains("signature mismatch") && err.contains("parameter"),
        "unexpected error: {err}"
    );
    verify_c_unit(
        struct_ca,
        "#include <stdint.h>\nint32_t ext_f(cairn_sigstruct_A a) { return a.x; }\n",
    )
    .expect("matching struct identity must verify");
}

// ---------------------------------------------------------------------------
// P0-2: #include allowlist (quoted includes fail closed)
// ---------------------------------------------------------------------------

#[test]
fn p0_2_includes_allowlist_only_standard_headers() {
    for header in [
        "#include <stdint.h>",
        "#include <stdbool.h>",
        "#include <stddef.h>",
        "#include <limits.h>",
    ] {
        let src = format!("{header}\nint32_t ext_f(int32_t x) {{ return 0; }}\n");
        check_i32_source(&src, "when true => out == 0")
            .unwrap_or_else(|e| panic!("allowlisted header `{header}` must verify: {e}"));
    }
    for bad in [
        "#include \"rename.h\"",
        "#include \"evil2.h\"",
        "#include <stdlib.h>",
        "#include <stdio.h>",
        "#include <string.h>",
        "#include \"cairn.h\"",
    ] {
        let src = format!("{bad}\nint32_t ext_f(int32_t x) {{ return 0; }}\n");
        check_i32_source(&src, "when true => out == 0")
            .expect_err(&format!("`{bad}` must fail closed"));
    }
    // Directly check specific fail-closed diagnostics.
    for (bad, needle) in [
        ("#include \"rename.h\"", "quoted"),
        ("#include \"evil2.h\"", "quoted"),
        ("#include <stdlib.h>", "unsupported C system header"),
    ] {
        let src = format!("{bad}\nint32_t ext_f(int32_t x) {{ return 0; }}\n");
        let err = check_i32_source(&src, "when true => out == 0")
            .expect_err("disallowed include must fail closed");
        assert!(err.contains(needle), "unexpected error for `{bad}`: {err}");
    }
    // Proof-bound C symbol scanner also rejects quoted/unknown includes.
    assert!(!extern_symbol_defined_in_input(
        b"#include \"rename.h\"\nint ext_f(int x) { return 0; }\n",
        "ext_f"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#include \"evil2.h\"\nint ext_f(int x) { return 0; }\n",
        "ext_f"
    ));
    assert!(!extern_symbol_defined_in_input(
        b"#include <stdlib.h>\nint ext_f(int x) { return 0; }\n",
        "ext_f"
    ));
    assert!(extern_symbol_defined_in_input(
        b"#include <stdint.h>\nint ext_f(int x) { return 0; }\n",
        "ext_f"
    ));
}

#[test]
fn p0_2_proof_verify_require_real_externs_rejects_quoted_includes() {
    let ca_src = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    for (include_line, file_name) in [
        ("#include \"rename.h\"", "rename.c"),
        ("#include \"evil2.h\"", "evil2.c"),
    ] {
        let tmp = TempDir::new("quoted_include");
        let src_dir = tmp.path().join("src");
        let out_dir = tmp.path().join("out");
        fs::create_dir_all(&src_dir).unwrap();
        let ca_path = src_dir.join("extprove.ca");
        fs::write(&ca_path, ca_src).unwrap();

        let prog = parse_check(ca_src);
        let report = verify_and_build_with_policy(
            &prog,
            &BuildOptions {
                out_dir: out_dir.clone(),
                extern_inputs: Vec::new(),
                source_digests: vec![("extprove.ca".into(), sha256_hex(ca_src.as_bytes()))],
            },
            ExternPolicy::AllowStubs,
        )
        .expect("stubbed proof must build");

        let evil_src = format!("{include_line}\nint32_t ext_f(int32_t x) {{ return 0; }}\n");
        fs::write(src_dir.join(file_name), &evil_src).unwrap();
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
                ("path".into(), Json::String(file_name.into())),
                ("sha256".into(), Json::String(digest)),
            ])]),
        );
        fs::write(&report.proof_path, proof_text).unwrap();

        // Library path reports a clear Malformed reason mentioning the include.
        let status = verify_proof_with_policy(
            &report.proof_path,
            &out_dir,
            &src_dir,
            ExternPolicy::RequireReal,
        )
        .expect("verify must not error internally");
        match status {
            ProofStatus::Malformed { reason } => {
                assert!(
                    reason.contains("include") || reason.contains("quoted"),
                    "unexpected malformed reason: {reason}"
                );
            }
            other => panic!("quoted include must fail closed, got {other:?}"),
        }

        // CLI `proof verify --require-real-externs` exits with drift failure.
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
            "proof verify --require-real-externs must reject quoted include: {}",
            combined(&cli)
        );
        let text = combined(&cli);
        assert!(
            text.contains("include") || text.contains("quoted"),
            "unexpected diagnostic: {text}"
        );
    }
}

// ---------------------------------------------------------------------------
// P0-3: C ternary operator applies usual arithmetic conversions
// ---------------------------------------------------------------------------

#[test]
fn p0_3_ternary_operator_usual_arithmetic_conversion() {
    let c_src = r#"#include <stdint.h>
int32_t ext_f(int32_t x) {
  return ((1 ? 46341 : 0L) * 46341) > 0 ? 1 : 0;
}
"#;
    // Valid C computes the product in int64_t and returns 1, so a rule
    // claiming it returns 0 must fail semantic verification.
    let err = check_i32_source(c_src, "when true => out == 0")
        .expect_err("i64 ternary branch must produce 1 and violate out == 0");
    assert!(
        err.contains("rule #0") || err.contains("semantic re-verification failed"),
        "unexpected error: {err}"
    );
    check_i32_source(c_src, "when true => out == 1")
        .expect("converted i64 ternary result must evaluate to 1");

    // bool/int mixing promotes to the common arithmetic type as well.
    let c_bool = r#"#include <stdbool.h>
#include <stdint.h>
int32_t ext_f(int32_t x) {
  return (x == 0) ? (x == 0) : 0L;
}
"#;
    let ca_bool = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when x == 0 => out == 1
  rule when x != 0 => out == 0
"#;
    verify_c_unit(ca_bool, c_bool).expect("ternary bool/i64 common type");
}

// ---------------------------------------------------------------------------
// P1-1: C signed overflow / UB / uninitialized locals fail closed
// ---------------------------------------------------------------------------

#[test]
fn p1_1_signed_overflow_and_ub_fail_closed() {
    let cases: [(&str, &str, &str); 15] = [
        (
            "add overflow",
            "int32_t ext_f(int32_t x) { if (x != 2147483647) return 0; return x + 1; }",
            "overflow",
        ),
        (
            "sub overflow",
            "int32_t ext_f(int32_t x) { if (x != INT32_MIN) return 0; return x - 1; }",
            "overflow",
        ),
        (
            "mul overflow",
            "int32_t ext_f(int32_t x) { return 46341 * 46341; }",
            "overflow",
        ),
        (
            "compound += overflow",
            "int32_t ext_f(int32_t x) { if (x != 2147483647) return 0; int32_t y = x; y += 1; return y; }",
            "overflow",
        ),
        (
            "compound -= overflow",
            "int32_t ext_f(int32_t x) { if (x != INT32_MIN) return 0; int32_t y = x; y -= 1; return y; }",
            "overflow",
        ),
        (
            "compound *= overflow",
            "int32_t ext_f(int32_t x) { int32_t y = 46341; y *= 46341; return y; }",
            "overflow",
        ),
        (
            "unary -INT_MIN",
            "int32_t ext_f(int32_t x) { if (x != INT32_MIN) return 0; return -x; }",
            "overflow",
        ),
        (
            "INT_MIN / -1",
            "int32_t ext_f(int32_t x) { if (x != INT32_MIN) return 0; return x / -1; }",
            "overflow",
        ),
        (
            "INT_MIN % -1",
            "int32_t ext_f(int32_t x) { if (x != INT32_MIN) return 0; return x % -1; }",
            "overflow",
        ),
        (
            "negative shift count",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; return 1 << -1; }",
            "shift",
        ),
        (
            "left shift >= width",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; return 1 << 32; }",
            "shift",
        ),
        (
            "right shift >= width",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; return x >> 32; }",
            "shift",
        ),
        (
            "signed left shift overflow",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; return 1 << 31; }",
            "overflow",
        ),
        (
            "left shift of negative signed value",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; return (-1) << 1; }",
            "negative",
        ),
        (
            "uninitialized local read",
            "int32_t ext_f(int32_t x) { if (x != 0) return 0; int32_t y; return y; }",
            "uninitialized",
        ),
    ];
    for (label, body, needle) in cases {
        let src = format!("#include <stdint.h>\n{body}\n");
        let err =
            check_i32_source(&src, "when true => out == 0").expect_err("UB case must fail closed");
        assert!(
            err.contains(needle),
            "{label}: expected error containing `{needle}`, got: {err}"
        );
    }

    // Writes before reads are valid C and must keep verifying.
    let ok_src = "#include <stdint.h>\nint32_t ext_f(int32_t x) { if (x != 0) return 0; int32_t y; y = 0; return y; }\n";
    check_i32_source(ok_src, "when true => out == 0")
        .expect("declared-then-assigned local must verify");

    // int64_t overflow is also rejected.
    let ca64 = r#"unit extprove v1

op extern "c" f as "ext_f"(x: i64) -> i64
  budget mem <= 64B, steps <= 8
  rule when true => out == 0i64
"#;
    let c64 = "#include <stdint.h>\nint64_t ext_f(int64_t x) { if (x != INT64_MAX) return 0L; return x + 1L; }\n";
    let err = verify_c_unit(ca64, c64).expect_err("int64_t overflow must fail closed");
    assert!(err.contains("overflow"), "unexpected error: {err}");
}

// ---------------------------------------------------------------------------
// P1-2: true/false resolution, skipped globals, and magic constant shadowing
// ---------------------------------------------------------------------------

#[test]
fn p1_2_true_false_locals_and_global_declarations_fail_closed() {
    // Local binding named `true`/`false` shadows the C keyword.
    let c_true = "#include <stdint.h>\nint32_t ext_f(int32_t x) { int true = 5; return true; }\n";
    check_i32_source(c_true, "when true => out == 5")
        .expect("local `true` must resolve before the C keyword");
    let c_false =
        "#include <stdint.h>\nint32_t ext_f(int32_t x) { int false = 7; return false; }\n";
    check_i32_source(c_false, "when true => out == 7")
        .expect("local `false` must resolve before the C keyword");

    // Parameter shadows INT32_MAX magic constant.
    let c_param = "#include <stdint.h>\nint32_t ext_f(int32_t INT32_MAX) { return INT32_MAX; }\n";
    check_i32_source(c_param, "when true => out == x")
        .expect("parameter named INT32_MAX must shadow the magic constant");

    // Parameter shadows a Cairn enum macro constant.
    let enum_ca = r#"unit extprove v1
type Mode = Low

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;
    let c_enum_param = "#include <stdint.h>\nint32_t ext_f(int32_t CAIRN_EXTPROVE_MODE_LOW) { return CAIRN_EXTPROVE_MODE_LOW; }\n";
    verify_c_unit(enum_ca, c_enum_param)
        .expect("parameter named CAIRN_* macro must shadow the magic constant");

    // A C function/prototype with the magic constant's name blocks substitution.
    let c_decl_shadow = r#"#include <stdint.h>
int32_t CAIRN_EXTPROVE_MODE_LOW(int32_t x) { return x; }
int32_t ext_f(int32_t x) { return CAIRN_EXTPROVE_MODE_LOW; }
"#;
    let err = verify_c_unit(enum_ca, c_decl_shadow).expect_err(
        "bare identifier shadowed by C declaration must not resolve to a magic constant",
    );
    assert!(
        err.contains("unresolved identifier"),
        "unexpected error: {err}"
    );

    // Unsupported top-level globals fail closed instead of being skipped.
    for (label, src) in [
        (
            "global initializer",
            "#include <stdint.h>\nint32_t g = 1;\nint32_t ext_f(int32_t x) { return 0; }\n",
        ),
        (
            "global CAIRN_* name",
            "#include <stdint.h>\nint32_t CAIRN_EXTPROVE_MODE_LOW = 0;\nint32_t ext_f(int32_t x) { return 0; }\n",
        ),
        (
            "static global",
            "#include <stdint.h>\nstatic int32_t g;\nint32_t ext_f(int32_t x) { return 0; }\n",
        ),
    ] {
        let err = verify_c_unit(enum_ca, src).expect_err("global declaration must fail closed");
        assert!(
            err.contains("top-level") || err.contains("global"),
            "{label}: unexpected error: {err}"
        );
    }

    // Benign typedef / struct / enum declarations remain accepted.
    let benign = r#"#include <stdint.h>
typedef int32_t myint;
struct S { int32_t a; };
enum { K = 1 };
int32_t ext_f(int32_t x) { return 0; }
"#;
    check_i32_source(benign, "when true => out == 0")
        .expect("benign typedef/struct/enum declarations must remain accepted");
}

// ---------------------------------------------------------------------------
// P1-3: per-case fuel supports valid 8-parameter extern ops
// ---------------------------------------------------------------------------

#[test]
fn p1_3_eight_parameter_extern_op_verifies() {
    let ca = r#"unit extprove v1

op extern "c" f as "ext_f8"(a0: i32, a1: i32, a2: i32, a3: i32, a4: i32, a5: i32, a6: i32, a7: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#;
    let c_src = r#"#include <stdint.h>
int32_t ext_f8(int32_t a0, int32_t a1, int32_t a2, int32_t a3,
               int32_t a4, int32_t a5, int32_t a6, int32_t a7) {
  return 0;
}
"#;
    verify_c_unit(ca, c_src).expect("valid 8-parameter extern op must verify with per-case fuel");
}

// ---------------------------------------------------------------------------
// P1-4: lockfile writes reject symlinks and are atomic
// ---------------------------------------------------------------------------

#[cfg(unix)]
#[test]
fn p1_4_lockfile_writes_reject_symlinks_and_are_atomic() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("lock_symlink");
    let victim = tmp.path().join("victim.txt");
    fs::write(&victim, b"victim-content").unwrap();
    let lock_link = tmp.path().join("cairn.lock.json");
    symlink(&victim, &lock_link).unwrap();

    let err = write_lock_file(&lock_link, &[], "irsha", "archsha")
        .expect_err("write_lock_file must reject a symlink target");
    assert!(err.contains("symlink"), "unexpected error: {err}");
    assert_eq!(fs::read(&victim).unwrap(), b"victim-content");
    assert!(
        fs::symlink_metadata(&lock_link)
            .unwrap()
            .file_type()
            .is_symlink()
    );

    let archive_path = tmp.path().join("libcairn.a");
    let header_path = tmp.path().join("cairn.h");
    fs::write(&archive_path, b"archive").unwrap();
    fs::write(&header_path, b"header").unwrap();
    let spec = LockSpec {
        sources: &[],
        ir_sha256: "irsha",
        archive_path: &archive_path,
        header_path: &header_path,
        extern_policy: ExternPolicy::RequireReal,
        extern_inputs: &[],
        has_extern_c: false,
    };
    let err =
        write_lock_spec_with_targets(&lock_link, &spec, "archsha", "hdrsha", &Default::default())
            .expect_err("write_lock_spec_with_targets must reject a symlink target");
    assert!(err.contains("symlink"), "unexpected error: {err}");
    assert_eq!(fs::read(&victim).unwrap(), b"victim-content");

    // Dangling symlink is also rejected.
    let dangling = tmp.path().join("dangling.lock.json");
    symlink(tmp.path().join("missing-target"), &dangling).unwrap();
    let err = write_lock_file(&dangling, &[], "irsha", "archsha")
        .expect_err("dangling symlink must be rejected");
    assert!(err.contains("symlink"), "unexpected error: {err}");

    // Regular-file write succeeds atomically and leaves no temp files behind.
    let real_lock = tmp.path().join("real.lock.json");
    write_lock_file(&real_lock, &[], "irsha", "archsha").expect("atomic lock write");
    let contents = fs::read_to_string(&real_lock).unwrap();
    assert!(contents.contains("cairn.lock.v1"));
    assert!(contents.contains("irsha"));
    for entry in fs::read_dir(tmp.path()).unwrap() {
        let name = entry.unwrap().file_name().to_string_lossy().into_owned();
        assert!(
            !name.contains(".tmp."),
            "atomic write must not leave temp files: {name}"
        );
    }
    // Overwriting an existing regular lock replaces it cleanly.
    write_lock_file(&real_lock, &[], "irsha2", "archsha2").expect("atomic replace");
    let contents = fs::read_to_string(&real_lock).unwrap();
    assert!(contents.contains("irsha2") && !contents.contains("irsha\""));
}

// ---------------------------------------------------------------------------
// P1-5: cross-unit type-name collisions resolved in all four emitters
// ---------------------------------------------------------------------------

#[test]
fn p1_5_cross_unit_type_name_collisions_across_emitters() {
    let u1 = parse_unit(
        r#"unit aB v1
type E = A | B
op pick() -> E
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return E.A;
}
"#,
    )
    .unwrap();
    let u2 = parse_unit(
        r#"unit a_b v1
type E = A | B
op pick() -> E
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return E.B;
}
"#,
    )
    .unwrap();
    let prog = check_program(vec![u1, u2]).expect("aB/a_b units must check");

    let rust_map = rust_type_name_map(&prog);
    let r1 = &rust_map[&("aB".to_string(), "E".to_string())];
    let r2 = &rust_map[&("a_b".to_string(), "E".to_string())];
    assert_ne!(r1, r2, "Rust type names must not collide");
    let rust = emit_rust_module(&prog).unwrap();
    assert!(rust.contains(&format!("pub enum {r1}")), "{rust}");
    assert!(rust.contains(&format!("pub enum {r2}")), "{rust}");
    assert!(rust.contains(&format!("-> {r1}")), "{rust}");
    assert!(rust.contains(&format!("-> {r2}")), "{rust}");
    if let Some(rustc) = find_tool("rustc") {
        let dir = TempDir::new("rust_collision");
        let src = dir.path().join("lib.rs");
        let out = dir.path().join("libcairn_collision.rlib");
        fs::write(&src, &rust).unwrap();
        let res = Command::new(rustc)
            .args(["--edition", "2024", "--crate-type", "lib"])
            .arg(&src)
            .arg("-o")
            .arg(&out)
            .output()
            .expect("spawn rustc");
        assert!(
            res.status.success(),
            "emitted Rust must compile:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let ts_map = ts_type_name_map(&prog);
    let t1 = &ts_map[&("aB".to_string(), "E".to_string())];
    let t2 = &ts_map[&("a_b".to_string(), "E".to_string())];
    assert_ne!(t1, t2, "TypeScript type names must not collide");
    let ts = emit_ts_module(&prog).unwrap();
    assert!(ts.contains(&format!("export const {t1}")), "{ts}");
    assert!(ts.contains(&format!("export const {t2}")), "{ts}");
    assert!(ts.contains(&format!("): {t1} {{")), "{ts}");
    assert!(ts.contains(&format!("): {t2} {{")), "{ts}");

    let py_map = py_type_name_map(&prog);
    let p1 = &py_map[&("aB".to_string(), "E".to_string())];
    let p2 = &py_map[&("a_b".to_string(), "E".to_string())];
    assert_ne!(p1, p2, "Python type names must not collide");
    let py = emit_py_module(&prog).unwrap();
    assert!(
        py.contains(&format!("class {p1}(_cairn_enum.IntEnum):")),
        "{py}"
    );
    assert!(
        py.contains(&format!("class {p2}(_cairn_enum.IntEnum):")),
        "{py}"
    );
    assert!(py.contains(&format!("-> {p1}:")), "{py}");
    assert!(py.contains(&format!("-> {p2}:")), "{py}");
    if let Some(python) = find_tool("python3") {
        let dir = TempDir::new("py_collision");
        let src = dir.path().join("mod.py");
        fs::write(&src, &py).unwrap();
        let res = Command::new(python)
            .args(["-I", "-m", "py_compile"])
            .arg(&src)
            .output()
            .expect("spawn python3");
        assert!(
            res.status.success(),
            "emitted Python must compile:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let go_map = go_type_name_map(&prog);
    let g1 = &go_map[&("aB".to_string(), "E".to_string())];
    let g2 = &go_map[&("a_b".to_string(), "E".to_string())];
    assert_ne!(g1, g2, "Go type names must not collide");
    let go = emit_go_module(&prog, "cairncollision").unwrap();
    assert!(go.contains(&format!("type {g1} int32")), "{go}");
    assert!(go.contains(&format!("type {g2} int32")), "{go}");
    if let Some(go_bin) = find_tool("go") {
        let dir = TempDir::new("go_collision");
        fs::write(
            dir.path().join("go.mod"),
            "module cairncollision\n\ngo 1.22\n",
        )
        .unwrap();
        fs::write(dir.path().join("cairn_verified.go"), &go).unwrap();
        let res = Command::new(go_bin)
            .current_dir(dir.path())
            .args(["build", "./..."])
            .output()
            .expect("spawn go");
        assert!(
            res.status.success(),
            "emitted Go must build:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }
}

// ---------------------------------------------------------------------------
// P1-6: Rust op-function shadowing and `_` identifier emission
// ---------------------------------------------------------------------------

#[test]
fn p1_6_rust_op_function_shadowing_and_underscore_identifiers() {
    let src = r#"unit u v1

op g() -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return 1;
}

op f(u_g: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out == u_g + 1
{
  return g() + u_g;
}

op h(_: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out == 0
{
  return _;
}
"#;
    let prog = parse_check(src);
    let rust = emit_rust_module(&prog).unwrap();
    assert!(
        rust.contains("fn u_f(cairn_l_u_g: i32)"),
        "colliding parameter must be renamed away from op function `u_g`:\n{rust}"
    );
    assert!(
        rust.contains("u_g().wrapping_add(cairn_l_u_g)"),
        "body must call op `u_g` while reading renamed parameter:\n{rust}"
    );
    assert!(
        rust.contains("fn u_h(cairn_u__: i32)"),
        "`_` identifier must escape to a valid Rust binding:\n{rust}"
    );
    let rustc = find_tool("rustc").expect("rustc is required for Rust emission regression");
    let dir = TempDir::new("rust_shadow");
    let file = dir.path().join("lib.rs");
    let out = dir.path().join("libcairn_shadow.rlib");
    fs::write(&file, &rust).unwrap();
    let res = Command::new(rustc)
        .args(["--edition", "2024", "--crate-type", "lib", "-D", "warnings"])
        .arg(&file)
        .arg("-o")
        .arg(&out)
        .output()
        .expect("spawn rustc");
    assert!(
        res.status.success(),
        "emitted Rust must compile under rustc:\n{rust}\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
}

// ---------------------------------------------------------------------------
// P2-1: TypeScript duplicate parameter names disambiguated
// ---------------------------------------------------------------------------

#[test]
fn p2_1_ts_duplicate_parameter_names_disambiguated() {
    let src = r#"unit tsparam v1

op f(_a: i32, a: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when true => out == _a
{
  return _a;
}
"#;
    let prog = parse_check(src);
    let ts = emit_ts_module(&prog).unwrap();
    let marker = "export function tsparam_f(";
    let start = ts.find(marker).expect("emitted function present") + marker.len();
    let rest = &ts[start..];
    let end = rest
        .find("): number")
        .expect("function return type present");
    let params = &rest[..end];
    let names: Vec<&str> = params
        .split(", ")
        .map(|p| p.split(':').next().unwrap().trim())
        .collect();
    let unique: BTreeSet<&str> = names.iter().copied().collect();
    assert_eq!(
        names.len(),
        unique.len(),
        "TypeScript parameter names must be unique: {params}"
    );
    assert_eq!(names.len(), 2, "expected two params: {params}");
    assert!(params.contains("_a") && params.contains("_a_1"), "{params}");
}

// ---------------------------------------------------------------------------
// P2-2 / P2-3: symlink/FIFO/unbounded readers fail closed
// ---------------------------------------------------------------------------

#[cfg(unix)]
#[test]
fn p2_2_p2_3_symlink_and_io_readers_fail_closed() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("readers");
    let archive = tmp.path().join("libcairn.a");
    let archive_target = tmp.path().join("archive-target.a");
    fs::write(&archive_target, b"real archive bytes").unwrap();
    fs::write(&archive, b"real archive bytes").unwrap();
    let archive_sha = sha256_hex(b"real archive bytes");

    let lock_path = tmp.path().join("cairn.lock.json");
    write_lock_file(&lock_path, &[], "irsha", &archive_sha).expect("write lock");
    let spec = LockSpec {
        sources: &[],
        ir_sha256: "irsha",
        archive_path: &archive,
        header_path: &tmp.path().join("cairn.h"),
        extern_policy: ExternPolicy::RequireReal,
        extern_inputs: &[],
        has_extern_c: false,
    };
    assert!(
        matches!(
            evaluate_lock_spec_with_targets(&lock_path, &spec, &EmitTargets::default()),
            LockStatus::CacheHit {}
        ),
        "real archive lock must cache-hit"
    );

    // Replace archive with a symlink: lock evaluation must not follow it.
    fs::remove_file(&archive).unwrap();
    symlink(&archive_target, &archive).unwrap();
    let status = evaluate_lock_spec_with_targets(&lock_path, &spec, &EmitTargets::default());
    match status {
        LockStatus::CacheMiss { reason } => {
            assert!(
                reason.contains("symlink") || reason.contains("non-regular"),
                "unexpected reason: {reason}"
            );
        }
        other => panic!("symlink archive must be a cache miss, got {other:?}"),
    }

    // Header symlink is also rejected by hardened lock evaluation.
    let archive2 = tmp.path().join("archive2.a");
    let header = tmp.path().join("cairn.h");
    let header_target = tmp.path().join("header-target.h");
    fs::write(&archive2, b"archive2").unwrap();
    fs::write(&header, b"header bytes").unwrap();
    fs::write(&header_target, b"header bytes").unwrap();
    let spec2 = LockSpec {
        sources: &[],
        ir_sha256: "irsha2",
        archive_path: &archive2,
        header_path: &header,
        extern_policy: ExternPolicy::RequireReal,
        extern_inputs: &[],
        has_extern_c: false,
    };
    let lock2 = tmp.path().join("lock2.json");
    write_lock_spec_with_targets(
        &lock2,
        &spec2,
        &sha256_hex(b"archive2"),
        &sha256_hex(b"header bytes"),
        &Default::default(),
    )
    .expect("write hardened lock");
    fs::remove_file(&header).unwrap();
    symlink(&header_target, &header).unwrap();
    let status = evaluate_lock_spec_with_targets(&lock2, &spec2, &EmitTargets::default());
    match status {
        LockStatus::CacheMiss { reason } => {
            assert!(
                reason.contains("symlink") || reason.contains("non-regular"),
                "unexpected reason: {reason}"
            );
        }
        other => panic!("symlink header must be a cache miss, got {other:?}"),
    }

    // Artifact digest hashing rejects symlinked artifacts.
    let artifact_target = tmp.path().join("artifact-target.ll");
    let artifact_dir = tmp.path().join("artifacts");
    fs::create_dir_all(&artifact_dir).unwrap();
    for name in [
        "cairn.ir.json",
        "verify.ll",
        "release.ll",
        "cairn.h",
        "libcairn.a",
    ] {
        let p = artifact_dir.join(name);
        if name == "verify.ll" {
            fs::write(&artifact_target, b"ll").unwrap();
            symlink(&artifact_target, &p).unwrap();
        } else {
            fs::write(&p, b"artifact").unwrap();
        }
    }
    let err = artifact_digests(&artifact_dir).expect_err("symlink artifact must be rejected");
    assert!(err.contains("symlink"), "unexpected error: {err}");

    // Extern coverage propagates read errors instead of silently stubbing.
    let prog = parse_check(
        r#"unit cover v1

op extern "c" f as "ext_f"(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == 0
"#,
    );
    let symlink_c = tmp.path().join("link.c");
    symlink(tmp.path().join("no-such.c"), &symlink_c).unwrap();
    for path in [symlink_c.clone(), tmp.path().join("missing.c")] {
        let refusals = evaluate_extern_coverage(&prog, &[path], ExternPolicy::AllowStubs)
            .expect_err("unreadable extern input must fail closed even under AllowStubs");
        assert_eq!(refusals.len(), 1);
        assert!(
            matches!(&refusals[0], ExternRefusal::Io { reason } if reason.contains("symlink") || reason.contains("failed")),
            "unexpected refusal: {refusals:?}"
        );
    }
    let real_c = tmp.path().join("real.c");
    fs::write(
        &real_c,
        b"#include <stdint.h>\nint32_t ext_f(int32_t x) { return 0; }\n",
    )
    .unwrap();
    let coverage = evaluate_extern_coverage(&prog, &[real_c], ExternPolicy::RequireReal).unwrap();
    assert!(coverage.stubbed_symbols.is_empty());

    // proof.rs regular-file reader rejects symlinks (and FIFOs via metadata).
    let target = tmp.path().join("proof-target.json");
    fs::write(&target, b"{}").unwrap();
    let symlink_proof = tmp.path().join("cairn.proof.json");
    symlink(&target, &symlink_proof).unwrap();
    let bound = read_regular_file_bounded(&symlink_proof, 1024, "proof").expect_err("symlink");
    assert!(bound.contains("symlink"), "unexpected error: {bound}");
}

// ---------------------------------------------------------------------------
// P2-4: dotted declaration identifiers rejected
// ---------------------------------------------------------------------------

#[test]
fn p2_4_dotted_declaration_identifiers_rejected() {
    let cases = [
        "unit dotty v1\ntype A.B = X | Y\n",
        "unit dotty v1\ntype E = A.B | C\n",
        "unit dotty v1\ntype S = { a.b: i32 }\n",
        "unit dotty v1\nop a.b(x: i32) -> i32\n  budget mem <= 64B, steps <= 8\n  trace forbid io\n{\n  return x;\n}\n",
        "unit dotty v1\nop f(x.y: i32) -> i32\n  budget mem <= 64B, steps <= 8\n  trace forbid io\n{\n  return x.y;\n}\n",
    ];
    for src in cases {
        let unit = parse_unit(src).unwrap_or_else(|e| panic!("parse failed for `{src}`: {e}"));
        let err = check_program(vec![unit]).expect_err("dotted declaration name must be rejected");
        assert!(
            err.contains("invalid") && err.contains("dotted"),
            "unexpected error for `{src}`: {err}"
        );
    }

    // Dotted unit names and qualified enum references remain valid.
    let ok = r#"unit my.unit v1
type E = X | Y
op choose() -> E
  budget mem <= 0B, steps <= 8
  trace forbid io
  rule when true => out == E.X
{
  return E.X;
}
"#;
    let prog = parse_check(ok);
    assert_eq!(prog.units[0].name, "my.unit");
}

// ---------------------------------------------------------------------------
// P2-5: GNU/C11/C23 keywords rejected for symbols and escaped by c_ident
// ---------------------------------------------------------------------------

#[test]
fn p2_5_gnu_c11_c23_keywords_rejected_and_escaped() {
    let keywords = [
        "asm",
        "typeof",
        "typeof_unqual",
        "__attribute__",
        "alignas",
        "alignof",
        "constexpr",
        "nullptr",
        "static_assert",
        "thread_local",
        "_Alignas",
        "_Alignof",
        "_Atomic",
        "_BitInt",
        "_Generic",
        "_Noreturn",
        "_Static_assert",
        "_Thread_local",
    ];
    for kw in keywords {
        let err = validate_extern_c_symbol(kw).expect_err("keyword symbol must be rejected");
        assert!(err.contains("C symbol"), "unexpected error for {kw}: {err}");
    }

    let fields: Vec<String> = keywords
        .iter()
        .map(|kw| format!("  {kw}: i32", kw = kw))
        .collect();
    let src = format!("unit kw v1\ntype S = {{\n{}\n}}\n", fields.join(",\n"));
    let prog = parse_check(&src);
    let header = emit_c_header(&prog);
    for kw in keywords {
        let escaped = format!("cairn_k_{kw}");
        assert!(
            header.contains(&format!("int32_t {escaped};")),
            "header must escape `{kw}` to `{escaped}`:\n{header}"
        );
    }
}
