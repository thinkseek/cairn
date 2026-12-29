//! Integration tests for Objective 19 verifier & C99 fallback soundness fixes:
//! 1. Conditional `trace when <cond> => forbid io` enforcement for direct and
//!    transitive `extern "c"` and `extern "exec"` IO sources.
//! 2. Fail-closed trace buffer overflow detection at `TRACE_CAPACITY` (4096).
//! 3. Product struct `==`/`!=` lowering via `cairn_eq_<tbase>` across native
//!    bodies, `rule`s, `trace when` predicates, and `extern "c"` boundary rules
//!    with dual-backend (`clang-llvm` + `CAIRN_FORCE_C99_FALLBACK=1`) parity.
//! 4. `-I <out_dir>` passed when linking `--extern <file.c>` outside `out_dir`
//!    so foreign C files can `#include "cairn.h"`.
//! 5. Strict `read_lock_file` / `evaluate_lock` via `crate::json` rejecting
//!    duplicate keys, malformed numbers, and invalid escapes.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::verify::{
    CCodeMode, LockStatus, TRACE_CAPACITY, emit_native_c, evaluate_lock, op_is_io_source,
    read_lock_file, struct_eq_helper_name,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_trace_struct_verify_{label}_{}_{n}",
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

#[derive(Clone, Copy, Debug)]
enum BackendMode {
    DefaultLlvm,
    ForceC99,
}

impl BackendMode {
    fn label(self) -> &'static str {
        match self {
            Self::DefaultLlvm => "default-llvm",
            Self::ForceC99 => "c99-fallback",
        }
    }

    fn expected_proof_backend(self) -> &'static str {
        match self {
            Self::DefaultLlvm => "clang-llvm",
            Self::ForceC99 => "c99-fallback",
        }
    }
}

fn true_binary_path() -> &'static str {
    if Path::new("/bin/true").is_file() {
        "/bin/true"
    } else if Path::new("/usr/bin/true").is_file() {
        "/usr/bin/true"
    } else {
        panic!("expected /bin/true or /usr/bin/true to exist")
    }
}

fn has_clang() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn modes_to_test() -> Vec<BackendMode> {
    if has_clang() {
        vec![BackendMode::DefaultLlvm, BackendMode::ForceC99]
    } else {
        vec![BackendMode::ForceC99]
    }
}

fn c_driver_for(mode: BackendMode) -> (PathBuf, Vec<String>) {
    if matches!(mode, BackendMode::DefaultLlvm) && has_clang() {
        return (PathBuf::from("clang"), Vec::new());
    }
    for name in ["cc", "gcc", "clang"] {
        if let Some(path) = env::var_os("PATH").and_then(|p| {
            env::split_paths(&p)
                .map(|d| d.join(name))
                .find(|c| c.is_file())
        }) {
            return (path, Vec::new());
        }
    }
    panic!("no C compiler available for harness link")
}

fn run_cairnc_build(
    mode: BackendMode,
    ca_files: &[&Path],
    out_dir: &Path,
    extern_files: &[&Path],
    allow_stubs: bool,
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.arg("build");
    for f in ca_files {
        cmd.arg(f);
    }
    cmd.arg("--out").arg(out_dir);
    for ext in extern_files {
        cmd.arg("--extern").arg(ext);
    }
    if allow_stubs {
        cmd.arg("--allow-extern-stubs");
    }
    match mode {
        BackendMode::DefaultLlvm => {
            cmd.env_remove("CAIRN_FORCE_C99_FALLBACK");
        }
        BackendMode::ForceC99 => {
            cmd.env("CAIRN_FORCE_C99_FALLBACK", "1");
        }
    }
    cmd.output().expect("spawn cairnc build")
}

fn combined_output(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_no_proof_or_archive(out_dir: &Path, ctx: &str) {
    assert!(
        !out_dir.join("cairn.proof.json").exists(),
        "{ctx}: cairn.proof.json must not be emitted on failure"
    );
    assert!(
        !out_dir.join("libcairn.a").exists(),
        "{ctx}: libcairn.a must not be emitted on failure"
    );
}

fn assert_proof_backend(out_dir: &Path, mode: BackendMode, ctx: &str) -> Json {
    let text = fs::read_to_string(out_dir.join("cairn.proof.json"))
        .unwrap_or_else(|e| panic!("{ctx}: missing cairn.proof.json: {e}"));
    let json = parse_json(&text).unwrap_or_else(|e| panic!("{ctx}: bad proof JSON: {e}"));
    let backend = json.get("backend").and_then(Json::as_str).unwrap_or("");
    assert_eq!(
        backend,
        mode.expected_proof_backend(),
        "{ctx}: unexpected backend in cairn.proof.json"
    );
    json
}

fn find_op<'a>(
    prog: &'a cairn::check::ResolvedProgram,
    unit: &str,
    op: &str,
) -> &'a cairn::ast::OpDecl {
    prog.units
        .iter()
        .find(|u| u.name == unit)
        .expect("unit present")
        .ops
        .iter()
        .find(|o| o.name == op)
        .expect("op present")
}

// ---------------------------------------------------------------------------
// 1. Public API contracts
// ---------------------------------------------------------------------------

#[test]
fn public_api_contracts_trace_capacity_io_source_and_helper_name() {
    assert_eq!(TRACE_CAPACITY, 4096);
    assert_eq!(
        struct_eq_helper_name("pa.approval", "Decision"),
        "cairn_eq_cairn_pa_approval_Decision"
    );

    let true_bin = true_binary_path();
    let src = format!(
        r#"
unit api_io v1

op extern "c" impure_c as "c_impure"(x: i32) -> i32
  budget mem <= 0B, steps <= 4

op extern "c" cond_forbid_c as "c_cond_forbid"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace when x == 0 => forbid io

op extern "c" pure_c as "c_pure"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io

op extern "exec" run_true as "{true_bin}"() -> i32
  budget mem <= 0B, steps <= 4

op native_wrapper(x: i32) -> i32
  budget mem <= 0B, steps <= 16
{{
  return impure_c(x);
}}
"#
    );
    let prog = check_program(vec![parse_unit(&src).expect("parse")]).expect("check");
    assert!(op_is_io_source(find_op(&prog, "api_io", "impure_c")));
    assert!(
        op_is_io_source(find_op(&prog, "api_io", "cond_forbid_c")),
        "extern \"c\" without top-level forbid io must remain an IO source"
    );
    assert!(!op_is_io_source(find_op(&prog, "api_io", "pure_c")));
    assert!(op_is_io_source(find_op(&prog, "api_io", "run_true")));
    assert!(!op_is_io_source(find_op(&prog, "api_io", "native_wrapper")));
}

#[test]
fn smt_eligibility_ignores_runtime_trace_clauses() {
    let src = r#"
unit callee_trace v1

op extern "c" step_a as "c_step_a"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io

op callee_with_req(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace require step_a
{
  return x;
}

op callee_pure(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace forbid io
{
  return x + 1;
}

op caller_mid(x: i32) -> i32
  budget mem <= 0B, steps <= 16
{
  return callee_with_req(x);
}

op caller_impure_trace(x: i32) -> i32
  budget mem <= 0B, steps <= 24
{
  return caller_mid(x);
}

op caller_pure(x: i32) -> i32
  budget mem <= 0B, steps <= 16
{
  return callee_pure(x);
}
"#;
    let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
    let unit = &prog.units[0];
    assert!(cairn::smt::op_is_smt_eligible(
        &prog,
        unit,
        find_op(&prog, "callee_trace", "caller_impure_trace")
    ));
    assert!(cairn::smt::op_is_smt_eligible(
        &prog,
        unit,
        find_op(&prog, "callee_trace", "caller_pure")
    ));
}

// ---------------------------------------------------------------------------
// 2. Conditional `trace when readonly == true => forbid io`
// ---------------------------------------------------------------------------

#[test]
fn conditional_forbid_io_fails_closed_for_direct_and_transitive_extern_c_and_exec() {
    let true_bin = true_binary_path();
    let cases = [
        (
            "direct_extern_c",
            "io_direct_c.write_c",
            r#"
unit io_direct_c v1
op extern "c" write_c as "c_write_direct"() -> i32
  budget mem <= 0B, steps <= 4
op act(readonly: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace when readonly == true => forbid io
{
  if readonly {
    return write_c();
  }
  return 0;
}
"#
            .to_string(),
            Some("int32_t c_write_direct(void) { return 1; }\n"),
        ),
        (
            "transitive_extern_c",
            "io_trans_c.write_c",
            r#"
unit io_trans_c v1
op extern "c" write_c as "c_write_trans"() -> i32
  budget mem <= 0B, steps <= 4
op helper_write() -> i32
  budget mem <= 0B, steps <= 16
{
  return write_c();
}
op act(readonly: bool) -> i32
  budget mem <= 0B, steps <= 32
  trace when readonly == true => forbid io
{
  if readonly {
    return helper_write();
  }
  return 0;
}
"#
            .to_string(),
            Some("int32_t c_write_trans(void) { return 2; }\n"),
        ),
        (
            "direct_extern_exec",
            "io_direct_exec.exec_true",
            format!(
                r#"
unit io_direct_exec v1
op extern "exec" exec_true as "{true_bin}"() -> i32
  budget mem <= 0B, steps <= 4
op act(readonly: bool) -> i32
  budget mem <= 0B, steps <= 16
  trace when readonly == true => forbid io
{{
  if readonly {{
    return exec_true();
  }}
  return 0;
}}
"#
            ),
            None,
        ),
        (
            "transitive_extern_exec",
            "io_trans_exec.exec_true",
            format!(
                r#"
unit io_trans_exec v1
op extern "exec" exec_true as "{true_bin}"() -> i32
  budget mem <= 0B, steps <= 4
op helper_exec() -> i32
  budget mem <= 0B, steps <= 16
{{
  return exec_true();
}}
op act(readonly: bool) -> i32
  budget mem <= 0B, steps <= 32
  trace when readonly == true => forbid io
{{
  if readonly {{
    return helper_exec();
  }}
  return 0;
}}
"#
            ),
            None,
        ),
    ];

    for (name, offending_qname, src, ext_c) in cases {
        for mode in modes_to_test() {
            let dir = TempDir::new(&format!("forbid_io_{name}_{}", mode.label()));
            let ca = dir.path().join("spec.ca");
            let out_dir = dir.path().join("out");
            fs::write(&ca, &src).unwrap();
            let ext_path = ext_c.map(|code| {
                let p = dir.path().join("ext.c");
                fs::write(&p, format!("#include <stdint.h>\n{code}")).unwrap();
                p
            });
            let exts: Vec<&Path> = ext_path.iter().map(PathBuf::as_path).collect();
            let out = run_cairnc_build(mode, &[&ca], &out_dir, &exts, false);
            let ctx = format!("{name} ({})", mode.label());
            assert_eq!(
                out.status.code(),
                Some(4),
                "{ctx}: expected exit code 4, got {:?}\n{}",
                out.status.code(),
                combined_output(&out)
            );
            let text = combined_output(&out);
            assert!(
                text.contains("COUNTEREXAMPLE: trace `forbid io` violated by"),
                "{ctx}: missing forbid io counterexample:\n{text}"
            );
            assert!(
                text.contains(offending_qname),
                "{ctx}: counterexample must name `{offending_qname}`:\n{text}"
            );
            assert_no_proof_or_archive(&out_dir, &ctx);
        }
    }
}

#[test]
fn conditional_forbid_io_passes_when_io_only_in_false_branch_or_callee_is_pure() {
    let true_bin = true_binary_path();
    let src = format!(
        r#"
unit io_ok v1

op extern "c" impure_c as "c_impure_ok"() -> i32
  budget mem <= 0B, steps <= 4

op extern "c" pure_c as "c_pure_ok"() -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io

op extern "exec" exec_true as "{true_bin}"() -> i32
  budget mem <= 0B, steps <= 4

op act_c(readonly: bool) -> i32
  budget mem <= 0B, steps <= 32
  trace when readonly == true => forbid io
{{
  if readonly {{
    return pure_c();
  }}
  return impure_c();
}}

op act_exec(readonly: bool) -> i32
  budget mem <= 0B, steps <= 32
  trace when readonly == true => forbid io
{{
  if readonly {{
    return pure_c();
  }}
  return exec_true();
}}
"#
    );

    for mode in modes_to_test() {
        let dir = TempDir::new(&format!("forbid_io_ok_{}", mode.label()));
        let ca = dir.path().join("io_ok.ca");
        let ext = dir.path().join("ext.c");
        let out_dir = dir.path().join("out");
        fs::write(&ca, &src).unwrap();
        fs::write(
            &ext,
            "#include <stdint.h>\nint32_t c_impure_ok(void) { return 7; }\nint32_t c_pure_ok(void) { return 3; }\n",
        )
        .unwrap();
        let out = run_cairnc_build(mode, &[&ca], &out_dir, &[&ext], false);
        let ctx = format!("io_ok ({})", mode.label());
        assert!(
            out.status.success(),
            "{ctx}: expected success:\n{}",
            combined_output(&out)
        );
        assert_proof_backend(&out_dir, mode, &ctx);
        assert!(out_dir.join("libcairn.a").is_file());
    }
}

// ---------------------------------------------------------------------------
// 3. Fail-closed trace buffer overflow
// ---------------------------------------------------------------------------

#[test]
fn trace_buffer_overflow_fails_closed_and_enforces_exact_capacity_boundary() {
    let make_src = |iters: u32| {
        format!(
            r#"
unit overflow_u v1

op helper() -> i32
  budget mem <= 0B, steps <= 4
{{
  return 1;
}}

op loop_it() -> i32
  budget mem <= 0B, steps <= 65536
{{
  let acc: i32 = 0;
  repeat {iters} {{
    acc = acc + helper();
  }}
  return acc;
}}
"#
        )
    };

    for mode in modes_to_test() {
        // 4100 helper calls + 1 caller entry = 4101 > 4096 -> must fail closed.
        let dir = TempDir::new(&format!("overflow_4100_{}", mode.label()));
        let ca = dir.path().join("overflow.ca");
        let out_dir = dir.path().join("out");
        fs::write(&ca, make_src(4100)).unwrap();
        let out = run_cairnc_build(mode, &[&ca], &out_dir, &[], false);
        let ctx = format!("overflow 4100 ({})", mode.label());
        assert_eq!(
            out.status.code(),
            Some(4),
            "{ctx}: expected exit code 4:\n{}",
            combined_output(&out)
        );
        let text = combined_output(&out);
        assert!(
            text.contains("COUNTEREXAMPLE: trace buffer overflow (cap 4096)"),
            "{ctx}: missing overflow diagnostic:\n{text}"
        );
        assert_no_proof_or_archive(&out_dir, &ctx);

        // Exact boundary: 4095 helper calls + 1 caller entry = 4096 == TRACE_CAPACITY -> passes.
        let ok_dir = TempDir::new(&format!("overflow_4095_{}", mode.label()));
        let ok_ca = ok_dir.path().join("exact_cap.ca");
        let ok_out_dir = ok_dir.path().join("out");
        fs::write(&ok_ca, make_src(4095)).unwrap();
        let ok_out = run_cairnc_build(mode, &[&ok_ca], &ok_out_dir, &[], false);
        let ok_ctx = format!("exact 4095 ({})", mode.label());
        assert!(
            ok_out.status.success(),
            "{ok_ctx}: expected success at exact TRACE_CAPACITY:\n{}",
            combined_output(&ok_out)
        );
        assert_proof_backend(&ok_out_dir, mode, &ok_ctx);

        // One over boundary: 4096 helper calls + 1 caller entry = 4097 > 4096 -> fails closed.
        let over_dir = TempDir::new(&format!("overflow_4096_{}", mode.label()));
        let over_ca = over_dir.path().join("over_by_one.ca");
        let over_out_dir = over_dir.path().join("out");
        fs::write(&over_ca, make_src(4096)).unwrap();
        let over_out = run_cairnc_build(mode, &[&over_ca], &over_out_dir, &[], false);
        let over_ctx = format!("over-by-one 4096 ({})", mode.label());
        assert_eq!(
            over_out.status.code(),
            Some(4),
            "{over_ctx}: expected exit code 4:\n{}",
            combined_output(&over_out)
        );
        assert!(
            combined_output(&over_out).contains("COUNTEREXAMPLE: trace buffer overflow (cap 4096)"),
            "{over_ctx}: missing overflow diagnostic:\n{}",
            combined_output(&over_out)
        );
        assert_no_proof_or_archive(&over_out_dir, &over_ctx);
    }
}

// ---------------------------------------------------------------------------
// 4. Struct `==`/`!=` dual-backend parity & single operand evaluation
// ---------------------------------------------------------------------------

#[test]
fn struct_equality_passes_with_single_evaluation_across_llvm_and_c99_backends() {
    let src = r#"
unit struct_eq_ok v1

type Mode = Idle | Run
type Pair = { flag: bool, val: i32, mode: Mode }
type Big = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op helper() -> i32
  budget mem <= 0B, steps <= 4
{
  return 1;
}

op extern "c" ext_pair as "c_ext_pair"(flag: bool) -> Pair
  budget mem <= 0B, steps <= 4
  rule when flag == true => out == Pair { flag: true, val: 7, mode: Mode.Run }
  rule when flag == false => out != Pair { flag: true, val: 7, mode: Mode.Run }

op extern "c" counted_pair as "c_counted_pair"(flag: bool) -> Pair
  budget mem <= 0B, steps <= 4

op eq_body(flag: bool) -> bool
  budget mem <= 0B, steps <= 32
  rule when flag == true => out == true
  rule when flag == false => out == false
{
  let a: Pair = Pair { flag: flag, val: 7, mode: Mode.Run };
  let b: Pair = Pair { flag: true, val: 7, mode: Mode.Run };
  return a == b;
}

op ne_body(flag: bool) -> bool
  budget mem <= 0B, steps <= 32
  rule when flag == true => out == false
  rule when flag == false => out == true
{
  let a: Pair = Pair { flag: flag, val: 7, mode: Mode.Run };
  let b: Pair = Pair { flag: true, val: 7, mode: Mode.Run };
  return a != b;
}

op eq_big(flag: bool) -> bool
  budget mem <= 0B, steps <= 32
  rule when true => out == flag
{
  let x: Big = Big { a: 1, b: 2, c: 3, d: 4, e: 5 };
  if flag {
    return x == Big { a: 1, b: 2, c: 3, d: 4, e: 5 };
  }
  return x == Big { a: 1, b: 2, c: 3, d: 4, e: 9 };
}

op struct_rule_and_trace(p: Pair) -> Pair
  budget mem <= 0B, steps <= 32
  trace when p == Pair { flag: true, val: 7, mode: Mode.Run } => require helper
  trace when p != Pair { flag: true, val: 7, mode: Mode.Run } => forbid helper
  rule when p == Pair { flag: true, val: 7, mode: Mode.Run } => out == p
  rule when p != Pair { flag: true, val: 7, mode: Mode.Run } => out != Pair { flag: true, val: 7, mode: Mode.Run }
{
  if p == Pair { flag: true, val: 7, mode: Mode.Run } {
    let dummy: i32 = helper();
    return Pair { flag: true, val: 7, mode: Mode.Run };
  }
  return Pair { flag: false, val: 0, mode: Mode.Idle };
}

op eq_counted_calls(flag: bool) -> bool
  budget mem <= 0B, steps <= 32
{
  return counted_pair(flag) == counted_pair(true);
}
"#;

    let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
    for c_mode in [CCodeMode::Verify, CCodeMode::Release] {
        let c_src = emit_native_c(&prog, c_mode);
        assert!(
            c_src.contains("static inline bool cairn_eq_cairn_struct_eq_ok_Pair(cairn_struct_eq_ok_Pair _a, cairn_struct_eq_ok_Pair _b)"),
            "missing Pair eq helper in {c_mode:?}:\n{c_src}"
        );
        assert!(
            c_src.contains("static inline bool cairn_eq_cairn_struct_eq_ok_Big(cairn_struct_eq_ok_Big _a, cairn_struct_eq_ok_Big _b)"),
            "missing Big eq helper in {c_mode:?}:\n{c_src}"
        );
        assert!(
            c_src.contains("cairn_eq_cairn_struct_eq_ok_Pair(_cairn_l0, _cairn_l1)"),
            "call operands must be evaluated left-to-right once each into temps for cairn_eq helper in {c_mode:?}:\n{c_src}"
        );
        assert_eq!(
            c_src
                .matches("= cairn_extwrap_struct_eq_ok__counted_pair(")
                .count(),
            2,
            "each counted_pair call must be emitted exactly once in {c_mode:?}:\n{c_src}"
        );
    }

    let ext_c_src = r#"
#include <stdbool.h>
#include <stdint.h>
enum { CAIRN_STRUCT_EQ_OK_MODE_IDLE = 0, CAIRN_STRUCT_EQ_OK_MODE_RUN = 1 };
typedef struct cairn_struct_eq_ok_Pair {
  bool flag;
  int32_t val;
  int32_t mode;
} cairn_struct_eq_ok_Pair;
static int32_t g_eval_calls = 0;
cairn_struct_eq_ok_Pair c_ext_pair(bool flag) {
  if (flag) {
    return (cairn_struct_eq_ok_Pair){ .flag = true, .val = 7, .mode = CAIRN_STRUCT_EQ_OK_MODE_RUN };
  }
  return (cairn_struct_eq_ok_Pair){ .flag = false, .val = 0, .mode = CAIRN_STRUCT_EQ_OK_MODE_IDLE };
}
cairn_struct_eq_ok_Pair c_counted_pair(bool flag) {
  g_eval_calls += 1;
  return (cairn_struct_eq_ok_Pair){ .flag = flag, .val = 7, .mode = CAIRN_STRUCT_EQ_OK_MODE_RUN };
}
int32_t c_get_eval_calls(void) { return g_eval_calls; }
"#;

    let harness_c_src = r#"
#include <stdio.h>
#include "cairn.h"
int32_t c_get_eval_calls(void);
int main(void) {
  int32_t before = c_get_eval_calls();
  bool eq = cairn_struct_eq_ok__eq_counted_calls(true);
  int32_t after = c_get_eval_calls();
  if (!eq || (after - before) != 2) {
    fprintf(stderr, "eq=%d calls=%d\n", (int)eq, (int)(after - before));
    return 1;
  }
  if (!cairn_struct_eq_ok__eq_big(true) || cairn_struct_eq_ok__eq_big(false)) {
    return 2;
  }
  printf("STRUCT_EQ_SINGLE_EVAL_OK\n");
  return 0;
}
"#;

    for mode in modes_to_test() {
        let dir = TempDir::new(&format!("struct_eq_ok_{}", mode.label()));
        let ext_dir = TempDir::new(&format!("struct_eq_ok_ext_{}", mode.label()));
        let ca = dir.path().join("struct_eq_ok.ca");
        let ext = ext_dir.path().join("ext.c");
        let out_dir = dir.path().join("out");
        let harness = dir.path().join("harness.c");
        let bin = dir.path().join("harness");
        fs::write(&ca, src).unwrap();
        fs::write(&ext, ext_c_src).unwrap();

        let out = run_cairnc_build(mode, &[&ca], &out_dir, &[&ext], false);
        let ctx = format!("struct_eq_ok ({})", mode.label());
        assert!(
            out.status.success(),
            "{ctx}: expected success:\n{}",
            combined_output(&out)
        );
        assert_proof_backend(&out_dir, mode, &ctx);

        fs::write(&harness, harness_c_src).unwrap();
        let (driver, prefix) = c_driver_for(mode);
        let link = Command::new(&driver)
            .args(&prefix)
            .args([
                "-O2",
                "-I",
                out_dir.to_str().unwrap(),
                harness.to_str().unwrap(),
                ext.to_str().unwrap(),
                out_dir.join("libcairn.a").to_str().unwrap(),
                "-o",
                bin.to_str().unwrap(),
            ])
            .output()
            .expect("link harness");
        assert!(
            link.status.success(),
            "{ctx}: harness link failed:\n{}",
            combined_output(&link)
        );
        let run = Command::new(&bin).output().expect("run harness");
        assert!(
            run.status.success(),
            "{ctx}: harness run failed:\n{}",
            combined_output(&run)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("STRUCT_EQ_SINGLE_EVAL_OK"));
    }
}

#[test]
fn struct_equality_catches_counterexamples_in_rule_trace_and_extern_on_both_backends() {
    let cases = [
        (
            "native_rule",
            "rule #0 violated",
            r#"
unit seq_bad_rule v1
type Pair = { flag: bool, val: i32 }
op bad(flag: bool) -> Pair
  budget mem <= 0B, steps <= 16
  rule when flag == true => out == Pair { flag: true, val: 7 }
{
  return Pair { flag: flag, val: 9 };
}
"#,
            None,
        ),
        (
            "trace_when",
            "trace `require helper` violated",
            r#"
unit seq_bad_trace v1
type Pair = { flag: bool, val: i32 }
op helper() -> i32
  budget mem <= 0B, steps <= 4
{
  return 1;
}
op bad(p: Pair) -> Pair
  budget mem <= 0B, steps <= 16
  trace when p == Pair { flag: true, val: 0 } => require helper
{
  return p;
}
"#,
            None,
        ),
        (
            "extern_c_rule",
            "extern black-box `seq_bad_ext.ext_make` violated rule #0",
            r#"
unit seq_bad_ext v1
type Pair = { flag: bool, val: i32 }
op extern "c" ext_make as "c_bad_make"(flag: bool) -> Pair
  budget mem <= 0B, steps <= 4
  rule when flag == true => out == Pair { flag: true, val: 42 }
op run(flag: bool) -> Pair
  budget mem <= 0B, steps <= 16
{
  return ext_make(flag);
}
"#,
            Some(
                r#"
#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_seq_bad_ext_Pair {
  bool flag;
  int32_t val;
} cairn_seq_bad_ext_Pair;
cairn_seq_bad_ext_Pair c_bad_make(bool flag) {
  return (cairn_seq_bad_ext_Pair){ .flag = flag, .val = 99 };
}
"#,
            ),
        ),
    ];

    for (name, needle, src, ext_c) in cases {
        for mode in modes_to_test() {
            let dir = TempDir::new(&format!("seq_bad_{name}_{}", mode.label()));
            let ca = dir.path().join("bad.ca");
            let out_dir = dir.path().join("out");
            fs::write(&ca, src).unwrap();
            let ext_path = ext_c.map(|code| {
                let p = dir.path().join("ext.c");
                fs::write(&p, code).unwrap();
                p
            });
            let exts: Vec<&Path> = ext_path.iter().map(PathBuf::as_path).collect();
            let out = run_cairnc_build(mode, &[&ca], &out_dir, &exts, false);
            let ctx = format!("{name} ({})", mode.label());
            assert_eq!(
                out.status.code(),
                Some(4),
                "{ctx}: expected exit code 4:\n{}",
                combined_output(&out)
            );
            let text = combined_output(&out);
            assert!(
                text.contains("COUNTEREXAMPLE:") && text.contains(needle),
                "{ctx}: expected counterexample containing `{needle}`:\n{text}"
            );
            assert_no_proof_or_archive(&out_dir, &ctx);
        }
    }
}

#[test]
fn cross_unit_shadowed_transitive_and_ambiguous_struct_eq_verifies_on_c99_fallback() {
    let base_a = r#"
unit base_a v1
type Box = { x: i32, y: i32 }
type Item = Low | High
op make_a(flag: bool) -> Box
  budget mem <= 0B, steps <= 16
{
  if flag {
    return Box { x: 1, y: 2 };
  }
  return Box { x: 3, y: 4 };
}
op make_item(high: bool) -> Item
  budget mem <= 0B, steps <= 16
{
  if high {
    return Item.High;
  }
  return Item.Low;
}
"#;
    let base_b = r#"
unit base_b v1
type Box = { flag: bool, code: i32 }
op make_b(flag: bool) -> Box
  budget mem <= 0B, steps <= 16
{
  return Box { flag: flag, code: 7 };
}
"#;
    let mid = r#"
unit mid v1
uses base_a
op forward_a(flag: bool) -> Box
  budget mem <= 0B, steps <= 32
{
  return base_a.make_a(flag);
}
"#;
    let app = r#"
unit app v1
uses base_a, base_b, mid
type Box = { flag: bool }
type Item = { v: i32 }

op check_all(a: bool, b: bool) -> bool
  budget mem <= 0B, steps <= 256
  rule when a == b => out == true
  rule when a != b => out == false
{
  let local_box: Box = Box { flag: a };
  let local_same: bool = local_box == Box { flag: b };
  let trans_same: bool = mid.forward_a(a) == mid.forward_a(b);
  let ambig_b_same: bool = base_b.make_b(a) == base_b.make_b(b);
  let enum_same: bool = base_a.make_item(a) == base_a.make_item(b);
  return local_same && trans_same && ambig_b_same && enum_same;
}

op proj_local_box(Box: Box) -> bool
  budget mem <= 0B, steps <= 16
  rule when true => out == Box.flag
{
  return Box.flag;
}
"#;

    let dir = TempDir::new("cross_unit_c99");
    let f_a = dir.path().join("base_a.ca");
    let f_b = dir.path().join("base_b.ca");
    let f_m = dir.path().join("mid.ca");
    let f_app = dir.path().join("app.ca");
    let out_dir = dir.path().join("out");
    fs::write(&f_a, base_a).unwrap();
    fs::write(&f_b, base_b).unwrap();
    fs::write(&f_m, mid).unwrap();
    fs::write(&f_app, app).unwrap();

    let out = run_cairnc_build(
        BackendMode::ForceC99,
        &[&f_a, &f_b, &f_m, &f_app],
        &out_dir,
        &[],
        false,
    );
    assert!(
        out.status.success(),
        "cross-unit C99 fallback failed:\n{}",
        combined_output(&out)
    );
    assert_proof_backend(&out_dir, BackendMode::ForceC99, "cross_unit_c99");
}

// ---------------------------------------------------------------------------
// 5. External `.c` outside `out_dir` doing `#include "cairn.h"` under RequireReal
// ---------------------------------------------------------------------------

#[test]
fn extern_c_outside_out_dir_compiles_under_require_real() {
    let src = r#"
unit ext_hdr v1
type Verdict = { allowed: bool, code: i32 }

op extern "c" eval_verdict as "c_eval_verdict"(v: Verdict) -> Verdict
  budget mem <= 0B, steps <= 4
  rule when v.allowed == false => out.allowed == false
  rule when v.allowed == true => out == v

op check(allowed: bool) -> Verdict
  budget mem <= 0B, steps <= 16
{
  return eval_verdict(Verdict { allowed: allowed, code: 12 });
}
"#;

    let good_c = r#"
#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_ext_hdr_Verdict {
  bool allowed;
  int32_t code;
} cairn_ext_hdr_Verdict;

cairn_ext_hdr_Verdict c_eval_verdict(cairn_ext_hdr_Verdict v) {
  if (!v.allowed) {
    cairn_ext_hdr_Verdict out = { .allowed = false, .code = 0 };
    return out;
  }
  return v;
}
"#;

    let bad_c = r#"
#include <stdbool.h>
#include <stdint.h>
typedef struct cairn_ext_hdr_Verdict {
  bool allowed;
  int32_t code;
} cairn_ext_hdr_Verdict;

cairn_ext_hdr_Verdict c_eval_verdict(cairn_ext_hdr_Verdict v) {
  cairn_ext_hdr_Verdict out = { .allowed = true, .code = v.code };
  return out;
}
"#;

    for mode in modes_to_test() {
        let spec_dir = TempDir::new(&format!("ext_hdr_spec_{}", mode.label()));
        let ext_dir = TempDir::new(&format!("ext_hdr_ext_{}", mode.label()));
        let out_dir = spec_dir.path().join("build_out");
        let ca = spec_dir.path().join("ext_hdr.ca");
        let good_ext = ext_dir.path().join("good_impl.c");
        let bad_ext = ext_dir.path().join("bad_impl.c");
        fs::write(&ca, src).unwrap();
        fs::write(&good_ext, good_c).unwrap();
        fs::write(&bad_ext, bad_c).unwrap();

        let ok_out = run_cairnc_build(mode, &[&ca], &out_dir, &[&good_ext], false);
        let ok_ctx = format!("ext_hdr good ({})", mode.label());
        assert!(
            ok_out.status.success(),
            "{ok_ctx}: expected RequireReal build with external implementation to pass:\n{}",
            combined_output(&ok_out)
        );
        let proof = assert_proof_backend(&out_dir, mode, &ok_ctx);
        assert_eq!(
            proof.get("extern_policy").and_then(Json::as_str),
            Some("require_real")
        );
        assert_eq!(
            proof
                .get("extern_stubbed")
                .and_then(Json::as_array)
                .map(<[Json]>::len),
            Some(0)
        );
        assert!(out_dir.join("libcairn.a").is_file());

        let bad_out_dir = spec_dir.path().join("build_bad_out");
        let bad_out = run_cairnc_build(mode, &[&ca], &bad_out_dir, &[&bad_ext], false);
        let bad_ctx = format!("ext_hdr bad ({})", mode.label());
        assert_eq!(
            bad_out.status.code(),
            Some(4),
            "{bad_ctx}: expected exit code 4:\n{}",
            combined_output(&bad_out)
        );
        assert!(
            combined_output(&bad_out).contains("COUNTEREXAMPLE: extern black-box"),
            "{bad_ctx}: expected extern counterexample:\n{}",
            combined_output(&bad_out)
        );
        assert_no_proof_or_archive(&bad_out_dir, &bad_ctx);
    }
}

// ---------------------------------------------------------------------------
// 6. Strict `read_lock_file` / `evaluate_lock` via `crate::json`
// ---------------------------------------------------------------------------

#[test]
fn read_lock_file_rejects_duplicate_keys_malformed_numbers_and_bad_escapes() {
    let dir = TempDir::new("strict_lock_json");
    let archive = dir.path().join("libcairn.a");
    fs::write(&archive, b"archive-bytes").unwrap();
    let sources = vec![("a.ca".to_string(), "sha-a".to_string())];

    let invalid_cases = [
        (
            "dup_top_archive_key",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"ir","archive_sha256":"good","archive_sha256":"evil","sources":[]}"#,
            "duplicate object key",
        ),
        (
            "dup_top_ir_key",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"a","canonical_ir_sha256":"b","archive_sha256":"arc","sources":[]}"#,
            "duplicate object key",
        ),
        (
            "dup_nested_source_key",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"ir","archive_sha256":"arc","sources":[{"path":"a.ca","sha256":"s1","sha256":"s2"}]}"#,
            "duplicate object key",
        ),
        (
            "leading_zero_number",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"ir","archive_sha256":"arc","sources":[],"extra":01}"#,
            "leading zero",
        ),
        (
            "float_number",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"ir","archive_sha256":"arc","sources":[],"extra":1.5}"#,
            "non-integer number",
        ),
        (
            "invalid_hex_escape",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"ir\x41","archive_sha256":"arc","sources":[]}"#,
            "invalid escape",
        ),
        (
            "unpaired_surrogate",
            r#"{"schema":"cairn.lock.v1","canonical_ir_sha256":"\uD800","archive_sha256":"arc","sources":[]}"#,
            "unpaired high surrogate",
        ),
    ];

    for (name, payload, expected_err) in invalid_cases {
        let lock_path = dir.path().join(format!("{name}.json"));
        fs::write(&lock_path, payload).unwrap();
        let err = read_lock_file(&lock_path)
            .expect_err(&format!("{name}: expected read_lock_file to reject JSON"));
        assert!(
            err.contains(expected_err),
            "{name}: expected error containing `{expected_err}`, got `{err}`"
        );
        let status = evaluate_lock(&lock_path, &sources, "ir", &archive);
        assert!(
            matches!(status, LockStatus::CacheMiss { .. }),
            "{name}: expected CacheMiss, got {status:?}"
        );
    }
}

#[test]
fn struct_spread_in_trace_when_condition_compiles_and_verifies() {
    let src = r#"
unit spread_trace v1
type P = { a: bool, b: i32 }

op keep(p: P) -> i32
  budget mem <= 64B, steps <= 16
  trace when P { a: true, ..p } == p => forbid io
{
  return p.b;
}
"#;
    let prog = check_program(vec![parse_unit(src).expect("parse spread trace")])
        .expect("check spread trace");
    let dir = TempDir::new("spread_trace");
    let out = dir.path().join("out");
    let report = cairn::verify::verify_and_build(
        &prog,
        &cairn::verify::BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect("struct spread inside `trace when` must compile and verify without panic");
    assert_eq!(report.verified_cases, 10);
    assert!(out.join("cairn.proof.json").is_file());
    let ir = fs::read_to_string(out.join("cairn.ir.json")).expect("read ir");
    assert!(
        ir.contains("\"field\": \"b\""),
        "desugared trace spread must retain base field `b`:\n{ir}"
    );
}

// ---------------------------------------------------------------------------
// 5. P0-2: SMT rule/vacuity/tautology checks survive runtime trace clauses
// ---------------------------------------------------------------------------

#[test]
fn smt_verifies_rules_and_vacuity_on_ops_with_runtime_trace_clauses() {
    assert!(
        cairn::smt::find_smt_solver().is_some(),
        "an SMT solver (z3/bitwuzla) is required for this regression test"
    );
    let dir = TempDir::new("smt_trace_rules");
    let run_build = |name: &str, src: &str, extra: &[&str], extra_env: &[(&str, &str)]| {
        let ca = dir.path().join(format!("{name}.ca"));
        let out = dir.path().join(format!("out_{name}"));
        fs::write(&ca, src).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.env("CAIRN_REQUIRE_SMT", "1");
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.arg("build").arg(&ca).arg("--out").arg(&out);
        for a in extra {
            cmd.arg(a);
        }
        cmd.output().expect("spawn cairnc")
    };

    // Genuine SMT counterexample on an op with `trace require helper`:
    // representative grid literals never hit x in 1500..=1509, so only SMT
    // (now enabled despite the runtime trace clause) catches this rule.
    let false_rule = r#"
unit tracesmt v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op bad(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace require helper
  rule when x / 10 == 150 => out == 100
{
  return helper(x);
}
"#;
    let out = run_build("false_rule", false_rule, &[], &[]);
    assert!(
        !out.status.success(),
        "false rule with trace must fail: {}",
        combined_output(&out)
    );
    let text = combined_output(&out);
    assert!(
        text.contains("COUNTEREXAMPLE: rule #0 violated"),
        "expected SMT counterexample for traced op, got:\n{text}"
    );
    assert_no_proof_or_archive(&dir.path().join("out_false_rule"), "traced false rule");

    // Vacuity check still runs for traced ops.
    let vacuous = r#"
unit tracesmt_v v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op vac(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace require helper
  rule when x > 10 && x < 5 => out == 0
{
  return helper(x);
}
"#;
    let out = run_build("vacuous", vacuous, &[], &[]);
    assert!(
        !out.status.success(),
        "vacuous rule with trace must fail: {}",
        combined_output(&out)
    );
    assert!(
        combined_output(&out).contains("VACUOUS RULE:"),
        "expected VACUOUS RULE for traced op, got:\n{}",
        combined_output(&out)
    );

    // Tautology check still runs for traced ops.
    let taut = r#"
unit tracesmt_t v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op taut(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace require helper
  rule when x >= 0 => out == out + 0
{
  return helper(x);
}
"#;
    let out = run_build("taut", taut, &[], &[]);
    assert!(
        !out.status.success(),
        "tautological rule with trace must fail: {}",
        combined_output(&out)
    );
    assert!(
        combined_output(&out).contains("TAUTOLOGICAL RULE:"),
        "expected TAUTOLOGICAL RULE for traced op, got:\n{}",
        combined_output(&out)
    );

    // Valid rule + trace clause still verifies and builds.
    let good = r#"
unit tracesmt_g v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op ok(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace require helper
  rule when x >= 0 => out == x
{
  return helper(x);
}
"#;
    let out = run_build("good", good, &[], &[]);
    assert!(
        out.status.success(),
        "valid traced rule must pass: {}",
        combined_output(&out)
    );
    assert!(dir.path().join("out_good/cairn.proof.json").is_file());

    // CAIRN_REQUIRE_SMT=1 must fail closed when an op with rules cannot be
    // SMT-verified (body calls an extern black box), instead of silently
    // accepting only the representative grid.
    let ext_rule = r#"
unit tracesmt_ext v1
op extern "c" bump as "smt_bump"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
op call_bump(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  rule when x >= 0 => out == x
{
  return bump(x);
}
"#;
    let ext_c = dir.path().join("smt_ext.c");
    fs::write(
        &ext_c,
        "#include <stdint.h>\nint32_t smt_bump(int32_t x) { return x; }\n",
    )
    .unwrap();
    let out = run_build(
        "ext_rule",
        ext_rule,
        &["--extern", ext_c.to_str().unwrap()],
        &[],
    );
    assert!(
        !out.status.success(),
        "CAIRN_REQUIRE_SMT=1 must reject non-SMT-verifiable op with rules: {}",
        combined_output(&out)
    );
    let text = combined_output(&out);
    assert!(
        text.contains("CAIRN_REQUIRE_SMT=1") && text.contains("cannot be verified via SMT"),
        "expected fail-closed require-SMT diagnostic, got:\n{text}"
    );
}

// ---------------------------------------------------------------------------
// 6. P1-1: LLVM short-circuit `&&` / `||`
// ---------------------------------------------------------------------------

#[test]
fn llvm_short_circuit_and_c99_fallback_agree_on_extern_side_effects() {
    let dir = TempDir::new("sc_side_effect");
    let ca = dir.path().join("sc.ca");
    let ext = dir.path().join("sc_ext.c");
    fs::write(
        &ca,
        r#"
unit sc_side v1
op extern "c" bump as "sc_bump"() -> i32
  budget mem <= 0B, steps <= 4
op sc(x: i32) -> bool
  budget mem <= 0B, steps <= 16
{
  return x != 0 && bump() > 0;
}
"#,
    )
    .unwrap();
    fs::write(
        &ext,
        r#"#include <stdint.h>
static int32_t g_calls = 0;
int32_t sc_bump(void) { g_calls += 1; return 1; }
int32_t sc_count(void) { return g_calls; }
"#,
    )
    .unwrap();
    let harness_src = r#"
#include <stdbool.h>
#include <stdio.h>
#include "cairn.h"
int32_t sc_count(void);
int main(void) {
  if (cairn_sc_side__sc(0) != false) return 1;
  if (sc_count() != 0) return 2;
  if (cairn_sc_side__sc(7) != true) return 3;
  if (sc_count() != 1) return 4;
  printf("SC_OK\n");
  return 0;
}
"#;
    for mode in modes_to_test() {
        let out_dir = dir.path().join(format!("out_{}", mode.label()));
        let out = run_cairnc_build(mode, &[&ca], &out_dir, &[&ext], false);
        let ctx = format!("short-circuit extern counter ({})", mode.label());
        assert!(
            out.status.success(),
            "{ctx}: build failed:\n{}",
            combined_output(&out)
        );
        let harness = dir.path().join(format!("harness_{}.c", mode.label()));
        let bin = dir.path().join(format!("harness_{}", mode.label()));
        fs::write(&harness, harness_src).unwrap();
        let (driver, prefix) = c_driver_for(mode);
        let link = Command::new(&driver)
            .args(&prefix)
            .args([
                "-O2",
                "-I",
                out_dir.to_str().unwrap(),
                harness.to_str().unwrap(),
                ext.to_str().unwrap(),
                out_dir.join("libcairn.a").to_str().unwrap(),
                "-o",
                bin.to_str().unwrap(),
            ])
            .output()
            .expect("link harness");
        assert!(
            link.status.success(),
            "{ctx}: link failed:\n{}",
            combined_output(&link)
        );
        let run = Command::new(&bin).output().expect("run harness");
        assert!(
            run.status.success(),
            "{ctx}: harness failed: code={:?} out={} err={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("SC_OK"));
    }
}

#[test]
fn trace_require_helper_short_circuit_agrees_on_llvm_and_c99_fallback() {
    // `x == 0 && helper(x)` skips helper for x != 0, so the unconditional
    // `trace require helper` must be violated on BOTH backends (an eager LLVM
    // `and i1` would incorrectly call helper eagerly and accept).
    let failing_src = r#"
unit sc_trace_fail v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op maybe(x: i32) -> bool
  budget mem <= 0B, steps <= 16
  trace require helper
{
  return x == 0 && helper(x) > 0;
}
"#;
    // Conditional form is satisfied on both backends.
    let passing_src = r#"
unit sc_trace_ok v1
op helper(x: i32) -> i32
  budget mem <= 0B, steps <= 4
{
  return x;
}
op maybe(x: i32) -> bool
  budget mem <= 0B, steps <= 16
  trace when x == 0 => require helper
{
  return x == 0 && helper(x) > 0;
}
"#;
    for mode in modes_to_test() {
        let dir = TempDir::new(&format!("sc_trace_{}", mode.label()));
        let fail_ca = dir.path().join("fail.ca");
        fs::write(&fail_ca, failing_src).unwrap();
        let fail_out_dir = dir.path().join("out_fail");
        let out = run_cairnc_build(mode, &[&fail_ca], &fail_out_dir, &[], false);
        let ctx = format!("short-circuit trace require ({})", mode.label());
        assert_eq!(
            out.status.code(),
            Some(4),
            "{ctx}: expected exit 4:\n{}",
            combined_output(&out)
        );
        assert!(
            combined_output(&out).contains("trace `require helper` violated"),
            "{ctx}: wrong diagnostic:\n{}",
            combined_output(&out)
        );
        assert_no_proof_or_archive(&fail_out_dir, &ctx);

        let ok_ca = dir.path().join("ok.ca");
        fs::write(&ok_ca, passing_src).unwrap();
        let ok_out_dir = dir.path().join("out_ok");
        let out = run_cairnc_build(mode, &[&ok_ca], &ok_out_dir, &[], false);
        let ctx = format!("short-circuit trace when ({})", mode.label());
        assert!(
            out.status.success(),
            "{ctx}: expected success:\n{}",
            combined_output(&out)
        );
        assert_proof_backend(&ok_out_dir, mode, &ctx);
    }
}

// ---------------------------------------------------------------------------
// 7. P1-2: Canonical evaluation order across LLVM and C99 fallback
// ---------------------------------------------------------------------------

#[test]
fn struct_literal_and_call_argument_evaluation_order_match_across_backends() {
    let dir = TempDir::new("eval_order");
    let ca = dir.path().join("ord.ca");
    let ext = dir.path().join("ord_ext.c");
    fs::write(
        &ca,
        r#"
unit ordcheck v1
type Pair = { a: i32, b: i32 }

op pair(x: i32, y: i32) -> i32
  budget mem <= 0B, steps <= 8
{
  return x * 10 + y;
}

op extern "c" a_mark as "ord_a"(x: i32) -> i32
  budget mem <= 0B, steps <= 4

op extern "c" b_mark as "ord_b"(x: i32) -> i32
  budget mem <= 0B, steps <= 4

op extern "c" first_mark as "ord_first"(x: i32) -> i32
  budget mem <= 0B, steps <= 4

op extern "c" second_mark as "ord_second"(x: i32) -> i32
  budget mem <= 0B, steps <= 4

op build_pair(x: i32) -> Pair
  budget mem <= 0B, steps <= 64
  trace a_mark -> b_mark
{
  return Pair { b: b_mark(x), a: a_mark(x) };
}

op call_pair(x: i32) -> i32
  budget mem <= 0B, steps <= 64
  trace first_mark -> second_mark
{
  return pair(first_mark(x), second_mark(x));
}
"#,
    )
    .unwrap();
    fs::write(
        &ext,
        r#"#include <stdint.h>
static char g_log[32];
static int g_n = 0;
static void put(char c) { if (g_n < 31) g_log[g_n++] = c; }
int32_t ord_a(int32_t x) { put('a'); return x * 0 + 1; }
int32_t ord_b(int32_t x) { put('b'); return x * 0 + 2; }
int32_t ord_first(int32_t x) { put('f'); return x * 0 + 1; }
int32_t ord_second(int32_t x) { put('s'); return x * 0 + 2; }
int32_t ord_len(void) { return g_n; }
int32_t ord_at(int32_t i) { return (i >= 0 && i < g_n) ? (unsigned char)g_log[i] : 0; }
"#,
    )
    .unwrap();
    let harness_src = r#"
#include <stdio.h>
#include "cairn.h"
int32_t ord_len(void);
int32_t ord_at(int32_t i);
int main(void) {
  cairn_ordcheck_Pair p = cairn_ordcheck__build_pair(9);
  if (p.a != 1 || p.b != 2) return 1;
  if (ord_len() != 2 || ord_at(0) != 'a' || ord_at(1) != 'b') return 2;
  if (cairn_ordcheck__call_pair(9) != 12) return 3;
  if (ord_len() != 4 || ord_at(2) != 'f' || ord_at(3) != 's') return 4;
  printf("EVAL_ORDER_OK\n");
  return 0;
}
"#;
    let mut results = Vec::new();
    for mode in modes_to_test() {
        let out_dir = dir.path().join(format!("out_{}", mode.label()));
        let out = run_cairnc_build(mode, &[&ca], &out_dir, &[&ext], false);
        let ctx = format!("evaluation order ({})", mode.label());
        assert!(
            out.status.success(),
            "{ctx}: build failed:\n{}",
            combined_output(&out)
        );
        assert_proof_backend(&out_dir, mode, &ctx);
        let harness = dir.path().join(format!("harness_{}.c", mode.label()));
        let bin = dir.path().join(format!("harness_{}", mode.label()));
        fs::write(&harness, harness_src).unwrap();
        let (driver, prefix) = c_driver_for(mode);
        let link = Command::new(&driver)
            .args(&prefix)
            .args([
                "-O2",
                "-I",
                out_dir.to_str().unwrap(),
                harness.to_str().unwrap(),
                ext.to_str().unwrap(),
                out_dir.join("libcairn.a").to_str().unwrap(),
                "-o",
                bin.to_str().unwrap(),
            ])
            .output()
            .expect("link harness");
        assert!(
            link.status.success(),
            "{ctx}: link failed:\n{}",
            combined_output(&link)
        );
        let run = Command::new(&bin).output().expect("run harness");
        assert!(
            run.status.success(),
            "{ctx}: harness failed: code={:?} out={} err={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        results.push(String::from_utf8_lossy(&run.stdout).trim().to_string());
    }
    assert!(results.iter().all(|r| r == "EVAL_ORDER_OK"), "{results:?}");
}
