//! Audit 82 P1-5 & Audit 126 regression tests: program-wide injective C/LLVM
//! symbol, typedef, extern-wrapper, `struct_eq` helper, and `CAIRN_*` enum macro
//! mangling across `check.rs`, `llvm.rs`, `verify.rs`, and `proof_semantics.rs`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use cairn::parser::parse_unit;
use cairn::proof::{ProofStatus, verify_proof_with_policy};
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, CCodeMode, ExternPolicy, emit_native_c, verify_and_build_with_policy,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_audit82_inj_{label}_{}_{id}",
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

fn check_units(srcs: &[&str]) -> ResolvedProgram {
    let units = srcs
        .iter()
        .map(|s| parse_unit(s).expect("parse unit"))
        .collect();
    check_program(units).expect("check program")
}

fn build_and_verify_proof(
    tmp: &TempDir,
    sources: &[(&str, &str)],
    extern_files: &[(&str, &str)],
) -> (ResolvedProgram, PathBuf) {
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir).expect("create src dir");

    let mut units = Vec::with_capacity(sources.len());
    let mut source_digests = Vec::with_capacity(sources.len());
    for (name, body) in sources {
        fs::write(src_dir.join(name), body).expect("write .ca source");
        units.push(parse_unit(body).expect("parse unit"));
        source_digests.push(((*name).to_string(), sha256_hex(body.as_bytes())));
    }
    let prog = check_program(units).expect("check program");

    let mut extern_inputs = Vec::with_capacity(extern_files.len());
    for (name, body) in extern_files {
        let p = src_dir.join(name);
        fs::write(&p, body).expect("write extern .c");
        extern_inputs.push(p);
    }

    let opts = BuildOptions {
        out_dir: out_dir.clone(),
        extern_inputs,
        source_digests,
    };
    let report = verify_and_build_with_policy(&prog, &opts, ExternPolicy::RequireReal)
        .expect("verify_and_build must succeed without C/LLVM symbol collision");
    assert!(report.verified_cases > 0, "expected verified cases");

    let status = verify_proof_with_policy(
        &report.proof_path,
        &out_dir,
        &src_dir,
        ExternPolicy::RequireReal,
    )
    .expect("proof verify must run cleanly");
    assert!(
        matches!(status, ProofStatus::Valid { .. }),
        "proof verify failed: {status:?}"
    );

    (prog, out_dir)
}

fn assert_c_header_strictly_clean(header_path: &Path) {
    let cc = ["clang", "cc", "gcc"].into_iter().find(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    });
    let Some(cc) = cc else { return };
    let stub_c = header_path.with_file_name("header_check.c");
    fs::write(
        &stub_c,
        "#include \"cairn.h\"\nint header_ok(void) { return 0; }\n",
    )
    .expect("write header_check.c");
    let out = Command::new(cc)
        .args([
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsyntax-only",
            "-I",
        ])
        .arg(header_path.parent().expect("header dir"))
        .arg(&stub_c)
        .output()
        .expect("invoke C compiler");
    assert!(
        out.status.success(),
        "cairn.h failed strict `-Wall -Wextra -Werror` check:\nSTDERR:\n{}\nHEADER:\n{}",
        String::from_utf8_lossy(&out.stderr),
        fs::read_to_string(header_path).unwrap_or_default()
    );
}

#[test]
fn dotted_and_underscored_units_compile_verify_and_link_without_collision() {
    let u_dot = r#"
unit a.b v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x + 1
{
  return x + 1;
}
"#;
    let u_under = r#"
unit a_b v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x + 2
{
  return x + 2;
}
"#;
    let u_caller = r#"
unit caller v1
uses a.b
uses a_b
op both(x: i32) -> i32
  budget mem <= 0B, steps <= 24
  rule when true => out == (x + 1) + (x + 2)
{
  let r1: i32 = a.b.f(x);
  let r2: i32 = a_b.f(x);
  return r1 + r2;
}
"#;

    // Order-independence: building in either source order must produce identical symbols & header.
    let prog_ab = check_units(&[u_dot, u_under, u_caller]);
    let prog_ba = check_units(&[u_under, u_dot, u_caller]);
    assert_eq!(prog_ab.c_symbols, prog_ba.c_symbols);
    assert_eq!(emit_c_header(&prog_ab), emit_c_header(&prog_ba));
    assert_eq!(
        emit_llvm_ir(&prog_ab, EmitMode::Release),
        emit_llvm_ir(&prog_ba, EmitMode::Release)
    );

    let sym_dot = &prog_ab.c_symbols["a.b.f"];
    let sym_under = &prog_ab.c_symbols["a_b.f"];
    assert_ne!(
        sym_dot, sym_under,
        "a.b.f and a_b.f must receive distinct C symbols"
    );

    let tmp = TempDir::new("dot_under_ops");
    let (_, out_dir) = build_and_verify_proof(
        &tmp,
        &[
            ("a_dot_b.ca", u_dot),
            ("a_under_b.ca", u_under),
            ("caller.ca", u_caller),
        ],
        &[],
    );
    assert_c_header_strictly_clean(&out_dir.join("cairn.h"));

    // Verify C99 fallback codegen also compiles and passes end-to-end.
    let c99 = emit_native_c(&prog_ab, CCodeMode::Release);
    assert!(c99.contains(&format!("int32_t {sym_dot}(")), "{c99}");
    assert!(c99.contains(&format!("int32_t {sym_under}(")), "{c99}");
}

#[test]
fn cross_boundary_structs_enums_macros_and_case_distinct_names_are_injective() {
    let u_a = r#"
unit a v1
type b_T = { x: i32 }
type b_E = Lo | Hi
op make_bt(x: i32) -> b_T
  budget mem <= 0B, steps <= 8
  rule when true => out == b_T { x: x }
{
  return b_T { x: x };
}
op pick_be(flag: bool) -> b_E
  budget mem <= 0B, steps <= 8
  rule when flag => out == b_E.Hi
{
  if flag {
    return b_E.Hi;
  }
  return b_E.Lo;
}
"#;
    let u_ab = r#"
unit a_b v1
type T = { a: i64, b: i64, c: i64 }
type E = Hi | Lo
op make_t(v: i64) -> T
  budget mem <= 0B, steps <= 8
  rule when true => out == T { a: v, b: v, c: v }
{
  return T { a: v, b: v, c: v };
}
op pick_e(flag: bool) -> E
  budget mem <= 0B, steps <= 8
  rule when flag => out == E.Lo
{
  if flag {
    return E.Lo;
  }
  return E.Hi;
}
"#;
    let u_case = r#"
unit cases v1
type E = foo | FOO
type e = FOO | foo
op foo(x: E) -> i32
  budget mem <= 0B, steps <= 8
  rule when x == E.foo => out == 1
  rule when x == E.FOO => out == 2
{
  match x {
    E.foo => { return 1; }
    E.FOO => { return 2; }
  }
}
op FOO(x: e) -> i32
  budget mem <= 0B, steps <= 8
  rule when x == e.FOO => out == 10
  rule when x == e.foo => out == 20
{
  match x {
    e.FOO => { return 10; }
    e.foo => { return 20; }
  }
}
"#;

    let prog = check_units(&[u_a, u_ab, u_case]);
    let c_names = prog.c_symbol_table();

    // All C typedef names, op symbols, struct_eq helpers, and CAIRN_* macros must be pairwise distinct.
    let mut ordinary = BTreeSet::new();
    for sym in c_names.ops.values() {
        assert!(ordinary.insert(sym.clone()), "duplicate op symbol: {sym}");
    }
    for ty in c_names.types.values() {
        assert!(ordinary.insert(ty.clone()), "duplicate typedef: {ty}");
    }
    for eq in c_names.struct_eqs.values() {
        assert!(ordinary.insert(eq.clone()), "duplicate struct_eq: {eq}");
    }
    let mut macros = BTreeSet::new();
    for m in c_names.enum_macros.values() {
        assert!(macros.insert(m.clone()), "duplicate CAIRN_* macro: {m}");
    }
    assert_ne!(c_names.type_name("a", "b_T"), c_names.type_name("a_b", "T"));
    assert_ne!(
        c_names.struct_eq_helper("a", "b_T"),
        c_names.struct_eq_helper("a_b", "T")
    );
    assert_ne!(
        c_names.enum_macro("cases", "E", "foo"),
        c_names.enum_macro("cases", "E", "FOO")
    );
    assert_ne!(
        c_names.enum_macro("cases", "E", "foo"),
        c_names.enum_macro("cases", "e", "foo")
    );

    let tmp = TempDir::new("cross_boundary_types");
    let (_, out_dir) = build_and_verify_proof(
        &tmp,
        &[("a.ca", u_a), ("a_b.ca", u_ab), ("cases.ca", u_case)],
        &[],
    );
    assert_c_header_strictly_clean(&out_dir.join("cairn.h"));
}

#[test]
fn colliding_extern_c_wrappers_structs_and_macros_pass_build_and_proof_semantics() {
    let u_dot = r#"
unit p.q v1
type Box = { v: i32 }
type Flag = Off | On
op extern "c" wrap as "ext_dot_fn"(b: Box, f: Flag) -> i32
  budget mem <= 0B, steps <= 8
  rule when f == Flag.On => out == b.v + 1
  rule when f == Flag.Off => out == b.v
"#;
    let u_under = r#"
unit p_q v1
type Box = { v: i32, keep: bool }
type Flag = On | Off
op extern "c" wrap as "ext_under_fn"(b: Box, f: Flag) -> i32
  budget mem <= 0B, steps <= 8
  rule when b.keep && f == Flag.On => out == b.v
  rule when !b.keep => out == 0
"#;
    let u_dot_full = format!(
        "{u_dot}\nop call_wrap(x: i32) -> i32\n  budget mem <= 0B, steps <= 16\n  rule when true => out == x + 1\n{{\n  return wrap(Box {{ v: x }}, Flag.On);\n}}\n"
    );
    let u_under_full = format!(
        "{u_under}\nop call_wrap(x: i32) -> i32\n  budget mem <= 0B, steps <= 16\n  rule when true => out == x\n{{\n  return wrap(Box {{ v: x, keep: true }}, Flag.On);\n}}\n"
    );

    let prog = check_units(&[&u_dot_full, &u_under_full]);
    let c_names = prog.c_symbol_table();

    let box_dot = c_names.type_name("p.q", "Box");
    let box_under = c_names.type_name("p_q", "Box");
    assert_ne!(box_dot, box_under);

    let wrap_dot = c_names.extern_wrapper("p.q", "wrap");
    let wrap_under = c_names.extern_wrapper("p_q", "wrap");
    assert_ne!(wrap_dot, wrap_under);

    let flag_dot_on = c_names.enum_macro("p.q", "Flag", "On");
    let flag_under_on = c_names.enum_macro("p_q", "Flag", "On");
    assert_ne!(flag_dot_on, flag_under_on);

    // Real C implementations referencing both disambiguated structs and CAIRN_* enum macros.
    let ext_c = format!(
        r#"#include <stdbool.h>
#include <stdint.h>

typedef struct {box_dot} {{ int32_t v; }} {box_dot};
typedef struct {box_under} {{ int32_t v; bool keep; }} {box_under};
enum {{ {flag_dot_on} = 1, {flag_under_on} = 0 }};

int32_t ext_dot_fn({box_dot} b, int32_t f) {{
    int32_t x = b.v;
    if (f == {flag_dot_on}) return (x == 2147483647) ? (-2147483647 - 1) : (x + 1);
    return x;
}}

int32_t ext_under_fn({box_under} b, int32_t f) {{
    if (!b.keep) return 0;
    if (f == {flag_under_on}) return b.v;
    return 0;
}}
"#
    );

    let tmp = TempDir::new("extern_c_collision");
    let (_, out_dir) = build_and_verify_proof(
        &tmp,
        &[("p_dot_q.ca", &u_dot_full), ("p_under_q.ca", &u_under_full)],
        &[("ext.c", &ext_c)],
    );
    assert_c_header_strictly_clean(&out_dir.join("cairn.h"));

    // Also verify `proof_semantics` directly resolves both disambiguated `CAIRN_*` macros
    // (without any local C `enum` shadowing) and both disambiguated struct types.
    let ext_c_macros_only = format!(
        r#"#include <stdbool.h>
#include <stdint.h>

int32_t ext_dot_fn({box_dot} b, int32_t f) {{
    int32_t x = b.v;
    if (f == {flag_dot_on}) return (x == 2147483647) ? (-2147483647 - 1) : (x + 1);
    return x;
}}

int32_t ext_under_fn({box_under} b, int32_t f) {{
    if (!b.keep) return 0;
    if (f == {flag_under_on}) return b.v;
    return 0;
}}
"#
    );
    cairn::proof_semantics::verify_proof_semantics(
        &prog,
        &BTreeSet::new(),
        &[ext_c_macros_only.into_bytes()],
    )
    .expect("proof_semantics must resolve disambiguated struct types and CAIRN_* macros");
}

#[test]
fn cross_namespace_op_type_helper_and_macro_collisions_are_disambiguated() {
    // Deliberately stress every cross-namespace collision:
    // - `a` + `op f` vs `a` + `type _f` (both base `cairn_a__f`)
    // - `a` + `op _f` vs `a_` + `op f` (both base `cairn_a___f`)
    // - `a` + `type T` (`cairn_eq_cairn_a_T`) vs `eq_cairn_a` + `type T` (`cairn_eq_cairn_a_T`)
    // - `rt` + `type trace` (base `cairn_rt_trace` vs runtime fn `cairn_rt_trace`)
    let u_a = r#"
unit a v1
type _f = A | B
type T = { v: i32 }
op f(x: _f) -> i32
  budget mem <= 0B, steps <= 8
{
  match x {
    _f.A => { return 1; }
    _f.B => { return 2; }
  }
}
op _f(v: i32) -> T
  budget mem <= 0B, steps <= 8
  rule when true => out == T { v: v }
{
  return T { v: v };
}
"#;
    let u_a_under = r#"
unit a_ v1
op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == x
{
  return x;
}
"#;
    let u_eq = r#"
unit eq_cairn_a v1
type T = Only
op get() -> T
  budget mem <= 0B, steps <= 4
{
  return T.Only;
}
"#;
    let u_rt = r#"
unit rt v1
type trace = Zero | One
op id(x: trace) -> trace
  budget mem <= 0B, steps <= 4
{
  return x;
}
"#;

    let tmp = TempDir::new("cross_namespace");
    let (prog, out_dir) = build_and_verify_proof(
        &tmp,
        &[
            ("a.ca", u_a),
            ("a_.ca", u_a_under),
            ("eq_cairn_a.ca", u_eq),
            ("rt.ca", u_rt),
        ],
        &[],
    );
    assert_c_header_strictly_clean(&out_dir.join("cairn.h"));

    let c_names = prog.c_symbol_table();
    assert_ne!(c_names.op_symbol("a", "f"), c_names.type_name("a", "_f"));
    assert_ne!(c_names.op_symbol("a", "_f"), c_names.op_symbol("a_", "f"));
    assert_ne!(
        c_names.struct_eq_helper("a", "T"),
        c_names.type_name("eq_cairn_a", "T")
    );
    assert_ne!(c_names.type_name("rt", "trace"), "cairn_rt_trace");
}

#[test]
fn dual_backend_cli_build_succeeds_for_colliding_units_types_and_macros() {
    let u1 = r#"
unit a.b v1
type T = { x: i32 }
type E = foo | FOO
op f(t: T, e: E) -> i32
  budget mem <= 0B, steps <= 12
  rule when e == E.foo => out == t.x
  rule when e == E.FOO => out == t.x + 1
{
  match e {
    E.foo => { return t.x; }
    E.FOO => { return t.x + 1; }
  }
}
"#;
    let u2 = r#"
unit a_b v1
type T = { flag: bool, code: i32 }
type e = FOO | foo
op f(t: T, m: e) -> i32
  budget mem <= 0B, steps <= 12
  rule when m == e.FOO => out == t.code
  rule when m == e.foo => out == t.code + 2
{
  if t == T { flag: true, code: t.code } {
    match m {
      e.FOO => { return t.code; }
      e.foo => { return t.code + 2; }
    }
  }
  match m {
    e.FOO => { return t.code; }
    e.foo => { return t.code + 2; }
  }
}
"#;

    let tmp = TempDir::new("dual_backend_cli");
    let f1 = tmp.path().join("a_dot_b.ca");
    let f2 = tmp.path().join("a_under_b.ca");
    fs::write(&f1, u1).expect("write f1");
    fs::write(&f2, u2).expect("write f2");

    for (label, force_c99) in [("llvm", false), ("c99", true)] {
        let out_dir = tmp.path().join(format!("out_{label}"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
        cmd.args([
            "build",
            f1.to_str().unwrap(),
            f2.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--json",
        ]);
        if force_c99 {
            cmd.env("CAIRN_FORCE_C99_FALLBACK", "1");
        } else {
            cmd.env_remove("CAIRN_FORCE_C99_FALLBACK");
        }
        let out = cmd.output().expect("run cairnc build");
        assert!(
            out.status.success(),
            "cairnc build ({label}) failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_c_header_strictly_clean(&out_dir.join("cairn.h"));
    }
}
