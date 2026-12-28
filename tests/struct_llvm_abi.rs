//! Regression tests for LLVM IR product-struct ABI soundness (Objective 14):
//! 1. Unsound `readnone` omitted on `sret`/`byval` (`>16B`) pure ops.
//! 2. Direct struct chunk packing slots zero-initialized before aggregate store.
//! 3. Structural `==`/`!=` lowered field-by-field in native bodies and extern rules.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::{ResolvedProgram, check_program};
use cairn::llvm::{EmitMode, emit_c_header, emit_llvm_ir, op_has_indirect_struct_abi};
use cairn::parser::parse_unit;
use cairn::verify::{BuildOptions, verify_and_build};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp(prefix: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "cairn_struct_llvm_abi_{prefix}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn find_op<'a>(
    prog: &'a ResolvedProgram,
    unit_name: &str,
    op_name: &str,
) -> (&'a cairn::ast::Unit, &'a cairn::ast::OpDecl) {
    let unit = prog
        .units
        .iter()
        .find(|u| u.name == unit_name)
        .expect("unit present");
    let op = unit
        .ops
        .iter()
        .find(|o| o.name == op_name)
        .expect("op present");
    (unit, op)
}

fn fn_define_line<'a>(ir: &'a str, sym: &str) -> &'a str {
    let needle = format!("@{sym}(");
    ir.lines()
        .find(|line| line.starts_with("define ") && line.contains(&needle))
        .unwrap_or_else(|| panic!("missing define line for @{sym}:\n{ir}"))
}

fn fn_body<'a>(ir: &'a str, sym: &str) -> &'a str {
    let needle = format!("@{sym}(");
    let mut offset = 0usize;
    for line in ir.split_inclusive('\n') {
        if line.starts_with("define ") && line.contains(&needle) {
            let rest = &ir[offset..];
            let end = rest
                .find("\n}\n")
                .map(|i| i + 3)
                .or_else(|| rest.find("\n}").map(|i| i + 2))
                .unwrap_or(rest.len());
            return &rest[..end];
        }
        offset += line.len();
    }
    panic!("missing function body for @{sym}:\n{ir}");
}

fn llvm_driver() -> Option<(PathBuf, Vec<String>, bool)> {
    let clang_ok = Command::new("clang")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if clang_ok {
        return Some((PathBuf::from("clang"), Vec::new(), true));
    }
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(path) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path) {
            candidates.push(dir.join("zig"));
        }
    }
    candidates.extend([
        PathBuf::from("/data00/spawn-toolchain/bin/zig"),
        PathBuf::from("/usr/local/bin/zig"),
        PathBuf::from("/usr/bin/zig"),
    ]);
    for zig in candidates {
        if zig.is_file() {
            return Some((zig, vec!["cc".to_string()], false));
        }
    }
    None
}

fn struct_c_driver() -> Option<(PathBuf, Vec<String>)> {
    if let Some((bin, prefix, _)) = llvm_driver() {
        return Some((bin, prefix));
    }
    for name in ["cc", "gcc"] {
        if let Some(path) = std::env::var_os("PATH").and_then(|p| {
            std::env::split_paths(&p)
                .map(|d| d.join(name))
                .find(|c| c.is_file())
        }) {
            return Some((path, Vec::new()));
        }
    }
    None
}

const ABI_TIERS_DEFS: &str = r#"
unit defs v1
type Eight = { a: i32, b: bool, c: bool }
type Twelve = { a: i32, b: i32, c: i32 }
type Sixteen = { a: i32, b: i32, c: i32, d: i32 }
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op scalar_op(x: i32, f: bool) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  if f {
    return x;
  }
  return 0;
}

op eight_op(x: Eight) -> Eight
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x;
}

op twelve_op(x: Twelve) -> Twelve
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x;
}

op sixteen_op(x: Sixteen) -> Sixteen
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x;
}

op ret_twenty(x: i32) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Twenty { a: x, b: 2, c: 3, d: 4, e: 5 };
}

op take_twenty(x: Twenty) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x.a;
}

op take_twenty_later(tag: i32, mid: Sixteen, big: Twenty) -> Eight
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Eight { a: tag + mid.a + big.e, b: true, c: false };
}

op roundtrip_twenty(x: Twenty) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x;
}
"#;

const ABI_TIERS_APP: &str = r#"
unit app v1
uses defs

op app_direct(x: Sixteen) -> Eight
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Eight { a: x.a, b: true, c: false };
}

op app_byval(x: Twenty) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return x.e;
}

op app_sret(x: i32) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Twenty { a: x, b: 0, c: 0, d: 0, e: 0 };
}
"#;

#[test]
fn op_has_indirect_struct_abi_classifies_all_abi_tiers() {
    let prog = check_program(vec![
        parse_unit(ABI_TIERS_DEFS).unwrap(),
        parse_unit(ABI_TIERS_APP).unwrap(),
    ])
    .unwrap();

    for (unit_name, op_name) in [
        ("defs", "scalar_op"),
        ("defs", "eight_op"),
        ("defs", "twelve_op"),
        ("defs", "sixteen_op"),
        ("app", "app_direct"),
    ] {
        let (u, op) = find_op(&prog, unit_name, op_name);
        assert!(
            !op_has_indirect_struct_abi(&prog, u, op),
            "{unit_name}.{op_name} must be classified as direct ABI"
        );
    }

    for (unit_name, op_name) in [
        ("defs", "ret_twenty"),
        ("defs", "take_twenty"),
        ("defs", "take_twenty_later"),
        ("defs", "roundtrip_twenty"),
        ("app", "app_byval"),
        ("app", "app_sret"),
    ] {
        let (u, op) = find_op(&prog, unit_name, op_name);
        assert!(
            op_has_indirect_struct_abi(&prog, u, op),
            "{unit_name}.{op_name} must be classified as indirect ABI"
        );
    }
}

#[test]
fn release_ir_omits_readnone_for_indirect_struct_ops_and_keeps_it_for_direct() {
    let prog = check_program(vec![
        parse_unit(ABI_TIERS_DEFS).unwrap(),
        parse_unit(ABI_TIERS_APP).unwrap(),
    ])
    .unwrap();

    let release_ll = emit_llvm_ir(&prog, EmitMode::Release);
    for sym in [
        "cairn_defs__scalar_op",
        "cairn_defs__eight_op",
        "cairn_defs__twelve_op",
        "cairn_defs__sixteen_op",
        "cairn_app__app_direct",
    ] {
        let def = fn_define_line(&release_ll, sym);
        assert!(
            def.ends_with(" nounwind readnone {"),
            "expected readnone on direct pure op @{sym}, got: {def}"
        );
    }

    for sym in [
        "cairn_defs__ret_twenty",
        "cairn_defs__take_twenty",
        "cairn_defs__take_twenty_later",
        "cairn_defs__roundtrip_twenty",
        "cairn_app__app_byval",
        "cairn_app__app_sret",
    ] {
        let def = fn_define_line(&release_ll, sym);
        assert!(
            def.ends_with(" nounwind {"),
            "expected nounwind-only on indirect pure op @{sym}, got: {def}"
        );
        assert!(
            !def.contains("readnone"),
            "indirect pure op @{sym} must not carry readnone: {def}"
        );
    }

    let verify_ll = emit_llvm_ir(&prog, EmitMode::Verify);
    for line in verify_ll.lines().filter(|l| l.starts_with("define ")) {
        assert!(
            !line.contains("readnone"),
            "verify IR must never carry readnone: {line}"
        );
    }
}

fn assert_pack_zero_initialized(body: &str, struct_ty: &str, chunks: &[(usize, &str)]) {
    let lines: Vec<&str> = body.lines().collect();
    let agg_store_needle = format!("store {struct_ty} ");
    let (agg_store_idx, pack) = lines
        .iter()
        .enumerate()
        .find_map(|(i, l)| {
            if !l.contains(&agg_store_needle) {
                return None;
            }
            let ptr = l.trim_end().rsplit(", ptr ").next()?;
            if ptr.starts_with("%slot_") || ptr == "%__cairn_sret" {
                return None;
            }
            Some((i, ptr.to_string()))
        })
        .unwrap_or_else(|| panic!("missing aggregate pack store of {struct_ty} in:\n{body}"));

    let alloca_prefix = format!("{pack} = alloca ");
    let alloca_line_idx = lines[..agg_store_idx]
        .iter()
        .position(|l| l.trim_start().starts_with(&alloca_prefix))
        .unwrap_or_else(|| panic!("missing `{alloca_prefix}` in:\n{body}"));
    let alloca_ty = lines[alloca_line_idx]
        .trim()
        .strip_prefix(&alloca_prefix)
        .unwrap();

    let pre_store = &lines[alloca_line_idx + 1..agg_store_idx];
    let post_store = &lines[agg_store_idx + 1..];

    if cfg!(target_arch = "aarch64") && (alloca_ty == "i64" || alloca_ty == "[2 x i64]") {
        let zero_val = if alloca_ty == "i64" {
            "0"
        } else {
            "zeroinitializer"
        };
        let zero_needle = format!("store {alloca_ty} {zero_val}, ptr {pack}");
        assert!(
            pre_store.iter().any(|l| l.contains(&zero_needle)),
            "missing AAPCS64 pre-store zero-init `{zero_needle}` in:\n{body}"
        );
        let load_needle = format!("load {alloca_ty}, ptr {pack}");
        assert!(
            post_store.iter().any(|l| l.contains(&load_needle)),
            "missing AAPCS64 post-store load `{load_needle}` in:\n{body}"
        );
        return;
    }

    for (offset, ll_ty) in chunks {
        let gep_needle = format!(" = getelementptr i8, ptr {pack}, i64 {offset}");
        let gep_pos = pre_store
            .iter()
            .position(|l| l.contains(&gep_needle))
            .unwrap_or_else(|| {
                panic!("missing pre-store zero-init gep offset {offset} for {pack} in:\n{body}")
            });
        let zp = pre_store[gep_pos]
            .trim()
            .split(" = getelementptr ")
            .next()
            .unwrap();
        let zero_store_needle = format!("store {ll_ty} 0, ptr {zp}");
        let zstore_pos = pre_store[gep_pos + 1..]
            .iter()
            .position(|l| l.trim() == zero_store_needle)
            .unwrap_or_else(|| {
                panic!("missing `{zero_store_needle}` before aggregate store in:\n{body}")
            });
        assert!(
            gep_pos + 1 + zstore_pos < pre_store.len(),
            "zero-store must precede aggregate store in:\n{body}"
        );

        let load_needle = format!(" = load {ll_ty}, ptr ");
        assert!(
            post_store.iter().any(|l| l.contains(&load_needle)),
            "missing post-store chunk load `{load_needle}` in:\n{body}"
        );
    }
}

#[test]
fn direct_struct_packing_zero_initializes_chunks_before_aggregate_store() {
    let src = r#"
unit padpack v1
type BoolPad = { a: bool, b: i32 }
type TwelvePad = { a: i32, b: i32, c: bool }

op make_pad(a: bool, b: i32) -> BoolPad
  budget mem <= 64B, steps <= 16
{
  return BoolPad { a: a, b: b };
}

op consume_pad(p: BoolPad) -> i32
  budget mem <= 64B, steps <= 16
{
  return p.b;
}

op forward_pad(a: bool, b: i32) -> i32
  budget mem <= 128B, steps <= 64
{
  return consume_pad(BoolPad { a: a, b: b });
}

op make_twelve(a: i32, b: i32, c: bool) -> TwelvePad
  budget mem <= 64B, steps <= 16
{
  return TwelvePad { a: a, b: b, c: c };
}

op consume_twelve(p: TwelvePad) -> i32
  budget mem <= 64B, steps <= 16
{
  return p.a;
}

op forward_twelve(a: i32, b: i32, c: bool) -> i32
  budget mem <= 128B, steps <= 64
{
  return consume_twelve(TwelvePad { a: a, b: b, c: c });
}
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();

    for mode in [EmitMode::Release, EmitMode::Verify] {
        let ir = emit_llvm_ir(&prog, mode);
        assert!(
            !ir.contains("llvm.memset") && !ir.contains("@memset"),
            "packing must not emit memset intrinsics/calls:\n{ir}"
        );

        // emit_return_value paths
        assert_pack_zero_initialized(
            fn_body(&ir, "cairn_padpack__make_pad"),
            "%struct.cairn_padpack_BoolPad",
            &[(0, "i64")],
        );
        assert_pack_zero_initialized(
            fn_body(&ir, "cairn_padpack__make_twelve"),
            "%struct.cairn_padpack_TwelvePad",
            &[(0, "i64"), (8, "i32")],
        );

        // push_call_arg direct-struct paths
        assert_pack_zero_initialized(
            fn_body(&ir, "cairn_padpack__forward_pad"),
            "%struct.cairn_padpack_BoolPad",
            &[(0, "i64")],
        );
        assert_pack_zero_initialized(
            fn_body(&ir, "cairn_padpack__forward_twelve"),
            "%struct.cairn_padpack_TwelvePad",
            &[(0, "i64"), (8, "i32")],
        );
    }
}

#[test]
fn struct_equality_lowers_field_by_field_in_native_and_extern_c_rules() {
    let base = parse_unit(
        r#"
unit eqbase v1
type Level = Low | High
type One = { x: i32 }
type Pair = { flag: bool, code: i32 }
type Med = { level: Level, n: i32, ok: bool }
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }
"#,
    )
    .unwrap();
    let app = parse_unit(
        r#"
unit eqapp v1
uses eqbase

op eq_one(a: One, b: One) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_one(a: One, b: One) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_pair(a: Pair, b: Pair) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_pair(a: Pair, b: Pair) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_med(a: Med, b: Med) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op eq_twenty(a: Twenty, b: Twenty) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op extern "c" ext_pair as "c_ext_pair"(p: Pair) -> Pair
  budget mem <= 64B, steps <= 16
  rule when p == Pair { flag: true, code: 1 } => out == p
  rule when p != Pair { flag: false, code: 0 } => out != Pair { flag: false, code: 0 }

op extern "c" ext_twenty as "c_ext_twenty"(p: Twenty) -> Twenty
  budget mem <= 64B, steps <= 16
  rule when true => out == p
"#,
    )
    .unwrap();
    let prog = check_program(vec![base, app]).unwrap();

    for mode in [EmitMode::Release, EmitMode::Verify] {
        let ir = emit_llvm_ir(&prog, mode);
        let ir2 = emit_llvm_ir(&prog, mode);
        assert_eq!(ir, ir2, "emitted LLVM IR must be deterministic");
        assert!(ir.contains("; ModuleID = 'cairn'"));
        assert!(
            !ir.contains("icmp eq %struct."),
            "must never emit `icmp eq %struct.`:\n{ir}"
        );
        assert!(
            !ir.contains("icmp ne %struct."),
            "must never emit `icmp ne %struct.`:\n{ir}"
        );

        let eq_one = fn_body(&ir, "cairn_eqapp__eq_one");
        assert!(eq_one.contains("extractvalue %struct.cairn_eqbase_One "));
        assert!(eq_one.contains(", 0\n"));
        assert!(eq_one.contains("icmp eq i32"));
        assert!(!eq_one.contains("xor i1"));

        let ne_one = fn_body(&ir, "cairn_eqapp__ne_one");
        assert!(ne_one.contains("extractvalue %struct.cairn_eqbase_One "));
        assert!(ne_one.contains("icmp eq i32"));
        assert!(ne_one.contains("xor i1 "));
        assert!(ne_one.contains(", true\n"));

        let eq_pair = fn_body(&ir, "cairn_eqapp__eq_pair");
        assert!(eq_pair.contains("extractvalue %struct.cairn_eqbase_Pair "));
        assert!(eq_pair.contains(", 0\n"));
        assert!(eq_pair.contains(", 1\n"));
        assert!(eq_pair.contains("icmp eq i1"));
        assert!(eq_pair.contains("icmp eq i32"));
        assert!(eq_pair.contains("and i1"));
        assert!(!eq_pair.contains("xor i1"));

        let ne_pair = fn_body(&ir, "cairn_eqapp__ne_pair");
        assert!(ne_pair.contains("extractvalue %struct.cairn_eqbase_Pair "));
        assert!(ne_pair.contains("icmp eq i1"));
        assert!(ne_pair.contains("icmp eq i32"));
        assert!(ne_pair.contains("and i1"));
        assert!(ne_pair.contains("xor i1 "));
        assert!(ne_pair.contains(", true\n"));

        let eq_med = fn_body(&ir, "cairn_eqapp__eq_med");
        assert!(eq_med.contains("extractvalue %struct.cairn_eqbase_Med "));
        assert!(eq_med.contains(", 2\n"));
        assert!(eq_med.contains("and i1"));

        let eq_twenty = fn_body(&ir, "cairn_eqapp__eq_twenty");
        assert!(eq_twenty.contains("extractvalue %struct.cairn_eqbase_Twenty "));
        assert!(eq_twenty.contains(", 4\n"));
        assert!(eq_twenty.contains("and i1"));

        let ext_pair = fn_body(&ir, "cairn_extwrap_eqapp__ext_pair");
        assert!(ext_pair.contains("extractvalue %struct.cairn_eqbase_Pair "));
        assert!(ext_pair.contains("icmp eq i1"));
        assert!(ext_pair.contains("icmp eq i32"));
        assert!(ext_pair.contains("and i1"));
        assert!(ext_pair.contains("xor i1 "));
        assert!(ext_pair.contains(", true\n"));

        let ext_twenty = fn_body(&ir, "cairn_extwrap_eqapp__ext_twenty");
        assert!(ext_twenty.contains("extractvalue %struct.cairn_eqbase_Twenty "));
        assert!(ext_twenty.contains(", 4\n"));
        assert!(ext_twenty.contains("icmp eq i32"));
        assert!(ext_twenty.contains("and i1"));
    }
}

#[test]
fn e2e_indirect_struct_pure_op_and_padded_structs_link_native_o2() {
    let src = r#"
unit abi_e2e v1
type BoolPad = { a: bool, b: i32 }
type Eight = { a: i32, b: bool, c: bool }
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op make_twenty(x: i32) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Twenty { a: x, b: 11, c: 22, d: 33, e: 44 };
}

op rotate_twenty(v: Twenty) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Twenty { a: v.e, b: v.a, c: v.b, d: v.c, e: v.d };
}

op project_twenty(x: i32) -> i32
  budget mem <= 256B, steps <= 64
  trace forbid io
{
  let t: Twenty = make_twenty(x);
  let r: Twenty = rotate_twenty(t);
  if r.b == 7 {
    return r.a + r.c + r.d + r.e;
  }
  return r.b;
}

op make_bool_pad(a: bool, b: i32) -> BoolPad
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return BoolPad { a: a, b: b };
}

op id_bool_pad(p: BoolPad) -> BoolPad
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return BoolPad { a: p.a, b: p.b };
}

op consume_bool_pad(p: BoolPad) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  if p.a {
    return p.b;
  }
  return 0;
}

op forward_bool_pad(a: bool, b: i32) -> i32
  budget mem <= 128B, steps <= 64
  trace forbid io
{
  return consume_bool_pad(BoolPad { a: a, b: b });
}

op make_eight(a: i32, b: bool, c: bool) -> Eight
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Eight { a: a, b: b, c: c };
}

op id_eight(p: Eight) -> Eight
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Eight { a: p.a, b: p.b, c: p.c };
}

op consume_eight(p: Eight) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  if p.b {
    return p.a;
  }
  return 0;
}

op forward_eight(a: i32, b: bool, c: bool) -> i32
  budget mem <= 128B, steps <= 64
  trace forbid io
{
  return consume_eight(Eight { a: a, b: b, c: c });
}
"#;
    let dir = fresh_tmp("e2e_o2");
    let out = dir.join("out");
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    let report = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect("indirect and padded struct unit must verify and build");

    let release_ll = fs::read_to_string(out.join("release.ll")).unwrap();
    assert!(!fn_define_line(&release_ll, "cairn_abi_e2e__make_twenty").contains("readnone"));
    assert!(!fn_define_line(&release_ll, "cairn_abi_e2e__rotate_twenty").contains("readnone"));
    assert_pack_zero_initialized(
        fn_body(&release_ll, "cairn_abi_e2e__make_bool_pad"),
        "%struct.cairn_abi_e2e_BoolPad",
        &[(0, "i64")],
    );
    assert_pack_zero_initialized(
        fn_body(&release_ll, "cairn_abi_e2e__forward_bool_pad"),
        "%struct.cairn_abi_e2e_BoolPad",
        &[(0, "i64")],
    );

    if let Some((driver, prefix)) = struct_c_driver() {
        let harness_c = dir.join("harness.c");
        fs::write(
            &harness_c,
            r#"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "cairn.h"

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void dirty_stack(void) {
    volatile uint8_t buf[256];
    for (int i = 0; i < 256; i++) {
        buf[i] = 0xA5;
    }
    (void)buf[0];
}

static int check_bool_pad_bytes(cairn_abi_e2e_BoolPad got, bool a, int32_t b, const char *tag) {
    cairn_abi_e2e_BoolPad exp;
    memset(&exp, 0, sizeof(exp));
    exp.a = a;
    exp.b = b;

    uint8_t raw[8];
    uint8_t exp_raw[8];
    memcpy(raw, &got, 8);
    memcpy(exp_raw, &exp, 8);

    if (raw[1] != 0 || raw[2] != 0 || raw[3] != 0 || memcmp(raw, exp_raw, 8) != 0) {
        printf("BAD_BOOLPAD %s: %02x %02x %02x %02x %02x %02x %02x %02x\n",
               tag, raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]);
        return 1;
    }
    return 0;
}

static int check_eight_bytes(cairn_abi_e2e_Eight got, int32_t a, bool b, bool c, const char *tag) {
    cairn_abi_e2e_Eight exp;
    memset(&exp, 0, sizeof(exp));
    exp.a = a;
    exp.b = b;
    exp.c = c;

    uint8_t raw[8];
    uint8_t exp_raw[8];
    memcpy(raw, &got, 8);
    memcpy(exp_raw, &exp, 8);

    if (raw[6] != 0 || raw[7] != 0 || memcmp(raw, exp_raw, 8) != 0) {
        printf("BAD_EIGHT %s: %02x %02x %02x %02x %02x %02x %02x %02x\n",
               tag, raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]);
        return 1;
    }
    return 0;
}

int main(void) {
    if (sizeof(cairn_abi_e2e_BoolPad) != 8 || offsetof(cairn_abi_e2e_BoolPad, b) != 4) {
        return 10;
    }
    if (sizeof(cairn_abi_e2e_Eight) != 8 || offsetof(cairn_abi_e2e_Eight, b) != 4 ||
        offsetof(cairn_abi_e2e_Eight, c) != 5) {
        return 11;
    }

    dirty_stack();
    cairn_abi_e2e_Twenty t = cairn_abi_e2e__make_twenty(7);
    if (t.a != 7 || t.b != 11 || t.c != 22 || t.d != 33 || t.e != 44) return 20;

    dirty_stack();
    cairn_abi_e2e_Twenty r = cairn_abi_e2e__rotate_twenty(t);
    if (r.a != 44 || r.b != 7 || r.c != 11 || r.d != 22 || r.e != 33) return 21;

    dirty_stack();
    if (cairn_abi_e2e__project_twenty(7) != 110) return 22;
    if (cairn_abi_e2e__project_twenty(0) != 0) return 23;
    if (cairn_abi_e2e__project_twenty(-5) != -5) return 24;

    dirty_stack();
    if (check_bool_pad_bytes(cairn_abi_e2e__make_bool_pad(true, 0x12345678), true, 0x12345678, "make_bp_t")) return 30;
    dirty_stack();
    if (check_bool_pad_bytes(cairn_abi_e2e__make_bool_pad(false, -42), false, -42, "make_bp_f")) return 31;

    cairn_abi_e2e_BoolPad dirty_bp;
    memset(&dirty_bp, 0xAA, sizeof(dirty_bp));
    dirty_bp.a = true;
    dirty_bp.b = 99;
    dirty_stack();
    if (check_bool_pad_bytes(cairn_abi_e2e__id_bool_pad(dirty_bp), true, 99, "id_bp_dirty")) return 32;
    if (cairn_abi_e2e__forward_bool_pad(true, 55) != 55) return 33;
    if (cairn_abi_e2e__forward_bool_pad(false, 55) != 0) return 34;

    dirty_stack();
    if (check_eight_bytes(cairn_abi_e2e__make_eight(0x11223344, true, false), 0x11223344, true, false, "make_eight")) return 40;
    cairn_abi_e2e_Eight dirty_eight;
    memset(&dirty_eight, 0xAA, sizeof(dirty_eight));
    dirty_eight.a = -77;
    dirty_eight.b = false;
    dirty_eight.c = true;
    dirty_stack();
    if (check_eight_bytes(cairn_abi_e2e__id_eight(dirty_eight), -77, false, true, "id_eight_dirty")) return 41;
    if (cairn_abi_e2e__forward_eight(88, true, false) != 88) return 42;
    if (cairn_abi_e2e__forward_eight(88, false, true) != 0) return 43;

    printf("E2E_ABI_O2_OK\n");
    return 0;
}
"#,
        )
        .unwrap();

        let harness_bin = dir.join("harness");
        let mut cmd = Command::new(&driver);
        cmd.args(&prefix);
        cmd.args([
            "-O2",
            "-I",
            out.to_str().unwrap(),
            harness_c.to_str().unwrap(),
            report.archive_path.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ]);
        let compiled = cmd.output().expect("spawn C driver");
        assert!(
            compiled.status.success(),
            "C -O2 harness failed to compile/link:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let run = Command::new(&harness_bin).output().unwrap();
        assert!(
            run.status.success(),
            "C -O2 harness failed:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("E2E_ABI_O2_OK"));
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn llvm_struct_eq_ne_compile_and_run_across_all_abi_tiers() {
    let Some((driver, prefix, accepts_x_ir)) = llvm_driver() else {
        return;
    };

    let src = r#"
unit struct_eq_rt v1
type Level = Low | Mid | High
type One = { v: i32 }
type Small = { flag: bool, code: i32 }
type Med = { level: Level, n: i32, ok: bool }
type Full16 = { a: i32, b: i32, c: i32, d: i32 }
type Big = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op eq_one(a: One, b: One) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_one(a: One, b: One) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_small(a: Small, b: Small) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_small(a: Small, b: Small) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_med(a: Med, b: Med) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_med(a: Med, b: Med) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_full16(a: Full16, b: Full16) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_full16(a: Full16, b: Full16) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op eq_big(a: Big, b: Big) -> bool
  budget mem <= 64B, steps <= 16
{
  return a == b;
}

op ne_big(a: Big, b: Big) -> bool
  budget mem <= 64B, steps <= 16
{
  return a != b;
}

op extern "c" ext_small_id as "c_ext_small_id"(p: Small) -> Small
  budget mem <= 64B, steps <= 16
  rule when true => out == p

op call_ext_small(p: Small) -> Small
  budget mem <= 128B, steps <= 64
{
  return ext_small_id(p);
}
"#;
    let dir = fresh_tmp("eq_llvm_run");
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    let header_path = dir.join("cairn.h");
    let ll_path = dir.join("release.ll");
    let obj_path = dir.join("release.o");
    let harness_c = dir.join("harness.c");
    let harness_bin = dir.join("harness");

    fs::write(&header_path, emit_c_header(&prog)).unwrap();
    fs::write(&ll_path, emit_llvm_ir(&prog, EmitMode::Release)).unwrap();

    let mut ll_cmd = Command::new(&driver);
    ll_cmd.args(&prefix);
    ll_cmd.arg("-O2");
    if accepts_x_ir {
        ll_cmd.args(["-x", "ir"]);
    }
    ll_cmd.args([
        "-c",
        ll_path.to_str().unwrap(),
        "-o",
        obj_path.to_str().unwrap(),
    ]);
    let ll_out = ll_cmd.output().expect("compile release.ll");
    assert!(
        ll_out.status.success(),
        "LLVM IR failed to compile at -O2:\n{}",
        String::from_utf8_lossy(&ll_out.stderr)
    );

    fs::write(
        &harness_c,
        r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "cairn.h"

cairn_struct_eq_rt_Small c_ext_small_id(cairn_struct_eq_rt_Small p) {
    return p;
}

int main(void) {
    cairn_struct_eq_rt_One o1 = { 42 }, o2 = { 42 }, o3 = { 43 };
    if (!cairn_struct_eq_rt__eq_one(o1, o2)) return 1;
    if (cairn_struct_eq_rt__ne_one(o1, o2)) return 2;
    if (cairn_struct_eq_rt__eq_one(o1, o3)) return 3;
    if (!cairn_struct_eq_rt__ne_one(o1, o3)) return 4;

    cairn_struct_eq_rt_Small s1, s2, s_diff;
    memset(&s1, 0x00, sizeof(s1));
    memset(&s2, 0xFF, sizeof(s2));
    s1.flag = true; s1.code = 100;
    s2.flag = true; s2.code = 100;
    if (!cairn_struct_eq_rt__eq_small(s1, s2)) return 10;
    if (cairn_struct_eq_rt__ne_small(s1, s2)) return 11;

    s_diff = s1; s_diff.flag = false;
    if (cairn_struct_eq_rt__eq_small(s1, s_diff)) return 12;
    if (!cairn_struct_eq_rt__ne_small(s1, s_diff)) return 13;
    s_diff = s1; s_diff.code = 101;
    if (cairn_struct_eq_rt__eq_small(s1, s_diff)) return 14;
    if (!cairn_struct_eq_rt__ne_small(s1, s_diff)) return 15;

    cairn_struct_eq_rt_Med m1 = { CAIRN_STRUCT_EQ_RT_LEVEL_MID, -9, true };
    cairn_struct_eq_rt_Med m2 = m1, md;
    if (!cairn_struct_eq_rt__eq_med(m1, m2)) return 20;
    if (cairn_struct_eq_rt__ne_med(m1, m2)) return 21;
    md = m1; md.level = CAIRN_STRUCT_EQ_RT_LEVEL_HIGH;
    if (cairn_struct_eq_rt__eq_med(m1, md) || !cairn_struct_eq_rt__ne_med(m1, md)) return 22;
    md = m1; md.n = -8;
    if (cairn_struct_eq_rt__eq_med(m1, md) || !cairn_struct_eq_rt__ne_med(m1, md)) return 23;
    md = m1; md.ok = false;
    if (cairn_struct_eq_rt__eq_med(m1, md) || !cairn_struct_eq_rt__ne_med(m1, md)) return 24;

    cairn_struct_eq_rt_Full16 f1 = { 1, 2, 3, 4 }, f2 = f1, fd;
    if (!cairn_struct_eq_rt__eq_full16(f1, f2)) return 30;
    if (cairn_struct_eq_rt__ne_full16(f1, f2)) return 31;
    fd = f1; fd.a = 9;
    if (cairn_struct_eq_rt__eq_full16(f1, fd) || !cairn_struct_eq_rt__ne_full16(f1, fd)) return 32;
    fd = f1; fd.b = 9;
    if (cairn_struct_eq_rt__eq_full16(f1, fd) || !cairn_struct_eq_rt__ne_full16(f1, fd)) return 33;
    fd = f1; fd.c = 9;
    if (cairn_struct_eq_rt__eq_full16(f1, fd) || !cairn_struct_eq_rt__ne_full16(f1, fd)) return 34;
    fd = f1; fd.d = 9;
    if (cairn_struct_eq_rt__eq_full16(f1, fd) || !cairn_struct_eq_rt__ne_full16(f1, fd)) return 35;

    cairn_struct_eq_rt_Big b1 = { 10, 20, 30, 40, 50 }, b2 = b1, bd;
    if (!cairn_struct_eq_rt__eq_big(b1, b2)) return 40;
    if (cairn_struct_eq_rt__ne_big(b1, b2)) return 41;
    bd = b1; bd.a = 99;
    if (cairn_struct_eq_rt__eq_big(b1, bd) || !cairn_struct_eq_rt__ne_big(b1, bd)) return 42;
    bd = b1; bd.b = 99;
    if (cairn_struct_eq_rt__eq_big(b1, bd) || !cairn_struct_eq_rt__ne_big(b1, bd)) return 43;
    bd = b1; bd.c = 99;
    if (cairn_struct_eq_rt__eq_big(b1, bd) || !cairn_struct_eq_rt__ne_big(b1, bd)) return 44;
    bd = b1; bd.d = 99;
    if (cairn_struct_eq_rt__eq_big(b1, bd) || !cairn_struct_eq_rt__ne_big(b1, bd)) return 45;
    bd = b1; bd.e = 99;
    if (cairn_struct_eq_rt__eq_big(b1, bd) || !cairn_struct_eq_rt__ne_big(b1, bd)) return 46;

    cairn_struct_eq_rt_Small got = cairn_struct_eq_rt__call_ext_small(s1);
    if (got.flag != s1.flag || got.code != s1.code) return 50;

    printf("LLVM_STRUCT_EQ_OK\n");
    return 0;
}
"#,
    )
    .unwrap();

    let mut link_cmd = Command::new(&driver);
    link_cmd.args(&prefix);
    link_cmd.args([
        "-O2",
        "-I",
        dir.to_str().unwrap(),
        harness_c.to_str().unwrap(),
        obj_path.to_str().unwrap(),
        "-o",
        harness_bin.to_str().unwrap(),
    ]);
    let link_out = link_cmd.output().expect("link struct eq harness");
    assert!(
        link_out.status.success(),
        "struct eq harness failed to link:\n{}",
        String::from_utf8_lossy(&link_out.stderr)
    );
    let run = Command::new(&harness_bin).output().unwrap();
    assert!(
        run.status.success(),
        "struct eq harness failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(String::from_utf8_lossy(&run.stdout).contains("LLVM_STRUCT_EQ_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn struct_equality_in_extern_exec_rules_lowers_without_struct_icmp() {
    let src = r#"
unit exec_eq v1
type Pair = { a: bool, b: i32 }

op extern "exec" run_true as "/bin/true"() -> i32
  budget mem <= 64B, steps <= 16
  rule when Pair { a: true, b: 1 } == Pair { a: true, b: 1 } => out == 0
  rule when Pair { a: true, b: 1 } != Pair { a: false, b: 2 } => out == 0
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();

    for mode in [EmitMode::Release, EmitMode::Verify] {
        let ir = emit_llvm_ir(&prog, mode);
        let ir2 = emit_llvm_ir(&prog, mode);
        assert_eq!(ir, ir2, "emitted LLVM IR must be deterministic");
        assert!(ir.contains("; ModuleID = 'cairn'"));
        assert!(
            !ir.contains("icmp eq %struct."),
            "must never emit `icmp eq %struct.`:\n{ir}"
        );
        assert!(
            !ir.contains("icmp ne %struct."),
            "must never emit `icmp ne %struct.`:\n{ir}"
        );

        let body = fn_body(&ir, "cairn_exec_eq__run_true");
        assert!(body.contains("extractvalue %struct.cairn_exec_eq_Pair "));
        assert!(body.contains("icmp eq i1"));
        assert!(body.contains("icmp eq i32"));
        assert!(body.contains("and i1"));
        assert!(body.contains("xor i1 "));
        assert!(body.contains(", true\n"));
    }

    if let Some((driver, prefix, accepts_x_ir)) = llvm_driver() {
        let dir = fresh_tmp("exec_eq_compile");
        let ll_path = dir.join("release.ll");
        let obj_path = dir.join("release.o");
        fs::write(&ll_path, emit_llvm_ir(&prog, EmitMode::Release)).unwrap();
        let mut cmd = Command::new(&driver);
        cmd.args(&prefix);
        cmd.arg("-O2");
        if accepts_x_ir {
            cmd.args(["-x", "ir"]);
        }
        cmd.args([
            "-c",
            ll_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ]);
        let out = cmd.output().expect("compile exec_eq release.ll");
        assert!(
            out.status.success(),
            "exec_eq LLVM IR failed to compile at -O2:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn cross_unit_shadowed_transitive_and_ambiguous_struct_eq_compiles_and_runs() {
    let base_a = parse_unit(
        r#"
unit base_a v1
type Box = { x: i32, y: i32 }
type Item = One | Two

op make_a(x: i32, y: i32) -> Box
  budget mem <= 64B, steps <= 16
{
  return Box { x: x, y: y };
}

op make_item(high: bool) -> Item
  budget mem <= 64B, steps <= 16
{
  if high {
    return Item.Two;
  }
  return Item.One;
}
"#,
    )
    .unwrap();
    let base_b = parse_unit(
        r#"
unit base_b v1
type Box = { flag: bool, code: i32 }

op make_b(flag: bool, code: i32) -> Box
  budget mem <= 64B, steps <= 16
{
  return Box { flag: flag, code: code };
}
"#,
    )
    .unwrap();
    let mid = parse_unit(
        r#"
unit mid v1
uses base_a

op forward_a(x: i32, y: i32) -> Box
  budget mem <= 128B, steps <= 64
{
  return base_a.make_a(x, y);
}
"#,
    )
    .unwrap();
    let shadow_app = parse_unit(
        r#"
unit shadow_app v1
uses base_a
type Box = { flag: bool }
type Item = { v: i32 }

op eq_shadowed_box(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_a(x1, y1) == base_a.make_a(x2, y2);
}

op ne_shadowed_box(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_a(x1, y1) != base_a.make_a(x2, y2);
}

op proj_local_box(b: Box) -> bool
  budget mem <= 64B, steps <= 16
{
  return b.flag;
}

op eq_shadowed_item(h1: bool, h2: bool) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_item(h1) == base_a.make_item(h2);
}

op ne_shadowed_item(h1: bool, h2: bool) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_item(h1) != base_a.make_item(h2);
}
"#,
    )
    .unwrap();
    let trans_app = parse_unit(
        r#"
unit trans_app v1
uses mid

op eq_trans_box(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 512B, steps <= 256
{
  return mid.forward_a(x1, y1) == mid.forward_a(x2, y2);
}

op ne_trans_box(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 512B, steps <= 256
{
  return mid.forward_a(x1, y1) != mid.forward_a(x2, y2);
}
"#,
    )
    .unwrap();
    let ambig_app = parse_unit(
        r#"
unit ambig_app v1
uses base_a, base_b

op eq_ambig_a(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_a(x1, y1) == base_a.make_a(x2, y2);
}

op ne_ambig_a(x1: i32, y1: i32, x2: i32, y2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_a.make_a(x1, y1) != base_a.make_a(x2, y2);
}

op eq_ambig_b(f1: bool, c1: i32, f2: bool, c2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_b.make_b(f1, c1) == base_b.make_b(f2, c2);
}

op ne_ambig_b(f1: bool, c1: i32, f2: bool, c2: i32) -> bool
  budget mem <= 256B, steps <= 128
{
  return base_b.make_b(f1, c1) != base_b.make_b(f2, c2);
}
"#,
    )
    .unwrap();

    let prog = check_program(vec![base_a, base_b, mid, shadow_app, trans_app, ambig_app])
        .expect("cross-unit nominal fixtures must type-check");

    for mode in [EmitMode::Release, EmitMode::Verify] {
        let ir = emit_llvm_ir(&prog, mode);
        let ir2 = emit_llvm_ir(&prog, mode);
        assert_eq!(ir, ir2, "emitted LLVM IR must be deterministic");
        assert!(
            !ir.contains("icmp eq %struct."),
            "found struct icmp eq:\n{ir}"
        );
        assert!(
            !ir.contains("icmp ne %struct."),
            "found struct icmp ne:\n{ir}"
        );

        for sym in [
            "cairn_shadow_app__eq_shadowed_box",
            "cairn_shadow_app__ne_shadowed_box",
            "cairn_trans_app__eq_trans_box",
            "cairn_trans_app__ne_trans_box",
            "cairn_ambig_app__eq_ambig_a",
            "cairn_ambig_app__ne_ambig_a",
        ] {
            let body = fn_body(&ir, sym);
            assert!(
                body.contains("extractvalue %struct.cairn_base_a_Box "),
                "expected base_a.Box extractvalue in @{sym}:\n{body}"
            );
            assert!(body.contains("icmp eq i32"), "missing i32 eq in @{sym}");
            assert!(body.contains("and i1"), "missing and i1 fold in @{sym}");
            if sym.contains("__ne_") {
                assert!(body.contains("xor i1 "), "missing xor negation in @{sym}");
            }
        }

        for sym in [
            "cairn_shadow_app__eq_shadowed_item",
            "cairn_shadow_app__ne_shadowed_item",
        ] {
            let body = fn_body(&ir, sym);
            assert!(
                !body.contains("extractvalue "),
                "shadowed enum @{sym} must not lower via extractvalue:\n{body}"
            );
            if sym.contains("__eq_") {
                assert!(
                    body.contains("icmp eq i32"),
                    "missing icmp eq i32 in @{sym}"
                );
            } else {
                assert!(
                    body.contains("icmp ne i32"),
                    "missing icmp ne i32 in @{sym}"
                );
            }
        }

        for sym in ["cairn_ambig_app__eq_ambig_b", "cairn_ambig_app__ne_ambig_b"] {
            let body = fn_body(&ir, sym);
            assert!(
                body.contains("extractvalue %struct.cairn_base_b_Box "),
                "expected base_b.Box extractvalue in @{sym}:\n{body}"
            );
            assert!(body.contains("icmp eq i1"), "missing i1 eq in @{sym}");
            assert!(body.contains("icmp eq i32"), "missing i32 eq in @{sym}");
            assert!(body.contains("and i1"), "missing and i1 fold in @{sym}");
        }
    }

    if let Some((driver, prefix, accepts_x_ir)) = llvm_driver() {
        let dir = fresh_tmp("cross_unit_eq");
        let header_path = dir.join("cairn.h");
        let ll_path = dir.join("release.ll");
        let obj_path = dir.join("release.o");
        let harness_c = dir.join("harness.c");
        let harness_bin = dir.join("harness");

        fs::write(&header_path, emit_c_header(&prog)).unwrap();
        fs::write(&ll_path, emit_llvm_ir(&prog, EmitMode::Release)).unwrap();

        let mut ll_cmd = Command::new(&driver);
        ll_cmd.args(&prefix);
        ll_cmd.arg("-O2");
        if accepts_x_ir {
            ll_cmd.args(["-x", "ir"]);
        }
        ll_cmd.args([
            "-c",
            ll_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ]);
        let ll_out = ll_cmd.output().expect("compile cross_unit release.ll");
        assert!(
            ll_out.status.success(),
            "cross_unit LLVM IR failed to compile at -O2:\n{}",
            String::from_utf8_lossy(&ll_out.stderr)
        );

        fs::write(
            &harness_c,
            r#"
#include <stdio.h>
#include "cairn.h"

int main(void) {
    if (!cairn_shadow_app__eq_shadowed_box(3, 7, 3, 7)) return 1;
    if (cairn_shadow_app__ne_shadowed_box(3, 7, 3, 7)) return 2;
    if (cairn_shadow_app__eq_shadowed_box(3, 7, 3, 8)) return 3;
    if (!cairn_shadow_app__ne_shadowed_box(3, 7, 3, 8)) return 4;
    cairn_shadow_app_Box local_b = { true };
    if (!cairn_shadow_app__proj_local_box(local_b)) return 5;
    local_b.flag = false;
    if (cairn_shadow_app__proj_local_box(local_b)) return 6;

    if (!cairn_shadow_app__eq_shadowed_item(true, true)) return 10;
    if (cairn_shadow_app__ne_shadowed_item(true, true)) return 11;
    if (cairn_shadow_app__eq_shadowed_item(true, false)) return 12;
    if (!cairn_shadow_app__ne_shadowed_item(true, false)) return 13;

    if (!cairn_trans_app__eq_trans_box(11, 22, 11, 22)) return 20;
    if (cairn_trans_app__ne_trans_box(11, 22, 11, 22)) return 21;
    if (cairn_trans_app__eq_trans_box(11, 22, 99, 22)) return 22;
    if (!cairn_trans_app__ne_trans_box(11, 22, 99, 22)) return 23;

    if (!cairn_ambig_app__eq_ambig_a(5, 6, 5, 6)) return 30;
    if (cairn_ambig_app__ne_ambig_a(5, 6, 5, 6)) return 31;
    if (cairn_ambig_app__eq_ambig_a(5, 6, 5, 9)) return 32;
    if (!cairn_ambig_app__ne_ambig_a(5, 6, 5, 9)) return 33;

    if (!cairn_ambig_app__eq_ambig_b(true, 77, true, 77)) return 40;
    if (cairn_ambig_app__ne_ambig_b(true, 77, true, 77)) return 41;
    if (cairn_ambig_app__eq_ambig_b(true, 77, false, 77)) return 42;
    if (!cairn_ambig_app__ne_ambig_b(true, 77, false, 77)) return 43;
    if (cairn_ambig_app__eq_ambig_b(true, 77, true, 78)) return 44;
    if (!cairn_ambig_app__ne_ambig_b(true, 77, true, 78)) return 45;

    printf("CROSS_UNIT_EQ_OK\n");
    return 0;
}
"#,
        )
        .unwrap();

        let mut link_cmd = Command::new(&driver);
        link_cmd.args(&prefix);
        link_cmd.args([
            "-O2",
            "-I",
            dir.to_str().unwrap(),
            harness_c.to_str().unwrap(),
            obj_path.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ]);
        let link_out = link_cmd.output().expect("link cross_unit harness");
        assert!(
            link_out.status.success(),
            "cross_unit harness failed to link:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        );
        let run = Command::new(&harness_bin).output().unwrap();
        assert!(
            run.status.success(),
            "cross_unit harness failed:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("CROSS_UNIT_EQ_OK"));

        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn direct_struct_push_call_arg_zero_initializes_padding_across_c_ffi_o2() {
    let Some((driver, prefix, accepts_x_ir)) = llvm_driver() else {
        return;
    };

    let src = r#"
unit ffi_pad_arg v1
type BoolPad = { a: bool, b: i32 }
type Eight = { a: i32, b: bool, c: bool }
type TwelvePad = { a: bool, b: i32, c: bool }
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op extern "c" check_bp as "c_check_bp"(p: BoolPad) -> bool
  budget mem <= 64B, steps <= 16

op extern "c" check_eight as "c_check_eight"(p: Eight) -> bool
  budget mem <= 64B, steps <= 16

op extern "c" check_twelve as "c_check_twelve"(p: TwelvePad) -> bool
  budget mem <= 64B, steps <= 16

op extern "c" ext_twenty as "c_ext_twenty"(p: Twenty) -> Twenty
  budget mem <= 64B, steps <= 16
  rule when true => out == p

op call_check_bp(a: bool, b: i32) -> bool
  budget mem <= 128B, steps <= 64
{
  return check_bp(BoolPad { a: a, b: b });
}

op call_check_eight(a: i32, b: bool, c: bool) -> bool
  budget mem <= 128B, steps <= 64
{
  return check_eight(Eight { a: a, b: b, c: c });
}

op call_check_twelve(a: bool, b: i32, c: bool) -> bool
  budget mem <= 128B, steps <= 64
{
  return check_twelve(TwelvePad { a: a, b: b, c: c });
}

op call_ext_twenty(x: i32) -> Twenty
  budget mem <= 128B, steps <= 64
{
  return ext_twenty(Twenty { a: x, b: 20, c: 30, d: 40, e: 50 });
}
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    let release_ll = emit_llvm_ir(&prog, EmitMode::Release);
    assert_pack_zero_initialized(
        fn_body(&release_ll, "cairn_ffi_pad_arg__call_check_bp"),
        "%struct.cairn_ffi_pad_arg_BoolPad",
        &[(0, "i64")],
    );
    assert_pack_zero_initialized(
        fn_body(&release_ll, "cairn_ffi_pad_arg__call_check_eight"),
        "%struct.cairn_ffi_pad_arg_Eight",
        &[(0, "i64")],
    );
    assert_pack_zero_initialized(
        fn_body(&release_ll, "cairn_ffi_pad_arg__call_check_twelve"),
        "%struct.cairn_ffi_pad_arg_TwelvePad",
        &[(0, "i64"), (8, "i32")],
    );

    let dir = fresh_tmp("push_arg_pad");
    let header_path = dir.join("cairn.h");
    let ll_path = dir.join("release.ll");
    let obj_path = dir.join("release.o");
    let harness_c = dir.join("harness.c");
    let harness_bin = dir.join("harness");

    fs::write(&header_path, emit_c_header(&prog)).unwrap();
    fs::write(&ll_path, &release_ll).unwrap();

    let mut ll_cmd = Command::new(&driver);
    ll_cmd.args(&prefix);
    ll_cmd.arg("-O2");
    if accepts_x_ir {
        ll_cmd.args(["-x", "ir"]);
    }
    ll_cmd.args([
        "-c",
        ll_path.to_str().unwrap(),
        "-o",
        obj_path.to_str().unwrap(),
    ]);
    let ll_out = ll_cmd.output().expect("compile ffi_pad_arg release.ll");
    assert!(
        ll_out.status.success(),
        "ffi_pad_arg LLVM IR failed to compile at -O2:\n{}",
        String::from_utf8_lossy(&ll_out.stderr)
    );

    fs::write(
        &harness_c,
        r#"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "cairn.h"

static bool g_bp_a;
static int32_t g_bp_b;
static int32_t g_e_a;
static bool g_e_b;
static bool g_e_c;
static bool g_tw_a;
static int32_t g_tw_b;
static bool g_tw_c;

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void dirty_stack(void) {
    volatile uint8_t buf[256];
    for (int i = 0; i < 256; i++) {
        buf[i] = 0xA5;
    }
    (void)buf[0];
}

bool c_check_bp(cairn_ffi_pad_arg_BoolPad p) {
    cairn_ffi_pad_arg_BoolPad exp;
    memset(&exp, 0, sizeof(exp));
    exp.a = g_bp_a;
    exp.b = g_bp_b;

    uint8_t raw[8];
    uint8_t exp_raw[8];
    memcpy(raw, &p, 8);
    memcpy(exp_raw, &exp, 8);
    return raw[1] == 0 && raw[2] == 0 && raw[3] == 0 && memcmp(raw, exp_raw, 8) == 0;
}

bool c_check_eight(cairn_ffi_pad_arg_Eight p) {
    cairn_ffi_pad_arg_Eight exp;
    memset(&exp, 0, sizeof(exp));
    exp.a = g_e_a;
    exp.b = g_e_b;
    exp.c = g_e_c;

    uint8_t raw[8];
    uint8_t exp_raw[8];
    memcpy(raw, &p, 8);
    memcpy(exp_raw, &exp, 8);
    return raw[6] == 0 && raw[7] == 0 && memcmp(raw, exp_raw, 8) == 0;
}

bool c_check_twelve(cairn_ffi_pad_arg_TwelvePad p) {
    cairn_ffi_pad_arg_TwelvePad exp;
    memset(&exp, 0, sizeof(exp));
    exp.a = g_tw_a;
    exp.b = g_tw_b;
    exp.c = g_tw_c;

    uint8_t raw[12];
    uint8_t exp_raw[12];
    memcpy(raw, &p, 12);
    memcpy(exp_raw, &exp, 12);
    /* Clang passes {bool, int32_t, bool} as (i64, i8) on SysV x86-64, so bytes
       9..11 are outside the C argument's passed chunk and undefined in C; check
       the internal padding bytes (1..3) inside chunk 0 plus all value fields. */
    return raw[0] == exp_raw[0] &&
           raw[1] == 0 && raw[2] == 0 && raw[3] == 0 &&
           memcmp(raw + 4, exp_raw + 4, 4) == 0 &&
           raw[8] == exp_raw[8];
}

cairn_ffi_pad_arg_Twenty c_ext_twenty(cairn_ffi_pad_arg_Twenty p) {
    return p;
}

int main(void) {
    if (sizeof(cairn_ffi_pad_arg_TwelvePad) != 12 ||
        offsetof(cairn_ffi_pad_arg_TwelvePad, b) != 4 ||
        offsetof(cairn_ffi_pad_arg_TwelvePad, c) != 8) {
        return 10;
    }

    g_bp_a = true; g_bp_b = 0x13579BDF;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_bp(g_bp_a, g_bp_b)) return 20;
    g_bp_a = false; g_bp_b = -99;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_bp(g_bp_a, g_bp_b)) return 21;

    g_e_a = 0x2468ACE0; g_e_b = true; g_e_c = false;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_eight(g_e_a, g_e_b, g_e_c)) return 30;
    g_e_a = -123; g_e_b = false; g_e_c = true;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_eight(g_e_a, g_e_b, g_e_c)) return 31;

    g_tw_a = true; g_tw_b = 0x7F112233; g_tw_c = true;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_twelve(g_tw_a, g_tw_b, g_tw_c)) return 40;
    g_tw_a = false; g_tw_b = -456; g_tw_c = false;
    dirty_stack();
    if (!cairn_ffi_pad_arg__call_check_twelve(g_tw_a, g_tw_b, g_tw_c)) return 41;

    dirty_stack();
    cairn_ffi_pad_arg_Twenty t = cairn_ffi_pad_arg__call_ext_twenty(10);
    if (t.a != 10 || t.b != 20 || t.c != 30 || t.d != 40 || t.e != 50) return 50;

    printf("PUSH_ARG_PAD_OK\n");
    return 0;
}
"#,
    )
    .unwrap();

    let mut link_cmd = Command::new(&driver);
    link_cmd.args(&prefix);
    link_cmd.args([
        "-O2",
        "-I",
        dir.to_str().unwrap(),
        harness_c.to_str().unwrap(),
        obj_path.to_str().unwrap(),
        "-o",
        harness_bin.to_str().unwrap(),
    ]);
    let link_out = link_cmd.output().expect("link push_arg_pad harness");
    assert!(
        link_out.status.success(),
        "push_arg_pad harness failed to link:\n{}",
        String::from_utf8_lossy(&link_out.stderr)
    );
    let run = Command::new(&harness_bin).output().unwrap();
    assert!(
        run.status.success(),
        "push_arg_pad harness failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(String::from_utf8_lossy(&run.stdout).contains("PUSH_ARG_PAD_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn release_ir_readnone_fixed_point_drops_readnone_for_caller_of_indirect_struct_callee() {
    let src = r#"
unit fp.abi v1
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }

op leaf(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
{
  return x + 1;
}

op direct_caller(x: i32) -> i32
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return leaf(x);
}

op make_twenty(x: i32) -> Twenty
  budget mem <= 64B, steps <= 16
  trace forbid io
{
  return Twenty { a: x, b: 0, c: 0, d: 0, e: 0 };
}

op scalar_caller(x: i32) -> i32
  budget mem <= 128B, steps <= 32
  trace forbid io
{
  let big: Twenty = make_twenty(x);
  return big.a;
}
"#;
    let prog = check_program(vec![parse_unit(src).unwrap()]).unwrap();
    let release_ll = emit_llvm_ir(&prog, EmitMode::Release);

    let leaf = fn_define_line(&release_ll, "cairn_fp_abi__leaf");
    assert!(
        leaf.ends_with(" nounwind readnone {"),
        "direct leaf should be readnone: {leaf}"
    );
    let direct = fn_define_line(&release_ll, "cairn_fp_abi__direct_caller");
    assert!(
        direct.ends_with(" nounwind readnone {"),
        "direct caller of direct readnone leaf should stay readnone: {direct}"
    );
    let indirect = fn_define_line(&release_ll, "cairn_fp_abi__make_twenty");
    assert!(
        !indirect.contains("readnone"),
        "indirect-ABI op must not be readnone: {indirect}"
    );
    let caller = fn_define_line(&release_ll, "cairn_fp_abi__scalar_caller");
    assert!(
        !caller.contains("readnone"),
        "direct caller of indirect-ABI helper must not inherit readnone: {caller}"
    );
    assert!(
        caller.ends_with(" nounwind {"),
        "caller should remain nounwind-only: {caller}"
    );
}
