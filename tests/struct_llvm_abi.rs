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

fn find_op<'a>(prog: &'a ResolvedProgram, unit_name: &str, op_name: &str) -> (&'a cairn::ast::Unit, &'a cairn::ast::OpDecl) {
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
    let alloca_needle = format!(" = alloca {struct_ty}");
    let alloca_line_idx = body
        .lines()
        .position(|l| l.trim_end().ends_with(&alloca_needle))
        .unwrap_or_else(|| panic!("missing `{alloca_needle}` in:\n{body}"));
    let lines: Vec<&str> = body.lines().collect();
    let pack = lines[alloca_line_idx]
        .trim()
        .split(" = alloca ")
        .next()
        .unwrap()
        .to_string();

    let agg_store_needle = format!("store {struct_ty} ");
    let agg_store_suffix = format!(", ptr {pack}");
    let agg_store_idx = lines
        .iter()
        .enumerate()
        .skip(alloca_line_idx + 1)
        .find(|(_, l)| l.contains(&agg_store_needle) && l.trim_end().ends_with(&agg_store_suffix))
        .map(|(i, _)| i)
        .unwrap_or_else(|| panic!("missing aggregate store into {pack} in:\n{body}"));

    let pre_store = &lines[alloca_line_idx + 1..agg_store_idx];
    let post_store = &lines[agg_store_idx + 1..];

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
