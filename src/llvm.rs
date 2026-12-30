//! Textual LLVM IR (`.ll`) and C ABI header (`.h`) emitter.
//!
//! Emits two modes from the same checked AST:
//! - `EmitMode::Verify`: instrumented with `@cairn_rt_step`, `@cairn_rt_trace`,
//!   `@cairn_rt_extern_budget`, and `@cairn_rt_extern_fail` for Compile==Verify.
//! - `EmitMode::Release`: zero-runtime-dependency `-O2` LLVM IR suitable for
//!   linking directly into Rust, Swift, Kotlin/JNI, and C via `libcairn.a`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::check::{CSymbolTable, ResolvedProgram, ResolvedType};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitMode {
    Verify,
    Release,
}

const LLVM_MODULE_ID: &str = "cairn";

/// Deterministic C typedef / struct-tag base for a type owned by `owner_unit`.
/// Enum typedefs and product struct typedefs share the `cairn_<unit>_<Name>`
/// namespace so the generated `cairn.h` is unambiguous and stable.
pub fn cairn_type_base(unit_name: &str, type_name: &str) -> String {
    format!("cairn_{}_{}", unit_name.replace('.', "_"), type_name)
}

pub(crate) fn c_type_name_with(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    ty: &TypeRef,
) -> String {
    match ty {
        TypeRef::Bool => "bool".to_string(),
        TypeRef::I32 => "int32_t".to_string(),
        TypeRef::I64 => "int64_t".to_string(),
        TypeRef::Named(n) => match prog.struct_owner(unit, n) {
            Some(owner) => c_names.type_name(owner, n),
            // A closed enum is represented by its `int32_t` discriminant.
            None => "int32_t".to_string(),
        },
    }
}

/// C99 type spelling for a [`TypeRef`] visible from `unit`. Product structs
/// lower to their emitted `typedef struct` name; `bool`/`i32`/closed enums
/// lower to the primitive C ABI spellings.
pub fn c_type_name(prog: &ResolvedProgram, unit: &Unit, ty: &TypeRef) -> String {
    let c_names = prog.c_symbol_table();
    c_type_name_with(prog, &c_names, unit, ty)
}

fn llvm_struct_type_with(c_names: &CSymbolTable, unit_name: &str, type_name: &str) -> String {
    format!("%struct.{}", c_names.type_name(unit_name, type_name))
}

fn llvm_value_ty_with(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    ty: &TypeRef,
) -> String {
    match ty {
        TypeRef::Bool => "i1".to_string(),
        TypeRef::I32 => "i32".to_string(),
        TypeRef::I64 => "i64".to_string(),
        TypeRef::Named(n) => match prog.struct_owner(unit, n) {
            Some(owner) => llvm_struct_type_with(c_names, owner, n),
            None => "i32".to_string(),
        },
    }
}

/// LLVM IR value type for a canonically resolved type, preserving nominal
/// ownership across shadowed, transitive, and ambiguous multi-unit boundaries.
fn llvm_value_ty_resolved(c_names: &CSymbolTable, ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "i1".to_string(),
        ResolvedType::I32 | ResolvedType::Enum { .. } => "i32".to_string(),
        ResolvedType::I64 => "i64".to_string(),
        ResolvedType::Struct { unit, name } => llvm_struct_type_with(c_names, unit, name),
    }
}

/// Byte size/align of a scalar field type (`bool`/`i32`/closed enum). Product
/// fields are restricted to these by the checker, so this never sees a struct.
fn scalar_size_align(ty: &TypeRef) -> (usize, usize) {
    match ty {
        TypeRef::Bool => (1, 1),
        TypeRef::I32 | TypeRef::Named(_) => (4, 4),
        TypeRef::I64 => (8, 8),
    }
}

fn round_up(value: usize, align: usize) -> usize {
    (value + align - 1) & !(align - 1)
}

/// Computed C/LLVM byte layout of a product struct. The algorithm mirrors the
/// C99 compiler and the textual LLVM aggregate declaration exactly.
#[derive(Debug, Clone)]
pub struct StructLayout {
    pub size: usize,
    pub align: usize,
}

fn struct_layout_by_owner(
    prog: &ResolvedProgram,
    owner: &str,
    type_name: &str,
) -> Option<StructLayout> {
    let fields = prog
        .structs
        .get(&(owner.to_string(), type_name.to_string()))?;
    let mut offset = 0usize;
    let mut align = 1usize;
    for f in fields {
        let (size, a) = scalar_size_align(&f.ty);
        align = align.max(a);
        offset = round_up(offset, a);
        offset += size;
    }
    Some(StructLayout {
        size: round_up(offset, align),
        align,
    })
}

/// One integer register chunk of the SysV integer-only coercion of a struct.
#[derive(Debug, Clone)]
pub struct ChunkAbi {
    /// Byte offset of this chunk within the struct.
    pub offset: usize,
    /// Meaningful byte width (1, 2, 3, 4, 5..8).
    pub bytes: usize,
    /// LLVM scalar type, matching clang's coercion (`i8`, `i24`, `i64`, ...).
    pub ll_ty: String,
}

/// Legalized ABI descriptor for a product struct.
#[derive(Debug, Clone)]
pub struct StructAbi {
    /// Named LLVM aggregate token, e.g. `%struct.cairn_u_P`.
    pub ll_ty: String,
    pub layout: StructLayout,
    /// `true` for structs larger than 16 bytes: passed via `byval` pointer and
    /// returned via `sret` pointer (SysV memory convention).
    pub indirect: bool,
    /// Integer chunks for the direct (size <= 16) register convention.
    pub chunks: Vec<ChunkAbi>,
}

fn struct_abi_by_owner(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    owner: &str,
    type_name: &str,
) -> Option<StructAbi> {
    let layout = struct_layout_by_owner(prog, owner, type_name)?;
    let ll_ty = llvm_struct_type_with(c_names, owner, type_name);
    let indirect = layout.size > 16;
    let mut chunks = Vec::new();
    if !indirect {
        if layout.size <= 8 {
            chunks.push(ChunkAbi {
                offset: 0,
                bytes: layout.size,
                ll_ty: format!("i{}", layout.size * 8),
            });
        } else {
            // Two eight-byte chunks; the tail keeps its exact (possibly narrow) width.
            chunks.push(ChunkAbi {
                offset: 0,
                bytes: 8,
                ll_ty: "i64".to_string(),
            });
            let tail = layout.size - 8;
            chunks.push(ChunkAbi {
                offset: 8,
                bytes: tail,
                ll_ty: format!("i{}", tail * 8),
            });
        }
    }
    Some(StructAbi {
        ll_ty,
        layout,
        indirect,
        chunks,
    })
}

pub fn struct_abi(prog: &ResolvedProgram, unit: &Unit, type_name: &str) -> Option<StructAbi> {
    let c_names = prog.c_symbol_table();
    let owner = prog.struct_owner(unit, type_name)?;
    struct_abi_by_owner(prog, &c_names, owner, type_name)
}

fn struct_abi_for_ty(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    ty: &TypeRef,
) -> Option<StructAbi> {
    match ty {
        TypeRef::Named(n) => {
            let owner = prog.struct_owner(unit, n)?;
            struct_abi_by_owner(prog, c_names, owner, n)
        }
        _ => None,
    }
}

/// Return-position ABI for a Cairn type.
enum RetAbi {
    /// Direct LLVM return token (`zeroext i1`, `i32`, `i64`, `{ i64, i32 }`...).
    Direct(String),
    /// Indirect struct: `void` return plus a leading `sret` pointer parameter.
    Sret(StructAbi),
}

/// True on AArch64 targets (macOS, iOS, Android, Linux arm64) where AAPCS64
/// passes <=8B integer structs in `i64`, 9..=16B structs in `[2 x i64]`, and
/// >16B structs via an indirect pointer without x86_64 `byval`.
const IS_AAPCS64: bool = cfg!(target_arch = "aarch64");

fn direct_ret_token(abi: &StructAbi) -> String {
    if abi.chunks.len() == 1 {
        abi.chunks[0].ll_ty.clone()
    } else if IS_AAPCS64 {
        "[2 x i64]".to_string()
    } else {
        let parts: Vec<String> = abi.chunks.iter().map(|c| c.ll_ty.clone()).collect();
        format!("{{ {} }}", parts.join(", "))
    }
}

fn indirect_param_decl(abi: &StructAbi) -> String {
    if IS_AAPCS64 {
        "ptr".to_string()
    } else {
        format!("ptr byval({}) align {}", abi.ll_ty, abi.layout.align)
    }
}

fn ret_abi(prog: &ResolvedProgram, c_names: &CSymbolTable, unit: &Unit, ty: &TypeRef) -> RetAbi {
    if let Some(abi) = struct_abi_for_ty(prog, c_names, unit, ty) {
        if abi.indirect {
            return RetAbi::Sret(abi);
        }
        return RetAbi::Direct(direct_ret_token(&abi));
    }
    match ty {
        TypeRef::Bool => RetAbi::Direct("zeroext i1".to_string()),
        TypeRef::I64 => RetAbi::Direct("i64".to_string()),
        _ => RetAbi::Direct("i32".to_string()),
    }
}

/// Parameter-position ABI for one Cairn parameter, before naming.
enum ParamAbi {
    /// Scalar token including attributes (`i1 zeroext`, `i32`).
    Scalar(String),
    /// Direct struct: one or two integer chunk parameters.
    DirectStruct(StructAbi),
    /// Indirect struct: one `byval` pointer parameter.
    ByValStruct(StructAbi),
}

fn param_abi(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    ty: &TypeRef,
) -> ParamAbi {
    if let Some(abi) = struct_abi_for_ty(prog, c_names, unit, ty) {
        return if abi.indirect {
            ParamAbi::ByValStruct(abi)
        } else {
            ParamAbi::DirectStruct(abi)
        };
    }
    match ty {
        TypeRef::Bool => ParamAbi::Scalar("i1 zeroext".to_string()),
        TypeRef::I64 => ParamAbi::Scalar("i64".to_string()),
        _ => ParamAbi::Scalar("i32".to_string()),
    }
}

/// True when `op` crosses the C/LLVM ABI with an indirect (`>16B`) product
/// struct — either an `sret` return or at least one `byval` parameter.
pub fn op_has_indirect_struct_abi(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    let c_names = prog.c_symbol_table();
    matches!(ret_abi(prog, &c_names, unit, &op.ret), RetAbi::Sret(_))
        || op.params.iter().any(|p| {
            matches!(
                param_abi(prog, &c_names, unit, &p.ty),
                ParamAbi::ByValStruct(_)
            )
        })
}

/// Type-only LLVM parameter tokens for an `declare` (no SSA names), including the
/// leading `sret` token for an indirect-struct return.
fn declare_abi(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    ret: &TypeRef,
    params: &[Param],
) -> (String, Vec<String>) {
    let mut decls = Vec::new();
    let ret_token = match ret_abi(prog, c_names, unit, ret) {
        RetAbi::Direct(t) => t,
        RetAbi::Sret(abi) => {
            decls.push(format!(
                "ptr sret({}) align {}",
                abi.ll_ty, abi.layout.align
            ));
            "void".to_string()
        }
    };
    for p in params {
        match param_abi(prog, c_names, unit, &p.ty) {
            ParamAbi::Scalar(t) => decls.push(t),
            ParamAbi::DirectStruct(abi) => {
                if IS_AAPCS64 {
                    decls.push(if abi.chunks.len() == 1 {
                        "i64".to_string()
                    } else {
                        "[2 x i64]".to_string()
                    });
                } else {
                    for c in &abi.chunks {
                        decls.push(c.ll_ty.clone());
                    }
                }
            }
            ParamAbi::ByValStruct(abi) => decls.push(indirect_param_decl(&abi)),
        }
    }
    (ret_token, decls)
}

/// A named function signature plan: declaration fragments (with names), the
/// incoming SSA argument names per Cairn parameter, and an optional `sret`.
struct SigPlan {
    decls: Vec<String>,
    /// Incoming argument SSA tokens (with `%`) for each Cairn parameter.
    args: Vec<Vec<String>>,
    sret: Option<String>,
    /// Token used in the `define` return position (`void` for sret).
    ret_token: String,
}

/// Allocate a collision-free set of LLVM SSA argument names. Keeps the
/// natural `%p_<name>` / `%p_<name>_c<k>` spellings for non-colliding
/// signatures (stable tests and readable IR) and appends a deterministic
/// numeric suffix only when a user parameter name would otherwise collide
/// with another parameter's chunked-struct spelling.
fn alloc_llvm_arg_names(wanted: &[String], used: &mut BTreeSet<String>) -> Vec<String> {
    let mut suffix = 0usize;
    loop {
        let candidate: Vec<String> = wanted
            .iter()
            .map(|w| {
                if suffix == 0 {
                    w.clone()
                } else {
                    format!("{w}_{suffix}")
                }
            })
            .collect();
        if candidate.iter().all(|c| !used.contains(c)) {
            for c in &candidate {
                used.insert(c.clone());
            }
            return candidate;
        }
        suffix += 1;
    }
}

fn plan_signature(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
) -> SigPlan {
    let mut decls = Vec::new();
    let mut args = Vec::new();
    let mut sret = None;
    let mut used_names: BTreeSet<String> = BTreeSet::new();
    let ret_token = match ret_abi(prog, c_names, unit, &op.ret) {
        RetAbi::Direct(t) => t,
        RetAbi::Sret(abi) => {
            let name = "%__cairn_sret".to_string();
            used_names.insert(name.clone());
            decls.push(format!(
                "ptr sret({}) align {} {name}",
                abi.ll_ty, abi.layout.align
            ));
            sret = Some(name);
            "void".to_string()
        }
    };
    for p in &op.params {
        let base = format!("p_{}", p.name);
        match param_abi(prog, c_names, unit, &p.ty) {
            ParamAbi::Scalar(tok) => {
                let name = alloc_llvm_arg_names(&[format!("%{base}")], &mut used_names);
                let name = name[0].clone();
                decls.push(format!("{tok} {name}"));
                args.push(vec![name]);
            }
            ParamAbi::DirectStruct(abi) => {
                if IS_AAPCS64 {
                    let name =
                        alloc_llvm_arg_names(&[format!("%{base}_c0")], &mut used_names)[0].clone();
                    let ty_tok = if abi.chunks.len() == 1 {
                        "i64"
                    } else {
                        "[2 x i64]"
                    };
                    decls.push(format!("{ty_tok} {name}"));
                    args.push(vec![name]);
                } else {
                    let wanted: Vec<String> = (0..abi.chunks.len())
                        .map(|k| format!("%{base}_c{k}"))
                        .collect();
                    let names = alloc_llvm_arg_names(&wanted, &mut used_names);
                    let mut arg_names = Vec::new();
                    for (c, name) in abi.chunks.iter().zip(names) {
                        decls.push(format!("{} {name}", c.ll_ty));
                        arg_names.push(name);
                    }
                    args.push(arg_names);
                }
            }
            ParamAbi::ByValStruct(abi) => {
                let name = alloc_llvm_arg_names(&[format!("%{base}")], &mut used_names)[0].clone();
                decls.push(format!("{} {name}", indirect_param_decl(&abi)));
                args.push(vec![name]);
            }
        }
    }
    SigPlan {
        decls,
        args,
        sret,
        ret_token,
    }
}

/// True when any op in the resolved program is an `extern "exec"` binding.
pub(crate) fn has_extern_exec(prog: &ResolvedProgram) -> bool {
    prog.units.iter().any(|u| {
        u.ops
            .iter()
            .any(|op| matches!(op.body, OpBody::ExternExec { .. }))
    })
}

/// Format raw UTF-8 bytes as a NUL-terminated LLVM IR `c"..."` constant.
/// Returns `(byte_len_with_nul, escaped_body)`.
fn llvm_c_string(s: &str) -> (usize, String) {
    let mut out = String::with_capacity(s.len() + 3);
    for &b in s.as_bytes() {
        if (0x20..=0x7e).contains(&b) && b != b'"' && b != b'\\' {
            out.push(b as char);
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
    out.push_str("\\00");
    (s.len() + 1, out)
}

fn op_llvm_readnone_eligible(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    memo: &mut BTreeMap<String, bool>,
    visiting: &mut BTreeSet<String>,
) -> bool {
    let q = format!("{}.{}", unit.name, op.name);
    if let Some(&known) = memo.get(&q) {
        return known;
    }
    if !visiting.insert(q.clone()) {
        return false;
    }
    let own_ok = matches!(op.body, OpBody::Native(_))
        && op
            .traces
            .iter()
            .any(|t| matches!(t, TraceClause::Forbid { target, .. } if target == "io"))
        && !op_has_indirect_struct_abi(prog, unit, op);
    let mut ok = own_ok;
    if ok {
        let mut callees = Vec::new();
        let mut push = |c: &str| callees.push(c.to_string());
        if let OpBody::Native(stmts) = &op.body {
            crate::check::visit_stmt_callees(stmts, &mut push);
        }
        for rule in &op.rules {
            crate::check::visit_expr_callees(&rule.when, &mut push);
            crate::check::visit_expr_callees(&rule.assert, &mut push);
        }
        for raw in callees {
            if prog.resolve_callee(unit, &raw).is_none()
                && crate::check::is_i64_mul_div_builtin(&raw)
            {
                continue;
            }
            let Some(tq) = prog.resolve_callee(unit, &raw) else {
                ok = false;
                break;
            };
            let Some(target) = prog.find_op(&tq) else {
                ok = false;
                break;
            };
            if !matches!(target.body, OpBody::Native(_)) {
                ok = false;
                break;
            }
            let (owner_name, _) = &prog.op_index[&tq];
            let Some(owner_unit) = prog.units.iter().find(|u| &u.name == owner_name) else {
                ok = false;
                break;
            };
            if !op_llvm_readnone_eligible(prog, owner_unit, target, memo, visiting) {
                ok = false;
                break;
            }
        }
    }
    visiting.remove(&q);
    memo.insert(q, ok);
    ok
}

fn compute_llvm_readnone_ops(prog: &ResolvedProgram) -> BTreeSet<String> {
    let mut memo = BTreeMap::new();
    let mut set = BTreeSet::new();
    for u in &prog.units {
        for op in &u.ops {
            let mut visiting = BTreeSet::new();
            if op_llvm_readnone_eligible(prog, u, op, &mut memo, &mut visiting) {
                set.insert(format!("{}.{}", u.name, op.name));
            }
        }
    }
    set
}

pub fn emit_llvm_ir(prog: &ResolvedProgram, mode: EmitMode) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "; ModuleID = '{LLVM_MODULE_ID}'");
    let _ = writeln!(out, "source_filename = \"{LLVM_MODULE_ID}\"");
    let _ = writeln!(out, "; Generated by cairnc (mode: {mode:?})");
    if mode == EmitMode::Verify {
        let _ = writeln!(out, "declare void @cairn_rt_step(i64)");
        let _ = writeln!(out, "declare void @cairn_rt_trace(i32)");
        let _ = writeln!(out, "declare void @cairn_rt_extern_budget(i64, i64)");
        let _ = writeln!(out, "declare void @cairn_rt_extern_fail(i32, i32)");
        let has_boundary_rules = prog.units.iter().flat_map(|u| &u.ops).any(|op| {
            matches!(op.body, OpBody::ExternC { .. } | OpBody::ExternExec { .. })
                && !op.rules.is_empty()
        });
        if has_boundary_rules {
            let _ = writeln!(out, "declare void @cairn_rt_suspend_rule_effects()");
            let _ = writeln!(out, "declare void @cairn_rt_resume_rule_effects()");
        }
    } else {
        let _ = writeln!(out, "declare void @llvm.trap() noreturn nounwind");
    }
    if has_extern_exec(prog) {
        let _ = writeln!(out, "declare i32 @cairn_rt_exec(ptr, ptr)");
    }
    let (uses_div, uses_rem) = crate::check::program_uses_div_rem(prog);
    let uses_i64 = crate::check::program_uses_i64(prog);
    if uses_div {
        out.push_str(
            "\ndefine internal i32 @__cairn_sdiv(i32 %a, i32 %b) {\n\
             entry:\n\
               %z = icmp eq i32 %b, 0\n\
               br i1 %z, label %ret_zero, label %chk_min\n\
             ret_zero:\n\
               ret i32 0\n\
             chk_min:\n\
               %is_min = icmp eq i32 %a, -2147483648\n\
               %is_neg1 = icmp eq i32 %b, -1\n\
               %ov = and i1 %is_min, %is_neg1\n\
               br i1 %ov, label %ret_min, label %do_div\n\
             ret_min:\n\
               ret i32 -2147483648\n\
             do_div:\n\
               %q = sdiv i32 %a, %b\n\
               ret i32 %q\n\
             }\n",
        );
        if uses_i64 {
            out.push_str(
                "\ndefine internal i64 @__cairn_sdiv64(i64 %a, i64 %b) {\n\
                 entry:\n\
                   %z = icmp eq i64 %b, 0\n\
                   br i1 %z, label %ret_zero, label %chk_min\n\
                 ret_zero:\n\
                   ret i64 0\n\
                 chk_min:\n\
                   %is_min = icmp eq i64 %a, -9223372036854775808\n\
                   %is_neg1 = icmp eq i64 %b, -1\n\
                   %ov = and i1 %is_min, %is_neg1\n\
                   br i1 %ov, label %ret_min, label %do_div\n\
                 ret_min:\n\
                   ret i64 -9223372036854775808\n\
                 do_div:\n\
                   %q = sdiv i64 %a, %b\n\
                   ret i64 %q\n\
                 }\n",
            );
        }
    }
    if uses_rem {
        out.push_str(
            "\ndefine internal i32 @__cairn_srem(i32 %a, i32 %b) {\n\
             entry:\n\
               %z = icmp eq i32 %b, 0\n\
               br i1 %z, label %ret_zero, label %chk_min\n\
             ret_zero:\n\
               ret i32 0\n\
             chk_min:\n\
               %is_min = icmp eq i32 %a, -2147483648\n\
               %is_neg1 = icmp eq i32 %b, -1\n\
               %ov = and i1 %is_min, %is_neg1\n\
               br i1 %ov, label %ret_zero, label %do_rem\n\
             do_rem:\n\
               %r = srem i32 %a, %b\n\
               ret i32 %r\n\
             }\n",
        );
        if uses_i64 {
            out.push_str(
                "\ndefine internal i64 @__cairn_srem64(i64 %a, i64 %b) {\n\
                 entry:\n\
                   %z = icmp eq i64 %b, 0\n\
                   br i1 %z, label %ret_zero, label %chk_min\n\
                 ret_zero:\n\
                   ret i64 0\n\
                 chk_min:\n\
                   %is_min = icmp eq i64 %a, -9223372036854775808\n\
                   %is_neg1 = icmp eq i64 %b, -1\n\
                   %ov = and i1 %is_min, %is_neg1\n\
                   br i1 %ov, label %ret_zero, label %do_rem\n\
                 do_rem:\n\
                   %r = srem i64 %a, %b\n\
                   ret i64 %r\n\
                 }\n",
            );
        }
    }
    let (muldiv_floor, muldiv_ceil) = crate::check::program_i64_mul_div_usage(prog);
    for (sym, used, ceil) in [
        ("__cairn_i64_mul_div_floor", muldiv_floor, false),
        ("__cairn_i64_mul_div_ceil", muldiv_ceil, true),
    ] {
        if !used {
            continue;
        }
        let qn = if ceil { "%neg_num" } else { "%num" };
        let qname = if ceil { "%fl" } else { "%q" };
        let prep = if ceil {
            "  %neg_num = sub i128 0, %num\n"
        } else {
            ""
        };
        let post = if ceil {
            "  %q = sub i128 0, %fl\n"
        } else {
            ""
        };
        let _ = write!(
            out,
            "\ndefine internal i64 @{sym}(i64 %a, i64 %b, i64 %c) {{\n\
entry:\n\
  %is_zero = icmp eq i64 %c, 0\n\
  br i1 %is_zero, label %ret_zero, label %normalize\n\
ret_zero:\n\
  ret i64 0\n\
normalize:\n\
  %a128 = sext i64 %a to i128\n\
  %b128 = sext i64 %b to i128\n\
  %c128 = sext i64 %c to i128\n\
  %prod = mul i128 %a128, %b128\n\
  %cneg = icmp slt i128 %c128, 0\n\
  %negprod = sub i128 0, %prod\n\
  %num = select i1 %cneg, i128 %negprod, i128 %prod\n\
  %negden = sub i128 0, %c128\n\
  %den = select i1 %cneg, i128 %negden, i128 %c128\n\
{prep}  %q0 = sdiv i128 {qn}, %den\n\
  %r0 = srem i128 {qn}, %den\n\
  %nneg = icmp slt i128 {qn}, 0\n\
  %rnz = icmp ne i128 %r0, 0\n\
  %adj = and i1 %nneg, %rnz\n\
  %qm1 = sub i128 %q0, 1\n\
  {qname} = select i1 %adj, i128 %qm1, i128 %q0\n\
{post}  %is_over = icmp sgt i128 %q, 9223372036854775807\n\
  %is_under = icmp slt i128 %q, -9223372036854775808\n\
  %over = select i1 %is_over, i128 9223372036854775807, i128 %q\n\
  %clamped = select i1 %is_under, i128 -9223372036854775808, i128 %over\n\
  %out = trunc i128 %clamped to i64\n\
  ret i64 %out\n\
}}\n"
        );
    }
    let _ = writeln!(out);

    let c_names = prog.c_symbol_table();

    // 0. Named product-struct layout types, one deterministic definition per
    //    struct in declaration order. Field types are bool/i32/closed-enum, so
    //    every member is a scalar and the LLVM layout matches the C99 header.
    for u in &prog.units {
        for td in &u.types {
            let Some(fields) = td.fields() else { continue };
            let struct_ty = llvm_struct_type_with(&c_names, &u.name, &td.name);
            let field_tys: Vec<String> = fields
                .iter()
                .map(|f| llvm_value_ty_with(prog, &c_names, u, &f.ty))
                .collect();
            let _ = writeln!(out, "{struct_ty} = type {{ {} }}", field_tys.join(", "));
        }
    }
    let _ = writeln!(out);

    // 1. Declare all `extern "c"` foreign symbols first in sorted symbol order.
    let mut declared_externs: BTreeMap<String, String> = BTreeMap::new();
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                declared_externs.entry(symbol.clone()).or_insert_with(|| {
                    let (ret_token, param_decls) =
                        declare_abi(prog, &c_names, u, &op.ret, &op.params);
                    format!(
                        "declare {} @{}({})",
                        ret_token,
                        symbol,
                        param_decls.join(", ")
                    )
                });
            }
        }
    }
    for decl in declared_externs.values() {
        let _ = writeln!(out, "{decl}");
    }
    let _ = writeln!(out);

    // 2. Emit wrappers for `extern "c"` black-box ops (enforcing boundary rules & trace).
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                emit_extern_wrapper(&mut out, prog, &c_names, u, op, symbol, mode);
            }
        }
    }

    // 2b. Emit shell-free POSIX exec wrappers for `extern "exec"` ops.
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::ExternExec { command } = &op.body {
                emit_extern_exec_op(&mut out, prog, &c_names, u, op, command, mode);
            }
        }
    }

    // 3. Emit native ops.
    let readnone_ops = if mode == EmitMode::Release {
        compute_llvm_readnone_ops(prog)
    } else {
        BTreeSet::new()
    };
    for u in &prog.units {
        for op in &u.ops {
            if matches!(op.body, OpBody::Native(_)) {
                let qname = format!("{}.{}", u.name, op.name);
                emit_native_op(
                    &mut out,
                    prog,
                    &c_names,
                    u,
                    op,
                    mode,
                    readnone_ops.contains(&qname),
                );
            }
        }
    }

    out
}

fn emit_extern_wrapper(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    symbol: &str,
    mode: EmitMode,
) {
    let qname = format!("{}.{}", unit.name, op.name);
    let trace_id = prog.trace_ids[&qname];
    let wrap_name = c_names.extern_wrapper(&unit.name, &op.name);
    let sig = plan_signature(prog, c_names, unit, op);
    let is_sret = matches!(ret_abi(prog, c_names, unit, &op.ret), RetAbi::Sret(_));

    let linkage = if mode == EmitMode::Verify {
        ""
    } else {
        "internal "
    };
    let _ = writeln!(
        out,
        "define {linkage}{} @{}({}) {{",
        sig.ret_token,
        wrap_name,
        sig.decls.join(", ")
    );
    let _ = writeln!(out, "entry:");

    let mut cg = FnCodegen::new(prog, c_names, unit, mode);
    cg.sret = sig.sret.clone();
    // Materialize every ABI parameter into its named slot so rule expressions
    // can read `p.field` uniformly.
    for (i, p) in op.params.iter().enumerate() {
        cg.spill_param(p, &sig.args[i]);
    }

    if mode == EmitMode::Verify {
        let _ = writeln!(cg.body, "  call void @cairn_rt_trace(i32 {trace_id})");
        let _ = writeln!(
            cg.body,
            "  call void @cairn_rt_extern_budget(i64 {}, i64 {})",
            op.budget.mem_bytes, op.budget.steps
        );
    }

    // Pack the spilled parameters back into the foreign symbol's legalized ABI.
    let mut call_args: Vec<String> = Vec::new();
    for p in &op.params {
        let (pv, _) = cg.emit_expr(&Expr::Ident(p.name.clone()));
        cg.push_call_arg(unit, &p.ty, &pv, &mut call_args);
    }

    // Call the raw foreign symbol. Direct returns are unpacked to the named
    // aggregate; indirect returns are written through the forwarded `sret`.
    let mut out_value: Option<String> = None;
    match ret_abi(prog, c_names, unit, &op.ret) {
        RetAbi::Direct(token) => {
            let raw_ret = cg.fresh();
            let _ = writeln!(
                cg.body,
                "  {raw_ret} = call {token} @{}({})",
                symbol,
                call_args.join(", ")
            );
            let value = if struct_abi_for_ty(prog, c_names, unit, &op.ret).is_some() {
                cg.unpack_direct_result(unit, &op.ret, &raw_ret)
            } else {
                raw_ret
            };
            out_value = Some(value);
        }
        RetAbi::Sret(abi) => {
            let sret = sig.sret.clone().expect("sret name");
            let mut all_args = vec![format!(
                "ptr sret({}) align {} {sret}",
                abi.ll_ty, abi.layout.align
            )];
            all_args.extend(call_args);
            let _ = writeln!(cg.body, "  call void @{}({})", symbol, all_args.join(", "));
        }
    }

    let out_rty = prog.resolve_type(unit, &op.ret).expect("checked ret type");
    if !op.rules.is_empty() {
        let rty = llvm_value_ty_resolved(c_names, &out_rty);
        if is_sret {
            // The foreign call wrote directly into the forwarded sret slot.
            cg.locals.insert(
                "out".to_string(),
                (sig.sret.clone().expect("sret name"), out_rty.clone()),
            );
        } else {
            let out_slot = cg.fresh_slot("out");
            let out_val = out_value.clone().expect("direct out value");
            let _ = writeln!(cg.body, "  {out_slot} = alloca {rty}");
            let _ = writeln!(cg.body, "  store {rty} {out_val}, ptr {out_slot}");
            cg.locals
                .insert("out".to_string(), (out_slot, out_rty.clone()));
        }

        emit_boundary_rules(&mut cg, op, trace_id, mode);
    }

    if is_sret {
        let _ = writeln!(cg.body, "  ret void");
    } else {
        let out_val = out_value.expect("direct out value");
        cg.emit_return_value(&out_val, &out_rty);
    }
    out.push_str(&cg.body);
    let _ = writeln!(out, "}}\n");
}

fn emit_boundary_rules(cg: &mut FnCodegen<'_>, op: &OpDecl, trace_id: i32, mode: EmitMode) {
    for (ridx, rule) in op.rules.iter().enumerate() {
        let when_true_lbl = cg.fresh_lbl("ext_rule_when");
        let when_false_lbl = cg.fresh_lbl("ext_rule_false");
        let eval_done_lbl = cg.fresh_lbl("ext_rule_done");
        let fail_lbl = cg.fresh_lbl("ext_rule_fail");
        let ok_lbl = cg.fresh_lbl("ext_rule_ok");
        if mode == EmitMode::Verify {
            // Pure helpers called from rule predicates must not consume the
            // op's step budget or pollute its runtime trace.
            let _ = writeln!(cg.body, "  call void @cairn_rt_suspend_rule_effects()");
        }
        let (wv, _) = cg.emit_expr(&rule.when);
        let bad_slot = cg.fresh();
        let _ = writeln!(cg.body, "  {bad_slot} = alloca i1");
        let _ = writeln!(cg.body, "  store i1 false, ptr {bad_slot}");
        let _ = writeln!(
            cg.body,
            "  br i1 {wv}, label %{when_true_lbl}, label %{when_false_lbl}"
        );
        let _ = writeln!(cg.body, "{when_true_lbl}:");
        // Short-circuit: only evaluate `assert` when `when` is true, matching
        // the C99 fallback's `if ((when) && !(assert))`.
        let (av, _) = cg.emit_expr(&rule.assert);
        let not_a = cg.fresh();
        let _ = writeln!(cg.body, "  {not_a} = xor i1 {av}, true");
        let _ = writeln!(cg.body, "  store i1 {not_a}, ptr {bad_slot}");
        let _ = writeln!(cg.body, "  br label %{eval_done_lbl}");
        let _ = writeln!(cg.body, "{when_false_lbl}:");
        let _ = writeln!(cg.body, "  br label %{eval_done_lbl}");
        let _ = writeln!(cg.body, "{eval_done_lbl}:");
        if mode == EmitMode::Verify {
            let _ = writeln!(cg.body, "  call void @cairn_rt_resume_rule_effects()");
        }
        let bad = cg.fresh();
        let _ = writeln!(cg.body, "  {bad} = load i1, ptr {bad_slot}");
        let _ = writeln!(cg.body, "  br i1 {bad}, label %{fail_lbl}, label %{ok_lbl}");
        let _ = writeln!(cg.body, "{fail_lbl}:");
        if mode == EmitMode::Verify {
            let _ = writeln!(
                cg.body,
                "  call void @cairn_rt_extern_fail(i32 {trace_id}, i32 {ridx})"
            );
            let _ = writeln!(cg.body, "  br label %{ok_lbl}");
        } else {
            let _ = writeln!(cg.body, "  call void @llvm.trap()");
            let _ = writeln!(cg.body, "  unreachable");
        }
        let _ = writeln!(cg.body, "{ok_lbl}:");
    }
}

fn emit_extern_exec_op(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    command: &str,
    mode: EmitMode,
) {
    let qname = format!("{}.{}", unit.name, op.name);
    let c_sym = &prog.c_symbols[&qname];
    let trace_id = prog.trace_ids[&qname];
    let parts = split_exec_command(command);

    let mut argv_elems = Vec::with_capacity(parts.len() + 1);
    for (idx, part) in parts.iter().enumerate() {
        let (len, escaped) = llvm_c_string(part);
        let gname = format!("@.exec.str.{c_sym}.{idx}");
        let _ = writeln!(
            out,
            "{gname} = private unnamed_addr constant [{len} x i8] c\"{escaped}\", align 1"
        );
        argv_elems.push(format!("ptr {gname}"));
    }
    argv_elems.push("ptr null".to_string());
    let argv_name = format!("@.exec.argv.{c_sym}");
    let _ = writeln!(
        out,
        "{argv_name} = private constant [{} x ptr] [{}]",
        argv_elems.len(),
        argv_elems.join(", ")
    );

    let _ = writeln!(out, "define i32 @{c_sym}() {{");
    let _ = writeln!(out, "entry:");
    let mut cg = FnCodegen::new(prog, c_names, unit, mode);
    if mode == EmitMode::Verify {
        let _ = writeln!(cg.body, "  call void @cairn_rt_trace(i32 {trace_id})");
        let _ = writeln!(
            cg.body,
            "  call void @cairn_rt_extern_budget(i64 {}, i64 {})",
            op.budget.mem_bytes, op.budget.steps
        );
    }
    let out_val = cg.fresh();
    let _ = writeln!(
        cg.body,
        "  {out_val} = call i32 @cairn_rt_exec(ptr @.exec.str.{c_sym}.0, ptr {argv_name})"
    );
    if !op.rules.is_empty() {
        let out_slot = cg.fresh_slot("out");
        let _ = writeln!(cg.body, "  {out_slot} = alloca i32");
        let _ = writeln!(cg.body, "  store i32 {out_val}, ptr {out_slot}");
        cg.locals
            .insert("out".to_string(), (out_slot, ResolvedType::I32));
        emit_boundary_rules(&mut cg, op, trace_id, mode);
    }
    let _ = writeln!(cg.body, "  ret i32 {out_val}");
    out.push_str(&cg.body);
    let _ = writeln!(out, "}}\n");
}

fn emit_native_op(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    mode: EmitMode,
    is_readnone: bool,
) {
    let OpBody::Native(stmts) = &op.body else {
        return;
    };
    let qname = format!("{}.{}", unit.name, op.name);
    let c_sym = &prog.c_symbols[&qname];
    let trace_id = prog.trace_ids[&qname];

    let sig = plan_signature(prog, c_names, unit, op);
    let pure_attr = if mode == EmitMode::Release && is_readnone {
        " nounwind readnone"
    } else {
        " nounwind"
    };

    let _ = writeln!(
        out,
        "define {} @{}({}){pure_attr} {{",
        sig.ret_token,
        c_sym,
        sig.decls.join(", ")
    );
    let _ = writeln!(out, "entry:");

    let mut cg = FnCodegen::new(prog, c_names, unit, mode);
    cg.sret = sig.sret;
    for (i, p) in op.params.iter().enumerate() {
        cg.spill_param(p, &sig.args[i]);
    }

    if mode == EmitMode::Verify {
        let _ = writeln!(cg.body, "  call void @cairn_rt_trace(i32 {trace_id})");
    }

    cg.emit_stmts(stmts);
    if !cg.terminated {
        let _ = writeln!(cg.body, "  unreachable");
    }

    out.push_str(&cg.body);
    let _ = writeln!(out, "}}\n");
}

struct FnCodegen<'a> {
    prog: &'a ResolvedProgram,
    c_names: &'a CSymbolTable,
    unit: &'a Unit,
    mode: EmitMode,
    body: String,
    locals: BTreeMap<String, (String, ResolvedType)>,
    next_tmp: usize,
    next_lbl: usize,
    terminated: bool,
    /// Incoming `sret` pointer name when this function returns an indirect
    /// (>16 byte) struct.
    sret: Option<String>,
}

impl<'a> FnCodegen<'a> {
    fn new(
        prog: &'a ResolvedProgram,
        c_names: &'a CSymbolTable,
        unit: &'a Unit,
        mode: EmitMode,
    ) -> Self {
        Self {
            prog,
            c_names,
            unit,
            mode,
            body: String::new(),
            locals: BTreeMap::new(),
            next_tmp: 0,
            next_lbl: 0,
            terminated: false,
            sret: None,
        }
    }

    fn fresh(&mut self) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        format!("%t{id}")
    }

    fn fresh_lbl(&mut self, prefix: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl += 1;
        format!("{prefix}_{id}")
    }

    /// Allocate a `%slot_<base>` alloca name not already used by any local
    /// parameter slot (keeps `%slot_x` for the common case, disambiguates a
    /// user parameter literally named `out` against the rule `out` slot).
    fn fresh_slot(&mut self, base: &str) -> String {
        let mut cand = format!("%slot_{base}");
        let mut n = 1usize;
        while self.locals.values().any(|(s, _)| s == &cand) {
            cand = format!("%slot_{base}_{n}");
            n += 1;
        }
        cand
    }

    /// Materialize one incoming ABI parameter into its named `%slot_<name>`
    /// alloca. Scalars are stored directly; direct structs are rebuilt from
    /// their integer chunks; indirect structs are copied from the `byval` ptr.
    fn spill_param(&mut self, p: &Param, incoming: &[String]) {
        let slot = self.fresh_slot(&p.name);
        let lty = llvm_value_ty_with(self.prog, self.c_names, self.unit, &p.ty);
        let _ = writeln!(self.body, "  {slot} = alloca {lty}");
        if let Some(abi) = struct_abi_for_ty(self.prog, self.c_names, self.unit, &p.ty) {
            if abi.indirect {
                let tmp = self.fresh();
                let ptr = &incoming[0];
                let _ = writeln!(self.body, "  {tmp} = load {lty}, ptr {ptr}");
                let _ = writeln!(self.body, "  store {lty} {tmp}, ptr {slot}");
            } else if IS_AAPCS64 {
                let raw_ty = if abi.chunks.len() == 1 {
                    "i64"
                } else {
                    "[2 x i64]"
                };
                let buf = self.fresh();
                let tmp = self.fresh();
                let _ = writeln!(self.body, "  {buf} = alloca {raw_ty}");
                let _ = writeln!(self.body, "  store {raw_ty} {}, ptr {buf}", incoming[0]);
                let _ = writeln!(self.body, "  {tmp} = load {lty}, ptr {buf}");
                let _ = writeln!(self.body, "  store {lty} {tmp}, ptr {slot}");
            } else {
                for (k, ch) in abi.chunks.iter().enumerate() {
                    let arg = &incoming[k];
                    let bp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {bp} = getelementptr i8, ptr {slot}, i64 {}",
                        ch.offset
                    );
                    let _ = writeln!(self.body, "  store {} {arg}, ptr {bp}", ch.ll_ty);
                }
            }
        } else {
            let _ = writeln!(self.body, "  store {lty} {}, ptr {slot}", incoming[0]);
        }
        let param_rty = self
            .prog
            .resolve_type(self.unit, &p.ty)
            .expect("checked param type");
        self.locals.insert(p.name.clone(), (slot, param_rty));
    }

    /// Zero-initialize every integer ABI chunk on `pack` before storing the
    /// aggregate value so internal and tail padding bytes are deterministically 0
    /// without emitting libc calls or intrinsics.
    fn zero_init_pack_chunks(&mut self, pack: &str, abi: &StructAbi) {
        for ch in &abi.chunks {
            let zp = self.fresh();
            let _ = writeln!(
                self.body,
                "  {zp} = getelementptr i8, ptr {pack}, i64 {}",
                ch.offset
            );
            let _ = writeln!(self.body, "  store {} 0, ptr {zp}", ch.ll_ty);
        }
    }

    /// Emit the function `ret` for a computed value of canonically resolved type `ty`,
    /// performing struct chunk packing or `sret` storage as required.
    fn emit_return_value(&mut self, val: &str, ty: &ResolvedType) {
        if let ResolvedType::Struct { unit, name } = ty {
            let abi = struct_abi_by_owner(self.prog, self.c_names, unit, name)
                .expect("checked struct abi");
            if abi.indirect {
                let sret = self
                    .sret
                    .clone()
                    .expect("sret slot required for indirect struct return");
                let _ = writeln!(self.body, "  store {} {val}, ptr {sret}", abi.ll_ty);
                let _ = writeln!(self.body, "  ret void");
                return;
            }
            if IS_AAPCS64 && abi.chunks.len() == 2 {
                let pack = self.fresh();
                let raw = self.fresh();
                let _ = writeln!(self.body, "  {pack} = alloca [2 x i64]");
                let _ = writeln!(self.body, "  store [2 x i64] zeroinitializer, ptr {pack}");
                let _ = writeln!(self.body, "  store {} {val}, ptr {pack}", abi.ll_ty);
                let _ = writeln!(self.body, "  {raw} = load [2 x i64], ptr {pack}");
                let _ = writeln!(self.body, "  ret [2 x i64] {raw}");
                return;
            }
            let pack = self.fresh();
            let _ = writeln!(self.body, "  {pack} = alloca {}", abi.ll_ty);
            self.zero_init_pack_chunks(&pack, &abi);
            let _ = writeln!(self.body, "  store {} {val}, ptr {pack}", abi.ll_ty);
            let mut chunks: Vec<(String, String)> = Vec::new();
            for ch in &abi.chunks {
                let bp = self.fresh();
                let cv = self.fresh();
                let _ = writeln!(
                    self.body,
                    "  {bp} = getelementptr i8, ptr {pack}, i64 {}",
                    ch.offset
                );
                let _ = writeln!(self.body, "  {cv} = load {}, ptr {bp}", ch.ll_ty);
                chunks.push((ch.ll_ty.clone(), cv));
            }
            if chunks.len() == 1 {
                let (ct, cv) = &chunks[0];
                let _ = writeln!(self.body, "  ret {ct} {cv}");
            } else {
                let rt = format!(
                    "{{ {} }}",
                    chunks
                        .iter()
                        .map(|(t, _)| t.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                let mut agg = "undef".to_string();
                for (k, (ct, cv)) in chunks.iter().enumerate() {
                    let tmp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {tmp} = insertvalue {rt} {agg}, {ct} {cv}, {k}"
                    );
                    agg = tmp;
                }
                let _ = writeln!(self.body, "  ret {rt} {agg}");
            }
            return;
        }
        let rt = llvm_value_ty_resolved(self.c_names, ty);
        let _ = writeln!(self.body, "  ret {rt} {val}");
    }

    /// Pack one Cairn argument value into the call-argument fragments required
    /// by the callee's legalized ABI.
    fn push_call_arg(
        &mut self,
        callee_unit: &Unit,
        ty: &TypeRef,
        val: &str,
        args: &mut Vec<String>,
    ) {
        match param_abi(self.prog, self.c_names, callee_unit, ty) {
            ParamAbi::Scalar(tok) => args.push(format!("{tok} {val}")),
            ParamAbi::DirectStruct(abi) => {
                if IS_AAPCS64 {
                    let raw_ty = if abi.chunks.len() == 1 {
                        "i64"
                    } else {
                        "[2 x i64]"
                    };
                    let zero = if abi.chunks.len() == 1 {
                        "0"
                    } else {
                        "zeroinitializer"
                    };
                    let pack = self.fresh();
                    let cv = self.fresh();
                    let _ = writeln!(self.body, "  {pack} = alloca {raw_ty}");
                    let _ = writeln!(self.body, "  store {raw_ty} {zero}, ptr {pack}");
                    let _ = writeln!(self.body, "  store {} {val}, ptr {pack}", abi.ll_ty);
                    let _ = writeln!(self.body, "  {cv} = load {raw_ty}, ptr {pack}");
                    args.push(format!("{raw_ty} {cv}"));
                } else {
                    let pack = self.fresh();
                    let _ = writeln!(self.body, "  {pack} = alloca {}", abi.ll_ty);
                    self.zero_init_pack_chunks(&pack, &abi);
                    let _ = writeln!(self.body, "  store {} {val}, ptr {pack}", abi.ll_ty);
                    for ch in &abi.chunks {
                        let bp = self.fresh();
                        let cv = self.fresh();
                        let _ = writeln!(
                            self.body,
                            "  {bp} = getelementptr i8, ptr {pack}, i64 {}",
                            ch.offset
                        );
                        let _ = writeln!(self.body, "  {cv} = load {}, ptr {bp}", ch.ll_ty);
                        args.push(format!("{} {cv}", ch.ll_ty));
                    }
                }
            }
            ParamAbi::ByValStruct(abi) => {
                let slot = self.fresh();
                let _ = writeln!(self.body, "  {slot} = alloca {}", abi.ll_ty);
                let _ = writeln!(self.body, "  store {} {val}, ptr {slot}", abi.ll_ty);
                args.push(format!("{} {slot}", indirect_param_decl(&abi)));
            }
        }
    }

    /// Unpack a direct-struct call result (scalar or chunk tuple) into a named
    /// aggregate SSA value.
    fn unpack_direct_result(&mut self, callee_unit: &Unit, ty: &TypeRef, raw: &str) -> String {
        let abi =
            struct_abi_for_ty(self.prog, self.c_names, callee_unit, ty).expect("struct result");
        if IS_AAPCS64 && abi.chunks.len() == 2 {
            let buf = self.fresh();
            let agg = self.fresh();
            let _ = writeln!(self.body, "  {buf} = alloca [2 x i64]");
            let _ = writeln!(self.body, "  store [2 x i64] {raw}, ptr {buf}");
            let _ = writeln!(self.body, "  {agg} = load {}, ptr {buf}", abi.ll_ty);
            return agg;
        }
        let slot = self.fresh();
        let _ = writeln!(self.body, "  {slot} = alloca {}", abi.ll_ty);
        if abi.chunks.len() == 1 {
            let ch = &abi.chunks[0];
            let bp = self.fresh();
            let _ = writeln!(
                self.body,
                "  {bp} = getelementptr i8, ptr {slot}, i64 {}",
                ch.offset
            );
            let _ = writeln!(self.body, "  store {} {raw}, ptr {bp}", ch.ll_ty);
        } else {
            let rt = format!(
                "{{ {} }}",
                abi.chunks
                    .iter()
                    .map(|c| c.ll_ty.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for (k, ch) in abi.chunks.iter().enumerate() {
                let cv = self.fresh();
                let _ = writeln!(self.body, "  {cv} = extractvalue {rt} {raw}, {k}");
                let bp = self.fresh();
                let _ = writeln!(
                    self.body,
                    "  {bp} = getelementptr i8, ptr {slot}, i64 {}",
                    ch.offset
                );
                let _ = writeln!(self.body, "  store {} {cv}, ptr {bp}", ch.ll_ty);
            }
        }
        let agg = self.fresh();
        let _ = writeln!(self.body, "  {agg} = load {}, ptr {slot}", abi.ll_ty);
        agg
    }

    fn emit_stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            if self.terminated {
                break;
            }
            if self.mode == EmitMode::Verify {
                let _ = writeln!(self.body, "  call void @cairn_rt_step(i64 1)");
            }
            match stmt {
                Stmt::Let { name, ty, expr, .. } => {
                    let (val, _) = self.emit_expr(expr);
                    let rty = self
                        .prog
                        .resolve_type(self.unit, ty)
                        .expect("checked let type");
                    let lty = llvm_value_ty_resolved(self.c_names, &rty);
                    let slot = self.fresh();
                    let _ = writeln!(self.body, "  {slot} = alloca {lty}");
                    let _ = writeln!(self.body, "  store {lty} {val}, ptr {slot}");
                    self.locals.insert(name.clone(), (slot, rty));
                }
                Stmt::Assign { name, expr, .. } => {
                    // Reassignment stores into the existing alloca slot, so
                    // loop-carried state (e.g. an accumulator) needs no PHI.
                    let (val, _) = self.emit_expr(expr);
                    let (slot, local_ty) = self
                        .locals
                        .get(name)
                        .cloned()
                        .expect("checked assignment target is a known local");
                    let lty = llvm_value_ty_resolved(self.c_names, &local_ty);
                    let _ = writeln!(self.body, "  store {lty} {val}, ptr {slot}");
                }
                Stmt::Repeat { count, body, .. } => {
                    // Structured counted loop over an i64 induction slot. The
                    // counter width covers the full u32 bound without signed
                    // overflow; the memory slot keeps the lowering uniform with
                    // the rest of the local model and -O2 turns it into a clean
                    // induction variable / PHI loop.
                    let counter = self.fresh();
                    let cond_lbl = self.fresh_lbl("rep_cond");
                    let body_lbl = self.fresh_lbl("rep_body");
                    let exit_lbl = self.fresh_lbl("rep_exit");
                    let _ = writeln!(self.body, "  {counter} = alloca i64");
                    let _ = writeln!(self.body, "  store i64 0, ptr {counter}");
                    let _ = writeln!(self.body, "  br label %{cond_lbl}");

                    let _ = writeln!(self.body, "{cond_lbl}:");
                    let cur = self.fresh();
                    let done = self.fresh();
                    let _ = writeln!(self.body, "  {cur} = load i64, ptr {counter}");
                    let _ = writeln!(self.body, "  {done} = icmp sge i64 {cur}, {count}");
                    let _ = writeln!(
                        self.body,
                        "  br i1 {done}, label %{exit_lbl}, label %{body_lbl}"
                    );

                    let _ = writeln!(self.body, "{body_lbl}:");
                    self.terminated = false;
                    let saved_locals = self.locals.clone();
                    self.emit_stmts(body);
                    self.locals = saved_locals;
                    if !self.terminated {
                        let cur2 = self.fresh();
                        let next = self.fresh();
                        let _ = writeln!(self.body, "  {cur2} = load i64, ptr {counter}");
                        let _ = writeln!(self.body, "  {next} = add i64 {cur2}, 1");
                        let _ = writeln!(self.body, "  store i64 {next}, ptr {counter}");
                        let _ = writeln!(self.body, "  br label %{cond_lbl}");
                    }

                    let _ = writeln!(self.body, "{exit_lbl}:");
                    self.terminated = false;
                }
                Stmt::Return { expr, .. } => {
                    let (val, ty) = self.emit_expr(expr);
                    self.emit_return_value(&val, &ty);
                    self.terminated = true;
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let (cv, _) = self.emit_expr(cond);
                    let then_lbl = self.fresh_lbl("then");
                    let else_lbl = self.fresh_lbl("else");
                    let merge_lbl = self.fresh_lbl("merge");
                    if else_body.is_empty() {
                        let _ = writeln!(
                            self.body,
                            "  br i1 {cv}, label %{then_lbl}, label %{merge_lbl}"
                        );
                        let _ = writeln!(self.body, "{then_lbl}:");
                        self.terminated = false;
                        let saved_locals = self.locals.clone();
                        self.emit_stmts(then_body);
                        self.locals = saved_locals;
                        if !self.terminated {
                            let _ = writeln!(self.body, "  br label %{merge_lbl}");
                        }
                        let _ = writeln!(self.body, "{merge_lbl}:");
                        self.terminated = false;
                    } else {
                        let _ = writeln!(
                            self.body,
                            "  br i1 {cv}, label %{then_lbl}, label %{else_lbl}"
                        );
                        let _ = writeln!(self.body, "{then_lbl}:");
                        self.terminated = false;
                        let saved_locals = self.locals.clone();
                        self.emit_stmts(then_body);
                        self.locals = saved_locals.clone();
                        let then_term = self.terminated;
                        if !then_term {
                            let _ = writeln!(self.body, "  br label %{merge_lbl}");
                        }

                        let _ = writeln!(self.body, "{else_lbl}:");
                        self.terminated = false;
                        self.emit_stmts(else_body);
                        self.locals = saved_locals;
                        let else_term = self.terminated;
                        if !else_term {
                            let _ = writeln!(self.body, "  br label %{merge_lbl}");
                        }

                        if then_term && else_term {
                            self.terminated = true;
                        } else {
                            let _ = writeln!(self.body, "{merge_lbl}:");
                            self.terminated = false;
                        }
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let (sv, st) = self.emit_expr(scrutinee);
                    let (enum_unit, enum_name) = match st {
                        ResolvedType::Enum { unit, name } => (unit, name),
                        _ => panic!("checked match scrutinee is enum"),
                    };
                    let arm_lbls: Vec<String> = (0..arms.len())
                        .map(|i| self.fresh_lbl(&format!("match_arm_{i}")))
                        .collect();
                    let merge_lbl = self.fresh_lbl("match_merge");
                    let default_idx = arms
                        .iter()
                        .position(|a| {
                            a.patterns
                                .iter()
                                .any(|p| matches!(p, MatchPat::Wildcard { .. }))
                        })
                        .unwrap_or(arms.len() - 1);
                    let default_lbl = &arm_lbls[default_idx];

                    let mut cases = String::new();
                    for (idx, arm) in arms.iter().enumerate() {
                        if idx == default_idx {
                            continue;
                        }
                        for pat in &arm.patterns {
                            if let Ok(Some((disc, _))) = self
                                .prog
                                .resolve_match_pattern(self.unit, &enum_unit, &enum_name, pat)
                            {
                                let _ = write!(cases, "\n    i32 {disc}, label %{}", arm_lbls[idx]);
                            }
                        }
                    }
                    let _ = writeln!(
                        self.body,
                        "  switch i32 {sv}, label %{default_lbl} [{cases}\n  ]"
                    );

                    let saved_locals = self.locals.clone();
                    let mut all_term = true;
                    for (idx, arm) in arms.iter().enumerate() {
                        let _ = writeln!(self.body, "{}:", arm_lbls[idx]);
                        self.terminated = false;
                        self.locals = saved_locals.clone();
                        self.emit_stmts(&arm.body);
                        if !self.terminated {
                            all_term = false;
                            let _ = writeln!(self.body, "  br label %{merge_lbl}");
                        }
                    }
                    self.locals = saved_locals;
                    if all_term {
                        self.terminated = true;
                    } else {
                        let _ = writeln!(self.body, "{merge_lbl}:");
                        self.terminated = false;
                    }
                }
            }
        }
    }

    /// Lower structural equality on a product struct identified by its nominal
    /// `(owner, struct_name)` pair so shadowed, transitive, and ambiguous
    /// cross-unit values compare against their true aggregate definition.
    fn emit_struct_eq_resolved(
        &mut self,
        owner: &str,
        struct_name: &str,
        lhs: &str,
        rhs: &str,
    ) -> String {
        let prog = self.prog;
        let owner_unit = prog
            .units
            .iter()
            .find(|u| u.name == owner)
            .expect("checked struct owner unit");
        let fields = prog
            .structs
            .get(&(owner.to_string(), struct_name.to_string()))
            .expect("checked struct fields");
        let struct_ty = llvm_struct_type_with(self.c_names, owner, struct_name);
        let mut acc: Option<String> = None;
        for (idx, field) in fields.iter().enumerate() {
            let fty = llvm_value_ty_with(prog, self.c_names, owner_unit, &field.ty);
            let lf = self.fresh();
            let rf = self.fresh();
            let cmp = self.fresh();
            let _ = writeln!(self.body, "  {lf} = extractvalue {struct_ty} {lhs}, {idx}");
            let _ = writeln!(self.body, "  {rf} = extractvalue {struct_ty} {rhs}, {idx}");
            let _ = writeln!(self.body, "  {cmp} = icmp eq {fty} {lf}, {rf}");
            acc = Some(match acc {
                None => cmp,
                Some(prev) => {
                    let combined = self.fresh();
                    let _ = writeln!(self.body, "  {combined} = and i1 {prev}, {cmp}");
                    combined
                }
            });
        }
        acc.unwrap_or_else(|| "true".to_string())
    }

    fn emit_expr(&mut self, expr: &Expr) -> (String, ResolvedType) {
        match expr {
            Expr::Bool(b) => (
                if *b { "true" } else { "false" }.to_string(),
                ResolvedType::Bool,
            ),
            Expr::Int(n) => (n.to_string(), ResolvedType::I32),
            Expr::Int64(n) => (n.to_string(), ResolvedType::I64),
            Expr::Ident(name) => {
                if let Some((slot, ty)) = self.locals.get(name).cloned() {
                    let tmp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {tmp} = load {}, ptr {slot}",
                        llvm_value_ty_resolved(self.c_names, &ty)
                    );
                    return (tmp, ty);
                }
                let (rty, disc) = self
                    .prog
                    .resolve_variant_resolved(self.unit, name)
                    .expect("checked variant");
                (disc.to_string(), rty)
            }
            Expr::Unary { op, expr } => {
                let (v, ty) = self.emit_expr(expr);
                let tmp = self.fresh();
                match op {
                    UnOp::Not => {
                        let _ = writeln!(self.body, "  {tmp} = xor i1 {v}, true");
                        (tmp, ResolvedType::Bool)
                    }
                    UnOp::Neg => {
                        let lt = llvm_value_ty_resolved(self.c_names, &ty);
                        let _ = writeln!(self.body, "  {tmp} = sub {lt} 0, {v}");
                        (tmp, ty)
                    }
                }
            }
            Expr::Cast { target, expr } => {
                let (v, ty) = self.emit_expr(expr);
                match (target, ty) {
                    (CastTarget::I64, ResolvedType::I32) => {
                        let tmp = self.fresh();
                        let _ = writeln!(self.body, "  {tmp} = sext i32 {v} to i64");
                        (tmp, ResolvedType::I64)
                    }
                    (CastTarget::I32, ResolvedType::I64) => {
                        let tmp = self.fresh();
                        let _ = writeln!(self.body, "  {tmp} = trunc i64 {v} to i32");
                        (tmp, ResolvedType::I32)
                    }
                    (CastTarget::I64, ResolvedType::I64) => (v, ResolvedType::I64),
                    (CastTarget::I32, ResolvedType::I32) => (v, ResolvedType::I32),
                    _ => panic!("checked cast expects i32 or i64"),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    // Short-circuit `&&` / `||` via real CFG blocks: the RHS is
                    // evaluated iff the LHS does not determine the result, and
                    // both paths merge with a `phi i1`.
                    let (lv, _) = self.emit_expr(lhs);
                    let lhs_join = self.fresh_lbl("sc_lhs");
                    let rhs_lbl = self.fresh_lbl("sc_rhs");
                    let rhs_join = self.fresh_lbl("sc_rhs_end");
                    let merge_lbl = self.fresh_lbl("sc_merge");
                    let _ = writeln!(self.body, "  br label %{lhs_join}");
                    let _ = writeln!(self.body, "{lhs_join}:");
                    if matches!(op, BinOp::And) {
                        let _ = writeln!(
                            self.body,
                            "  br i1 {lv}, label %{rhs_lbl}, label %{merge_lbl}"
                        );
                    } else {
                        let _ = writeln!(
                            self.body,
                            "  br i1 {lv}, label %{merge_lbl}, label %{rhs_lbl}"
                        );
                    }
                    let _ = writeln!(self.body, "{rhs_lbl}:");
                    let (rv, _) = self.emit_expr(rhs);
                    let _ = writeln!(self.body, "  br label %{rhs_join}");
                    let _ = writeln!(self.body, "{rhs_join}:");
                    let _ = writeln!(self.body, "  br label %{merge_lbl}");
                    let _ = writeln!(self.body, "{merge_lbl}:");
                    let short = if matches!(op, BinOp::And) {
                        "false"
                    } else {
                        "true"
                    };
                    let tmp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {tmp} = phi i1 [ {short}, %{lhs_join} ], [ {rv}, %{rhs_join} ]"
                    );
                    return (tmp, ResolvedType::Bool);
                }
                let (lv, lty) = self.emit_expr(lhs);
                let (rv, _) = self.emit_expr(rhs);
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && let ResolvedType::Struct {
                        unit: owner,
                        name: struct_name,
                    } = &lty
                {
                    let eq = self.emit_struct_eq_resolved(owner, struct_name, &lv, &rv);
                    if matches!(op, BinOp::Ne) {
                        let tmp = self.fresh();
                        let _ = writeln!(self.body, "  {tmp} = xor i1 {eq}, true");
                        return (tmp, ResolvedType::Bool);
                    }
                    return (eq, ResolvedType::Bool);
                }
                let tmp = self.fresh();
                let lt = llvm_value_ty_resolved(self.c_names, &lty);
                match op {
                    BinOp::Eq => {
                        let _ = writeln!(self.body, "  {tmp} = icmp eq {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::Ne => {
                        let _ = writeln!(self.body, "  {tmp} = icmp ne {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::Lt => {
                        let _ = writeln!(self.body, "  {tmp} = icmp slt {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::Le => {
                        let _ = writeln!(self.body, "  {tmp} = icmp sle {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::Gt => {
                        let _ = writeln!(self.body, "  {tmp} = icmp sgt {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::Ge => {
                        let _ = writeln!(self.body, "  {tmp} = icmp sge {lt} {lv}, {rv}");
                        (tmp, ResolvedType::Bool)
                    }
                    BinOp::And | BinOp::Or => unreachable!("short-circuit handled above"),
                    BinOp::Add => {
                        let _ = writeln!(self.body, "  {tmp} = add {lt} {lv}, {rv}");
                        (tmp, lty)
                    }
                    BinOp::Sub => {
                        let _ = writeln!(self.body, "  {tmp} = sub {lt} {lv}, {rv}");
                        (tmp, lty)
                    }
                    BinOp::Mul => {
                        let _ = writeln!(self.body, "  {tmp} = mul {lt} {lv}, {rv}");
                        (tmp, lty)
                    }
                    BinOp::Div => {
                        let fn_name = if lty == ResolvedType::I64 {
                            "@__cairn_sdiv64"
                        } else {
                            "@__cairn_sdiv"
                        };
                        let _ = writeln!(
                            self.body,
                            "  {tmp} = call {lt} {fn_name}({lt} {lv}, {lt} {rv})"
                        );
                        (tmp, lty)
                    }
                    BinOp::Rem => {
                        let fn_name = if lty == ResolvedType::I64 {
                            "@__cairn_srem64"
                        } else {
                            "@__cairn_srem"
                        };
                        let _ = writeln!(
                            self.body,
                            "  {tmp} = call {lt} {fn_name}({lt} {lv}, {lt} {rv})"
                        );
                        (tmp, lty)
                    }
                }
            }
            Expr::Call { callee, args } => {
                if self.prog.resolve_callee(self.unit, callee).is_none()
                    && crate::check::is_i64_mul_div_builtin(callee)
                {
                    let mut rendered = Vec::with_capacity(args.len());
                    for a in args {
                        let (av, _) = self.emit_expr(a);
                        rendered.push(av);
                    }
                    let fn_name = if callee == "i64_mul_div_floor" {
                        "@__cairn_i64_mul_div_floor"
                    } else {
                        "@__cairn_i64_mul_div_ceil"
                    };
                    let tmp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {tmp} = call i64 {fn_name}(i64 {}, i64 {}, i64 {})",
                        rendered[0], rendered[1], rendered[2]
                    );
                    return (tmp, ResolvedType::I64);
                }
                let q = self
                    .prog
                    .resolve_callee(self.unit, callee)
                    .expect("checked callee");
                let target_op = self.prog.find_op(&q).expect("checked target");
                let (owner_name, _) = &self.prog.op_index[&q];
                let owner_unit = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner_name)
                    .expect("checked owner unit");
                let ret_rty = self
                    .prog
                    .resolve_type(owner_unit, &target_op.ret)
                    .expect("checked callee return type");

                // Evaluate arguments and pack structs into the legalized ABI.
                let mut eval_args: Vec<String> = Vec::with_capacity(args.len());
                for (a, p) in args.iter().zip(&target_op.params) {
                    let (av, _) = self.emit_expr(a);
                    self.push_call_arg(owner_unit, &p.ty, &av, &mut eval_args);
                }
                let sym = match &target_op.body {
                    OpBody::Native(_) | OpBody::ExternExec { .. } => {
                        self.prog.c_symbols[&q].clone()
                    }
                    OpBody::ExternC { .. } => {
                        self.c_names.extern_wrapper(owner_name, &target_op.name)
                    }
                };

                match ret_abi(self.prog, self.c_names, owner_unit, &target_op.ret) {
                    RetAbi::Direct(token) => {
                        let tmp = self.fresh();
                        let _ = writeln!(
                            self.body,
                            "  {tmp} = call {token} @{}({})",
                            sym,
                            eval_args.join(", ")
                        );
                        if struct_abi_for_ty(self.prog, self.c_names, owner_unit, &target_op.ret)
                            .is_some()
                        {
                            let agg = self.unpack_direct_result(owner_unit, &target_op.ret, &tmp);
                            (agg, ret_rty)
                        } else {
                            (tmp, ret_rty)
                        }
                    }
                    RetAbi::Sret(abi) => {
                        // Allocate the hidden return slot, pass it first, then
                        // load the named aggregate the callee wrote.
                        let ret_slot = self.fresh();
                        let _ = writeln!(self.body, "  {ret_slot} = alloca {}", abi.ll_ty);
                        let mut all_args = vec![format!(
                            "ptr sret({}) align {} {ret_slot}",
                            abi.ll_ty, abi.layout.align
                        )];
                        all_args.extend(eval_args);
                        let _ =
                            writeln!(self.body, "  call void @{}({})", sym, all_args.join(", "));
                        let agg = self.fresh();
                        let _ = writeln!(self.body, "  {agg} = load {}, ptr {ret_slot}", abi.ll_ty);
                        (agg, ret_rty)
                    }
                }
            }
            Expr::StructLit { name, fields, .. } => {
                // Checker guarantees `name` is a visible struct with every field
                // supplied exactly once; lower via an `insertvalue` chain in the
                // declared field order so the aggregate layout is deterministic.
                let owner = self
                    .prog
                    .struct_owner(self.unit, name)
                    .expect("checked struct");
                let field_decls = self
                    .prog
                    .struct_fields(self.unit, name)
                    .expect("checked struct fields");
                let struct_ty = llvm_struct_type_with(self.c_names, owner, name);
                // Evaluate field expressions in canonical declaration order,
                // matching C99 designated initializers and the Rust/Go/TS/Py
                // emitters, so side effects never depend on field source order.
                let decl_order: Vec<(usize, String)> = field_decls
                    .iter()
                    .enumerate()
                    .map(|(idx, f)| (idx, f.name.clone()))
                    .collect();
                let mut emitted: Vec<(usize, String, String)> =
                    Vec::with_capacity(decl_order.len());
                for (idx, fname) in decl_order {
                    let fexpr = fields
                        .iter()
                        .find(|(n, _)| n == &fname)
                        .map(|(_, e)| e)
                        .expect("checked struct field");
                    let (fv, fty) = self.emit_expr(fexpr);
                    emitted.push((idx, fv, llvm_value_ty_resolved(self.c_names, &fty)));
                }
                let mut agg = "undef".to_string();
                for (idx, fv, fty) in emitted {
                    let tmp = self.fresh();
                    let _ = writeln!(
                        self.body,
                        "  {tmp} = insertvalue {struct_ty} {agg}, {fty} {fv}, {idx}"
                    );
                    agg = tmp;
                }
                (
                    agg,
                    ResolvedType::Struct {
                        unit: owner.to_string(),
                        name: name.clone(),
                    },
                )
            }
            Expr::Field { base, field } => {
                // Qualified closed-enum variant `TypeName.VariantName`.
                if let Expr::Ident(tname) = base.as_ref()
                    && !self.locals.contains_key(tname)
                    && let Some((rty, disc)) = self
                        .prog
                        .resolve_variant_resolved(self.unit, &format!("{tname}.{field}"))
                {
                    return (disc.to_string(), rty);
                }
                // Struct field projection: load/derive the aggregate then extract.
                let (bv, bty) = self.emit_expr(base);
                let ResolvedType::Struct {
                    unit: owner,
                    name: struct_name,
                } = bty
                else {
                    panic!("checked field projection requires struct, got `{bty:?}`");
                };
                let field_decls = self
                    .prog
                    .structs
                    .get(&(owner.clone(), struct_name.clone()))
                    .expect("checked struct field");
                let owner_unit = self
                    .prog
                    .units
                    .iter()
                    .find(|u| u.name == owner)
                    .expect("checked struct owner unit");
                let idx = field_decls
                    .iter()
                    .position(|f| &f.name == field)
                    .expect("checked field");
                let fty = self
                    .prog
                    .resolve_type(owner_unit, &field_decls[idx].ty)
                    .expect("checked field type");
                let struct_ty = llvm_struct_type_with(self.c_names, &owner, &struct_name);
                let tmp = self.fresh();
                let _ = writeln!(self.body, "  {tmp} = extractvalue {struct_ty} {bv}, {idx}");
                (tmp, fty)
            }
        }
    }
}

const C_STD_TYPEDEFS: &[&str] = &[
    "FILE",
    "fpos_t",
    "div_t",
    "ldiv_t",
    "lldiv_t",
    "va_list",
    "int8_t",
    "int16_t",
    "int32_t",
    "int64_t",
    "uint8_t",
    "uint16_t",
    "uint32_t",
    "uint64_t",
    "intptr_t",
    "uintptr_t",
    "intmax_t",
    "uintmax_t",
    "size_t",
    "ssize_t",
    "ptrdiff_t",
    "wchar_t",
    "wint_t",
    "time_t",
    "clock_t",
    "mbstate_t",
    "sig_atomic_t",
    "max_align_t",
    "jmp_buf",
    "sigjmp_buf",
    "u_char",
    "u_short",
    "u_int",
    "u_long",
];

fn c_std_typedef(name: &str) -> bool {
    C_STD_TYPEDEFS.contains(&name) || name.ends_with("_t")
}

const C_STD_MACROS: &[&str] = &[
    "INT8_MIN",
    "INT8_MAX",
    "INT16_MIN",
    "INT16_MAX",
    "INT32_MIN",
    "INT32_MAX",
    "INT64_MIN",
    "INT64_MAX",
    "UINT8_MAX",
    "UINT16_MAX",
    "UINT32_MAX",
    "UINT64_MAX",
    "EOF",
    "EXIT_SUCCESS",
    "EXIT_FAILURE",
    "RAND_MAX",
    "stdin",
    "stdout",
    "stderr",
    "BUFSIZ",
    "FILENAME_MAX",
    "SEEK_SET",
    "SEEK_CUR",
    "SEEK_END",
    "linux",
    "unix",
    "errno",
    "NAN",
    "INFINITY",
    "HUGE_VAL",
    "BIG_ENDIAN",
    "LITTLE_ENDIAN",
    "BYTE_ORDER",
    "CAIRN_GENERATED_H",
    "SIZE_MAX",
    "PTRDIFF_MIN",
    "PTRDIFF_MAX",
    "INTPTR_MIN",
    "INTPTR_MAX",
    "UINTPTR_MAX",
    "INTMAX_MIN",
    "INTMAX_MAX",
    "UINTMAX_MAX",
    "CHAR_BIT",
    "SCHAR_MIN",
    "SCHAR_MAX",
    "UCHAR_MAX",
    "SHRT_MIN",
    "SHRT_MAX",
    "USHRT_MAX",
    "INT_MIN",
    "INT_MAX",
    "UINT_MAX",
    "LONG_MIN",
    "LONG_MAX",
    "ULONG_MAX",
    "LLONG_MIN",
    "LLONG_MAX",
    "ULLONG_MAX",
    "MB_CUR_MAX",
    "MB_LEN_MAX",
    "FOPEN_MAX",
    "TMP_MAX",
    "L_tmpnam",
];

const C_STD_FUNCTION_MACROS: &[&str] = &[
    "assert",
    "offsetof",
    "va_start",
    "va_arg",
    "va_end",
    "va_copy",
    "isnan",
    "isfinite",
    "isinf",
    "isnormal",
    "signbit",
    "fpclassify",
    "isgreater",
    "isless",
    "isunordered",
    "isgreaterequal",
    "islessequal",
    "islessgreater",
];

fn c_std_macro(name: &str) -> bool {
    C_STD_MACROS.contains(&name)
        || C_STD_FUNCTION_MACROS.contains(&name)
        || matches!(
            name,
            "CHAR_MIN"
                | "CHAR_MAX"
                | "EDOM"
                | "ERANGE"
                | "EILSEQ"
                | "sun"
                | "math_errhandling"
                | "CLOCKS_PER_SEC"
                | "TIME_UTC"
                | "WEOF"
                | "DECIMAL_DIG"
        )
        || [
            "INT_LEAST",
            "INT_FAST",
            "UINT_LEAST",
            "UINT_FAST",
            "WCHAR_",
            "WINT_",
            "SIG",
            "HUGE_VAL",
            "MATH_",
            "FP_",
            "FLT_",
            "DBL_",
            "LDBL_",
            "LC_",
            "M_",
            "FE_",
        ]
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

/// C++ keywords that must not leak into generated `extern "C"` headers when
/// a C++ consumer includes `cairn.h`.
const CPLUSPLUS_KEYWORDS: &[&str] = &[
    "class",
    "template",
    "new",
    "delete",
    "operator",
    "namespace",
    "virtual",
    "public",
    "private",
    "protected",
    "typename",
    "friend",
    "mutable",
    "explicit",
    "using",
    "try",
    "catch",
    "throw",
    "this",
    "nullptr",
    "noexcept",
    "constexpr",
    "decltype",
    "alignas",
    "alignof",
    "thread_local",
    "char16_t",
    "char32_t",
    "char8_t",
    "wchar_t",
    "and",
    "or",
    "not",
    "xor",
    "bitand",
    "bitor",
    "compl",
    "and_eq",
    "or_eq",
    "xor_eq",
    "not_eq",
    "static_cast",
    "dynamic_cast",
    "const_cast",
    "reinterpret_cast",
    "typeid",
    "export",
    "co_await",
    "co_return",
    "co_yield",
    "concept",
    "consteval",
    "constinit",
    "requires",
];

/// Escape C99/C11 keywords, compiler-reserved identifiers, and standard
/// typedef/macro names so generated `cairn.h` and C harnesses stay valid C99.
pub(crate) fn c_ident(name: &str) -> String {
    // Injective escaping: generated identifiers/temporaries live under the
    // `cairn_` / `_cairn` prefixes, so escape user identifiers that already
    // start with either prefix to `cairn_u_...` before keyword escaping. This
    // keeps `int` vs `cairn_int` and `_cairn_l0` vs generated locals distinct.
    if name.starts_with("cairn_") || name.starts_with("_cairn") {
        return format!("cairn_u_{name}");
    }
    if crate::check::C_RESERVED_KEYWORDS.contains(&name) || CPLUSPLUS_KEYWORDS.contains(&name) {
        return format!("cairn_k_{name}");
    }
    if name.starts_with("__")
        || (name.starts_with('_')
            && name
                .as_bytes()
                .get(1)
                .is_some_and(|b| b.is_ascii_uppercase()))
    {
        return format!("cairn_r_{name}");
    }
    if c_std_typedef(name) {
        return format!("cairn_t_{name}");
    }
    if c_std_macro(name) {
        return format!("cairn_m_{name}");
    }
    name.to_string()
}

/// Emits a clean C99 header usable directly by C, Rust FFI, Swift bridging, and JNI.
pub fn emit_c_header(prog: &ResolvedProgram) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "/* Generated by cairnc — verified C ABI contract */");
    let _ = writeln!(out, "#ifndef CAIRN_GENERATED_H");
    let _ = writeln!(out, "#define CAIRN_GENERATED_H");
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <stdint.h>\n");
    let _ = writeln!(out, "#ifdef __cplusplus\nextern \"C\" {{\n#endif\n");

    let c_names = prog.c_symbol_table();
    for u in &prog.units {
        for td in &u.types {
            let tbase = c_names.type_name(&u.name, &td.name);
            if let Some(fields) = td.fields() {
                // Deterministic C99 product layout. Every field is a scalar
                // (bool / int32_t / closed-enum discriminant), matching the
                // textual LLVM aggregate declaration field-for-field.
                let _ = writeln!(out, "typedef struct {tbase} {{");
                for f in fields {
                    let fty = c_type_name_with(prog, &c_names, u, &f.ty);
                    let _ = writeln!(out, "    {fty} {name};", name = c_ident(&f.name));
                }
                let _ = writeln!(out, "}} {tbase};");
                let _ = writeln!(out);
                continue;
            }
            // Closed enum: represented by its int32_t discriminant ABI.
            let _ = writeln!(out, "typedef int32_t {tbase};");
            for (idx, v) in td.variants.iter().enumerate() {
                let macro_name = c_names.enum_macro(&u.name, &td.name, v);
                let _ = writeln!(out, "#define {macro_name} ((int32_t){idx})");
            }
            let _ = writeln!(out);
        }
        for op in &u.ops {
            let q = format!("{}.{}", u.name, op.name);
            let sym = &prog.c_symbols[&q];
            let ret_c = c_type_name_with(prog, &c_names, u, &op.ret);
            let params_c: Vec<String> = op
                .params
                .iter()
                .map(|p| {
                    format!(
                        "{} {}",
                        c_type_name_with(prog, &c_names, u, &p.ty),
                        c_ident(&p.name)
                    )
                })
                .collect();
            let sig = if params_c.is_empty() {
                "void".to_string()
            } else {
                params_c.join(", ")
            };
            let comment = match &op.body {
                OpBody::Native(_) => "verified native op",
                OpBody::ExternC { .. } => "extern black-box contract",
                OpBody::ExternExec { .. } => "extern exec black-box contract",
            };
            let _ = writeln!(
                out,
                "/* {q} ({comment}; budget: mem<={}B, steps<={}) */",
                op.budget.mem_bytes, op.budget.steps
            );
            let _ = writeln!(out, "{ret_c} {sym}({sig});\n");
        }
    }

    let _ = writeln!(out, "#ifdef __cplusplus\n}}\n#endif");
    let _ = writeln!(out, "#endif /* CAIRN_GENERATED_H */");
    out
}

#[cfg(test)]
mod struct_abi_tests {
    use super::*;
    use crate::check::check_program;
    use crate::parser::parse_unit;

    const SRC: &str = r#"
unit abitest v1
type Eight = { a: i32, b: bool, c: bool }
type BoolPad = { a: bool, b: i32 }
type Twelve = { a: i32, b: i32, c: i32 }
type Sixteen = { a: i32, b: i32, c: i32, d: i32 }
type Twenty = { a: i32, b: i32, c: i32, d: i32, e: i32 }
op f(x: Eight) -> Eight
  budget mem <= 64B, steps <= 64
{
  return x;
}
"#;

    fn resolved() -> ResolvedProgram {
        check_program(vec![parse_unit(SRC).unwrap()]).unwrap()
    }

    fn first_unit(prog: &ResolvedProgram) -> &Unit {
        &prog.units[0]
    }

    #[test]
    fn layout_and_chunks_match_clang_sysv_integer_coercion() {
        let prog = resolved();
        let u = first_unit(&prog);

        // 4 + 1 + 1, padded to alignment 4 -> 8 bytes: one i64 register chunk.
        let eight = struct_abi(&prog, u, "Eight").unwrap();
        assert_eq!(eight.layout.size, 8);
        assert_eq!(eight.layout.align, 4);
        assert!(!eight.indirect);
        assert_eq!(eight.chunks.len(), 1);
        assert_eq!(eight.chunks[0].offset, 0);
        assert_eq!(eight.chunks[0].bytes, 8);
        assert_eq!(eight.chunks[0].ll_ty, "i64");

        // bool at 0, implicit 3-byte pad, i32 at 4 -> still 8 bytes / i64.
        let pad = struct_abi(&prog, u, "BoolPad").unwrap();
        assert_eq!(pad.layout.size, 8);
        assert_eq!(pad.layout.align, 4);
        assert_eq!(pad.chunks.len(), 1);
        assert_eq!(pad.chunks[0].ll_ty, "i64");

        // 12 bytes -> { i64, i32 } two chunks, tail keeps exact width.
        let twelve = struct_abi(&prog, u, "Twelve").unwrap();
        assert_eq!(twelve.layout.size, 12);
        assert!(!twelve.indirect);
        assert_eq!(twelve.chunks.len(), 2);
        assert_eq!(twelve.chunks[0].offset, 0);
        assert_eq!(twelve.chunks[0].bytes, 8);
        assert_eq!(twelve.chunks[0].ll_ty, "i64");
        assert_eq!(twelve.chunks[1].offset, 8);
        assert_eq!(twelve.chunks[1].bytes, 4);
        assert_eq!(twelve.chunks[1].ll_ty, "i32");

        // Exactly 16 bytes stays direct as two i64 chunks (tuple return).
        let sixteen = struct_abi(&prog, u, "Sixteen").unwrap();
        assert_eq!(sixteen.layout.size, 16);
        assert!(!sixteen.indirect);
        assert_eq!(sixteen.chunks.len(), 2);
        assert_eq!(sixteen.chunks[0].ll_ty, "i64");
        assert_eq!(sixteen.chunks[1].ll_ty, "i64");

        // >16 bytes -> memory convention: sret return + byval parameter.
        let twenty = struct_abi(&prog, u, "Twenty").unwrap();
        assert_eq!(twenty.layout.size, 20);
        assert!(twenty.indirect);
        assert!(twenty.chunks.is_empty());
    }

    #[test]
    fn header_and_ll_emit_ordered_named_structs() {
        let prog = resolved();
        let header = emit_c_header(&prog);
        assert!(header.contains("typedef struct cairn_abitest_Eight {"));
        assert!(header.contains("    int32_t a;"));
        assert!(header.contains("    bool b;"));
        assert!(header.contains("    bool c;"));
        assert!(header.contains("} cairn_abitest_Eight;"));

        let ll = emit_llvm_ir(&prog, EmitMode::Release);
        assert!(ll.contains("%struct.cairn_abitest_Eight = type { i32, i1, i1 }"));
        assert!(ll.contains("%struct.cairn_abitest_BoolPad = type { i1, i32 }"));
        assert!(ll.contains("%struct.cairn_abitest_Twelve = type { i32, i32, i32 }"));
        assert!(ll.contains("%struct.cairn_abitest_Twenty = type { i32, i32, i32, i32, i32 }"));
        // The 8-byte struct op is legalized to a single i64 scalar boundary.
        assert!(ll.contains("define i64 @cairn_abitest__f(i64 %p_x_c0)"));
    }
}
