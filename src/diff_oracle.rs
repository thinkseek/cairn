//! Cross-backend differential oracle (`--verify-emitted` / `CAIRN_VERIFY_EMITTED=1`).
//!
//! Compiles and executes the emitted zero-FFI Rust, Go, TypeScript, and Python
//! artifacts against either the verified native `libcairn.a` (LLVM/C) oracle or
//! the zero-`clang` in-process reference interpreter (`--fast`) over identical
//! boundary + AST-literal + deterministic PRNG fuzz vectors, asserting 100%
//! bit-exact agreement before any artifact or `cairn.proof.json` is sealed.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::ast::*;
use crate::check::{CSymbolTable, ResolvedProgram, ResolvedType};
use crate::go_emit::{GoNameAlloc, build_go_names, go_field_name, go_field_names_in_decl};
use crate::llvm::c_ident;
use crate::proof_semantics::{Fuel, Interp, SEMANTIC_FUEL_OVERALL, Semantics, Value};
use crate::py_emit::{py_ident, py_op_name, py_op_name_map, py_type_name, py_type_name_map};
use crate::rust_emit::{
    rust_ident, rust_op_name, rust_op_name_map, rust_type_name, rust_type_name_map,
    rust_variant_name,
};
use crate::ts_emit::{ts_member, ts_op_name, ts_op_name_map, ts_type_name, ts_type_name_map};

type NameMap = BTreeMap<(String, String), String>;
type EnumVariantMap<'a> = BTreeMap<(&'a str, &'a str), &'a [String]>;
type GoFieldMaps<'a> = BTreeMap<(&'a str, &'a str), BTreeMap<String, String>>;

const MAX_BOUNDARY_VECTORS_PER_OP: usize = 96;
const PRNG_VECTORS_PER_OP: usize = 128;
static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

enum ReferenceOracle<'a> {
    NativeC {
        archive_path: &'a Path,
        header_path: &'a Path,
    },
    Inproc,
}

impl ReferenceOracle<'_> {
    const fn label(&self) -> &'static str {
        match self {
            Self::NativeC { .. } => "llvm/c",
            Self::Inproc => "inproc",
        }
    }

    const fn description(&self) -> &'static str {
        match self {
            Self::NativeC { .. } => "compiled LLVM/C oracle",
            Self::Inproc => "in-process reference interpreter",
        }
    }
}

#[derive(Debug, Clone)]
enum ConcreteVal {
    I32(i32),
    I64(i64),
    Bool(bool),
    Enum {
        unit: String,
        name: String,
        idx: usize,
    },
    Struct {
        unit: String,
        name: String,
        fields: Vec<(String, ConcreteVal)>,
    },
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

struct ScratchDir(PathBuf);

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, Clone)]
pub struct DiffOracleReport {
    pub ops_checked: usize,
    pub vectors_per_backend: usize,
    pub checked_rust: bool,
    pub checked_go: bool,
    pub checked_ts: bool,
    pub checked_py: bool,
}

/// Emitted zero-FFI sources to check against the LLVM/C oracle.
pub struct EmittedSources<'a> {
    pub rust: Option<&'a str>,
    pub go: Option<(&'a str, &'a str)>,
    pub ts: Option<&'a str>,
    pub py: Option<&'a str>,
}

/// Run bit-exact differential verification comparing `libcairn.a` (LLVM/C)
/// against emitted Rust and/or Go artifacts across all pure native ops.
pub fn verify_emitted_parity(
    prog: &ResolvedProgram,
    out_dir: &Path,
    archive_path: &Path,
    header_path: &Path,
    rust_src: Option<&str>,
    go_src: Option<(&str, &str)>,
) -> Result<DiffOracleReport, String> {
    let sources = EmittedSources {
        rust: rust_src,
        go: go_src,
        ts: None,
        py: None,
    };
    verify_emitted_parity_with_sources(prog, out_dir, archive_path, header_path, &sources)
}

/// Run bit-exact differential verification for all requested emitted targets
/// against the compiled native `libcairn.a` (LLVM/C) oracle.
pub fn verify_emitted_parity_with_sources(
    prog: &ResolvedProgram,
    out_dir: &Path,
    archive_path: &Path,
    header_path: &Path,
    sources: &EmittedSources<'_>,
) -> Result<DiffOracleReport, String> {
    verify_emitted_parity_core(
        prog,
        out_dir,
        sources,
        ReferenceOracle::NativeC {
            archive_path,
            header_path,
        },
    )
}

/// Run bit-exact zero-`clang` differential verification for all requested
/// emitted targets against Cairn's in-process reference interpreter.
pub fn verify_emitted_parity_inproc(
    prog: &ResolvedProgram,
    out_dir: &Path,
    sources: &EmittedSources<'_>,
) -> Result<DiffOracleReport, String> {
    verify_emitted_parity_core(prog, out_dir, sources, ReferenceOracle::Inproc)
}

fn verify_emitted_parity_core(
    prog: &ResolvedProgram,
    out_dir: &Path,
    sources: &EmittedSources<'_>,
    oracle: ReferenceOracle<'_>,
) -> Result<DiffOracleReport, String> {
    let (rust_src, go_src, ts_src, py_src) = (sources.rust, sources.go, sources.ts, sources.py);
    if rust_src.is_none() && go_src.is_none() && ts_src.is_none() && py_src.is_none() {
        return Err("diff-oracle: `--verify-emitted` requires at least one emitted target (`--emit-rust`, `--emit-go`, `--emit-ts`, or `--emit-py`)".to_string());
    }

    let enums: EnumVariantMap<'_> = prog
        .enums
        .iter()
        .map(|((u, t), vs)| ((u.as_str(), t.as_str()), vs.as_slice()))
        .collect();
    let mut op_vectors: Vec<(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)> = Vec::new();
    let mut total_vectors = 0usize;
    for u in &prog.units {
        for op in &u.ops {
            if !matches!(op.body, OpBody::Native(_)) {
                continue;
            }
            let vecs = generate_vectors_for_op(prog, &enums, u, op);
            total_vectors += vecs.len();
            op_vectors.push((u, op, vecs));
        }
    }
    if op_vectors.is_empty() {
        return Ok(DiffOracleReport {
            ops_checked: 0,
            vectors_per_backend: 0,
            checked_rust: rust_src.is_some(),
            checked_go: go_src.is_some(),
            checked_ts: ts_src.is_some(),
            checked_py: py_src.is_some(),
        });
    }

    let scratch_id = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let scratch = ScratchDir(out_dir.join(format!(
        ".cairn_diff_oracle_{}_{scratch_id}",
        std::process::id()
    )));
    let _ = fs::remove_dir_all(&scratch.0);
    fs::create_dir_all(&scratch.0).map_err(|e| format!("diff-oracle mkdir: {e}"))?;

    let op_vecs = &op_vectors;
    let enums_ref = &enums;
    let scratch_dir = &scratch.0;
    let oracle_label = oracle.label();
    let oracle_desc = oracle.description();
    let (ref_res, rs_res, go_res, ts_res, py_res) = std::thread::scope(|s| {
        let rs_h = rust_src.map(|src| {
            s.spawn(move || run_rust_target(prog, op_vecs, enums_ref, scratch_dir, src))
        });
        let go_h = go_src.map(|(pkg, src)| {
            s.spawn(move || run_go_target(prog, op_vecs, enums_ref, scratch_dir, pkg, src))
        });
        let ts_h = ts_src
            .map(|src| s.spawn(move || run_ts_target(prog, op_vecs, enums_ref, scratch_dir, src)));
        let py_h = py_src
            .map(|src| s.spawn(move || run_py_target(prog, op_vecs, enums_ref, scratch_dir, src)));
        let ref_res = match oracle {
            ReferenceOracle::NativeC {
                archive_path,
                header_path,
            } => run_c_oracle(prog, op_vecs, scratch_dir, archive_path, header_path),
            ReferenceOracle::Inproc => run_inproc_oracle(prog, op_vecs),
        };
        (
            ref_res,
            rs_h.map(|h| h.join().expect("diff-oracle rust thread panicked")),
            go_h.map(|h| h.join().expect("diff-oracle go thread panicked")),
            ts_h.map(|h| h.join().expect("diff-oracle ts thread panicked")),
            py_h.map(|h| h.join().expect("diff-oracle py thread panicked")),
        )
    });

    let ref_lines = ref_res?;
    for (backend, res) in [
        ("rust", rs_res),
        ("go", go_res),
        ("ts", ts_res),
        ("py", py_res),
    ] {
        if let Some(lines) = res.transpose()? {
            compare_outputs(
                backend,
                oracle_label,
                oracle_desc,
                &op_vectors,
                &ref_lines,
                &lines,
            )?;
        }
    }

    Ok(DiffOracleReport {
        ops_checked: op_vectors.len(),
        vectors_per_backend: total_vectors,
        checked_rust: rust_src.is_some(),
        checked_go: go_src.is_some(),
        checked_ts: ts_src.is_some(),
        checked_py: py_src.is_some(),
    })
}

fn compare_outputs(
    backend: &str,
    oracle_label: &str,
    oracle_desc: &str,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    expected: &[String],
    actual: &[String],
) -> Result<(), String> {
    if expected.len() != actual.len() {
        return Err(format!(
            "DIFFERENTIAL ORACLE FAILED (no artifact or proof emitted):\n  backend: {backend}\n  reason: output count mismatch ({oracle_label}={}, {backend}={})",
            expected.len(),
            actual.len()
        ));
    }
    let mut flat_idx = 0usize;
    for (u, op, vecs) in op_vectors {
        for (vi, args) in vecs.iter().enumerate() {
            if expected[flat_idx] != actual[flat_idx] {
                return Err(format!(
                    "DIFFERENTIAL ORACLE FAILED (no artifact or proof emitted):\n  backend: {backend} disagreed with {oracle_desc}\n  op: {}.{}\n  vector #{vi}: {:?}\n  {oracle_label}: {}\n  {backend}: {}",
                    u.name, op.name, args, expected[flat_idx], actual[flat_idx]
                ));
            }
            flat_idx += 1;
        }
    }
    Ok(())
}

fn expr_uses_mul_div_rem(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => false,
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_uses_mul_div_rem(expr)
        }
        Expr::Binary { op, lhs, rhs } => {
            matches!(op, BinOp::Mul | BinOp::Div | BinOp::Rem)
                || expr_uses_mul_div_rem(lhs)
                || expr_uses_mul_div_rem(rhs)
        }
        Expr::Call { args, .. } => args.iter().any(expr_uses_mul_div_rem),
        Expr::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_uses_mul_div_rem(e)),
    }
}

fn stmts_use_mul_div_rem(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
            expr_uses_mul_div_rem(expr)
        }
        Stmt::Repeat { body, .. } => stmts_use_mul_div_rem(body),
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_uses_mul_div_rem(cond)
                || stmts_use_mul_div_rem(then_body)
                || stmts_use_mul_div_rem(else_body)
        }
        Stmt::Match {
            scrutinee, arms, ..
        } => {
            expr_uses_mul_div_rem(scrutinee)
                || arms.iter().any(|arm| stmts_use_mul_div_rem(&arm.body))
        }
    })
}

fn op_uses_mul_div_rem(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    let mut visited = BTreeSet::new();
    let mut stack = vec![(unit, op)];
    while let Some((u, cur)) = stack.pop() {
        let q = format!("{}.{}", u.name, cur.name);
        if !visited.insert(q) {
            continue;
        }
        let OpBody::Native(stmts) = &cur.body else {
            continue;
        };
        if stmts_use_mul_div_rem(stmts) {
            return true;
        }
        crate::check::visit_stmt_callees(stmts, &mut |callee| {
            if let Some(cq) = prog.resolve_callee(u, callee)
                && let Some((owner_name, _)) = prog.op_index.get(&cq)
                && let Some(owner) = prog.units.iter().find(|x| &x.name == owner_name)
                && let Some(cop) = prog.find_op(&cq)
            {
                stack.push((owner, cop));
            }
        });
    }
    false
}

fn generate_vectors_for_op(
    prog: &ResolvedProgram,
    enums: &EnumVariantMap<'_>,
    unit: &Unit,
    op: &OpDecl,
) -> Vec<Vec<ConcreteVal>> {
    const I32_EXTRA_ANCHORS: [i32; 4] = [-2, 2, i32::MIN / 2, i32::MAX / 2];
    let mut i32_pool: BTreeSet<i32> = [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX - 1, i32::MAX]
        .into_iter()
        .collect();
    let mut i64_pool: BTreeSet<i64> = [
        i64::MIN,
        i64::MIN + 1,
        i64::MIN / 2,
        -1_000_000_000i64,
        -2,
        -1,
        0,
        1,
        2,
        1_000_000_000i64,
        i64::MAX / 2,
        i64::MAX - 1,
        i64::MAX,
    ]
    .into_iter()
    .collect();
    let (i32_lits, i64_lits) = crate::verify::collect_op_int_literals(op);
    for value in i32_lits {
        i32_pool.insert(value);
        i32_pool.insert(value.wrapping_sub(1));
        i32_pool.insert(value.wrapping_add(1));
    }
    for value in i64_lits {
        i64_pool.insert(value);
        i64_pool.insert(value.wrapping_sub(1));
        i64_pool.insert(value.wrapping_add(1));
    }
    if op_uses_mul_div_rem(prog, unit, op) {
        i32_pool.extend(I32_EXTRA_ANCHORS);
    }
    let mut i32_prng_pool = i32_pool.clone();
    i32_prng_pool.extend(I32_EXTRA_ANCHORS);
    let i32s: Vec<i32> = i32_pool.into_iter().collect();
    let i32_prng: Vec<i32> = i32_prng_pool.into_iter().collect();
    let i64s: Vec<i64> = i64_pool.into_iter().collect();

    let param_tys: Vec<ResolvedType> = op
        .params
        .iter()
        .map(|p| prog.resolve_type(unit, &p.ty).expect("checked param type"))
        .collect();

    let mut vectors = Vec::new();
    if param_tys.is_empty() {
        vectors.push(Vec::new());
        return vectors;
    }

    // Boundary deterministic grid (stride-sampled across pools to stay bounded).
    let mut seed: u64 = 0xCA1B_D1FF_0001;
    for b in unit.name.bytes().chain(op.name.bytes()) {
        seed = seed.wrapping_mul(131).wrapping_add(u64::from(b));
    }
    let mut rng = Rng(seed);

    let per_param: Vec<Vec<ConcreteVal>> = param_tys
        .iter()
        .map(|ty| boundary_values_for_type(prog, enums, ty, &i32s, &i64s))
        .collect();

    // Deterministic mixed-radix walk over boundary combinations up to cap.
    let total_combos = per_param
        .iter()
        .fold(1usize, |acc, v| acc.saturating_mul(v.len().max(1)));
    let take_boundary = total_combos.min(MAX_BOUNDARY_VECTORS_PER_OP);
    let stride = if total_combos > take_boundary {
        (total_combos / take_boundary).max(1)
    } else {
        1
    };
    for k in 0..take_boundary {
        let mut idx = (k * stride) % total_combos;
        let mut row = Vec::with_capacity(per_param.len());
        for choices in &per_param {
            let n = choices.len().max(1);
            row.push(choices[idx % n].clone());
            idx /= n;
        }
        vectors.push(row);
    }

    // Deterministic PRNG vectors mixing literal pools and full-width bit patterns.
    for _ in 0..PRNG_VECTORS_PER_OP {
        let row = param_tys
            .iter()
            .map(|ty| random_value_for_type(prog, enums, ty, &i32_prng, &i64s, &mut rng))
            .collect();
        vectors.push(row);
    }
    vectors
}

fn boundary_values_for_type(
    prog: &ResolvedProgram,
    enums: &EnumVariantMap<'_>,
    ty: &ResolvedType,
    i32s: &[i32],
    i64s: &[i64],
) -> Vec<ConcreteVal> {
    match ty {
        ResolvedType::Bool => vec![ConcreteVal::Bool(false), ConcreteVal::Bool(true)],
        ResolvedType::I32 => i32s.iter().copied().map(ConcreteVal::I32).collect(),
        ResolvedType::I64 => i64s.iter().copied().map(ConcreteVal::I64).collect(),
        ResolvedType::Enum { unit, name } => (0..enums[&(unit.as_str(), name.as_str())].len())
            .map(|idx| ConcreteVal::Enum {
                unit: unit.clone(),
                name: name.clone(),
                idx,
            })
            .collect(),
        ResolvedType::Struct { unit, name } => {
            let fdecls = struct_fields_by_unit(prog, unit, name);
            let field_choices: Vec<Vec<ConcreteVal>> = fdecls
                .iter()
                .map(|(_, fty)| boundary_values_for_type(prog, enums, fty, i32s, i64s))
                .collect();
            let total = field_choices
                .iter()
                .fold(1usize, |acc, v| acc.saturating_mul(v.len().max(1)));
            let take = total.min(MAX_BOUNDARY_VECTORS_PER_OP);
            let stride = if total > take {
                (total / take).max(1)
            } else {
                1
            };
            let mut out = Vec::with_capacity(take);
            for k in 0..take {
                let mut idx = (k * stride) % total;
                let mut fields = Vec::with_capacity(fdecls.len());
                for ((fnm, _), choices) in fdecls.iter().zip(&field_choices) {
                    let n = choices.len().max(1);
                    fields.push((fnm.clone(), choices[idx % n].clone()));
                    idx /= n;
                }
                out.push(ConcreteVal::Struct {
                    unit: unit.clone(),
                    name: name.clone(),
                    fields,
                });
            }
            out
        }
    }
}

fn random_value_for_type(
    prog: &ResolvedProgram,
    enums: &EnumVariantMap<'_>,
    ty: &ResolvedType,
    i32s: &[i32],
    i64s: &[i64],
    rng: &mut Rng,
) -> ConcreteVal {
    match ty {
        ResolvedType::Bool => ConcreteVal::Bool((rng.next_u64() & 1) == 1),
        ResolvedType::I32 => {
            let r = rng.next_u64();
            if (r & 3) != 0 && !i32s.is_empty() {
                ConcreteVal::I32(i32s[(r as usize) % i32s.len()])
            } else {
                ConcreteVal::I32(rng.next_u64() as i32)
            }
        }
        ResolvedType::I64 => {
            let r = rng.next_u64();
            if (r & 3) != 0 && !i64s.is_empty() {
                ConcreteVal::I64(i64s[(r as usize) % i64s.len()])
            } else {
                ConcreteVal::I64(rng.next_u64() as i64)
            }
        }
        ResolvedType::Enum { unit, name } => ConcreteVal::Enum {
            unit: unit.clone(),
            name: name.clone(),
            idx: (rng.next_u64() as usize) % enums[&(unit.as_str(), name.as_str())].len().max(1),
        },
        ResolvedType::Struct { unit, name } => {
            let fdecls = struct_fields_by_unit(prog, unit, name);
            let fields = fdecls
                .iter()
                .map(|(fnm, fty)| {
                    (
                        fnm.clone(),
                        random_value_for_type(prog, enums, fty, i32s, i64s, rng),
                    )
                })
                .collect();
            ConcreteVal::Struct {
                unit: unit.clone(),
                name: name.clone(),
                fields,
            }
        }
    }
}

fn struct_fields_by_unit(
    prog: &ResolvedProgram,
    unit_name: &str,
    type_name: &str,
) -> Vec<(String, ResolvedType)> {
    let u = prog
        .units
        .iter()
        .find(|u| u.name == unit_name)
        .expect("struct unit");
    let td = u
        .types
        .iter()
        .find(|t| t.name == type_name)
        .expect("struct type");
    let TypeKind::Struct { fields } = &td.kind else {
        panic!("expected struct {unit_name}.{type_name}");
    };
    fields
        .iter()
        .map(|f| {
            (
                f.name.clone(),
                prog.resolve_type(u, &f.ty).expect("field ty"),
            )
        })
        .collect()
}

fn lookup_name(
    map: &NameMap,
    unit: &str,
    name: &str,
    fallback: fn(&str, &str) -> String,
) -> String {
    map.get(&(unit.to_string(), name.to_string()))
        .cloned()
        .unwrap_or_else(|| fallback(unit, name))
}

fn enum_variant<'a>(enums: &EnumVariantMap<'a>, unit: &str, name: &str, idx: usize) -> &'a str {
    &enums[&(unit, name)][idx]
}

fn format_exit_status(status: std::process::ExitStatus) -> String {
    format!("{status}")
}

fn struct_types(prog: &ResolvedProgram) -> impl Iterator<Item = (&str, &str)> {
    prog.units.iter().flat_map(|u| {
        u.types
            .iter()
            .filter(|t| matches!(t.kind, TypeKind::Struct { .. }))
            .map(|t| (u.name.as_str(), t.name.as_str()))
    })
}

fn call_args(op: &OpDecl, row: &str) -> String {
    (0..op.params.len())
        .map(|i| format!("{row}.p{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn c_const_literal(val: &ConcreteVal) -> String {
    match val {
        ConcreteVal::I32(v) => {
            if *v == i32::MIN {
                "(-2147483647 - 1)".to_string()
            } else {
                format!("((int32_t){v})")
            }
        }
        ConcreteVal::I64(v) => {
            if *v == i64::MIN {
                "(-9223372036854775807LL - 1LL)".to_string()
            } else {
                format!("((int64_t){v}LL)")
            }
        }
        ConcreteVal::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        ConcreteVal::Enum { idx, .. } => format!("((int32_t){idx})"),
        ConcreteVal::Struct { fields, .. } => {
            let inner: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!(".{} = {}", c_ident(k), c_const_literal(v)))
                .collect();
            format!("{{ {} }}", inner.join(", "))
        }
    }
}

fn emit_c_print(out: &mut String, expr: &str, ty: &ResolvedType, c_names: &CSymbolTable) {
    match ty {
        ResolvedType::I32 | ResolvedType::Enum { .. } => {
            let _ = writeln!(out, "    printf(\"%d\", (int)({expr}));");
        }
        ResolvedType::I64 => {
            let _ = writeln!(out, "    printf(\"%lld\", (long long)({expr}));");
        }
        ResolvedType::Bool => {
            let _ = writeln!(out, "    printf(\"%d\", ({expr}) ? 1 : 0);");
        }
        ResolvedType::Struct { unit, name } => {
            let _ = writeln!(
                out,
                "    print_struct_{}({expr});",
                c_names.type_name(unit, name)
            );
        }
    }
}

fn concrete_to_value(val: &ConcreteVal) -> Value {
    match val {
        ConcreteVal::I32(v) => Value::I32(*v),
        ConcreteVal::I64(v) => Value::I64(*v),
        ConcreteVal::Bool(b) => Value::Bool(*b),
        ConcreteVal::Enum { unit, name, idx } => Value::Enum {
            unit: unit.clone(),
            name: name.clone(),
            disc: *idx as i32,
        },
        ConcreteVal::Struct { unit, name, fields } => Value::Struct {
            unit: unit.clone(),
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), concrete_to_value(v)))
                .collect(),
        },
    }
}

fn format_inproc_value(
    struct_order: &BTreeMap<(&str, &str), Vec<&str>>,
    out: &mut String,
    val: &Value,
) -> Result<(), String> {
    match val {
        Value::I32(v) => {
            let _ = write!(out, "{v}");
        }
        Value::I64(v) => {
            let _ = write!(out, "{v}");
        }
        Value::Bool(b) => out.push(if *b { '1' } else { '0' }),
        Value::Enum { disc, .. } => {
            let _ = write!(out, "{disc}");
        }
        Value::Struct { unit, name, fields } => {
            let order = struct_order
                .get(&(unit.as_str(), name.as_str()))
                .ok_or_else(|| format!("diff-oracle: unknown struct `{unit}.{name}`"))?;
            out.push('{');
            for (i, fname) in order.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let fv = fields.get(*fname).ok_or_else(|| {
                    format!("diff-oracle: missing field `{fname}` on `{unit}.{name}`")
                })?;
                format_inproc_value(struct_order, out, fv)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn run_inproc_oracle(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
) -> Result<Vec<String>, String> {
    let struct_order: BTreeMap<(&str, &str), Vec<&str>> = prog
        .structs
        .iter()
        .map(|((u, t), fs)| {
            (
                (u.as_str(), t.as_str()),
                fs.iter().map(|f| f.name.as_str()).collect(),
            )
        })
        .collect();
    let sem = Semantics::new(prog, &[]);
    let stubs = BTreeSet::new();
    let mut fuel = Fuel::new(SEMANTIC_FUEL_OVERALL);
    let total: usize = op_vectors.iter().map(|(_, _, v)| v.len()).sum();
    let mut lines = Vec::with_capacity(total);
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        for (vi, raw_args) in vecs.iter().enumerate() {
            let args: Vec<Value> = raw_args.iter().map(concrete_to_value).collect();
            fuel.reset_case();
            let mut interp = Interp::new(&sem, &stubs, &mut fuel);
            let result = interp.exec_op(u, op, &args).map_err(|e| {
                format!(
                    "diff-oracle inproc interpreter failed on `{}.{}` vector #{vi}: {e}",
                    u.name, op.name
                )
            })?;
            let mut line = format!("{oi}:{vi}:");
            format_inproc_value(&struct_order, &mut line, &result)?;
            lines.push(line);
        }
    }
    Ok(lines)
}

fn run_c_oracle(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    scratch: &Path,
    archive_path: &Path,
    header_path: &Path,
) -> Result<Vec<String>, String> {
    let abs_header = header_path
        .canonicalize()
        .unwrap_or_else(|_| header_path.to_path_buf());
    let c_names = prog.c_symbol_table();
    let mut src = String::from("#include <stdio.h>\n#include <stdint.h>\n#include <stdbool.h>\n");
    let _ = writeln!(src, "#include \"{}\"\n", abs_header.display());
    for (unit, name) in struct_types(prog) {
        let ty = c_names.type_name(unit, name);
        let _ = writeln!(src, "static void print_struct_{ty}({ty} v) {{");
        src.push_str("    putchar('{');\n");
        for (i, (field, ty)) in struct_fields_by_unit(prog, unit, name).iter().enumerate() {
            if i > 0 {
                src.push_str("    putchar(',');\n");
            }
            emit_c_print(&mut src, &format!("v.{}", c_ident(field)), ty, &c_names);
        }
        src.push_str("    putchar('}');\n}\n");
    }
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        let sym = &prog.c_symbols[&format!("{}.{}", u.name, op.name)];
        let ret_ty = prog.resolve_type(u, &op.ret).expect("ret ty");
        let ret_c = crate::llvm::c_type_name(prog, u, &op.ret);
        let _ = writeln!(src, "static void run_op_{oi}(void) {{");
        if op.params.is_empty() {
            let _ = writeln!(src, "    {ret_c} r = {sym}();\n    printf(\"{oi}:0:\");");
        } else {
            src.push_str("    typedef struct {\n");
            for (i, p) in op.params.iter().enumerate() {
                let _ = writeln!(
                    src,
                    "        {} p{i};",
                    crate::llvm::c_type_name(prog, u, &p.ty)
                );
            }
            let _ = writeln!(
                src,
                "    }} Args_{oi};\n    static const Args_{oi} vecs[] = {{"
            );
            for args in vecs {
                let row = args
                    .iter()
                    .map(c_const_literal)
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(src, "        {{ {row} }},");
            }
            src.push_str(
                "    };\n    for (size_t vi = 0; vi < sizeof(vecs)/sizeof(vecs[0]); ++vi) {\n",
            );
            let _ = writeln!(src, "    {ret_c} r = {sym}({});", call_args(op, "vecs[vi]"));
            let _ = writeln!(src, "    printf(\"{oi}:%zu:\", vi);");
        }
        emit_c_print(&mut src, "r", &ret_ty, &c_names);
        src.push_str("    putchar('\\n');\n");
        if !op.params.is_empty() {
            src.push_str("    }\n");
        }
        src.push_str("}\n");
    }
    src.push_str("int main(void) {\n");
    for oi in 0..op_vectors.len() {
        let _ = writeln!(src, "    run_op_{oi}();");
    }
    src.push_str("    return 0;\n}\n");

    let c_path = scratch.join("oracle.c");
    let bin_path = scratch.join("oracle_c");
    fs::write(&c_path, src).map_err(|e| format!("diff-oracle write oracle.c: {e}"))?;

    let cc = find_tool("clang", &["/usr/bin/clang"])
        .or_else(|| find_tool("cc", &["/usr/bin/cc"]))
        .ok_or_else(|| "diff-oracle: no C compiler (`clang` or `cc`) found".to_string())?;
    let archive_arg = crate::verify::tool_path_arg(archive_path);
    let comp = Command::new(&cc)
        .args(["-std=c99", "-O1"])
        .arg(&c_path)
        .arg(&archive_arg)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("diff-oracle spawn C compiler: {e}"))?;
    if !comp.status.success() {
        return Err(format!(
            "diff-oracle C compile failed ({}):\n{}",
            format_exit_status(comp.status),
            String::from_utf8_lossy(&comp.stderr)
        ));
    }
    let run = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("diff-oracle run oracle_c: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "diff-oracle oracle_c exited {}:\n{}",
            format_exit_status(run.status),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(ToOwned::to_owned)
        .collect())
}

fn rust_oracle_type(type_names: &NameMap, ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "bool".into(),
        ResolvedType::I32 => "i32".into(),
        ResolvedType::I64 => "i64".into(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => {
            format!(
                "cairn_verified::{}",
                lookup_name(type_names, unit, name, rust_type_name)
            )
        }
    }
}

fn rust_literal(enums: &EnumVariantMap<'_>, type_names: &NameMap, val: &ConcreteVal) -> String {
    match val {
        ConcreteVal::I32(v) => {
            if *v == i32::MIN {
                "i32::MIN".to_string()
            } else {
                format!("{v}i32")
            }
        }
        ConcreteVal::I64(v) => {
            if *v == i64::MIN {
                "i64::MIN".to_string()
            } else {
                format!("{v}i64")
            }
        }
        ConcreteVal::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        ConcreteVal::Enum { unit, name, idx } => {
            let v = enum_variant(enums, unit, name, *idx);
            let vname = rust_variant_name(enums[&(unit.as_str(), name.as_str())], v);
            format!(
                "cairn_verified::{}::{}",
                lookup_name(type_names, unit, name, rust_type_name),
                vname
            )
        }
        ConcreteVal::Struct { unit, name, fields } => {
            let inner: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{}: {}", rust_ident(k), rust_literal(enums, type_names, v)))
                .collect();
            format!(
                "cairn_verified::{} {{ {} }}",
                lookup_name(type_names, unit, name, rust_type_name),
                inner.join(", ")
            )
        }
    }
}

fn emit_rust_print(out: &mut String, expr: &str, ty: &ResolvedType, type_names: &NameMap) {
    match ty {
        ResolvedType::I32 | ResolvedType::I64 => {
            let _ = writeln!(out, "        let _ = write!(buf, \"{{}}\", {expr});");
        }
        ResolvedType::Bool => {
            let _ = writeln!(
                out,
                "        let _ = write!(buf, \"{{}}\", if {expr} {{ 1 }} else {{ 0 }});"
            );
        }
        ResolvedType::Enum { .. } => {
            let _ = writeln!(
                out,
                "        let _ = write!(buf, \"{{}}\", ({expr}).as_i32());"
            );
        }
        ResolvedType::Struct { unit, name } => {
            let _ = writeln!(
                out,
                "    fmt_struct_{}(buf, &{expr});",
                lookup_name(type_names, unit, name, rust_type_name)
            );
        }
    }
}

fn run_rust_target(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    enums: &EnumVariantMap<'_>,
    scratch: &Path,
    rust_src: &str,
) -> Result<Vec<String>, String> {
    let type_names = rust_type_name_map(prog);
    let op_names = rust_op_name_map(prog);
    let mod_path = scratch.join("cairn_verified.rs");
    fs::write(&mod_path, rust_src)
        .map_err(|e| format!("diff-oracle write cairn_verified.rs: {e}"))?;

    let mut src = String::from(
        "#![allow(dead_code, unused_variables, non_snake_case)]\nuse std::fmt::Write;\nmod cairn_verified;\n",
    );
    for (unit, name) in struct_types(prog) {
        let ty = lookup_name(&type_names, unit, name, rust_type_name);
        let _ = writeln!(
            src,
            "fn fmt_struct_{ty}(buf: &mut String, v: &cairn_verified::{ty}) {{"
        );
        src.push_str("    buf.push('{');\n");
        for (i, (field, ty)) in struct_fields_by_unit(prog, unit, name).iter().enumerate() {
            if i > 0 {
                src.push_str("    buf.push(',');\n");
            }
            emit_rust_print(
                &mut src,
                &format!("v.{}", rust_ident(field)),
                ty,
                &type_names,
            );
        }
        src.push_str("    buf.push('}');\n}\n");
    }
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        let fn_name = lookup_name(&op_names, &u.name, &op.name, rust_op_name);
        let ret_ty = prog.resolve_type(u, &op.ret).expect("ret ty");
        let _ = writeln!(src, "#[inline(never)]\nfn run_op_{oi}(buf: &mut String) {{");
        if op.params.is_empty() {
            let _ = writeln!(
                src,
                "    let r = cairn_verified::{fn_name}();\n    buf.push_str(\"{oi}:0:\");"
            );
        } else {
            let _ = writeln!(src, "    struct Args{oi} {{");
            for (i, p) in op.params.iter().enumerate() {
                let ty = prog.resolve_type(u, &p.ty).expect("param ty");
                let _ = writeln!(src, "        p{i}: {},", rust_oracle_type(&type_names, &ty));
            }
            let _ = writeln!(src, "    }}\n    static VECS: &[Args{oi}] = &[");
            for args in vecs {
                let row = args
                    .iter()
                    .enumerate()
                    .map(|(i, v)| format!("p{i}: {}", rust_literal(enums, &type_names, v)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(src, "        Args{oi} {{ {row} }},");
            }
            src.push_str("    ];\n    for (vi, a) in VECS.iter().enumerate() {\n        let a = std::hint::black_box(a);\n");
            let _ = writeln!(
                src,
                "        let r = cairn_verified::{fn_name}({});",
                call_args(op, "a")
            );
            let _ = writeln!(src, "        let _ = write!(buf, \"{oi}:{{vi}}:\");");
        }
        emit_rust_print(&mut src, "r", &ret_ty, &type_names);
        src.push_str("        buf.push('\\n');\n");
        if !op.params.is_empty() {
            src.push_str("    }\n");
        }
        src.push_str("}\n");
    }
    src.push_str("fn main() {\n    let mut buf = String::new();\n");
    for oi in 0..op_vectors.len() {
        let _ = writeln!(src, "    run_op_{oi}(&mut buf);");
    }
    src.push_str("    print!(\"{buf}\");\n}\n");

    let rs_path = scratch.join("oracle_rs.rs");
    let bin_path = scratch.join("oracle_rs");
    fs::write(&rs_path, src).map_err(|e| format!("diff-oracle write oracle_rs.rs: {e}"))?;

    let cargo_rustc = env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo/bin/rustc"));
    let mut extras: Vec<&str> = Vec::new();
    let cargo_str = cargo_rustc.as_ref().and_then(|p| p.to_str()).unwrap_or("");
    if !cargo_str.is_empty() {
        extras.push(cargo_str);
    }
    let rustc = find_tool("rustc", &extras)
        .ok_or_else(|| "diff-oracle: `--verify-emitted` requires `rustc` on PATH".to_string())?;
    let comp = Command::new(&rustc)
        .args(["--edition=2024", "-D", "warnings", "-O"])
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("diff-oracle spawn rustc: {e}"))?;
    if !comp.status.success() {
        return Err(format!(
            "diff-oracle rustc compile failed ({}):\n{}",
            format_exit_status(comp.status),
            String::from_utf8_lossy(&comp.stderr)
        ));
    }
    let run = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("diff-oracle run oracle_rs: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "diff-oracle oracle_rs exited {}:\n{}",
            format_exit_status(run.status),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(ToOwned::to_owned)
        .collect())
}

fn go_field_lookup(fields: &GoFieldMaps<'_>, unit: &str, name: &str, field: &str) -> String {
    fields
        .get(&(unit, name))
        .and_then(|m| m.get(field))
        .cloned()
        .unwrap_or_else(|| go_field_name(field))
}

fn go_literal(
    enums: &EnumVariantMap<'_>,
    names: &GoNameAlloc,
    fields_map: &GoFieldMaps<'_>,
    val: &ConcreteVal,
) -> String {
    match val {
        ConcreteVal::I32(v) => format!("int32({v})"),
        ConcreteVal::I64(v) => format!("int64({v})"),
        ConcreteVal::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        ConcreteVal::Enum { unit, name, idx } => {
            let v = enum_variant(enums, unit, name, *idx);
            names.variant_name(unit, name, v)
        }
        ConcreteVal::Struct { unit, name, fields } => {
            let inner: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        go_field_lookup(fields_map, unit, name, k),
                        go_literal(enums, names, fields_map, v)
                    )
                })
                .collect();
            format!("{}{{{}}}", names.type_name(unit, name), inner.join(", "))
        }
    }
}

fn emit_go_print(out: &mut String, expr: &str, ty: &ResolvedType, names: &GoNameAlloc) {
    match ty {
        ResolvedType::I32 | ResolvedType::I64 => {
            let _ = writeln!(
                out,
                "\t\t_cairnOracle_fmt.Fprintf(_cairnOracle_buf, \"%d\", {expr})"
            );
        }
        ResolvedType::Bool => {
            let _ = writeln!(
                out,
                "\t\t_cairnOracle_fmt.Fprintf(_cairnOracle_buf, \"%d\", _cairnOracle_b2i({expr}))"
            );
        }
        ResolvedType::Enum { .. } => {
            let _ = writeln!(
                out,
                "\t\t_cairnOracle_fmt.Fprintf(_cairnOracle_buf, \"%d\", int32({expr}))"
            );
        }
        ResolvedType::Struct { unit, name } => {
            let _ = writeln!(
                out,
                "    _cairnOracle_printStruct_{}(_cairnOracle_buf, {expr})",
                names.type_name(unit, name)
            );
        }
    }
}

fn run_go_target(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    enums: &EnumVariantMap<'_>,
    scratch: &Path,
    pkg: &str,
    go_src: &str,
) -> Result<Vec<String>, String> {
    let names = build_go_names(prog);
    let field_maps: GoFieldMaps<'_> = prog
        .structs
        .iter()
        .map(|((u, t), fs)| ((u.as_str(), t.as_str()), go_field_names_in_decl(fs)))
        .collect();
    let go_dir = scratch.join("go_oracle");
    fs::create_dir_all(&go_dir).map_err(|e| format!("diff-oracle mkdir go_oracle: {e}"))?;
    fs::write(go_dir.join("go.mod"), "module cairndifforacle\n\ngo 1.22\n")
        .map_err(|e| format!("diff-oracle write go.mod: {e}"))?;

    let pkg_line = format!("package {pkg}\n");
    let rewritten = go_src.replacen(&pkg_line, "package main\n", 1);
    fs::write(go_dir.join("cairn_verified.go"), rewritten)
        .map_err(|e| format!("diff-oracle write cairn_verified.go: {e}"))?;

    let mut src = String::from(
        "package main\n\nimport (\n\t_cairnOracle_bytes \"bytes\"\n\t_cairnOracle_fmt \"fmt\"\n\t_cairnOracle_os \"os\"\n)\n\nfunc _cairnOracle_b2i(_cairnOracle_b bool) int { if _cairnOracle_b { return 1 }; return 0 }\n\n",
    );
    for (unit, name) in struct_types(prog) {
        let ty = names.type_name(unit, name);
        let _ = writeln!(
            src,
            "func _cairnOracle_printStruct_{ty}(_cairnOracle_buf *_cairnOracle_bytes.Buffer, _cairnOracle_v {ty}) {{"
        );
        src.push_str("\t_cairnOracle_buf.WriteByte('{')\n");
        for (i, (field, ty)) in struct_fields_by_unit(prog, unit, name).iter().enumerate() {
            if i > 0 {
                src.push_str("\t_cairnOracle_buf.WriteByte(',')\n");
            }
            emit_go_print(
                &mut src,
                &format!(
                    "_cairnOracle_v.{}",
                    go_field_lookup(&field_maps, unit, name, field)
                ),
                ty,
                &names,
            );
        }
        src.push_str("\t_cairnOracle_buf.WriteByte('}')\n}\n");
    }
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        let fn_name = names.op_name(&u.name, &op.name);
        let ret_ty = prog.resolve_type(u, &op.ret).expect("ret ty");
        let _ = writeln!(
            src,
            "func _cairnOracle_runOp_{oi}(_cairnOracle_buf *_cairnOracle_bytes.Buffer) {{"
        );
        if op.params.is_empty() {
            let _ = writeln!(
                src,
                "\t_cairnOracle_r := {fn_name}()\n\t_cairnOracle_buf.WriteString(\"{oi}:0:\")"
            );
        } else {
            src.push_str("\t_cairnOracle_vecs := []struct {\n");
            for (i, p) in op.params.iter().enumerate() {
                let ty = prog.resolve_type(u, &p.ty).expect("param ty");
                let _ = writeln!(
                    src,
                    "\t\t_cairnOracle_p{i} {}",
                    names.type_for_resolved(&ty)
                );
            }
            src.push_str("\t}{\n");
            for args in vecs {
                let row = args
                    .iter()
                    .map(|v| go_literal(enums, &names, &field_maps, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(src, "\t\t{{{row}}},");
            }
            let call = (0..op.params.len())
                .map(|i| format!("_cairnOracle_a._cairnOracle_p{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            src.push_str(
                "\t}\n\tfor _cairnOracle_vi, _cairnOracle_a := range _cairnOracle_vecs {\n",
            );
            let _ = writeln!(src, "\t\t_cairnOracle_r := {fn_name}({call})");
            let _ = writeln!(
                src,
                "\t\t_cairnOracle_fmt.Fprintf(_cairnOracle_buf, \"{oi}:%d:\", _cairnOracle_vi)"
            );
        }
        emit_go_print(&mut src, "_cairnOracle_r", &ret_ty, &names);
        src.push_str("\t\t_cairnOracle_buf.WriteByte('\\n')\n");
        if !op.params.is_empty() {
            src.push_str("\t}\n");
        }
        src.push_str("}\n");
    }
    src.push_str("func main() {\n\tvar _cairnOracle_buf _cairnOracle_bytes.Buffer\n");
    for oi in 0..op_vectors.len() {
        let _ = writeln!(src, "\t_cairnOracle_runOp_{oi}(&_cairnOracle_buf)");
    }
    src.push_str("\t_, _ = _cairnOracle_os.Stdout.Write(_cairnOracle_buf.Bytes())\n}\n");
    fs::write(go_dir.join("main.go"), src)
        .map_err(|e| format!("diff-oracle write main.go: {e}"))?;

    let go_bin = find_tool("go", &["/opt/homebrew/bin/go", "/usr/local/go/bin/go"])
        .ok_or_else(|| "diff-oracle: `--verify-emitted` requires `go` on PATH".to_string())?;
    let vet = Command::new(&go_bin)
        .current_dir(&go_dir)
        .env("CGO_ENABLED", "0")
        .env("GOTOOLCHAIN", "local")
        .args(["vet", "."])
        .output()
        .map_err(|e| format!("diff-oracle spawn go vet: {e}"))?;
    if !vet.status.success() {
        return Err(format!(
            "diff-oracle go vet failed ({}):\n{}",
            format_exit_status(vet.status),
            String::from_utf8_lossy(&vet.stderr)
        ));
    }
    let run = Command::new(&go_bin)
        .current_dir(&go_dir)
        .env("CGO_ENABLED", "0")
        .env("GOTOOLCHAIN", "local")
        .args(["run", "."])
        .output()
        .map_err(|e| format!("diff-oracle spawn go run: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "diff-oracle go run failed ({}):\n{}",
            format_exit_status(run.status),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(ToOwned::to_owned)
        .collect())
}

fn ts_literal(enums: &EnumVariantMap<'_>, type_names: &NameMap, val: &ConcreteVal) -> String {
    match val {
        ConcreteVal::I32(v) => format!("{v}"),
        ConcreteVal::I64(v) => format!("{v}n"),
        ConcreteVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        ConcreteVal::Enum { unit, name, idx } => {
            let v = enum_variant(enums, unit, name, *idx);
            ts_member(
                &format!("k.{}", lookup_name(type_names, unit, name, ts_type_name)),
                v,
            )
        }
        ConcreteVal::Struct { fields, .. } => {
            let inner: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    let key = if k == "__proto__" {
                        "[\"__proto__\"]".to_string()
                    } else {
                        k.clone()
                    };
                    format!("{key}: {}", ts_literal(enums, type_names, v))
                })
                .collect();
            format!("{{ {} }}", inner.join(", "))
        }
    }
}

fn ts_fmt_expr(expr: &str, ty: &ResolvedType, type_names: &NameMap) -> String {
    match ty {
        ResolvedType::I32 | ResolvedType::I64 | ResolvedType::Enum { .. } => {
            format!("String({expr})")
        }
        ResolvedType::Bool => format!("(({expr}) ? \"1\" : \"0\")"),
        ResolvedType::Struct { unit, name } => {
            format!(
                "fmt_{}({expr})",
                lookup_name(type_names, unit, name, ts_type_name)
            )
        }
    }
}

fn call_args_index(op: &OpDecl, row: &str) -> String {
    (0..op.params.len())
        .map(|i| format!("{row}[{i}]"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn run_ts_target(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    enums: &EnumVariantMap<'_>,
    scratch: &Path,
    ts_src: &str,
) -> Result<Vec<String>, String> {
    let type_names = ts_type_name_map(prog);
    let op_names = ts_op_name_map(prog);
    let dir = scratch.join("ts_oracle");
    fs::create_dir_all(&dir).map_err(|e| format!("diff-oracle mkdir ts_oracle: {e}"))?;
    fs::write(dir.join("cairn_verified.ts"), ts_src)
        .map_err(|e| format!("diff-oracle write cairn_verified.ts: {e}"))?;
    let mut src = String::from("import * as k from \"./cairn_verified.ts\";\n\n");
    for (unit, name) in struct_types(prog) {
        let id = lookup_name(&type_names, unit, name, ts_type_name);
        let parts: Vec<String> = struct_fields_by_unit(prog, unit, name)
            .iter()
            .map(|(field, ty)| ts_fmt_expr(&format!("v[{field:?}]"), ty, &type_names))
            .collect();
        let body = if parts.is_empty() {
            "\"{}\"".to_string()
        } else {
            format!("\"{{\" + {} + \"}}\"", parts.join(" + \",\" + "))
        };
        let _ = writeln!(
            src,
            "function fmt_{id}(v: any): string {{\n    return {body};\n}}\n"
        );
    }
    src.push_str("const out: string[] = [];\n");
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        let fn_name = lookup_name(&op_names, &u.name, &op.name, ts_op_name);
        let ret_ty = prog.resolve_type(u, &op.ret).expect("ret ty");
        let fmt = ts_fmt_expr("r", &ret_ty, &type_names);
        src.push_str("{\n");
        if op.params.is_empty() {
            let _ = writeln!(
                src,
                "let r = k.{fn_name}();\nout.push(\"{oi}:0:\" + {fmt});"
            );
        } else {
            src.push_str("const vecs = [\n");
            for args in vecs {
                let row = args
                    .iter()
                    .enumerate()
                    .map(|(i, v)| format!("p{i}: {}", ts_literal(enums, &type_names, v)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(src, "    {{ {row} }},");
            }
            src.push_str("];\n");
            let _ = writeln!(
                src,
                "for (let vi = 0; vi < vecs.length; vi++) {{\n    const a = vecs[vi];\n    const r = k.{fn_name}({});\n    out.push(\"{oi}:\" + vi + \":\" + {fmt});\n}}",
                call_args(op, "a")
            );
        }
        src.push_str("}\n");
    }
    src.push_str("process.stdout.write(out.join(\"\\n\") + \"\\n\");\n");
    let main_path = dir.join("main.ts");
    fs::write(&main_path, src).map_err(|e| format!("diff-oracle write main.ts: {e}"))?;
    let node = find_tool("node", &[]).ok_or_else(|| {
        "diff-oracle: `--verify-emitted` with `--emit-ts` requires `node` on PATH".to_string()
    })?;
    let run = Command::new(&node)
        .arg(&main_path)
        .output()
        .map_err(|e| format!("diff-oracle spawn node: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "diff-oracle node run failed ({}):\n{}",
            format_exit_status(run.status),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(ToOwned::to_owned)
        .collect())
}

fn py_literal(enums: &EnumVariantMap<'_>, type_names: &NameMap, val: &ConcreteVal) -> String {
    match val {
        ConcreteVal::I32(v) => format!("{v}"),
        ConcreteVal::I64(v) => format!("{v}"),
        ConcreteVal::Bool(b) => if *b { "True" } else { "False" }.to_string(),
        ConcreteVal::Enum { unit, name, idx } => {
            let v = enum_variant(enums, unit, name, *idx);
            format!(
                "k.{}.{}",
                lookup_name(type_names, unit, name, py_type_name),
                py_ident(v)
            )
        }
        ConcreteVal::Struct { unit, name, fields } => {
            let args: Vec<String> = fields
                .iter()
                .map(|(_, v)| py_literal(enums, type_names, v))
                .collect();
            format!(
                "k.{}({})",
                lookup_name(type_names, unit, name, py_type_name),
                args.join(", ")
            )
        }
    }
}

fn py_fmt_expr(expr: &str, ty: &ResolvedType, type_names: &NameMap) -> String {
    match ty {
        ResolvedType::I32 | ResolvedType::I64 => format!("str({expr})"),
        ResolvedType::Bool => format!("(\"1\" if {expr} else \"0\")"),
        ResolvedType::Enum { .. } => format!("str(int({expr}))"),
        ResolvedType::Struct { unit, name } => {
            format!(
                "fmt_{}({expr})",
                lookup_name(type_names, unit, name, py_type_name)
            )
        }
    }
}

fn run_py_target(
    prog: &ResolvedProgram,
    op_vectors: &[(&Unit, &OpDecl, Vec<Vec<ConcreteVal>>)],
    enums: &EnumVariantMap<'_>,
    scratch: &Path,
    py_src: &str,
) -> Result<Vec<String>, String> {
    let type_names = py_type_name_map(prog);
    let op_names = py_op_name_map(prog);
    let dir = scratch.join("py_oracle");
    fs::create_dir_all(&dir).map_err(|e| format!("diff-oracle mkdir py_oracle: {e}"))?;
    fs::write(dir.join("cairn_verified.py"), py_src)
        .map_err(|e| format!("diff-oracle write cairn_verified.py: {e}"))?;
    let mut src = String::from(
        "import os\nimport sys\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nimport cairn_verified as k\n\n",
    );
    for (unit, name) in struct_types(prog) {
        let id = lookup_name(&type_names, unit, name, py_type_name);
        let parts: Vec<String> = struct_fields_by_unit(prog, unit, name)
            .iter()
            .map(|(field, ty)| {
                py_fmt_expr(
                    &format!("getattr(v, {:?})", py_ident(field)),
                    ty,
                    &type_names,
                )
            })
            .collect();
        let body = if parts.is_empty() {
            "return \"{}\"".to_string()
        } else {
            format!(
                "return \"{{\" + \",\".join([{}]) + \"}}\"",
                parts.join(", ")
            )
        };
        let _ = writeln!(src, "def fmt_{id}(v):\n    {body}\n");
    }
    src.push_str("out = []\n");
    for (oi, (u, op, vecs)) in op_vectors.iter().enumerate() {
        let fn_name = lookup_name(&op_names, &u.name, &op.name, py_op_name);
        let ret_ty = prog.resolve_type(u, &op.ret).expect("ret ty");
        let fmt = py_fmt_expr("r", &ret_ty, &type_names);
        if op.params.is_empty() {
            let _ = writeln!(src, "r = k.{fn_name}()\nout.append(\"{oi}:0:\" + {fmt})");
        } else {
            src.push_str("vecs = [\n");
            for args in vecs {
                let row = args
                    .iter()
                    .map(|v| py_literal(enums, &type_names, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(src, "    ({row},),");
            }
            src.push_str("]\n");
            let _ = writeln!(
                src,
                "for vi, a in enumerate(vecs):\n    r = k.{fn_name}({})\n    out.append(\"{oi}:\" + str(vi) + \":\" + {fmt})",
                call_args_index(op, "a")
            );
        }
    }
    src.push_str("sys.stdout.write(\"\\n\".join(out) + \"\\n\")\n");
    let main_path = dir.join("main.py");
    fs::write(&main_path, src).map_err(|e| format!("diff-oracle write main.py: {e}"))?;
    let py = find_tool(
        "python3",
        &[
            "/usr/bin/python3",
            "/usr/local/bin/python3",
            "/opt/homebrew/bin/python3",
        ],
    )
    .ok_or_else(|| {
        "diff-oracle: `--verify-emitted` with `--emit-py` requires `python3` on PATH".to_string()
    })?;
    let run = Command::new(&py)
        .arg("-I")
        .arg(&main_path)
        .output()
        .map_err(|e| format!("diff-oracle spawn python3: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "diff-oracle python3 run failed ({}):\n{}",
            format_exit_status(run.status),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(ToOwned::to_owned)
        .collect())
}

fn find_tool(name: &str, fallbacks: &[&str]) -> Option<PathBuf> {
    if let Some(path) = env::var_os("PATH") {
        for dir in env::split_paths(&path) {
            let p = dir.join(name);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    for fb in fallbacks {
        let p = PathBuf::from(fb);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}
