//! Deterministic zero-unsafe Rust codegen emitter (`--emit-rust`).
//!
//! Lowers a checked pure/native [`ResolvedProgram`] directly into a standalone
//! `#![forbid(unsafe_code)]` Rust module (`cairn_verified.rs`) matching LLVM IR
//! and C99 fallback wrapping `i32` semantics.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};

const PREC_TOP: u8 = 0;
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_CMP: u8 = 3;
const PREC_UNARY: u8 = 4;
const PREC_ATOM: u8 = 5;

/// Convert snake_case / dotted / mixed identifier into PascalCase (ASCII).
pub(crate) fn to_pascal_case(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for seg in raw.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut chars = seg.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        out.insert_str(0, "Cairn");
    }
    out
}

/// Fail closed if any unit contains an `extern "c"` or `extern "exec"` op.
pub(crate) fn ensure_native_only(prog: &ResolvedProgram, target_label: &str) -> Result<(), String> {
    for u in &prog.units {
        for op in &u.ops {
            match &op.body {
                OpBody::Native(_) => {}
                OpBody::ExternC { symbol } => {
                    return Err(format!(
                        "cannot emit zero-FFI {target_label} for `extern \"c\"` op `{}.{}` (symbol `{symbol}`): foreign C bindings require FFI",
                        u.name, op.name
                    ));
                }
                OpBody::ExternExec { command } => {
                    return Err(format!(
                        "cannot emit zero-FFI {target_label} for `extern \"exec\"` op `{}.{}` (command `{command}`): process exec bindings are not supported in zero-FFI {target_label} emission",
                        u.name, op.name
                    ));
                }
            }
        }
    }
    Ok(())
}

/// CamelCase prefix for a unit name (e.g. `pa.policy_struct` -> `PaPolicyStruct`).
pub fn rust_unit_prefix(unit_name: &str) -> String {
    to_pascal_case(unit_name)
}

fn rust_type_component(type_name: &str) -> String {
    let pascal = to_pascal_case(type_name);
    if pascal.is_empty() {
        "CairnType".to_string()
    } else {
        pascal
    }
}

/// Deterministic Rust enum/struct name for a nominal Cairn type.
pub fn rust_type_name(unit_name: &str, type_name: &str) -> String {
    format!(
        "{}{}",
        rust_unit_prefix(unit_name),
        rust_type_component(type_name)
    )
}

const RUST_RESERVED_TYPES: &str = "as async await break const continue crate dyn else enum extern false fn for gen if impl in let loop match mod move mut pub ref return self Self static struct super trait true type unsafe use where while abstract become box do final macro override priv try typeof unsized virtual yield bool char f32 f64 i8 i16 i32 i64 i128 isize str u8 u16 u32 u64 u128 usize Option Some None Result Ok Err Box String Vec Copy Clone Debug PartialEq Eq Default Iterator Into From AsRef Drop Send Sync Sized Fn FnMut FnOnce std core alloc println vec format write writeln panic assert matches todo unreachable dbg HashMap HashSet Rc Arc Cell RefCell Mutex Cow Path PathBuf OsString OsStr";
const RUST_KEYWORDS: &str = "as async await break const continue crate dyn else enum extern false fn for gen if impl in let loop match mod move mut pub ref return self Self static struct super trait true type unsafe use where while abstract become box do final macro override priv try typeof unsized virtual yield";
const RUST_HELPERS: &[&str] = &[
    "cairn_i32_div",
    "cairn_i32_rem",
    "cairn_i64_div",
    "cairn_i64_rem",
    "cairn_i64_mul_div_floor",
    "cairn_i64_mul_div_ceil",
];

/// Returns `(uses_floor, uses_ceil)` for unshadowed `i64_mul_div_floor` /
/// `i64_mul_div_ceil` intrinsic calls across native op bodies.
pub(crate) fn program_mul_div_intrinsics(prog: &ResolvedProgram) -> (bool, bool) {
    let mut flags = (false, false);
    for u in &prog.units {
        for op in &u.ops {
            let OpBody::Native(stmts) = &op.body else {
                continue;
            };
            crate::check::visit_stmt_callees(stmts, &mut |callee| {
                if prog.resolve_callee(u, callee).is_some() {
                    return;
                }
                match callee {
                    "i64_mul_div_floor" => flags.0 = true,
                    "i64_mul_div_ceil" => flags.1 = true,
                    _ => {}
                }
            });
        }
    }
    flags
}

fn rust_reserved(name: &str) -> bool {
    RUST_RESERVED_TYPES
        .split_ascii_whitespace()
        .any(|word| word == name)
}

fn rust_is_snake_case(name: &str) -> bool {
    let body = name.trim_start_matches('_');
    if body.is_empty() {
        return false;
    }
    let mut prev_underscore = false;
    for b in body.bytes() {
        match b {
            b'a'..=b'z' | b'0'..=b'9' => prev_underscore = false,
            b'_' if !prev_underscore => prev_underscore = true,
            _ => return false,
        }
    }
    true
}

fn rust_escape_ident(name: &str) -> String {
    let mut out = String::with_capacity(8 + name.len() * 2);
    out.push_str("cairn_v_");
    for b in name.bytes() {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub(crate) fn program_type_keys(prog: &ResolvedProgram) -> Vec<(String, String)> {
    prog.units
        .iter()
        .flat_map(|u| u.types.iter().map(|td| (u.name.clone(), td.name.clone())))
        .collect()
}

pub(crate) fn program_native_op_keys(prog: &ResolvedProgram) -> Vec<(String, String)> {
    prog.units
        .iter()
        .flat_map(|u| {
            u.ops
                .iter()
                .filter(|op| matches!(op.body, OpBody::Native(_)))
                .map(|op| (u.name.clone(), op.name.clone()))
        })
        .collect()
}

fn alloc_program_names(
    mut items: Vec<(String, String)>,
    mut used: BTreeSet<String>,
    base_fn: impl Fn(&str, &str) -> String,
    disambig: impl Fn(&str, usize) -> String,
) -> BTreeMap<(String, String), String> {
    items.sort_unstable();
    let mut assigned = BTreeMap::new();
    for (uname, item_name) in items {
        let base = base_fn(&uname, &item_name);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = disambig(&base, n);
            n += 1;
        }
        assigned.insert((uname, item_name), cand);
    }
    assigned
}

pub(crate) fn alloc_type_name_map(
    prog: &ResolvedProgram,
    reserved_words: &str,
    extra_reserved: &[&str],
    base_fn: impl Fn(&str, &str) -> String,
    disambig: impl Fn(&str, usize) -> String,
) -> BTreeMap<(String, String), String> {
    let used = reserved_words
        .split_ascii_whitespace()
        .map(str::to_string)
        .chain(extra_reserved.iter().map(|s| (*s).to_string()))
        .collect();
    alloc_program_names(program_type_keys(prog), used, base_fn, disambig)
}

pub(crate) fn alloc_op_name_map_with(
    prog: &ResolvedProgram,
    type_names: &BTreeMap<(String, String), String>,
    helpers: &[&str],
    type_helper_prefix: Option<&str>,
    base_fn: fn(&str, &str) -> String,
) -> BTreeMap<(String, String), String> {
    let mut used: BTreeSet<String> = helpers.iter().map(|s| (*s).to_string()).collect();
    for t in type_names.values() {
        used.insert(t.clone());
        if let Some(prefix) = type_helper_prefix {
            used.insert(format!("{prefix}{t}"));
        }
    }
    alloc_program_names(program_native_op_keys(prog), used, base_fn, |b, n| {
        format!("{b}__{n}")
    })
}

pub(crate) fn alloc_op_name_map(
    prog: &ResolvedProgram,
    type_names: &BTreeMap<(String, String), String>,
    helpers: &[&str],
    type_helper_prefix: Option<&str>,
) -> BTreeMap<(String, String), String> {
    alloc_op_name_map_with(
        prog,
        type_names,
        helpers,
        type_helper_prefix,
        rust_raw_op_name,
    )
}

pub(crate) fn alloc_alpha_name(
    raw: &str,
    used: &mut BTreeSet<String>,
    ident: fn(&str) -> String,
) -> String {
    let base = ident(raw);
    if used.insert(base.clone()) {
        return base;
    }
    let mut n = 1usize;
    loop {
        let candidate = format!("{base}__{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn alpha_rename_expr(expr: &Expr, env: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Int(n) => Expr::Int(*n),
        Expr::Int64(n) => Expr::Int64(*n),
        Expr::Ident(name) => Expr::Ident(env.get(name).cloned().unwrap_or_else(|| name.clone())),
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(alpha_rename_expr(expr, env)),
        },
        Expr::Cast { target, expr } => Expr::Cast {
            target: *target,
            expr: Box::new(alpha_rename_expr(expr, env)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(alpha_rename_expr(lhs, env)),
            rhs: Box::new(alpha_rename_expr(rhs, env)),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| alpha_rename_expr(a, env)).collect(),
        },
        Expr::StructLit { name, fields, .. } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), alpha_rename_expr(v, env)))
                .collect(),
            spread: None,
        },
        Expr::Field { base, field } => {
            // Preserve unqualified enum type qualifiers when not shadowed by a local.
            if let Expr::Ident(tname) = base.as_ref()
                && !env.contains_key(tname)
            {
                return Expr::Field {
                    base: base.clone(),
                    field: field.clone(),
                };
            }
            Expr::Field {
                base: Box::new(alpha_rename_expr(base, env)),
                field: field.clone(),
            }
        }
    }
}

/// Alpha-rename every `let` binding to a function-unique identifier using
/// `ident` so languages without same-block shadowing (Go, Python) never
/// collide and liveness remains exact across shadows.
pub(crate) fn alpha_rename_stmts(
    stmts: &[Stmt],
    env: &mut BTreeMap<String, String>,
    used: &mut BTreeSet<String>,
    ident: fn(&str) -> String,
) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                expr,
                span,
            } => {
                let expr = alpha_rename_expr(expr, env);
                let fresh = alloc_alpha_name(name, used, ident);
                env.insert(name.clone(), fresh.clone());
                out.push(Stmt::Let {
                    name: fresh,
                    ty: ty.clone(),
                    expr,
                    span: *span,
                });
            }
            Stmt::Assign { name, expr, span } => {
                let target = env.get(name).cloned().unwrap_or_else(|| ident(name));
                out.push(Stmt::Assign {
                    name: target,
                    expr: alpha_rename_expr(expr, env),
                    span: *span,
                });
            }
            Stmt::Repeat { count, body, span } => out.push(Stmt::Repeat {
                count: *count,
                body: alpha_rename_stmts(body, &mut env.clone(), used, ident),
                span: *span,
            }),
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => out.push(Stmt::If {
                cond: alpha_rename_expr(cond, env),
                then_body: alpha_rename_stmts(then_body, &mut env.clone(), used, ident),
                else_body: alpha_rename_stmts(else_body, &mut env.clone(), used, ident),
                span: *span,
            }),
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => out.push(Stmt::Match {
                scrutinee: alpha_rename_expr(scrutinee, env),
                arms: arms
                    .iter()
                    .map(|arm| MatchArm {
                        patterns: arm.patterns.clone(),
                        body: alpha_rename_stmts(&arm.body, &mut env.clone(), used, ident),
                        span: arm.span,
                    })
                    .collect(),
                span: *span,
            }),
            Stmt::Return { expr, span } => out.push(Stmt::Return {
                expr: alpha_rename_expr(expr, env),
                span: *span,
            }),
        }
    }
    out
}

/// Program-wide injective, collision-free Rust type names for all nominal
/// types, preserving legacy `rust_type_name` spellings when collision-free.
pub fn rust_type_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    alloc_type_name_map(
        prog,
        RUST_RESERVED_TYPES,
        RUST_HELPERS,
        rust_type_name,
        rust_disambiguated_type_name,
    )
}

fn rust_disambiguated_type_name(base: &str, n: usize) -> String {
    let mut out = String::with_capacity(base.len() + 7);
    let mut chars = base.chars();
    match chars.next() {
        Some(c) if c.is_ascii_lowercase() => out.push(c.to_ascii_uppercase()),
        Some(c) => out.push(c),
        None => {}
    }
    out.extend(chars);
    let _ = write!(out, "Cairn{n}");
    out
}

fn rust_raw_op_name(unit_name: &str, op_name: &str) -> String {
    format!("{}_{}", unit_name.replace('.', "_"), op_name)
}

/// Deterministic snake_case Rust function name for a native Cairn op.
pub fn rust_op_name(unit_name: &str, op_name: &str) -> String {
    let raw = rust_raw_op_name(unit_name, op_name);
    if rust_is_snake_case(&raw) && !rust_reserved(&raw) {
        raw
    } else {
        rust_escape_ident(&raw)
    }
}

/// Program-wide injective, collision-free Rust function names for all native
/// ops, keeping legacy `rust_op_name` spellings when collision-free.
pub fn rust_op_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    alloc_op_name_map_with(
        prog,
        &rust_type_name_map(prog),
        RUST_HELPERS,
        None,
        rust_op_name,
    )
}

/// Injective, collision-free Rust function name for a native op across the
/// whole program. Single-unit/non-colliding programs keep the legacy
/// `rust_op_name` spelling; collisions receive a deterministic `__N` suffix.
pub fn rust_op_name_in_program(prog: &ResolvedProgram, unit_name: &str, op_name: &str) -> String {
    rust_op_name_map(prog)
        .get(&(unit_name.to_string(), op_name.to_string()))
        .cloned()
        .unwrap_or_else(|| rust_op_name(unit_name, op_name))
}

pub(crate) fn rust_ident(name: &str) -> String {
    // Injective escaping: every escaped spelling starts with `cairn_`, so
    // user identifiers already starting with `cairn_` are prefixed with
    // `cairn_u_` first. Reserved words/prelude names and non-snake-case
    // identifiers receive lint-safe lower-case spellings.
    if name == "_" {
        return "cairn_u__".to_string();
    }
    if name.starts_with("cairn_") {
        let escaped = format!("cairn_u_{name}");
        return if rust_is_snake_case(&escaped) {
            escaped
        } else {
            rust_escape_ident(name)
        };
    }
    if rust_reserved(name) {
        if RUST_KEYWORDS.split_ascii_whitespace().any(|k| k == name) {
            return match name {
                "self" | "super" | "crate" => format!("cairn_{name}"),
                "Self" => rust_escape_ident(name),
                _ => format!("r#{name}"),
            };
        }
        return if rust_is_snake_case(name) {
            format!("cairn_r_{name}")
        } else {
            rust_escape_ident(name)
        };
    }
    if rust_is_snake_case(name) {
        name.to_string()
    } else {
        rust_escape_ident(name)
    }
}

fn rust_unused_ident(name: &str) -> String {
    if let Some(raw) = name.strip_prefix("r#") {
        format!("_{raw}")
    } else if name.starts_with('_') {
        name.to_string()
    } else {
        format!("_{name}")
    }
}

fn rust_variant_base(variant: &str) -> String {
    let base = rust_ident(variant);
    let upper_camel = base.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && base.chars().all(|c| c.is_ascii_alphanumeric());
    if upper_camel {
        base
    } else {
        let pascal = to_pascal_case(variant);
        if pascal.is_empty() {
            "CairnV".to_string()
        } else if rust_reserved(&pascal) {
            format!("{pascal}Cairn")
        } else {
            pascal
        }
    }
}

pub(crate) fn rust_variant_name_map(variants: &[String]) -> BTreeMap<String, String> {
    let mut used: BTreeSet<String> = BTreeSet::from(["from_i32".to_string(), "as_i32".to_string()]);
    let mut out = BTreeMap::new();
    for v in variants {
        let base = rust_variant_base(v);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{base}Cairn{n}");
            n += 1;
        }
        out.insert(v.clone(), cand);
    }
    out
}

pub(crate) fn rust_variant_name(variants: &[String], variant: &str) -> String {
    rust_variant_name_map(variants)
        .remove(variant)
        .unwrap_or_else(|| rust_variant_base(variant))
}

/// Allocate a Rust local/parameter spelling that never shadows an emitted
/// op/helper function name. Renamed spellings live under the dedicated
/// `cairn_l_` prefix, which `rust_ident` can never produce from any raw name,
/// keeping the mapping injective.
fn rust_fn_local_name(name: &str, reserved: &BTreeSet<String>) -> String {
    let base = rust_ident(name);
    if !reserved.contains(&base) {
        return base;
    }
    let mut cand = format!("cairn_l_{base}");
    let mut n = 1usize;
    while reserved.contains(&cand) {
        cand = format!("cairn_l_{base}_{n}");
        n += 1;
    }
    cand
}

fn format_rust_int(neg: bool, abs: u64, ty: &str) -> String {
    if abs < 100_000 {
        return if neg {
            format!("-{abs}{ty}")
        } else {
            format!("{abs}{ty}")
        };
    }
    let digits = abs.to_string();
    let mut grouped = String::with_capacity(digits.len() + digits.len() / 3 + 5);
    if neg {
        grouped.push('-');
    }
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            grouped.push('_');
        }
        grouped.push(ch);
    }
    grouped.push('_');
    grouped.push_str(ty);
    grouped
}

fn rust_type_for_resolved(
    ty: &ResolvedType,
    type_names: &BTreeMap<(String, String), String>,
) -> String {
    match ty {
        ResolvedType::Bool => "bool".to_string(),
        ResolvedType::I32 => "i32".to_string(),
        ResolvedType::I64 => "i64".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => type_names
            .get(&(unit.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| rust_type_name(unit, name)),
    }
}

/// Emit a standalone `#![forbid(unsafe_code)]` Rust module for `prog`.
///
/// Fails closed if any unit contains an `extern "c"` or `extern "exec"` op.
pub fn emit_rust_module(prog: &ResolvedProgram) -> Result<String, String> {
    ensure_native_only(prog, "Rust")?;

    let mut out = String::from("#![forbid(unsafe_code)]\n");
    out.push_str(
        "// Generated by cairnc --emit-rust — verified zero-unsafe Rust module; do not edit.\n",
    );
    let units: Vec<String> = prog
        .units
        .iter()
        .map(|u| format!("{} (v{})", u.name, u.version))
        .collect();
    let _ = writeln!(out, "// Canonical units: {}\n", units.join(", "));

    let type_names = rust_type_name_map(prog);
    let mut types_out = String::new();
    for u in &prog.units {
        for td in &u.types {
            let rname = type_names
                .get(&(u.name.clone(), td.name.clone()))
                .cloned()
                .unwrap_or_else(|| rust_type_name(&u.name, &td.name));
            match &td.kind {
                TypeKind::Enum { variants } => {
                    let vnames = rust_variant_name_map(variants);
                    let _ = writeln!(
                        types_out,
                        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n#[repr(i32)]\npub enum {rname} {{"
                    );
                    for (idx, v) in variants.iter().enumerate() {
                        let _ = writeln!(
                            types_out,
                            "    {} = {idx},",
                            vnames.get(v).expect("variant name")
                        );
                    }
                    let _ = writeln!(
                        types_out,
                        "}}\n\nimpl {rname} {{\n    pub const fn from_i32(v: i32) -> ::core::option::Option<Self> {{\n        match v {{"
                    );
                    for (idx, v) in variants.iter().enumerate() {
                        let _ = writeln!(
                            types_out,
                            "            {idx} => ::core::option::Option::Some(Self::{}),",
                            vnames.get(v).expect("variant name")
                        );
                    }
                    let _ = writeln!(
                        types_out,
                        "            _ => ::core::option::Option::None,\n        }}\n    }}\n\n    pub const fn as_i32(self) -> i32 {{\n        self as i32\n    }}\n}}\n"
                    );
                }
                TypeKind::Struct { fields } => {
                    let _ = writeln!(
                        types_out,
                        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub struct {rname} {{"
                    );
                    for f in fields {
                        let rty = prog.resolve_type(u, &f.ty).expect("checked field type");
                        let _ = writeln!(
                            types_out,
                            "    pub {}: {},",
                            rust_ident(&f.name),
                            rust_type_for_resolved(&rty, &type_names)
                        );
                    }
                    let _ = writeln!(types_out, "}}\n");
                }
            }
        }
    }

    let divrem_flags: Cell<(bool, bool, bool, bool)> = Cell::new((false, false, false, false));
    let muldiv_flags: Cell<(bool, bool)> = Cell::new((false, false));
    let op_names = alloc_op_name_map_with(prog, &type_names, RUST_HELPERS, None, rust_op_name);
    let mut reserved: BTreeSet<String> = op_names.values().cloned().collect();
    for helper in RUST_HELPERS {
        reserved.insert((*helper).to_string());
    }
    let mut ops_out = String::new();
    for u in &prog.units {
        for op in &u.ops {
            let OpBody::Native(stmts) = &op.body else {
                continue;
            };
            let liveness = analyze_stmts_liveness(stmts);
            let mut locals = BTreeMap::new();
            let mut param_meta = Vec::with_capacity(op.params.len());
            let mut prepend = String::new();
            for p in &op.params {
                let rty = prog.resolve_type(u, &p.ty).expect("checked param type");
                let live_in = liveness.live_in.contains(&p.name);
                let live_writes = liveness.live_writes.get(&p.name).copied().unwrap_or(0);
                let referenced = live_in || live_writes > 0;
                let assigned = live_writes > 0;
                let overwritten = !live_in && live_writes > 0;
                let local_base = rust_fn_local_name(&p.name, &reserved);
                let base = if referenced && !overwritten {
                    local_base.clone()
                } else {
                    rust_unused_ident(&rust_ident(&p.name))
                };
                locals.insert(p.name.clone(), rty.clone());
                param_meta.push((
                    referenced,
                    assigned,
                    overwritten,
                    base,
                    local_base,
                    rty,
                    live_writes,
                ));
            }
            let mut used_names: BTreeSet<String> = reserved.clone();
            for (referenced, _, overwritten, base, _, _, _) in &param_meta {
                if *referenced && !*overwritten {
                    used_names.insert(base.clone());
                }
            }
            collect_local_rust_names(stmts, &mut used_names, &reserved);
            let params: Vec<String> = param_meta
                .into_iter()
                .map(
                    |(referenced, assigned, overwritten, base, local_base, rty, live_writes)| {
                        let pname = if referenced && !overwritten {
                            base
                        } else {
                            let mut candidate = base.clone();
                            let mut n = 1usize;
                            while !used_names.insert(candidate.clone()) {
                                candidate = format!("{base}_{n}");
                                n += 1;
                            }
                            candidate
                        };
                        if overwritten {
                            let kw = if live_writes >= 2 { "mut " } else { "" };
                            let _ = writeln!(
                                prepend,
                                "    let {kw}{local_base}: {};",
                                rust_type_for_resolved(&rty, &type_names)
                            );
                        }
                        let kw = if assigned && !overwritten { "mut " } else { "" };
                        format!("{kw}{pname}: {}", rust_type_for_resolved(&rty, &type_names))
                    },
                )
                .collect();
            let ret_rty = prog.resolve_type(u, &op.ret).expect("checked ret type");
            let fname = op_names
                .get(&(u.name.clone(), op.name.clone()))
                .cloned()
                .unwrap_or_else(|| rust_op_name(&u.name, &op.name));
            let _ = writeln!(
                ops_out,
                "pub fn {fname}({}) -> {} {{",
                params.join(", "),
                rust_type_for_resolved(&ret_rty, &type_names)
            );
            ops_out.push_str(&prepend);
            RustFnGen {
                prog,
                unit: u,
                op_names: &op_names,
                type_names: &type_names,
                reserved: &reserved,
                divrem: &divrem_flags,
                muldiv: &muldiv_flags,
            }
            .emit_stmts(
                &mut ops_out,
                stmts,
                &mut locals,
                1,
                liveness.always_returns,
                &liveness,
            );
            if !liveness.always_returns {
                ops_out.push_str("    unreachable!()\n");
            }
            ops_out.push_str("}\n\n");
        }
    }

    let (div32, rem32, div64, rem64) = divrem_flags.get();
    if div32 {
        out.push_str(
            "#[inline]\nfn cairn_i32_div(a: i32, b: i32) -> i32 {\n    if b == 0 { 0 } else { a.wrapping_div(b) }\n}\n\n",
        );
    }
    if rem32 {
        out.push_str(
            "#[inline]\nfn cairn_i32_rem(a: i32, b: i32) -> i32 {\n    if b == 0 { 0 } else { a.wrapping_rem(b) }\n}\n\n",
        );
    }
    if div64 {
        out.push_str(
            "#[inline]\nfn cairn_i64_div(a: i64, b: i64) -> i64 {\n    if b == 0 { 0 } else { a.wrapping_div(b) }\n}\n\n",
        );
    }
    if rem64 {
        out.push_str(
            "#[inline]\nfn cairn_i64_rem(a: i64, b: i64) -> i64 {\n    if b == 0 { 0 } else { a.wrapping_rem(b) }\n}\n\n",
        );
    }
    let (muldiv_floor, muldiv_ceil) = muldiv_flags.get();
    if muldiv_floor {
        out.push_str(
            "#[inline]\nfn cairn_i64_mul_div_floor(a: i64, b: i64, c: i64) -> i64 {\n    if c == 0 {\n        return 0;\n    }\n    let mut num = i128::from(a) * i128::from(b);\n    let mut den = i128::from(c);\n    if den < 0 {\n        num = -num;\n        den = -den;\n    }\n    let q = num.div_euclid(den).clamp(i128::from(i64::MIN), i128::from(i64::MAX));\n    i64::try_from(q).unwrap_or_default()\n}\n\n",
        );
    }
    if muldiv_ceil {
        out.push_str(
            "#[inline]\nfn cairn_i64_mul_div_ceil(a: i64, b: i64, c: i64) -> i64 {\n    if c == 0 {\n        return 0;\n    }\n    let mut num = i128::from(a) * i128::from(b);\n    let mut den = i128::from(c);\n    if den < 0 {\n        num = -num;\n        den = -den;\n    }\n    let q = (-((-num).div_euclid(den))).clamp(i128::from(i64::MIN), i128::from(i64::MAX));\n    i64::try_from(q).unwrap_or_default()\n}\n\n",
        );
    }
    out.push_str(&types_out);
    out.push_str(&ops_out);
    while out.ends_with("\n\n") {
        out.pop();
    }
    Ok(out)
}

fn collect_local_rust_names(
    stmts: &[Stmt],
    out: &mut BTreeSet<String>,
    reserved: &BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, .. } => {
                out.insert(rust_fn_local_name(name, reserved));
            }
            Stmt::Assign { name, .. } => {
                out.insert(rust_fn_local_name(name, reserved));
            }
            Stmt::Repeat { body, .. } => collect_local_rust_names(body, out, reserved),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_rust_names(then_body, out, reserved);
                collect_local_rust_names(else_body, out, reserved);
            }
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    collect_local_rust_names(&arm.body, out, reserved);
                }
            }
            Stmt::Return { .. } => {}
        }
    }
}

fn stmt_always_returns(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && then_body.iter().any(stmt_always_returns)
                && else_body.iter().any(stmt_always_returns)
        }
        Stmt::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| a.body.iter().any(stmt_always_returns))
        }
        _ => false,
    }
}

fn reachable_prefix(stmts: &[Stmt]) -> &[Stmt] {
    for (idx, stmt) in stmts.iter().enumerate() {
        if idx + 1 == stmts.len() {
            return stmts;
        }
        if stmt_always_returns(stmt) {
            return &stmts[..=idx];
        }
    }
    stmts
}

fn collect_expr_uses(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) => {}
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            collect_expr_uses(expr, out)
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_uses(lhs, out);
            collect_expr_uses(rhs, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_expr_uses(a, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, e) in fields {
                collect_expr_uses(e, out);
            }
        }
    }
}

fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) => false,
        Expr::Ident(name) => name == target,
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            expr_mentions_ident(expr, target)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_ident(lhs, target) || expr_mentions_ident(rhs, target)
        }
        Expr::Call { args, .. } => args.iter().any(|a| expr_mentions_ident(a, target)),
        Expr::StructLit { fields, .. } => {
            fields.iter().any(|(_, e)| expr_mentions_ident(e, target))
        }
    }
}

fn stmts_mention_ident(stmts: &[Stmt], target: &str, allow_shadow: bool) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, .. } => {
                if expr_mentions_ident(expr, target) {
                    return true;
                }
                if name == target {
                    return !allow_shadow;
                }
            }
            Stmt::Assign { name, expr, .. } => {
                if name == target || expr_mentions_ident(expr, target) {
                    return true;
                }
            }
            Stmt::Return { expr, .. } => {
                if expr_mentions_ident(expr, target) {
                    return true;
                }
            }
            Stmt::Repeat { body, .. } => {
                if stmts_mention_ident(body, target, allow_shadow) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_mentions_ident(cond, target)
                    || stmts_mention_ident(then_body, target, allow_shadow)
                    || stmts_mention_ident(else_body, target, allow_shadow)
                {
                    return true;
                }
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                if expr_mentions_ident(scrutinee, target)
                    || arms
                        .iter()
                        .any(|a| stmts_mention_ident(&a.body, target, allow_shadow))
                {
                    return true;
                }
            }
        }
    }
    false
}

fn is_dead_stmt(stmt: &Stmt, info: &StmtLiveness) -> bool {
    matches!(
        (stmt, info),
        (
            Stmt::Let { .. },
            StmtLiveness::Let {
                init_live: false,
                writes_in_rest: 0,
            }
        ) | (Stmt::Assign { .. }, StmtLiveness::Assign { live: false })
    )
}

fn effective_branch_len(body: &[Stmt], block_live: &BlockLiveness) -> usize {
    let mut len = block_live.stmts.len();
    while len > 0 && is_dead_stmt(&body[len - 1], &block_live.stmts[len - 1]) {
        len -= 1;
    }
    len
}

fn single_live_stmt<'a>(
    body: &'a [Stmt],
    block_live: &'a BlockLiveness,
) -> Option<(&'a Stmt, &'a StmtLiveness)> {
    let mut found = None;
    for (stmt, info) in body.iter().zip(&block_live.stmts) {
        if is_dead_stmt(stmt, info) {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some((stmt, info));
    }
    found
}

fn branch_bool_literal(body: &[Stmt], block_live: &BlockLiveness, target: &str) -> Option<bool> {
    if block_live.always_returns {
        return None;
    }
    match single_live_stmt(body, block_live) {
        Some((
            Stmt::Assign {
                name,
                expr: Expr::Bool(b),
                ..
            },
            StmtLiveness::Assign { live: true },
        )) if name == target => Some(*b),
        _ => None,
    }
}

fn can_fold_init_stmt(stmt: &Stmt, info: &StmtLiveness, target: &str) -> bool {
    match (stmt, info) {
        (Stmt::Assign { name, expr, .. }, StmtLiveness::Assign { live: true }) => {
            name == target && !expr_mentions_ident(expr, target)
        }
        (
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            },
            StmtLiveness::If {
                then_block,
                else_block,
            },
        ) => {
            if else_body.is_empty() || (then_block.always_returns && else_block.always_returns) {
                return false;
            }
            !expr_mentions_ident(cond, target)
                && can_fold_init_branch(then_body, then_block, target)
                && can_fold_init_branch(else_body, else_block, target)
        }
        (
            Stmt::Match {
                scrutinee, arms, ..
            },
            StmtLiveness::Match { arms: arm_lives },
        ) => {
            !arms.is_empty()
                && !arm_lives.iter().all(|a| a.always_returns)
                && !expr_mentions_ident(scrutinee, target)
                && arms
                    .iter()
                    .zip(arm_lives)
                    .all(|(arm, arm_live)| can_fold_init_branch(&arm.body, arm_live, target))
        }
        _ => false,
    }
}

fn can_fold_init_branch(body: &[Stmt], block_live: &BlockLiveness, target: &str) -> bool {
    if block_live.always_returns {
        return !stmts_mention_ident(&body[..block_live.stmts.len()], target, true);
    }
    let eff_len = effective_branch_len(body, block_live);
    if eff_len == 0 || stmts_mention_ident(&body[..eff_len - 1], target, false) {
        return false;
    }
    can_fold_init_stmt(&body[eff_len - 1], &block_live.stmts[eff_len - 1], target)
}

fn find_late_init_target(
    stmts: &[Stmt],
    stmt_lives: &[StmtLiveness],
    start_idx: usize,
    target: &str,
) -> Option<usize> {
    for idx in start_idx..stmt_lives.len() {
        if can_fold_init_stmt(&stmts[idx], &stmt_lives[idx], target) {
            return Some(idx);
        }
        if stmts_mention_ident(std::slice::from_ref(&stmts[idx]), target, false) {
            return None;
        }
    }
    None
}

/// Precomputed single-pass backward liveness and live-write-count summary for a
/// reachable statement prefix, shared by all four zero-FFI emitters.
pub(crate) struct BlockLiveness {
    pub(crate) live_in: BTreeSet<String>,
    /// Maximum live assignments along any path within this block (capped at 2)
    /// to bindings in scope on entry to the block.
    pub(crate) live_writes: BTreeMap<String, u8>,
    /// Per-statement liveness info aligned 1:1 with the reachable prefix.
    pub(crate) stmts: Vec<StmtLiveness>,
    pub(crate) always_returns: bool,
}

pub(crate) enum StmtLiveness {
    Let {
        init_live: bool,
        writes_in_rest: u8,
    },
    Assign {
        live: bool,
    },
    Repeat {
        body: BlockLiveness,
    },
    If {
        then_block: BlockLiveness,
        else_block: BlockLiveness,
    },
    Match {
        arms: Vec<BlockLiveness>,
    },
    Return,
}

fn merge_branch_writes<'a>(
    branches: impl IntoIterator<Item = &'a BlockLiveness>,
    after: &BTreeMap<String, u8>,
) -> BTreeMap<String, u8> {
    let mut merged = BTreeMap::new();
    let mut bump = |v: &String, path: u8| {
        let entry = merged.entry(v.clone()).or_insert(0);
        *entry = (*entry).max(path);
    };
    for b in branches {
        if !b.always_returns {
            for (v, &aw) in after {
                let bw = b.live_writes.get(v).copied().unwrap_or(0);
                bump(v, bw.saturating_add(aw).min(2));
            }
        }
        for (v, &bw) in &b.live_writes {
            let aw = if b.always_returns {
                0
            } else {
                after.get(v).copied().unwrap_or(0)
            };
            bump(v, bw.saturating_add(aw).min(2));
        }
    }
    merged
}

/// Exact single-pass backward liveness and live-write-count analysis over a
/// pure native function body.
pub(crate) fn analyze_stmts_liveness(stmts: &[Stmt]) -> BlockLiveness {
    analyze_block_liveness(stmts, &BTreeSet::new())
}

fn analyze_block_liveness(stmts: &[Stmt], live_out: &BTreeSet<String>) -> BlockLiveness {
    let prefix = reachable_prefix(stmts);
    let mut first_let: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, stmt) in prefix.iter().enumerate() {
        if let Stmt::Let { name, .. } = stmt {
            first_let.entry(name.as_str()).or_insert(idx);
        }
    }
    // Any `let` binding declared directly in `prefix` goes out of scope at the
    // end of `prefix`, so it never inherits an outer binding's `live_out`.
    let mut live: BTreeSet<String> = live_out
        .iter()
        .filter(|name| !first_let.contains_key(name.as_str()))
        .cloned()
        .collect();
    let mut writes: BTreeMap<String, u8> = BTreeMap::new();
    let mut stmt_info: Vec<StmtLiveness> = Vec::with_capacity(prefix.len());
    let mut suffix_returns = false;
    for (idx, stmt) in prefix.iter().enumerate().rev() {
        let (info, stmt_returns) = match stmt {
            Stmt::Return { expr, .. } => {
                live.clear();
                writes.clear();
                collect_expr_uses(expr, &mut live);
                (StmtLiveness::Return, true)
            }
            Stmt::Assign { name, expr, .. } => {
                let is_live =
                    live.contains(name) && !matches!(expr, Expr::Ident(rhs) if rhs == name);
                if is_live {
                    live.remove(name);
                    collect_expr_uses(expr, &mut live);
                    let entry = writes.entry(name.clone()).or_insert(0);
                    *entry = entry.saturating_add(1).min(2);
                }
                (StmtLiveness::Assign { live: is_live }, false)
            }
            Stmt::Let { name, expr, .. } => {
                let init_live = live.remove(name);
                if init_live {
                    collect_expr_uses(expr, &mut live);
                }
                let writes_in_rest = writes.remove(name).unwrap_or(0);
                if first_let.get(name.as_str()) == Some(&idx)
                    && live_out.contains(name)
                    && !suffix_returns
                {
                    live.insert(name.clone());
                }
                (
                    StmtLiveness::Let {
                        init_live,
                        writes_in_rest,
                    },
                    false,
                )
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let then_block = analyze_block_liveness(then_body, &live);
                let else_block = analyze_block_liveness(else_body, &live);
                live = then_block.live_in.clone();
                live.extend(else_block.live_in.iter().cloned());
                collect_expr_uses(cond, &mut live);
                let after = std::mem::take(&mut writes);
                writes = merge_branch_writes([&then_block, &else_block], &after);
                let returns = then_block.always_returns && else_block.always_returns;
                (
                    StmtLiveness::If {
                        then_block,
                        else_block,
                    },
                    returns,
                )
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                let mut arm_blocks = Vec::with_capacity(arms.len());
                let mut merged_live = BTreeSet::new();
                for arm in arms {
                    let block = analyze_block_liveness(&arm.body, &live);
                    merged_live.extend(block.live_in.iter().cloned());
                    arm_blocks.push(block);
                }
                live = merged_live;
                collect_expr_uses(scrutinee, &mut live);
                let after = std::mem::take(&mut writes);
                writes = merge_branch_writes(arm_blocks.iter(), &after);
                let returns = !arm_blocks.is_empty() && arm_blocks.iter().all(|b| b.always_returns);
                (StmtLiveness::Match { arms: arm_blocks }, returns)
            }
            Stmt::Repeat { body, .. } => {
                let mut loop_live = live.clone();
                let mut body_block;
                loop {
                    body_block = analyze_block_liveness(body, &loop_live);
                    let before = loop_live.len();
                    loop_live.extend(body_block.live_in.iter().cloned());
                    if loop_live.len() == before {
                        break;
                    }
                }
                live = loop_live;
                // Any live assignment inside a `for` loop requires `mut` in Rust.
                for (v, &w) in &body_block.live_writes {
                    if w > 0 {
                        writes.insert(v.clone(), 2);
                    }
                }
                (StmtLiveness::Repeat { body: body_block }, false)
            }
        };
        suffix_returns |= stmt_returns;
        stmt_info.push(info);
    }
    stmt_info.reverse();
    BlockLiveness {
        live_in: live,
        live_writes: writes,
        stmts: stmt_info,
        always_returns: suffix_returns,
    }
}

struct RustFnGen<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op_names: &'a BTreeMap<(String, String), String>,
    type_names: &'a BTreeMap<(String, String), String>,
    reserved: &'a BTreeSet<String>,
    divrem: &'a Cell<(bool, bool, bool, bool)>,
    muldiv: &'a Cell<(bool, bool)>,
}

impl<'a> RustFnGen<'a> {
    fn local_name(&self, raw: &str) -> String {
        rust_fn_local_name(raw, self.reserved)
    }

    fn type_name(&self, unit: &str, name: &str) -> String {
        self.type_names
            .get(&(unit.to_string(), name.to_string()))
            .cloned()
            .unwrap_or_else(|| rust_type_name(unit, name))
    }

    fn variant_name(&self, unit: &str, name: &str, variant: &str) -> String {
        self.prog
            .enums
            .get(&(unit.to_string(), name.to_string()))
            .map(|vs| rust_variant_name(vs, variant))
            .unwrap_or_else(|| rust_variant_base(variant))
    }

    fn emit_and_conds(
        &self,
        conds: &[&Expr],
        locals: &BTreeMap<String, ResolvedType>,
        in_if_cond: bool,
    ) -> String {
        if let [single] = conds {
            self.emit_expr(single, locals, PREC_TOP, in_if_cond)
        } else {
            conds
                .iter()
                .map(|c| self.emit_expr(c, locals, PREC_AND, in_if_cond))
                .collect::<Vec<_>>()
                .join(" && ")
        }
    }

    fn emit_negated_conds(
        &self,
        conds: &[&Expr],
        locals: &BTreeMap<String, ResolvedType>,
    ) -> String {
        if let [single] = conds {
            match single {
                // `!true` / `!false` fold to a literal; clippy flags `!true`.
                Expr::Bool(b) => (!*b).to_string(),
                Expr::Unary {
                    op: UnOp::Not,
                    expr: inner,
                } => self.emit_expr(inner, locals, PREC_TOP, false),
                // Negating a comparison directly avoids `clippy::nonminimal_bool`
                // on `!(a == b)` (and keeps `!(a && b)` for compound conditions).
                Expr::Binary { op, lhs, rhs }
                    if matches!(
                        op,
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    ) =>
                {
                    let swapped = match op {
                        BinOp::Eq => BinOp::Ne,
                        BinOp::Ne => BinOp::Eq,
                        BinOp::Lt => BinOp::Ge,
                        BinOp::Le => BinOp::Gt,
                        BinOp::Gt => BinOp::Le,
                        BinOp::Ge => BinOp::Lt,
                        _ => unreachable!("comparison operator"),
                    };
                    let negated = Expr::Binary {
                        op: swapped,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    };
                    self.emit_expr(&negated, locals, PREC_TOP, false)
                }
                _ => format!("!{}", self.emit_expr(single, locals, PREC_UNARY, false)),
            }
        } else {
            format!("!({})", self.emit_and_conds(conds, locals, false))
        }
    }

    fn format_match_pats(
        &self,
        enum_unit: &str,
        enum_name: &str,
        r_enum: &str,
        patterns: &[MatchPat],
    ) -> String {
        patterns
            .iter()
            .map(|pat| {
                match self
                    .prog
                    .resolve_match_pattern(self.unit, enum_unit, enum_name, pat)
                {
                    Ok(None) => "_".to_string(),
                    Ok(Some((_, vname))) => {
                        format!(
                            "{r_enum}::{}",
                            self.variant_name(enum_unit, enum_name, &vname)
                        )
                    }
                    Err(_) => panic!("checked match pattern"),
                }
            })
            .collect::<Vec<_>>()
            .join(" | ")
    }

    fn emit_init_stmt(
        &self,
        out: &mut String,
        stmt: &Stmt,
        info: &StmtLiveness,
        target: &str,
        locals: &BTreeMap<String, ResolvedType>,
        indent: usize,
    ) {
        match (stmt, info) {
            (Stmt::Assign { expr, .. }, _) => {
                out.push_str(&self.emit_expr(expr, locals, PREC_TOP, false));
            }
            (
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                },
                StmtLiveness::If {
                    then_block,
                    else_block,
                },
            ) => {
                let pad = "    ".repeat(indent);
                let mut cur_cond = cond;
                let mut cur_then = then_body;
                let mut cur_else = else_body;
                let mut cur_then_live = then_block;
                let mut cur_else_live = else_block;
                let mut first = true;
                loop {
                    if let (Some(b1), Some(b2)) = (
                        branch_bool_literal(cur_then, cur_then_live, target),
                        branch_bool_literal(cur_else, cur_else_live, target),
                    ) && b1 != b2
                    {
                        let val = if b1 {
                            self.emit_expr(cur_cond, locals, PREC_TOP, false)
                        } else {
                            self.emit_negated_conds(&[cur_cond], locals)
                        };
                        if first {
                            out.push_str(&val);
                        } else {
                            let _ = write!(out, "{pad}}} else {{\n{pad}    {val}\n{pad}}}");
                        }
                        return;
                    }
                    let c = self.emit_expr(cur_cond, locals, PREC_TOP, true);
                    if first {
                        let _ = writeln!(out, "if {c} {{");
                        first = false;
                    } else {
                        let _ = writeln!(out, "{pad}}} else if {c} {{");
                    }
                    self.emit_init_branch(out, cur_then, cur_then_live, target, locals, indent + 1);
                    if let Some((
                        Stmt::If {
                            cond: nc,
                            then_body: nt,
                            else_body: ne,
                            ..
                        },
                        StmtLiveness::If {
                            then_block: ntl,
                            else_block: nel,
                        },
                    )) = single_live_stmt(cur_else, cur_else_live)
                        && !ne.is_empty()
                    {
                        cur_cond = nc;
                        cur_then = nt;
                        cur_else = ne;
                        cur_then_live = ntl;
                        cur_else_live = nel;
                        continue;
                    }
                    let _ = writeln!(out, "{pad}}} else {{");
                    self.emit_init_branch(out, cur_else, cur_else_live, target, locals, indent + 1);
                    let _ = write!(out, "{pad}}}");
                    break;
                }
            }
            (
                Stmt::Match {
                    scrutinee, arms, ..
                },
                StmtLiveness::Match { arms: arm_lives },
            ) => {
                let pad = "    ".repeat(indent);
                let (enum_unit, enum_name) =
                    crate::check::expr_enum_type(self.prog, self.unit, scrutinee, locals)
                        .expect("checked match scrutinee is enum");
                let r_enum = self.type_name(&enum_unit, &enum_name);
                let sc = self.emit_expr(scrutinee, locals, PREC_TOP, false);
                let _ = writeln!(out, "match {sc} {{");
                for (arm, arm_live) in arms.iter().zip(arm_lives) {
                    let pats =
                        self.format_match_pats(&enum_unit, &enum_name, &r_enum, &arm.patterns);
                    let _ = writeln!(out, "{pad}    {pats} => {{");
                    self.emit_init_branch(out, &arm.body, arm_live, target, locals, indent + 2);
                    let _ = writeln!(out, "{pad}    }}");
                }
                let _ = write!(out, "{pad}}}");
            }
            _ => unreachable!("can_fold_init_stmt ensures Assign/If/Match"),
        }
    }

    fn emit_init_branch(
        &self,
        out: &mut String,
        body: &[Stmt],
        block_live: &BlockLiveness,
        target: &str,
        locals: &BTreeMap<String, ResolvedType>,
        indent: usize,
    ) {
        let mut branch_locals = locals.clone();
        if block_live.always_returns {
            self.emit_stmt_slice(
                out,
                body,
                &block_live.stmts,
                &mut branch_locals,
                indent,
                false,
            );
            return;
        }
        let eff_len = effective_branch_len(body, block_live);
        if eff_len > 1 {
            self.emit_stmt_slice(
                out,
                &body[..eff_len - 1],
                &block_live.stmts[..eff_len - 1],
                &mut branch_locals,
                indent,
                false,
            );
        }
        out.push_str(&"    ".repeat(indent));
        self.emit_init_stmt(
            out,
            &body[eff_len - 1],
            &block_live.stmts[eff_len - 1],
            target,
            &branch_locals,
            indent,
        );
        out.push('\n');
    }

    fn emit_stmts(
        &self,
        out: &mut String,
        stmts: &[Stmt],
        locals: &mut BTreeMap<String, ResolvedType>,
        indent: usize,
        is_tail: bool,
        liveness: &BlockLiveness,
    ) {
        self.emit_stmt_slice(out, stmts, &liveness.stmts, locals, indent, is_tail);
    }

    fn emit_stmt_slice(
        &self,
        out: &mut String,
        stmts: &[Stmt],
        stmt_lives: &[StmtLiveness],
        locals: &mut BTreeMap<String, ResolvedType>,
        indent: usize,
        is_tail: bool,
    ) {
        let pad = "    ".repeat(indent);
        let mut pending_inits: BTreeMap<usize, (&str, ResolvedType, bool)> = BTreeMap::new();
        for (stmt_idx, (stmt, info)) in stmts.iter().zip(stmt_lives).enumerate() {
            if let Some((name, rty, needs_mut)) = pending_inits.remove(&stmt_idx) {
                let lname = self.local_name(name);
                let kw = if needs_mut { "mut " } else { "" };
                let _ = write!(
                    out,
                    "{pad}let {kw}{lname}: {} = ",
                    rust_type_for_resolved(&rty, self.type_names)
                );
                self.emit_init_stmt(out, stmt, info, name, locals, indent);
                out.push_str(";\n");
                locals.insert(name.to_string(), rty);
                continue;
            }
            match (stmt, info) {
                (
                    Stmt::Let { name, ty, expr, .. },
                    &StmtLiveness::Let {
                        init_live,
                        writes_in_rest,
                    },
                ) => {
                    let rty = self
                        .prog
                        .resolve_type(self.unit, ty)
                        .expect("checked let type");
                    // Emit the initializer against the PRIOR `locals` map so a
                    // type-changing shadow (`let x: i64 = i64(x);`) still sees
                    // the outer `x` binding instead of the new shadowed type.
                    let init_val = if init_live {
                        Some(self.emit_expr(expr, locals, PREC_TOP, false))
                    } else {
                        None
                    };
                    if !init_live && writes_in_rest == 0 {
                        locals.insert(name.clone(), rty);
                        continue;
                    }
                    if !init_live
                        && let Some(target_idx) =
                            find_late_init_target(stmts, stmt_lives, stmt_idx + 1, name)
                        && !pending_inits.contains_key(&target_idx)
                    {
                        let needs_mut = writes_in_rest >= 2;
                        pending_inits.insert(target_idx, (name.as_str(), rty, needs_mut));
                        continue;
                    }
                    locals.insert(name.clone(), rty.clone());
                    let lname = self.local_name(name);
                    let needs_mut = (u8::from(init_live) + writes_in_rest) >= 2;
                    let kw = if needs_mut { "mut " } else { "" };
                    if let Some(val) = init_val {
                        let _ = writeln!(
                            out,
                            "{pad}let {kw}{lname}: {} = {val};",
                            rust_type_for_resolved(&rty, self.type_names)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{pad}let {kw}{lname}: {};",
                            rust_type_for_resolved(&rty, self.type_names)
                        );
                    }
                }
                (Stmt::Assign { name, expr, .. }, &StmtLiveness::Assign { live }) => {
                    if !live {
                        continue;
                    }
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    let _ = writeln!(out, "{pad}{} = {val};", self.local_name(name));
                }
                (Stmt::Repeat { count, body, .. }, StmtLiveness::Repeat { body: body_live }) => {
                    let _ = writeln!(out, "{pad}for _ in 0..{count}u32 {{");
                    self.emit_stmts(out, body, &mut locals.clone(), indent + 1, false, body_live);
                    let _ = writeln!(out, "{pad}}}");
                }
                (
                    Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        ..
                    },
                    StmtLiveness::If {
                        then_block,
                        else_block,
                    },
                ) => {
                    let chain_returns = then_block.always_returns && else_block.always_returns;
                    let branch_tail = is_tail && chain_returns;
                    let mut cur_cond = cond;
                    let mut cur_then = then_body;
                    let mut cur_else = else_body;
                    let mut cur_then_live = then_block;
                    let mut cur_else_live = else_block;
                    let mut first = true;
                    loop {
                        let mut conds = vec![cur_cond];
                        while cur_else.is_empty() {
                            if let (
                                [
                                    Stmt::If {
                                        cond: ic,
                                        then_body: it,
                                        else_body: ie,
                                        ..
                                    },
                                ],
                                [
                                    StmtLiveness::If {
                                        then_block: itl, ..
                                    },
                                ],
                            ) = (cur_then.as_slice(), cur_then_live.stmts.as_slice())
                                && ie.is_empty()
                            {
                                conds.push(ic);
                                cur_then = it;
                                cur_then_live = itl;
                                continue;
                            }
                            break;
                        }
                        if first
                            && let [
                                Stmt::Return {
                                    expr: Expr::Bool(b1),
                                    ..
                                },
                            ] = cur_then.as_slice()
                        {
                            let else_bool = match cur_else.as_slice() {
                                [
                                    Stmt::Return {
                                        expr: Expr::Bool(b2),
                                        ..
                                    },
                                ] => Some(*b2),
                                [] => match stmts.get(stmt_idx + 1) {
                                    Some(Stmt::Return {
                                        expr: Expr::Bool(b2),
                                        ..
                                    }) => Some(*b2),
                                    _ => None,
                                },
                                _ => None,
                            };
                            if let Some(b2) = else_bool
                                && *b1 != b2
                            {
                                let val = if *b1 {
                                    self.emit_and_conds(&conds, locals, false)
                                } else {
                                    self.emit_negated_conds(&conds, locals)
                                };
                                if is_tail {
                                    let _ = writeln!(out, "{pad}{val}");
                                } else {
                                    let _ = writeln!(out, "{pad}return {val};");
                                }
                                // Both paths return, including the consumed fallback.
                                return;
                            }
                        }
                        let c = self.emit_and_conds(&conds, locals, true);
                        if first {
                            let _ = writeln!(out, "{pad}if {c} {{");
                            first = false;
                        } else {
                            let _ = writeln!(out, "{pad}}} else if {c} {{");
                        }
                        self.emit_stmts(
                            out,
                            cur_then,
                            &mut locals.clone(),
                            indent + 1,
                            branch_tail,
                            cur_then_live,
                        );
                        if cur_else.is_empty() {
                            let _ = writeln!(out, "{pad}}}");
                            break;
                        }
                        if let (
                            [
                                Stmt::If {
                                    cond: nc,
                                    then_body: nt,
                                    else_body: ne,
                                    ..
                                },
                            ],
                            [
                                StmtLiveness::If {
                                    then_block: ntl,
                                    else_block: nel,
                                },
                            ],
                        ) = (cur_else.as_slice(), cur_else_live.stmts.as_slice())
                        {
                            cur_cond = nc;
                            cur_then = nt;
                            cur_else = ne;
                            cur_then_live = ntl;
                            cur_else_live = nel;
                            continue;
                        }
                        let _ = writeln!(out, "{pad}}} else {{");
                        self.emit_stmts(
                            out,
                            cur_else,
                            &mut locals.clone(),
                            indent + 1,
                            branch_tail,
                            cur_else_live,
                        );
                        let _ = writeln!(out, "{pad}}}");
                        break;
                    }
                    if chain_returns {
                        break;
                    }
                }
                (
                    Stmt::Match {
                        scrutinee, arms, ..
                    },
                    StmtLiveness::Match { arms: arm_lives },
                ) => {
                    let (enum_unit, enum_name) =
                        crate::check::expr_enum_type(self.prog, self.unit, scrutinee, locals)
                            .expect("checked match scrutinee is enum");
                    let r_enum = self.type_name(&enum_unit, &enum_name);
                    let sc = self.emit_expr(scrutinee, locals, PREC_TOP, false);
                    let all_return =
                        !arm_lives.is_empty() && arm_lives.iter().all(|a| a.always_returns);
                    let arm_tail = is_tail && all_return;
                    let _ = writeln!(out, "{pad}match {sc} {{");
                    for (arm, arm_live) in arms.iter().zip(arm_lives) {
                        let pats =
                            self.format_match_pats(&enum_unit, &enum_name, &r_enum, &arm.patterns);
                        let _ = writeln!(out, "{pad}    {pats} => {{");
                        self.emit_stmts(
                            out,
                            &arm.body,
                            &mut locals.clone(),
                            indent + 2,
                            arm_tail,
                            arm_live,
                        );
                        let _ = writeln!(out, "{pad}    }}");
                    }
                    let _ = writeln!(out, "{pad}}}");
                    if all_return {
                        break;
                    }
                }
                (Stmt::Return { expr, .. }, StmtLiveness::Return) => {
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    if is_tail {
                        let _ = writeln!(out, "{pad}{val}");
                    } else {
                        let _ = writeln!(out, "{pad}return {val};");
                    }
                    break;
                }
                _ => unreachable!("liveness info aligns with statements"),
            }
        }
    }

    fn emit_enum_variant(&self, unit: &str, name: &str, variant: &str) -> String {
        format!(
            "{}::{}",
            self.type_name(unit, name),
            self.variant_name(unit, name, variant)
        )
    }

    fn emit_expr(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, ResolvedType>,
        parent_prec: u8,
        in_if_cond: bool,
    ) -> String {
        match expr {
            Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Expr::Int(n) if *n == i32::MIN => "i32::MIN".to_string(),
            Expr::Int(n) if *n < 0 && parent_prec >= PREC_ATOM => {
                format!(
                    "({})",
                    format_rust_int(true, u64::from(n.unsigned_abs()), "i32")
                )
            }
            Expr::Int(n) => format_rust_int(*n < 0, u64::from(n.unsigned_abs()), "i32"),
            Expr::Int64(n) if *n == i64::MIN => "i64::MIN".to_string(),
            Expr::Int64(n) if *n < 0 && parent_prec >= PREC_ATOM => {
                format!("({})", format_rust_int(true, n.unsigned_abs(), "i64"))
            }
            Expr::Int64(n) => format_rust_int(*n < 0, n.unsigned_abs(), "i64"),
            Expr::Ident(name) if locals.contains_key(name) => self.local_name(name),
            Expr::Ident(name) => {
                let (rty, _) = self
                    .prog
                    .resolve_variant_resolved(self.unit, name)
                    .expect("checked variant");
                let ResolvedType::Enum { unit, name: tname } = rty else {
                    panic!("checked variant `{name}` is not an enum")
                };
                self.emit_enum_variant(&unit, &tname, name)
            }
            Expr::Unary {
                op: UnOp::Not,
                expr,
            } => {
                let wrap = PREC_UNARY < parent_prec;
                let s = format!(
                    "!{}",
                    self.emit_expr(expr, locals, PREC_UNARY, !wrap && in_if_cond)
                );
                if wrap { format!("({s})") } else { s }
            }
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                format!(
                    "{}.wrapping_neg()",
                    self.emit_expr(expr, locals, PREC_ATOM, false)
                )
            }
            Expr::Cast { target, expr } => {
                let src_i64 = crate::check::expr_is_i64(self.prog, self.unit, expr, locals);
                match (target, src_i64) {
                    (CastTarget::I64, false) => {
                        format!(
                            "i64::from({})",
                            self.emit_expr(expr, locals, PREC_TOP, false)
                        )
                    }
                    (CastTarget::I32, true) => {
                        let inner = self.emit_expr(expr, locals, PREC_TOP, false);
                        let block = format!(
                            "{{ let _b = ({inner}).to_le_bytes(); i32::from_le_bytes([_b[0], _b[1], _b[2], _b[3]]) }}"
                        );
                        // Block expressions need parentheses as operands of
                        // binary/unary/field expressions; at top-level value
                        // positions (`return`, `let`, call args) extra parens
                        // would trip rustc's `unused_parens` under -D warnings.
                        if parent_prec > PREC_TOP {
                            format!("({block})")
                        } else {
                            block
                        }
                    }
                    _ => self.emit_expr(expr, locals, parent_prec, in_if_cond),
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul),
                lhs,
                rhs,
            } => {
                let m = match op {
                    BinOp::Add => "wrapping_add",
                    BinOp::Sub => "wrapping_sub",
                    BinOp::Mul => "wrapping_mul",
                    _ => unreachable!(),
                };
                format!(
                    "{}.{m}({})",
                    self.emit_expr(lhs, locals, PREC_ATOM, false),
                    self.emit_expr(rhs, locals, PREC_TOP, false)
                )
            }
            Expr::Binary {
                op: op @ (BinOp::Div | BinOp::Rem),
                lhs,
                rhs,
            } => {
                let is64 = crate::check::expr_is_i64(self.prog, self.unit, lhs, locals);
                let f = match (*op, is64) {
                    (BinOp::Div, true) => {
                        self.divrem.set((
                            self.divrem.get().0,
                            self.divrem.get().1,
                            true,
                            self.divrem.get().3,
                        ));
                        "cairn_i64_div"
                    }
                    (BinOp::Rem, true) => {
                        self.divrem.set((
                            self.divrem.get().0,
                            self.divrem.get().1,
                            self.divrem.get().2,
                            true,
                        ));
                        "cairn_i64_rem"
                    }
                    (BinOp::Div, false) => {
                        self.divrem.set((
                            true,
                            self.divrem.get().1,
                            self.divrem.get().2,
                            self.divrem.get().3,
                        ));
                        "cairn_i32_div"
                    }
                    (BinOp::Rem, false) => {
                        self.divrem.set((
                            self.divrem.get().0,
                            true,
                            self.divrem.get().2,
                            self.divrem.get().3,
                        ));
                        "cairn_i32_rem"
                    }
                    _ => unreachable!(),
                };
                format!(
                    "{f}({}, {})",
                    self.emit_expr(lhs, locals, PREC_TOP, false),
                    self.emit_expr(rhs, locals, PREC_TOP, false)
                )
            }
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } if matches!(lhs.as_ref(), Expr::Bool(_)) || matches!(rhs.as_ref(), Expr::Bool(_)) => {
                match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Bool(l), Expr::Bool(r)) => if (*op == BinOp::Eq) == (l == r) {
                        "true"
                    } else {
                        "false"
                    }
                    .to_string(),
                    (Expr::Bool(b), other) | (other, Expr::Bool(b)) => {
                        let negate = (*op == BinOp::Eq) != *b;
                        if negate {
                            let wrap = PREC_UNARY < parent_prec;
                            let s = format!(
                                "!{}",
                                self.emit_expr(other, locals, PREC_UNARY, !wrap && in_if_cond)
                            );
                            if wrap { format!("({s})") } else { s }
                        } else {
                            self.emit_expr(other, locals, parent_prec, in_if_cond)
                        }
                    }
                    _ => unreachable!(),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let (own, lp, rp, sym) = match op {
                    BinOp::Or => (PREC_OR, PREC_OR, PREC_AND, "||"),
                    BinOp::And => (PREC_AND, PREC_AND, PREC_CMP, "&&"),
                    BinOp::Eq => (PREC_CMP, PREC_UNARY, PREC_UNARY, "=="),
                    BinOp::Ne => (PREC_CMP, PREC_UNARY, PREC_UNARY, "!="),
                    BinOp::Lt => (PREC_CMP, PREC_UNARY, PREC_UNARY, "<"),
                    BinOp::Le => (PREC_CMP, PREC_UNARY, PREC_UNARY, "<="),
                    BinOp::Gt => (PREC_CMP, PREC_UNARY, PREC_UNARY, ">"),
                    BinOp::Ge => (PREC_CMP, PREC_UNARY, PREC_UNARY, ">="),
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        unreachable!()
                    }
                };
                let wrap = own < parent_prec;
                let cc = !wrap && in_if_cond;
                let s = format!(
                    "{} {sym} {}",
                    self.emit_expr(lhs, locals, lp, cc),
                    self.emit_expr(rhs, locals, rp, cc)
                );
                if wrap { format!("({s})") } else { s }
            }
            Expr::Call { callee, args } => {
                if self.prog.resolve_callee(self.unit, callee).is_none() {
                    let f = match callee.as_str() {
                        "i64_mul_div_floor" => {
                            self.muldiv.set((true, self.muldiv.get().1));
                            "cairn_i64_mul_div_floor"
                        }
                        "i64_mul_div_ceil" => {
                            self.muldiv.set((self.muldiv.get().0, true));
                            "cairn_i64_mul_div_ceil"
                        }
                        _ => panic!("checked callee"),
                    };
                    let rendered: Vec<String> = args
                        .iter()
                        .map(|a| self.emit_expr(a, locals, PREC_TOP, false))
                        .collect();
                    return format!("{f}({})", rendered.join(", "));
                }
                let q = self
                    .prog
                    .resolve_callee(self.unit, callee)
                    .expect("checked callee");
                let (owner, idx) = &self.prog.op_index[&q];
                let target = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner)
                    .and_then(|u| u.ops.get(*idx))
                    .expect("checked op");
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| self.emit_expr(a, locals, PREC_TOP, false))
                    .collect();
                let fname = self
                    .op_names
                    .get(&(owner.clone(), target.name.clone()))
                    .cloned()
                    .unwrap_or_else(|| rust_op_name(owner, &target.name));
                format!("{fname}({})", rendered.join(", "))
            }
            Expr::StructLit { name, fields, .. } => {
                let owner = self
                    .prog
                    .struct_owner(self.unit, name)
                    .expect("checked struct");
                let decls = self
                    .prog
                    .struct_fields(self.unit, name)
                    .expect("checked struct fields");
                let inits: Vec<String> = decls
                    .iter()
                    .map(|fd| {
                        let fe = fields
                            .iter()
                            .find(|(n, _)| n == &fd.name)
                            .map(|(_, e)| e)
                            .expect("checked field");
                        let fname = rust_ident(&fd.name);
                        let val = self.emit_expr(fe, locals, PREC_TOP, false);
                        if matches!(fe, Expr::Ident(v) if locals.contains_key(v) && val == fname) {
                            fname
                        } else {
                            format!("{fname}: {val}")
                        }
                    })
                    .collect();
                let lit = format!("{} {{ {} }}", self.type_name(owner, name), inits.join(", "));
                if in_if_cond || parent_prec >= PREC_ATOM {
                    format!("({lit})")
                } else {
                    lit
                }
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && !locals.contains_key(tname)
                    && let Some((rty, _)) = self
                        .prog
                        .resolve_variant_resolved(self.unit, &format!("{tname}.{field}"))
                {
                    let ResolvedType::Enum { unit, name } = rty else {
                        panic!("checked variant `{tname}.{field}` is not an enum")
                    };
                    return self.emit_enum_variant(&unit, &name, field);
                }
                format!(
                    "{}.{}",
                    self.emit_expr(base, locals, PREC_ATOM, in_if_cond),
                    rust_ident(field)
                )
            }
        }
    }
}
