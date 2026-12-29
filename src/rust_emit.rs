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

/// Deterministic Rust enum/struct name for a nominal Cairn type.
pub fn rust_type_name(unit_name: &str, type_name: &str) -> String {
    format!("{}{}", rust_unit_prefix(unit_name), type_name)
}

const RUST_RESERVED_TYPES: &str = "as async await break const continue crate dyn else enum extern false fn for gen if impl in let loop match mod move mut pub ref return self Self static struct super trait true type unsafe use where while abstract become box do final macro override priv try typeof unsized virtual yield bool char f32 f64 i8 i16 i32 i64 i128 isize str u8 u16 u32 u64 u128 usize Option Some None Result Ok Err Box String Vec Copy Clone Debug PartialEq Eq Default Iterator Into From AsRef Drop Send Sync Sized Fn FnMut FnOnce std core alloc println vec format write writeln panic assert matches todo unreachable dbg HashMap HashSet Rc Arc Cell RefCell Mutex Cow Path PathBuf OsString OsStr";
const RUST_HELPERS: &[&str] = &[
    "cairn_i32_div",
    "cairn_i32_rem",
    "cairn_i64_div",
    "cairn_i64_rem",
    "_cairn_i32",
    "_cairn_i64",
];

/// Program-wide injective, collision-free Rust type names for all nominal
/// types, preserving legacy `rust_type_name` spellings when collision-free.
pub fn rust_type_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    let mut items: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for td in &u.types {
            items.push((u.name.clone(), td.name.clone()));
        }
    }
    items.sort_unstable();
    let mut used: BTreeSet<String> = RUST_RESERVED_TYPES
        .split_ascii_whitespace()
        .map(str::to_string)
        .chain(RUST_HELPERS.iter().map(|s| (*s).to_string()))
        .collect();
    let mut assigned = BTreeMap::new();
    for (uname, tname) in items {
        let base = rust_type_name(&uname, &tname);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = rust_disambiguated_type_name(&base, n);
            n += 1;
        }
        assigned.insert((uname, tname), cand);
    }
    assigned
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

/// Injective, collision-free Rust type name across the whole program.
pub fn rust_type_name_in_program(
    prog: &ResolvedProgram,
    unit_name: &str,
    type_name: &str,
) -> String {
    rust_type_name_map(prog)
        .get(&(unit_name.to_string(), type_name.to_string()))
        .cloned()
        .unwrap_or_else(|| rust_type_name(unit_name, type_name))
}

/// Deterministic Rust function name for a native Cairn op.
pub fn rust_op_name(unit_name: &str, op_name: &str) -> String {
    format!("{}_{}", unit_name.replace('.', "_"), op_name)
}

/// Program-wide injective, collision-free Rust function names for all native
/// ops, keeping legacy `rust_op_name` spellings when collision-free.
pub fn rust_op_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    let mut used: BTreeSet<String> = rust_type_name_map(prog).values().cloned().collect();
    for helper in RUST_HELPERS {
        used.insert((*helper).to_string());
    }
    let mut ops: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for op in &u.ops {
            if matches!(op.body, OpBody::Native(_)) {
                ops.push((u.name.clone(), op.name.clone()));
            }
        }
    }
    ops.sort_unstable();
    let mut assigned: BTreeMap<(String, String), String> = BTreeMap::new();
    for (uname, oname) in ops {
        let base = rust_op_name(&uname, &oname);
        let mut cand = base.clone();
        let mut n = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{base}__{n}");
            n += 1;
        }
        assigned.insert((uname, oname), cand);
    }
    assigned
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
    // `cairn_u_` first. That keeps `self`/`cairn_self` and `type`/`cairn_u_...`
    // distinct instead of colliding on the escape prefix.
    if name == "_" {
        return "cairn_u__".to_string();
    }
    if name.starts_with("cairn_") {
        return format!("cairn_u_{name}");
    }
    match name {
        "self" | "Self" | "super" | "crate" => format!("cairn_{name}"),
        "as" | "async" | "await" | "break" | "const" | "continue" | "dyn" | "else" | "enum"
        | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let" | "loop"
        | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct"
        | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while" | "abstract"
        | "become" | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof"
        | "unsized" | "virtual" | "yield" => format!("r#{name}"),
        _ => name.to_string(),
    }
}

fn rust_unused_ident(name: &str) -> String {
    if name.starts_with('_') {
        name.to_string()
    } else {
        format!("_{name}")
    }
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

fn format_rust_i32(n: i32) -> String {
    if n == i32::MIN {
        return "i32::MIN".to_string();
    }
    let abs = n.unsigned_abs();
    if abs < 100_000 {
        return format!("{n}i32");
    }
    let digits = abs.to_string();
    let mut grouped = String::with_capacity(digits.len() + digits.len() / 3 + 5);
    if n < 0 {
        grouped.push('-');
    }
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            grouped.push('_');
        }
        grouped.push(ch);
    }
    grouped.push_str("_i32");
    grouped
}

fn format_rust_i64(n: i64) -> String {
    if n == i64::MIN {
        return "i64::MIN".to_string();
    }
    let abs = n.unsigned_abs();
    if abs < 100_000 {
        return format!("{n}i64");
    }
    let digits = abs.to_string();
    let mut grouped = String::with_capacity(digits.len() + digits.len() / 3 + 5);
    if n < 0 {
        grouped.push('-');
    }
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            grouped.push('_');
        }
        grouped.push(ch);
    }
    grouped.push_str("_i64");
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
    for u in &prog.units {
        for op in &u.ops {
            match &op.body {
                OpBody::Native(_) => {}
                OpBody::ExternC { symbol } => {
                    return Err(format!(
                        "cannot emit zero-unsafe Rust for `extern \"c\"` op `{}.{}` (symbol `{symbol}`): foreign C bindings require FFI",
                        u.name, op.name
                    ));
                }
                OpBody::ExternExec { command } => {
                    return Err(format!(
                        "cannot emit zero-unsafe Rust for `extern \"exec\"` op `{}.{}` (command `{command}`): process exec bindings are not supported in zero-unsafe Rust emission",
                        u.name, op.name
                    ));
                }
            }
        }
    }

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
                    let _ = writeln!(
                        types_out,
                        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n#[repr(i32)]\npub enum {rname} {{"
                    );
                    for (idx, v) in variants.iter().enumerate() {
                        let _ = writeln!(types_out, "    {} = {idx},", rust_ident(v));
                    }
                    let _ = writeln!(
                        types_out,
                        "}}\n\nimpl {rname} {{\n    pub const fn from_i32(v: i32) -> ::core::option::Option<Self> {{\n        match v {{"
                    );
                    for (idx, v) in variants.iter().enumerate() {
                        let _ = writeln!(
                            types_out,
                            "            {idx} => ::core::option::Option::Some(Self::{}),",
                            rust_ident(v)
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
    let op_names = rust_op_name_map(prog);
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
            let empty_live = BTreeSet::new();
            let (live_in, _) = compute_stmts_liveness(stmts, &empty_live);
            let mut locals = BTreeMap::new();
            let mut param_meta = Vec::with_capacity(op.params.len());
            for p in &op.params {
                let rty = prog.resolve_type(u, &p.ty).expect("checked param type");
                let live_writes = max_live_writes(&p.name, stmts, &empty_live);
                let referenced = live_in.contains(&p.name) || live_writes > 0;
                let assigned = live_writes > 0;
                let base = if referenced {
                    rust_fn_local_name(&p.name, &reserved)
                } else {
                    rust_unused_ident(&rust_ident(&p.name))
                };
                locals.insert(p.name.clone(), rty.clone());
                param_meta.push((referenced, assigned, base, rty));
            }
            let mut used_names: BTreeSet<String> = reserved.clone();
            for (referenced, _, base, _) in &param_meta {
                if *referenced {
                    used_names.insert(base.clone());
                }
            }
            collect_local_rust_names(stmts, &mut used_names, &reserved);
            let params: Vec<String> = param_meta
                .into_iter()
                .map(|(referenced, assigned, base, rty)| {
                    let pname = if referenced {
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
                    let kw = if assigned { "mut " } else { "" };
                    format!("{kw}{pname}: {}", rust_type_for_resolved(&rty, &type_names))
                })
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
            let always_returns = stmts_rust_always_return(stmts);
            RustFnGen {
                prog,
                unit: u,
                op_names: &op_names,
                type_names: &type_names,
                reserved: &reserved,
                divrem: &divrem_flags,
            }
            .emit_stmts(
                &mut ops_out,
                stmts,
                &mut locals,
                1,
                always_returns,
                &empty_live,
            );
            if !always_returns {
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

pub(crate) fn stmts_rust_always_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && stmts_rust_always_return(then_body)
                && stmts_rust_always_return(else_body)
        }
        Stmt::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| stmts_rust_always_return(&a.body))
        }
        _ => false,
    })
}

pub(crate) fn reachable_prefix(stmts: &[Stmt]) -> &[Stmt] {
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Stmt::Return { .. } => return &stmts[..=idx],
            Stmt::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty()
                && stmts_rust_always_return(then_body)
                && stmts_rust_always_return(else_body) =>
            {
                return &stmts[..=idx];
            }
            Stmt::Match { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| stmts_rust_always_return(&a.body)) =>
            {
                return &stmts[..=idx];
            }
            _ => {}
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

/// Exact backward liveness over a pure native lexical block.
/// Returns `(live_in, live_after_each_stmt)` for the reachable prefix.
///
/// Any `let` binding declared directly in `stmts` goes out of scope at the end
/// of `stmts`, so it never kills an outer binding of the same name that is in
/// `live_out` along a falling-through path.
pub(crate) fn compute_stmts_liveness(
    stmts: &[Stmt],
    live_out: &BTreeSet<String>,
) -> (BTreeSet<String>, Vec<BTreeSet<String>>) {
    let prefix = reachable_prefix(stmts);
    let mut first_let: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, stmt) in prefix.iter().enumerate() {
        if let Stmt::Let { name, .. } = stmt {
            first_let.entry(name.as_str()).or_insert(idx);
        }
    }
    let mut live_after = vec![BTreeSet::new(); prefix.len()];
    let mut live: BTreeSet<String> = live_out
        .iter()
        .filter(|name| !first_let.contains_key(name.as_str()))
        .cloned()
        .collect();
    for (idx, stmt) in prefix.iter().enumerate().rev() {
        live_after[idx] = live.clone();
        match stmt {
            Stmt::Return { expr, .. } => {
                live.clear();
                collect_expr_uses(expr, &mut live);
            }
            Stmt::Assign { name, expr, .. } => {
                if live.contains(name) && !matches!(expr, Expr::Ident(rhs) if rhs == name) {
                    live.remove(name);
                    collect_expr_uses(expr, &mut live);
                }
            }
            Stmt::Let { name, expr, .. } => {
                if live.remove(name) {
                    collect_expr_uses(expr, &mut live);
                }
                if first_let.get(name.as_str()) == Some(&idx)
                    && live_out.contains(name)
                    && !stmts_rust_always_return(&prefix[idx + 1..])
                {
                    live.insert(name.clone());
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let (t_in, _) = compute_stmts_liveness(then_body, &live);
                let (e_in, _) = compute_stmts_liveness(else_body, &live);
                live = t_in;
                live.extend(e_in);
                collect_expr_uses(cond, &mut live);
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                let mut merged = BTreeSet::new();
                for arm in arms {
                    let (a_in, _) = compute_stmts_liveness(&arm.body, &live);
                    merged.extend(a_in);
                }
                live = merged;
                collect_expr_uses(scrutinee, &mut live);
            }
            Stmt::Repeat { body, .. } => {
                let mut loop_live = live.clone();
                loop {
                    let (b_in, _) = compute_stmts_liveness(body, &loop_live);
                    let before = loop_live.len();
                    loop_live.extend(b_in);
                    if loop_live.len() == before {
                        break;
                    }
                }
                live = loop_live;
            }
        }
    }
    (live, live_after)
}

/// Maximum number of live assignments to `target` along any path (capped at 2).
/// Matches `rustc`'s `unused_mut` rule so single-init locals omit `mut` while
/// multi-write or loop-assigned locals keep `mut`.
pub(crate) fn max_live_writes(target: &str, stmts: &[Stmt], live_out: &BTreeSet<String>) -> u8 {
    let prefix = reachable_prefix(stmts);
    let (_, live_after) = compute_stmts_liveness(prefix, live_out);
    let mut total = 0u8;
    for (idx, stmt) in prefix.iter().enumerate() {
        let after = &live_after[idx];
        match stmt {
            Stmt::Let { name, .. } if name == target => break,
            Stmt::Assign { name, expr, .. }
                if name == target
                    && after.contains(name)
                    && !matches!(expr, Expr::Ident(rhs) if rhs == name) =>
            {
                total = total.saturating_add(1).min(2);
            }
            Stmt::Repeat { body, .. } => {
                let mut loop_live = after.clone();
                loop {
                    let (b_in, _) = compute_stmts_liveness(body, &loop_live);
                    let before = loop_live.len();
                    loop_live.extend(b_in);
                    if loop_live.len() == before {
                        break;
                    }
                }
                if max_live_writes(target, body, &loop_live) > 0 {
                    // Any assignment inside a `for` loop requires `mut` in Rust.
                    total = 2;
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                let tw = max_live_writes(target, then_body, after);
                let ew = max_live_writes(target, else_body, after);
                total = total.saturating_add(tw.max(ew)).min(2);
            }
            Stmt::Match { arms, .. } => {
                let mw = arms
                    .iter()
                    .map(|a| max_live_writes(target, &a.body, after))
                    .max()
                    .unwrap_or(0);
                total = total.saturating_add(mw).min(2);
            }
            Stmt::Return { .. } => break,
            _ => {}
        }
    }
    total
}

struct RustFnGen<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    op_names: &'a BTreeMap<(String, String), String>,
    type_names: &'a BTreeMap<(String, String), String>,
    reserved: &'a BTreeSet<String>,
    divrem: &'a Cell<(bool, bool, bool, bool)>,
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

    fn emit_stmts(
        &self,
        out: &mut String,
        stmts: &[Stmt],
        locals: &mut BTreeMap<String, ResolvedType>,
        indent: usize,
        is_tail: bool,
        live_out: &BTreeSet<String>,
    ) {
        let pad = "    ".repeat(indent);
        let prefix = reachable_prefix(stmts);
        let (_, live_after) = compute_stmts_liveness(prefix, live_out);
        for (idx, stmt) in prefix.iter().enumerate() {
            let after = &live_after[idx];
            match stmt {
                Stmt::Let { name, ty, expr, .. } => {
                    let rty = self
                        .prog
                        .resolve_type(self.unit, ty)
                        .expect("checked let type");
                    let rest = &prefix[idx + 1..];
                    let init_live = after.contains(name);
                    // Liveness at the point just after this `let` already
                    // accounts for same-block shadowing: names bound in this
                    // block go out of scope here instead of inheriting an outer
                    // binding's `live_out`. Using it (not raw `live_out`) keeps
                    // dead assignments to a shadowed local from emitting an
                    // uninitialized `let`.
                    let writes_in_rest = max_live_writes(name, rest, after);
                    // Emit the initializer against the PRIOR `locals` map so a
                    // type-changing shadow (`let x: i64 = i64(x);`) still sees
                    // the outer `x` binding instead of the new shadowed type.
                    let init_val = if init_live {
                        Some(self.emit_expr(expr, locals, PREC_TOP, false))
                    } else {
                        None
                    };
                    locals.insert(name.clone(), rty.clone());
                    if !init_live && writes_in_rest == 0 {
                        continue;
                    }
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
                Stmt::Assign { name, expr, .. } => {
                    if !after.contains(name) || matches!(expr, Expr::Ident(rhs) if rhs == name) {
                        continue;
                    }
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    let _ = writeln!(out, "{pad}{} = {val};", self.local_name(name));
                }
                Stmt::Repeat { count, body, .. } => {
                    let mut loop_live = after.clone();
                    loop {
                        let (b_in, _) = compute_stmts_liveness(body, &loop_live);
                        let before = loop_live.len();
                        loop_live.extend(b_in);
                        if loop_live.len() == before {
                            break;
                        }
                    }
                    let _ = writeln!(out, "{pad}for _ in 0..{count}u32 {{");
                    self.emit_stmts(
                        out,
                        body,
                        &mut locals.clone(),
                        indent + 1,
                        false,
                        &loop_live,
                    );
                    let _ = writeln!(out, "{pad}}}");
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let chain_returns = !else_body.is_empty()
                        && stmts_rust_always_return(then_body)
                        && stmts_rust_always_return(else_body);
                    let branch_tail = is_tail && chain_returns;
                    let mut cur_cond = cond;
                    let mut cur_then = then_body;
                    let mut cur_else = else_body;
                    let mut first = true;
                    loop {
                        let c = self.emit_expr(cur_cond, locals, PREC_TOP, true);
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
                            after,
                        );
                        if cur_else.is_empty() {
                            let _ = writeln!(out, "{pad}}}");
                            break;
                        }
                        if let [
                            Stmt::If {
                                cond: nc,
                                then_body: nt,
                                else_body: ne,
                                ..
                            },
                        ] = cur_else.as_slice()
                        {
                            cur_cond = nc;
                            cur_then = nt;
                            cur_else = ne;
                            continue;
                        }
                        let _ = writeln!(out, "{pad}}} else {{");
                        self.emit_stmts(
                            out,
                            cur_else,
                            &mut locals.clone(),
                            indent + 1,
                            branch_tail,
                            after,
                        );
                        let _ = writeln!(out, "{pad}}}");
                        break;
                    }
                    if chain_returns {
                        break;
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let (enum_unit, enum_name) =
                        crate::check::expr_enum_type(self.prog, self.unit, scrutinee, locals)
                            .expect("checked match scrutinee is enum");
                    let r_enum = self.type_name(&enum_unit, &enum_name);
                    let sc = self.emit_expr(scrutinee, locals, PREC_TOP, false);
                    let all_return =
                        !arms.is_empty() && arms.iter().all(|a| stmts_rust_always_return(&a.body));
                    let arm_tail = is_tail && all_return;
                    let _ = writeln!(out, "{pad}match {sc} {{");
                    for arm in arms {
                        let pats: Vec<String> =
                            arm.patterns
                                .iter()
                                .map(|pat| {
                                    match self.prog.resolve_match_pattern(
                                        self.unit, &enum_unit, &enum_name, pat,
                                    ) {
                                        Ok(None) => "_".to_string(),
                                        Ok(Some((_, vname))) => {
                                            format!("{r_enum}::{}", rust_ident(&vname))
                                        }
                                        Err(_) => panic!("checked match pattern"),
                                    }
                                })
                                .collect();
                        let _ = writeln!(out, "{pad}    {} => {{", pats.join(" | "));
                        self.emit_stmts(
                            out,
                            &arm.body,
                            &mut locals.clone(),
                            indent + 2,
                            arm_tail,
                            after,
                        );
                        let _ = writeln!(out, "{pad}    }}");
                    }
                    let _ = writeln!(out, "{pad}}}");
                    if all_return {
                        break;
                    }
                }
                Stmt::Return { expr, .. } => {
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    if is_tail {
                        let _ = writeln!(out, "{pad}{val}");
                    } else {
                        let _ = writeln!(out, "{pad}return {val};");
                    }
                    break;
                }
            }
        }
    }

    fn emit_enum_variant(&self, unit: &str, name: &str, variant: &str) -> String {
        format!("{}::{}", self.type_name(unit, name), rust_ident(variant))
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
                format!("({})", format_rust_i32(*n))
            }
            Expr::Int(n) => format_rust_i32(*n),
            Expr::Int64(n) if *n == i64::MIN => "i64::MIN".to_string(),
            Expr::Int64(n) if *n < 0 && parent_prec >= PREC_ATOM => {
                format!("({})", format_rust_i64(*n))
            }
            Expr::Int64(n) => format_rust_i64(*n),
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
                        format!(
                            "{}: {}",
                            rust_ident(&fd.name),
                            self.emit_expr(fe, locals, PREC_TOP, false)
                        )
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
