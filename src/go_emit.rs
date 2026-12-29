//! Deterministic zero-FFI pure-Go (`CGO_ENABLED=0`) codegen emitter (`--emit-go`).
//!
//! Lowers a checked pure/native [`ResolvedProgram`] into a standalone Go module
//! matching LLVM `i32` wrapping semantics without any foreign bindings.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};
use crate::rust_emit::{
    compute_stmts_liveness, ensure_native_only, max_live_writes, reachable_prefix,
    rust_unit_prefix, stmts_rust_always_return, to_pascal_case,
};

/// Default package clause used by `--emit-go` when no package name is given.
pub const DEFAULT_GO_PACKAGE: &str = "cairn";

const PREC_TOP: u8 = 0;
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_CMP: u8 = 3;
const PREC_CMP_RHS: u8 = 4;
const PREC_ADD: u8 = 5;
const PREC_MUL: u8 = 6;
const PREC_UNARY: u8 = 7;
const PREC_ATOM: u8 = 8;

const GO_KEYWORDS: &[&str] = &[
    "break",
    "case",
    "chan",
    "const",
    "continue",
    "default",
    "defer",
    "else",
    "fallthrough",
    "for",
    "func",
    "go",
    "goto",
    "if",
    "import",
    "interface",
    "map",
    "package",
    "range",
    "return",
    "select",
    "struct",
    "switch",
    "type",
    "var",
];
const GO_PREDECLARED: &[&str] = &[
    "any",
    "append",
    "bool",
    "byte",
    "cap",
    "clear",
    "close",
    "comparable",
    "complex",
    "complex64",
    "complex128",
    "copy",
    "delete",
    "error",
    "false",
    "float32",
    "float64",
    "imag",
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "iota",
    "len",
    "make",
    "max",
    "min",
    "new",
    "nil",
    "panic",
    "print",
    "println",
    "real",
    "recover",
    "rune",
    "string",
    "true",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uintptr",
];

/// Validate an emitted Go package identifier.
pub fn validate_go_package_name(pkg: &str) -> Result<(), String> {
    let mut bytes = pkg.bytes();
    let Some(first) = bytes.next() else {
        return Err("invalid Go package name ``: must not be empty".to_string());
    };
    if !(first.is_ascii_alphabetic() || first == b'_')
        || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(format!(
            "invalid Go package name `{pkg}`: must match [a-zA-Z_][a-zA-Z0-9_]*"
        ));
    }
    if pkg == "_" || GO_KEYWORDS.contains(&pkg) {
        return Err(format!(
            "invalid Go package name `{pkg}`: reserved Go keyword or blank identifier"
        ));
    }
    Ok(())
}

/// Deterministic Go enum/struct type name for a nominal Cairn type.
pub fn go_type_name(unit_name: &str, type_name: &str) -> String {
    format!("{}{}", rust_unit_prefix(unit_name), type_name)
}

const GO_HELPERS: &[&str] = &["cairnI32Div", "cairnI32Rem", "cairnI64Div", "cairnI64Rem"];

/// Program-wide deterministic allocator for every Go package-level name
/// (helpers, types, enum constants, FromI32 funcs, and ops), reserving Go
/// keywords and predeclared identifiers.
struct GoNameAlloc {
    type_names: BTreeMap<(String, String), String>,
    variant_names: BTreeMap<(String, String, String), String>,
    enum_from_i32_names: BTreeMap<(String, String), String>,
    op_names: BTreeMap<(String, String), String>,
    helper_names: BTreeMap<String, String>,
}

fn alloc_go_suffix(base: &str, used: &mut BTreeSet<String>, sep: &str) -> String {
    let mut cand = base.to_string();
    let mut n = 2usize;
    while !used.insert(cand.clone()) {
        cand = format!("{base}{sep}{n}");
        n += 1;
    }
    cand
}

fn alloc_go_op(base: &str, used: &mut BTreeSet<String>) -> String {
    let mut cand = base.to_string();
    while !used.insert(cand.clone()) {
        cand.push_str("Op");
    }
    cand
}

fn build_go_names(prog: &ResolvedProgram) -> GoNameAlloc {
    let mut used: BTreeSet<String> = GO_KEYWORDS
        .iter()
        .chain(GO_PREDECLARED.iter())
        .map(|s| (*s).to_string())
        .chain(["main", "_"].iter().map(|s| (*s).to_string()))
        .collect();
    let mut helper_names = BTreeMap::new();
    for helper in GO_HELPERS {
        let name = alloc_go_suffix(helper, &mut used, "__");
        helper_names.insert((*helper).to_string(), name);
    }
    let mut items: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for td in &u.types {
            items.push((u.name.clone(), td.name.clone()));
        }
    }
    items.sort_unstable();
    let mut type_names = BTreeMap::new();
    for (uname, tname) in &items {
        let base = go_type_name(uname, tname);
        let name = alloc_go_suffix(&base, &mut used, "__");
        type_names.insert((uname.clone(), tname.clone()), name);
    }
    let mut variant_names = BTreeMap::new();
    let mut enum_from_i32_names = BTreeMap::new();
    for (uname, tname) in &items {
        let key = (uname.clone(), tname.clone());
        let Some(variants) = prog.enums.get(&key) else {
            continue;
        };
        let tbase = &type_names[&key];
        for v in variants {
            let base = format!("{tbase}{}", go_variant_component(v));
            let name = alloc_go_suffix(&base, &mut used, "_");
            variant_names.insert((uname.clone(), tname.clone(), v.clone()), name);
        }
        let name = alloc_go_suffix(&format!("{tbase}FromI32"), &mut used, "__");
        enum_from_i32_names.insert(key, name);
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
    let mut op_names = BTreeMap::new();
    for (uname, oname) in ops {
        let name = alloc_go_op(&go_op_name(&uname, &oname), &mut used);
        op_names.insert((uname, oname), name);
    }
    GoNameAlloc {
        type_names,
        variant_names,
        enum_from_i32_names,
        op_names,
        helper_names,
    }
}

impl GoNameAlloc {
    fn type_name(&self, unit: &str, name: &str) -> String {
        self.type_names
            .get(&(unit.to_string(), name.to_string()))
            .cloned()
            .unwrap_or_else(|| go_type_name(unit, name))
    }

    fn variant_name(&self, unit: &str, name: &str, variant: &str) -> String {
        self.variant_names
            .get(&(unit.to_string(), name.to_string(), variant.to_string()))
            .cloned()
            .unwrap_or_else(|| {
                format!(
                    "{}{}",
                    self.type_name(unit, name),
                    go_variant_component(variant)
                )
            })
    }

    fn enum_from_i32_name(&self, unit: &str, name: &str) -> String {
        self.enum_from_i32_names
            .get(&(unit.to_string(), name.to_string()))
            .cloned()
            .unwrap_or_else(|| format!("{}FromI32", self.type_name(unit, name)))
    }

    fn op_name(&self, unit: &str, op: &str) -> String {
        self.op_names
            .get(&(unit.to_string(), op.to_string()))
            .cloned()
            .unwrap_or_else(|| go_op_name(unit, op))
    }

    fn helper_name(&self, base: &str) -> String {
        self.helper_names
            .get(base)
            .cloned()
            .unwrap_or_else(|| base.to_string())
    }

    fn all_names(&self) -> BTreeSet<String> {
        self.type_names
            .values()
            .chain(self.variant_names.values())
            .chain(self.enum_from_i32_names.values())
            .chain(self.op_names.values())
            .chain(self.helper_names.values())
            .cloned()
            .collect()
    }
}

/// Program-wide injective, collision-free Go type names for all nominal
/// types, preserving legacy spellings when collision-free.
pub fn go_type_name_map(prog: &ResolvedProgram) -> BTreeMap<(String, String), String> {
    build_go_names(prog).type_names
}

/// Injective, collision-free Go type name across the whole program.
pub fn go_type_name_in_program(prog: &ResolvedProgram, unit_name: &str, type_name: &str) -> String {
    build_go_names(prog).type_name(unit_name, type_name)
}

/// Deterministic, collision-free PascalCase for Go exported field/op
/// identifiers. Canonical lowercase `snake_case` spellings keep the familiar
/// `GrantMb` / `ComplexPolicy` spelling; any other spelling (for example
/// camelCase `aB` that would collide with `a_b`'s `AB`, or names with
/// leading/double separators) is escaped with an underscore marker plus hex
/// bytes. Canonical outputs never contain `_`, so the two classes cannot
/// collide and the mapping is injective over raw names.
fn go_pascal_ident(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut canonical = !bytes.is_empty() && bytes[0].is_ascii_lowercase();
    let mut prev_sep = false;
    if canonical {
        for (i, &b) in bytes.iter().enumerate() {
            if b.is_ascii_lowercase() || b.is_ascii_digit() {
                prev_sep = false;
            } else if b == b'_' && i > 0 && i + 1 < bytes.len() && !prev_sep {
                prev_sep = true;
            } else {
                canonical = false;
                break;
            }
        }
    }
    if canonical {
        return to_pascal_case(raw);
    }
    let base = to_pascal_case(raw);
    let mut out = String::new();
    if base.starts_with(|c: char| c.is_ascii_uppercase()) {
        out.push_str(&base);
    } else {
        out.push('X');
        out.push_str(&base);
    }
    out.push('_');
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Deterministic exported Go function name for a native Cairn op.
pub fn go_op_name(unit_name: &str, op_name: &str) -> String {
    format!(
        "{}{}",
        rust_unit_prefix(unit_name),
        go_pascal_ident(op_name)
    )
}

/// Collision-safe exported Go function name for a native Cairn op in `prog`.
///
/// Go shares one package namespace across types, constants, and functions.
/// If `go_op_name(unit, op)` collides with any emitted Go type or enum variant
/// (for example `op place_cost` vs `type PlaceCost`), suffix with `Op` until unique.
pub fn go_op_name_in_program(prog: &ResolvedProgram, unit_name: &str, op_name: &str) -> String {
    build_go_names(prog).op_name(unit_name, op_name)
}

/// Exported Go struct field name for a Cairn product field.
pub fn go_field_name(field_name: &str) -> String {
    go_pascal_ident(field_name)
}

/// Collision-safe exported Go field names for one product struct declaration
/// in declaration order (e.g. `a_b` and `aB` both PascalCase to `AB`, so the
/// second receives a deterministic `_2` suffix).
pub fn go_field_names_in_decl(fields: &[FieldDecl]) -> BTreeMap<String, String> {
    let mut used = BTreeSet::new();
    let mut assigned = BTreeMap::new();
    for fd in fields {
        let base = go_field_name(&fd.name);
        let mut cand = base.clone();
        let mut n = 1usize;
        while !used.insert(cand.clone()) {
            n += 1;
            cand = format!("{base}_{n}");
        }
        assigned.insert(fd.name.clone(), cand);
    }
    assigned
}

/// Context-aware Go field spelling for a nominal struct owned by `unit`.
pub fn go_field_name_for(
    prog: &ResolvedProgram,
    unit: &str,
    type_name: &str,
    field: &str,
) -> String {
    if let Some(fields) = prog.structs.get(&(unit.to_string(), type_name.to_string())) {
        return go_field_names_in_decl(fields)
            .get(field)
            .cloned()
            .unwrap_or_else(|| go_field_name(field));
    }
    go_field_name(field)
}

/// Exported Go enum constant name for a Cairn variant.
///
/// Clean PascalCase variant spellings (e.g. `Low`, `L0`) keep their familiar
/// name; every other spelling is encoded with the injective `go_pascal_ident`
/// so snake_case (`a_b`) and camelCase (`aB`) can never collide.
fn go_variant_component(variant: &str) -> String {
    let bytes = variant.as_bytes();
    let clean_pascal = !bytes.is_empty()
        && bytes[0].is_ascii_uppercase()
        && bytes.iter().all(|b| b.is_ascii_alphanumeric());
    if clean_pascal {
        variant.to_string()
    } else {
        go_pascal_ident(variant)
    }
}

pub fn go_variant_name(unit_name: &str, type_name: &str, variant: &str) -> String {
    format!(
        "{}{}",
        go_type_name(unit_name, type_name),
        go_variant_component(variant)
    )
}

/// Context-aware Go enum constant name for a variant of `unit_name.type_name`.
pub fn go_variant_name_for(
    prog: &ResolvedProgram,
    unit_name: &str,
    type_name: &str,
    variant: &str,
) -> String {
    build_go_names(prog).variant_name(unit_name, type_name, variant)
}

fn go_local_ident(name: &str) -> String {
    if name == "_"
        || GO_KEYWORDS.contains(&name)
        || GO_PREDECLARED.contains(&name)
        || name.starts_with("_cairnI")
    {
        format!("cairn_{name}")
    } else {
        name.to_string()
    }
}

fn alloc_go_name(raw: &str, used: &mut BTreeSet<String>) -> String {
    let base = go_local_ident(raw);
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

fn rename_go_expr(expr: &Expr, env: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Int(n) => Expr::Int(*n),
        Expr::Int64(n) => Expr::Int64(*n),
        Expr::Ident(name) => Expr::Ident(env.get(name).cloned().unwrap_or_else(|| name.clone())),
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(rename_go_expr(expr, env)),
        },
        Expr::Cast { target, expr } => Expr::Cast {
            target: *target,
            expr: Box::new(rename_go_expr(expr, env)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(rename_go_expr(lhs, env)),
            rhs: Box::new(rename_go_expr(rhs, env)),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| rename_go_expr(a, env)).collect(),
        },
        Expr::StructLit { name, fields, .. } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rename_go_expr(v, env)))
                .collect(),
            spread: None,
        },
        Expr::Field { base, field } => {
            if let Expr::Ident(tname) = base.as_ref()
                && !env.contains_key(tname)
            {
                return Expr::Field {
                    base: base.clone(),
                    field: field.clone(),
                };
            }
            Expr::Field {
                base: Box::new(rename_go_expr(base, env)),
                field: field.clone(),
            }
        }
    }
}

/// Alpha-rename every `let` binding to a function-unique Go identifier so
/// same-block / parameter shadowing never triggers Go `redeclared in this block`
/// and liveness stays exact across shadows.
fn rename_go_stmts(
    stmts: &[Stmt],
    env: &mut BTreeMap<String, String>,
    used: &mut BTreeSet<String>,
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
                let expr = rename_go_expr(expr, env);
                let fresh = alloc_go_name(name, used);
                env.insert(name.clone(), fresh.clone());
                out.push(Stmt::Let {
                    name: fresh,
                    ty: ty.clone(),
                    expr,
                    span: *span,
                });
            }
            Stmt::Assign { name, expr, span } => {
                let target = env
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| go_local_ident(name));
                out.push(Stmt::Assign {
                    name: target,
                    expr: rename_go_expr(expr, env),
                    span: *span,
                });
            }
            Stmt::Repeat { count, body, span } => {
                out.push(Stmt::Repeat {
                    count: *count,
                    body: rename_go_stmts(body, &mut env.clone(), used),
                    span: *span,
                });
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let cond = rename_go_expr(cond, env);
                out.push(Stmt::If {
                    cond,
                    then_body: rename_go_stmts(then_body, &mut env.clone(), used),
                    else_body: rename_go_stmts(else_body, &mut env.clone(), used),
                    span: *span,
                });
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                let scrutinee = rename_go_expr(scrutinee, env);
                let arms = arms
                    .iter()
                    .map(|arm| MatchArm {
                        patterns: arm.patterns.clone(),
                        body: rename_go_stmts(&arm.body, &mut env.clone(), used),
                        span: arm.span,
                    })
                    .collect();
                out.push(Stmt::Match {
                    scrutinee,
                    arms,
                    span: *span,
                });
            }
            Stmt::Return { expr, span } => out.push(Stmt::Return {
                expr: rename_go_expr(expr, env),
                span: *span,
            }),
        }
    }
    out
}

pub(crate) fn go_type_for_resolved_in_program(prog: &ResolvedProgram, ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "bool".to_string(),
        ResolvedType::I32 => "int32".to_string(),
        ResolvedType::I64 => "int64".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => {
            go_type_name_in_program(prog, unit, name)
        }
    }
}

/// Fold all-constant i32 expressions with exact wrapping/div/rem semantics so
/// Go never rejects an overflowing constant expression at compile time.
fn const_i32(expr: &Expr) -> Option<i32> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => Some(const_i32(expr)?.wrapping_neg()),
        Expr::Cast {
            target: CastTarget::I32,
            expr,
        } => const_i32(expr).or_else(|| const_i64(expr).map(|n| n as i32)),
        Expr::Binary { op, lhs, rhs } => {
            let (a, b) = (const_i32(lhs)?, const_i32(rhs)?);
            Some(match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div if b == 0 => 0,
                BinOp::Div if a == i32::MIN && b == -1 => i32::MIN,
                BinOp::Div => a / b,
                BinOp::Rem if b == 0 || (a == i32::MIN && b == -1) => 0,
                BinOp::Rem => a % b,
                _ => return None,
            })
        }
        _ => None,
    }
}

fn const_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int64(n) => Some(*n),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => Some(const_i64(expr)?.wrapping_neg()),
        Expr::Cast {
            target: CastTarget::I64,
            expr,
        } => const_i64(expr).or_else(|| const_i32(expr).map(i64::from)),
        Expr::Binary { op, lhs, rhs } => {
            let (a, b) = (const_i64(lhs)?, const_i64(rhs)?);
            Some(match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div if b == 0 => 0,
                BinOp::Div if a == i64::MIN && b == -1 => i64::MIN,
                BinOp::Div => a / b,
                BinOp::Rem if b == 0 || (a == i64::MIN && b == -1) => 0,
                BinOp::Rem => a % b,
                _ => return None,
            })
        }
        _ => None,
    }
}

/// Emit a standalone pure-Go (`CGO_ENABLED=0`) module for `prog`.
///
/// Fails closed on invalid package names and on any `extern` op.
pub fn emit_go_module(prog: &ResolvedProgram, package_name: &str) -> Result<String, String> {
    validate_go_package_name(package_name)?;
    ensure_native_only(prog, "Go")?;

    let mut out = String::from(
        "// Code generated by cairnc --emit-go — verified pure-Go (CGO_ENABLED=0) module; DO NOT EDIT.\n",
    );
    let units: Vec<String> = prog
        .units
        .iter()
        .map(|u| format!("{} (v{})", u.name, u.version))
        .collect();
    let _ = writeln!(
        out,
        "// Canonical units: {}\n\npackage {package_name}\n",
        units.join(", ")
    );

    let names = build_go_names(prog);
    let global_names = names.all_names();
    let (div32, rem32, div64, rem64) = crate::check::program_bodies_use_div_rem_by_width(prog);
    let helper = |base: &str| names.helper_name(base);
    if div32 {
        let h = helper("cairnI32Div");
        let _ = writeln!(
            out,
            "func {h}(a, b int32) int32 {{\n\tif b == 0 {{\n\t\treturn 0\n\t}}\n\tif a == -2147483648 && b == -1 {{\n\t\treturn -2147483648\n\t}}\n\treturn a / b\n}}\n"
        );
    }
    if rem32 {
        let h = helper("cairnI32Rem");
        let _ = writeln!(
            out,
            "func {h}(a, b int32) int32 {{\n\tif b == 0 || (a == -2147483648 && b == -1) {{\n\t\treturn 0\n\t}}\n\treturn a % b\n}}\n"
        );
    }
    if div64 {
        let h = helper("cairnI64Div");
        let _ = writeln!(
            out,
            "func {h}(a, b int64) int64 {{\n\tif b == 0 {{\n\t\treturn 0\n\t}}\n\tif a == -9223372036854775808 && b == -1 {{\n\t\treturn -9223372036854775808\n\t}}\n\treturn a / b\n}}\n"
        );
    }
    if rem64 {
        let h = helper("cairnI64Rem");
        let _ = writeln!(
            out,
            "func {h}(a, b int64) int64 {{\n\tif b == 0 || (a == -9223372036854775808 && b == -1) {{\n\t\treturn 0\n\t}}\n\treturn a % b\n}}\n"
        );
    }

    for u in &prog.units {
        for td in &u.types {
            let tname = names.type_name(&u.name, &td.name);
            match &td.kind {
                TypeKind::Enum { variants } => {
                    let vnames: Vec<String> = variants
                        .iter()
                        .map(|v| names.variant_name(&u.name, &td.name, v))
                        .collect();
                    let max_vlen = vnames.iter().map(String::len).max().unwrap_or(0);
                    let _ = writeln!(out, "type {tname} int32\n\nconst (");
                    for (idx, vname) in vnames.iter().enumerate() {
                        let _ =
                            writeln!(out, "\t{vname:<width$} {tname} = {idx}", width = max_vlen);
                    }
                    let fname = names.enum_from_i32_name(&u.name, &td.name);
                    let _ = writeln!(
                        out,
                        ")\n\nfunc {fname}(v int32) ({tname}, bool) {{\n\tswitch v {{"
                    );
                    for (idx, vname) in vnames.iter().enumerate() {
                        let _ = writeln!(out, "\tcase {idx}:\n\t\treturn {vname}, true");
                    }
                    let _ = writeln!(out, "\tdefault:\n\t\treturn 0, false\n\t}}\n}}\n");
                }
                TypeKind::Struct { fields } => {
                    if fields.is_empty() {
                        let _ = writeln!(out, "type {tname} struct{{}}\n");
                        continue;
                    }
                    let field_names = go_field_names_in_decl(fields);
                    let max_len = fields
                        .iter()
                        .map(|f| field_names[&f.name].len())
                        .max()
                        .unwrap_or(0);
                    let _ = writeln!(out, "type {tname} struct {{");
                    for f in fields {
                        let rty = prog.resolve_type(u, &f.ty).expect("checked field type");
                        let fname = field_names[&f.name].clone();
                        let _ = writeln!(
                            out,
                            "\t{fname:<width$} {}",
                            type_name_resolved(&names, &rty),
                            width = max_len
                        );
                    }
                    let _ = writeln!(out, "}}\n");
                }
            }
        }
    }

    for u in &prog.units {
        for op in &u.ops {
            let OpBody::Native(raw_stmts) = &op.body else {
                continue;
            };
            let mut used = global_names.clone();
            let mut env = BTreeMap::new();
            let mut locals = BTreeMap::new();
            let mut params = Vec::with_capacity(op.params.len());
            for p in &op.params {
                let rty = prog.resolve_type(u, &p.ty).expect("checked param type");
                let pname = alloc_go_name(&p.name, &mut used);
                env.insert(p.name.clone(), pname.clone());
                params.push(format!("{pname} {}", type_name_resolved(&names, &rty)));
                locals.insert(pname, rty);
            }
            let stmts = rename_go_stmts(raw_stmts, &mut env, &mut used);
            let ret_rty = prog.resolve_type(u, &op.ret).expect("checked ret type");
            let _ = writeln!(
                out,
                "func {}({}) {} {{",
                names.op_name(&u.name, &op.name),
                params.join(", "),
                type_name_resolved(&names, &ret_rty)
            );
            let empty_live = BTreeSet::new();
            GoFnGen {
                prog,
                unit: u,
                names: &names,
            }
            .emit_stmts(&mut out, &stmts, &mut locals, 1, &empty_live, 0);
            if !stmts_rust_always_return(&stmts) {
                out.push_str("\tpanic(\"unreachable\")\n");
            }
            out.push_str("}\n\n");
        }
    }
    while out.ends_with("\n\n") {
        out.pop();
    }
    Ok(out)
}

fn type_name_resolved(names: &GoNameAlloc, ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "bool".to_string(),
        ResolvedType::I32 => "int32".to_string(),
        ResolvedType::I64 => "int64".to_string(),
        ResolvedType::Enum { unit, name } | ResolvedType::Struct { unit, name } => {
            names.type_name(unit, name)
        }
    }
}

struct GoFnGen<'a> {
    prog: &'a ResolvedProgram,
    unit: &'a Unit,
    names: &'a GoNameAlloc,
}

impl GoFnGen<'_> {
    fn type_name(&self, unit: &str, name: &str) -> String {
        self.names.type_name(unit, name)
    }

    fn type_for_resolved(&self, ty: &ResolvedType) -> String {
        type_name_resolved(self.names, ty)
    }

    fn variant_name(&self, unit: &str, name: &str, variant: &str) -> String {
        self.names.variant_name(unit, name, variant)
    }
    fn emit_stmts(
        &self,
        out: &mut String,
        stmts: &[Stmt],
        locals: &mut BTreeMap<String, ResolvedType>,
        indent: usize,
        live_out: &BTreeSet<String>,
        repeat_depth: usize,
    ) {
        let pad = "\t".repeat(indent);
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
                    let writes_in_rest = max_live_writes(name, rest, live_out);
                    locals.insert(name.clone(), rty.clone());
                    if !init_live && writes_in_rest == 0 {
                        continue;
                    }
                    let lname = name;
                    let gotype = self.type_for_resolved(&rty);
                    if init_live {
                        let val = self.emit_expr(expr, locals, PREC_TOP, false);
                        let _ = writeln!(out, "{pad}var {lname} {gotype} = {val}");
                    } else {
                        let _ = writeln!(out, "{pad}var {lname} {gotype}");
                    }
                }
                Stmt::Assign { name, expr, .. } => {
                    if !after.contains(name) || matches!(expr, Expr::Ident(rhs) if rhs == name) {
                        continue;
                    }
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    let _ = writeln!(out, "{pad}{name} = {val}");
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
                    let iv = format!("_cairnI{repeat_depth}");
                    let _ = writeln!(out, "{pad}for {iv} := 0; {iv} < {count}; {iv}++ {{");
                    self.emit_stmts(
                        out,
                        body,
                        &mut locals.clone(),
                        indent + 1,
                        &loop_live,
                        repeat_depth + 1,
                    );
                    let _ = writeln!(out, "{pad}}}");
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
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
                            after,
                            repeat_depth,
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
                            after,
                            repeat_depth,
                        );
                        let _ = writeln!(out, "{pad}}}");
                        break;
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let (enum_unit, enum_name) =
                        crate::check::expr_enum_type(self.prog, self.unit, scrutinee, locals)
                            .expect("checked match scrutinee is enum");
                    let sc = self.emit_expr(scrutinee, locals, PREC_TOP, false);
                    let _ = writeln!(out, "{pad}switch {sc} {{");
                    let last_idx = arms.len().saturating_sub(1);
                    for (idx, arm) in arms.iter().enumerate() {
                        let is_default = idx == last_idx
                            || arm
                                .patterns
                                .iter()
                                .any(|p| matches!(p, MatchPat::Wildcard { .. }));
                        if is_default {
                            let _ = writeln!(out, "{pad}default:");
                        } else {
                            let cases: Vec<String> = arm
                                .patterns
                                .iter()
                                .map(|pat| {
                                    match self.prog.resolve_match_pattern(
                                        self.unit, &enum_unit, &enum_name, pat,
                                    ) {
                                        Ok(Some((_, vname))) => {
                                            self.variant_name(&enum_unit, &enum_name, &vname)
                                        }
                                        _ => panic!("checked match pattern"),
                                    }
                                })
                                .collect();
                            let _ = writeln!(out, "{pad}case {}:", cases.join(", "));
                        }
                        self.emit_stmts(
                            out,
                            &arm.body,
                            &mut locals.clone(),
                            indent + 1,
                            after,
                            repeat_depth,
                        );
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
                Stmt::Return { expr, .. } => {
                    let val = self.emit_expr(expr, locals, PREC_TOP, false);
                    let _ = writeln!(out, "{pad}return {val}");
                    break;
                }
            }
        }
    }

    fn emit_enum_variant(&self, unit: &str, name: &str, variant: &str) -> String {
        self.variant_name(unit, name, variant)
    }

    fn emit_expr(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, ResolvedType>,
        parent_prec: u8,
        in_if_cond: bool,
    ) -> String {
        if let Some(n) = const_i32(expr) {
            return format!("int32({n})");
        }
        if let Some(n) = const_i64(expr) {
            return format!("int64({n})");
        }
        match expr {
            Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Expr::Int(_) | Expr::Int64(_) => {
                unreachable!("integer literals are emitted as constants before match")
            }
            Expr::Ident(name) if locals.contains_key(name) => name.clone(),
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
                    self.emit_expr(expr, locals, PREC_ATOM, !wrap && in_if_cond)
                );
                if wrap { format!("({s})") } else { s }
            }
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                let wrap = PREC_UNARY < parent_prec;
                let s = format!("-{}", self.emit_expr(expr, locals, PREC_ATOM, false));
                if wrap { format!("({s})") } else { s }
            }
            Expr::Cast { target, expr } => {
                let inner = self.emit_expr(expr, locals, PREC_TOP, false);
                match target {
                    CastTarget::I64 => format!("int64({inner})"),
                    CastTarget::I32 => format!("int32({inner})"),
                }
            }
            Expr::Binary {
                op: op @ (BinOp::Div | BinOp::Rem),
                lhs,
                rhs,
            } => {
                let is64 = crate::check::expr_is_i64(self.prog, self.unit, lhs, locals);
                let f = match (*op, is64) {
                    (BinOp::Div, true) => self.names.helper_name("cairnI64Div"),
                    (BinOp::Rem, true) => self.names.helper_name("cairnI64Rem"),
                    (BinOp::Div, false) => self.names.helper_name("cairnI32Div"),
                    (BinOp::Rem, false) => self.names.helper_name("cairnI32Rem"),
                    _ => unreachable!(),
                };
                format!(
                    "{f}({}, {})",
                    self.emit_expr(lhs, locals, PREC_TOP, false),
                    self.emit_expr(rhs, locals, PREC_TOP, false)
                )
            }
            Expr::Binary { op, lhs, rhs } => {
                let (own, lp, rp, sym) = match op {
                    BinOp::Add => (PREC_ADD, PREC_ADD, PREC_MUL, "+"),
                    BinOp::Sub => (PREC_ADD, PREC_ADD, PREC_MUL, "-"),
                    BinOp::Mul => (PREC_MUL, PREC_MUL, PREC_UNARY, "*"),
                    BinOp::Or => (PREC_OR, PREC_OR, PREC_AND, "||"),
                    BinOp::And => (PREC_AND, PREC_AND, PREC_CMP, "&&"),
                    BinOp::Eq => (PREC_CMP, PREC_CMP, PREC_CMP + 1, "=="),
                    BinOp::Ne => (PREC_CMP, PREC_CMP, PREC_CMP + 1, "!="),
                    BinOp::Lt => (PREC_CMP, PREC_CMP, PREC_CMP + 1, "<"),
                    BinOp::Le => (PREC_CMP, PREC_CMP, PREC_CMP + 1, "<="),
                    BinOp::Gt => (PREC_CMP, PREC_CMP, PREC_CMP + 1, ">"),
                    BinOp::Ge => (PREC_CMP, PREC_CMP, PREC_CMP + 1, ">="),
                    BinOp::Div | BinOp::Rem => unreachable!(),
                };
                let wrap = own < parent_prec;
                let cc = !wrap && in_if_cond;
                let lhs_s = self.emit_expr(lhs, locals, lp, cc);
                let rhs_s = self.emit_expr(rhs, locals, rp, cc);
                let tight = !wrap
                    && ((matches!(op, BinOp::Mul) && parent_prec > 0)
                        || (matches!(op, BinOp::Add | BinOp::Sub)
                            && matches!(parent_prec, PREC_CMP | PREC_CMP_RHS)));
                let s = if tight {
                    format!("{lhs_s}{sym}{rhs_s}")
                } else {
                    format!("{lhs_s} {sym} {rhs_s}")
                };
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
                format!(
                    "{}({})",
                    self.names.op_name(owner, &target.name),
                    rendered.join(", ")
                )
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
                let field_names = go_field_names_in_decl(decls);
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
                            field_names[&fd.name],
                            self.emit_expr(fe, locals, PREC_TOP, false)
                        )
                    })
                    .collect();
                let lit = format!("{}{{{}}}", self.type_name(owner, name), inits.join(", "));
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
                let fname = crate::check::expr_struct_type(self.prog, self.unit, base, locals)
                    .map(|(owner, sname)| go_field_name_for(self.prog, &owner, &sname, field))
                    .unwrap_or_else(|| go_field_name(field));
                format!(
                    "{}.{}",
                    self.emit_expr(base, locals, PREC_ATOM, in_if_cond),
                    fname
                )
            }
        }
    }
}
