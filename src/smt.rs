//! Pure std-only `QF_BV` SMT-LIB2 verifier backend (`z3` / `bitwuzla`).
//!
//! Translates pure native Cairn ops (including helper `op` calls, bounded
//! `repeat N`, `if`/`else`, local reassignment, closed enums, flat structs,
//! and exact 32-bit wrapping/total arithmetic) into linear-size SSA `QF_BV`
//! SMT-LIB2 queries. Proves every `rule when <cond> => <assert>` over the
//! entire `2^32` signed bit-vector domain (UNSAT) or extracts a concrete
//! counterexample witness (SAT).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::ast::*;
use crate::check::{ResolvedProgram, ResolvedType};

/// Available external SMT-LIB2 solver binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtSolver {
    pub name: &'static str,
    pub path: PathBuf,
}

/// Locate an installed SMT solver (`z3` or `bitwuzla`), respecting
/// `CAIRN_DISABLE_SMT=1` and `CAIRN_SMT_BIN`.
pub fn find_smt_solver() -> Option<SmtSolver> {
    if std::env::var("CAIRN_DISABLE_SMT")
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"))
    {
        return None;
    }
    if let Ok(explicit) = std::env::var("CAIRN_SMT_BIN") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            let name = if p
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|s| s.contains("bitwuzla"))
            {
                "bitwuzla"
            } else {
                "z3"
            };
            return Some(SmtSolver { name, path: p });
        }
    }
    for (name, candidates) in [
        (
            "z3",
            vec![
                PathBuf::from("z3"),
                PathBuf::from("/opt/homebrew/bin/z3"),
                PathBuf::from("/usr/local/bin/z3"),
                PathBuf::from("/usr/bin/z3"),
            ],
        ),
        (
            "bitwuzla",
            vec![
                PathBuf::from("bitwuzla"),
                PathBuf::from("/opt/homebrew/bin/bitwuzla"),
                PathBuf::from("/usr/local/bin/bitwuzla"),
                PathBuf::from("/usr/bin/bitwuzla"),
            ],
        ),
    ] {
        for cand in candidates {
            if let Some(found) = resolve_executable(&cand) {
                return Some(SmtSolver { name, path: found });
            }
        }
        if let Ok(home) = std::env::var("HOME") {
            let local = PathBuf::from(home).join(".local/bin").join(name);
            if local.is_file() {
                return Some(SmtSolver { name, path: local });
            }
        }
    }
    None
}

fn resolve_executable(cmd: &Path) -> Option<PathBuf> {
    if cmd.components().count() > 1 {
        return cmd.is_file().then(|| cmd.to_path_buf());
    }
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let full = dir.join(cmd);
        if full.is_file() {
            return Some(full);
        }
    }
    None
}

/// True when `op` and all its transitive callees are pure native ops with no
/// runtime ordering/require trace clauses (making `op` 100% SMT-verifiable).
pub fn op_is_smt_eligible(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    if !matches!(op.body, OpBody::Native(_)) {
        return false;
    }
    if op_has_runtime_trace_clauses(&op.traces) {
        return false;
    }
    let mut visited = BTreeSet::new();
    callees_all_native(prog, unit, op, &mut visited)
}

fn op_has_runtime_trace_clauses(clauses: &[TraceClause]) -> bool {
    clauses.iter().any(|c| match c {
        TraceClause::Forbid { target, .. } => target != "io",
        TraceClause::Require { .. } | TraceClause::Order { .. } => true,
        TraceClause::When { clauses, .. } => op_has_runtime_trace_clauses(clauses),
    })
}

fn callees_all_native(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    visited: &mut BTreeSet<String>,
) -> bool {
    let q = format!("{}.{}", unit.name, op.name);
    if !visited.insert(q) {
        return true;
    }
    let OpBody::Native(stmts) = &op.body else {
        return false;
    };
    let mut callees = Vec::new();
    collect_stmts_callees(stmts, &mut callees);
    for callee_name in callees {
        let Some(target_q) = prog.resolve_callee(unit, &callee_name) else {
            return false;
        };
        let Some(target_op) = prog.find_op(&target_q) else {
            return false;
        };
        let (owner_name, _) = &prog.op_index[&target_q];
        let Some(owner_unit) = prog.units.iter().find(|u| &u.name == owner_name) else {
            return false;
        };
        if !callees_all_native(prog, owner_unit, target_op, visited) {
            return false;
        }
    }
    true
}

fn collect_stmts_callees(stmts: &[Stmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                collect_expr_callees(expr, out);
            }
            Stmt::Repeat { body, .. } => collect_stmts_callees(body, out),
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_callees(cond, out);
                collect_stmts_callees(then_body, out);
                collect_stmts_callees(else_body, out);
            }
        }
    }
}

fn collect_expr_callees(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Bool(_) | Expr::Int(_) | Expr::Ident(_) => {}
        Expr::Unary { expr, .. } | Expr::Field { base: expr, .. } => {
            collect_expr_callees(expr, out)
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_callees(lhs, out);
            collect_expr_callees(rhs, out);
        }
        Expr::Call { callee, args } => {
            out.push(callee.clone());
            for a in args {
                collect_expr_callees(a, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, e) in fields {
                collect_expr_callees(e, out);
            }
        }
    }
}

/// Summary of an SMT verification pass across a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtReport {
    pub solver_name: &'static str,
    pub proved_ops: usize,
    pub proved_rules: usize,
}

/// Verify every SMT-eligible op's rules in `prog` over the full `2^32` domain.
pub fn verify_program_smt(prog: &ResolvedProgram, solver: &SmtSolver) -> Result<SmtReport, String> {
    let mut proved_ops = 0usize;
    let mut proved_rules = 0usize;
    for unit in &prog.units {
        for op in &unit.ops {
            if !op_is_smt_eligible(prog, unit, op) {
                continue;
            }
            if op.rules.is_empty() {
                proved_ops += 1;
                continue;
            }
            verify_op_smt(prog, unit, op, solver)?;
            proved_ops += 1;
            proved_rules += op.rules.len();
        }
    }
    Ok(SmtReport {
        solver_name: solver.name,
        proved_ops,
        proved_rules,
    })
}

#[derive(Debug, Clone)]
enum SmtVal {
    Bool(String),
    I32(String),
    Enum {
        unit: String,
        name: String,
        sym: String,
    },
    Struct {
        unit: String,
        name: String,
        fields: BTreeMap<String, SmtVal>,
    },
}

impl SmtVal {
    fn as_scalar(&self) -> &str {
        match self {
            SmtVal::Bool(s) | SmtVal::I32(s) | SmtVal::Enum { sym: s, .. } => s,
            SmtVal::Struct { .. } => panic!("expected scalar SMT value"),
        }
    }
}

struct SmtBuilder<'a> {
    prog: &'a ResolvedProgram,
    decls: String,
    next_id: usize,
}

impl<'a> SmtBuilder<'a> {
    fn new(prog: &'a ResolvedProgram) -> Self {
        Self {
            prog,
            decls: String::new(),
            next_id: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("_{prefix}_{id}")
    }

    fn def_bool(&mut self, expr: &str) -> String {
        if expr == "true" || expr == "false" {
            return expr.to_string();
        }
        let n = self.fresh("b");
        let _ = writeln!(self.decls, "(define-fun {n} () Bool {expr})");
        n
    }

    fn def_bv32(&mut self, expr: &str) -> String {
        let n = self.fresh("v");
        let _ = writeln!(self.decls, "(define-fun {n} () (_ BitVec 32) {expr})");
        n
    }

    fn bv32_const(v: i32) -> String {
        format!("#x{:08x}", v as u32)
    }

    fn default_val(&mut self, ty: &ResolvedType) -> SmtVal {
        match ty {
            ResolvedType::Bool => SmtVal::Bool("false".to_string()),
            ResolvedType::I32 => SmtVal::I32("#x00000000".to_string()),
            ResolvedType::Enum { unit, name } => SmtVal::Enum {
                unit: unit.clone(),
                name: name.clone(),
                sym: "#x00000000".to_string(),
            },
            ResolvedType::Struct { unit, name } => {
                let u = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == unit)
                    .expect("unit");
                let fdecls = self.prog.struct_fields(u, name).expect("struct fields");
                let mut fields = BTreeMap::new();
                for fd in fdecls {
                    let fty = self.prog.resolve_type(u, &fd.ty).expect("field ty");
                    fields.insert(fd.name.clone(), self.default_val(&fty));
                }
                SmtVal::Struct {
                    unit: unit.clone(),
                    name: name.clone(),
                    fields,
                }
            }
        }
    }

    fn ite_val(&mut self, cond: &str, t: &SmtVal, e: &SmtVal) -> SmtVal {
        if cond == "true" {
            return t.clone();
        }
        if cond == "false" {
            return e.clone();
        }
        match (t, e) {
            (SmtVal::Bool(a), SmtVal::Bool(b)) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::Bool(self.def_bool(&format!("(ite {cond} {a} {b})")))
            }
            (SmtVal::I32(a), SmtVal::I32(b)) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::I32(self.def_bv32(&format!("(ite {cond} {a} {b})")))
            }
            (SmtVal::Enum { unit, name, sym: a }, SmtVal::Enum { sym: b, .. }) => {
                if a == b {
                    return t.clone();
                }
                SmtVal::Enum {
                    unit: unit.clone(),
                    name: name.clone(),
                    sym: self.def_bv32(&format!("(ite {cond} {a} {b})")),
                }
            }
            (
                SmtVal::Struct {
                    unit,
                    name,
                    fields: fa,
                },
                SmtVal::Struct { fields: fb, .. },
            ) => {
                let mut merged = BTreeMap::new();
                for (k, va) in fa {
                    let vb = &fb[k];
                    merged.insert(k.clone(), self.ite_val(cond, va, vb));
                }
                SmtVal::Struct {
                    unit: unit.clone(),
                    name: name.clone(),
                    fields: merged,
                }
            }
            _ => panic!("mismatched SMT types in ite"),
        }
    }

    fn eq_val(&mut self, a: &SmtVal, b: &SmtVal) -> String {
        match (a, b) {
            (SmtVal::Struct { fields: fa, .. }, SmtVal::Struct { fields: fb, .. }) => {
                let mut parts = Vec::with_capacity(fa.len());
                for (k, va) in fa {
                    parts.push(self.eq_val(va, &fb[k]));
                }
                if parts.is_empty() {
                    "true".to_string()
                } else {
                    self.def_bool(&format!("(and {})", parts.join(" ")))
                }
            }
            _ => self.def_bool(&format!("(= {} {})", a.as_scalar(), b.as_scalar())),
        }
    }

    fn eval_expr(&mut self, unit: &Unit, env: &BTreeMap<String, SmtVal>, expr: &Expr) -> SmtVal {
        match expr {
            Expr::Bool(b) => SmtVal::Bool(if *b { "true" } else { "false" }.to_string()),
            Expr::Int(v) => SmtVal::I32(Self::bv32_const(*v)),
            Expr::Ident(name) => {
                if let Some(v) = env.get(name) {
                    return v.clone();
                }
                if let Some((tname, disc)) = self.prog.resolve_variant(unit, name) {
                    let owner = match self
                        .prog
                        .resolve_type(unit, &TypeRef::Named(tname.clone()))
                    {
                        Ok(ResolvedType::Enum { unit: u, .. }) => u,
                        _ => unit.name.clone(),
                    };
                    return SmtVal::Enum {
                        unit: owner,
                        name: tname,
                        sym: Self::bv32_const(disc),
                    };
                }
                panic!("unresolved ident `{name}` in SMT encoder")
            }
            Expr::Unary { op: UnOp::Not, expr } => {
                let v = self.eval_expr(unit, env, expr);
                SmtVal::Bool(self.def_bool(&format!("(not {})", v.as_scalar())))
            }
            Expr::Unary { op: UnOp::Neg, expr } => {
                let v = self.eval_expr(unit, env, expr);
                SmtVal::I32(self.def_bv32(&format!("(bvneg {})", v.as_scalar())))
            }
            Expr::Binary { op, lhs, rhs } => {
                let lv = self.eval_expr(unit, env, lhs);
                let rv = self.eval_expr(unit, env, rhs);
                match op {
                    BinOp::Eq => SmtVal::Bool(self.eq_val(&lv, &rv)),
                    BinOp::Ne => {
                        let eq = self.eq_val(&lv, &rv);
                        SmtVal::Bool(self.def_bool(&format!("(not {eq})")))
                    }
                    BinOp::Lt => SmtVal::Bool(
                        self.def_bool(&format!("(bvslt {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Le => SmtVal::Bool(
                        self.def_bool(&format!("(bvsle {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Gt => SmtVal::Bool(
                        self.def_bool(&format!("(bvsgt {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Ge => SmtVal::Bool(
                        self.def_bool(&format!("(bvsge {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::And => SmtVal::Bool(
                        self.def_bool(&format!("(and {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Or => SmtVal::Bool(
                        self.def_bool(&format!("(or {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Add => SmtVal::I32(
                        self.def_bv32(&format!("(bvadd {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Sub => SmtVal::I32(
                        self.def_bv32(&format!("(bvsub {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Mul => SmtVal::I32(
                        self.def_bv32(&format!("(bvmul {} {})", lv.as_scalar(), rv.as_scalar())),
                    ),
                    BinOp::Div => {
                        let (l, r) = (lv.as_scalar(), rv.as_scalar());
                        SmtVal::I32(self.def_bv32(&format!(
                            "(ite (= {r} #x00000000) #x00000000 (ite (and (= {l} #x80000000) (= {r} #xffffffff)) #x80000000 (bvsdiv {l} {r})))"
                        )))
                    }
                    BinOp::Rem => {
                        let (l, r) = (lv.as_scalar(), rv.as_scalar());
                        SmtVal::I32(self.def_bv32(&format!(
                            "(ite (or (= {r} #x00000000) (and (= {l} #x80000000) (= {r} #xffffffff))) #x00000000 (bvsrem {l} {r}))"
                        )))
                    }
                }
            }
            Expr::Call { callee, args } => {
                let q = self.prog.resolve_callee(unit, callee).expect("callee");
                let target_op = self.prog.find_op(&q).expect("target op");
                let (owner_name, _) = &self.prog.op_index[&q];
                let owner_unit = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner_name)
                    .expect("owner unit");
                let mut call_env = BTreeMap::new();
                for (p, a) in target_op.params.iter().zip(args) {
                    let av = self.eval_expr(unit, env, a);
                    call_env.insert(p.name.clone(), av);
                }
                self.eval_op_body(owner_unit, target_op, call_env)
            }
            Expr::StructLit { name, fields } => {
                let owner = self
                    .prog
                    .struct_owner(unit, name)
                    .expect("struct owner")
                    .to_string();
                let mut fmap = BTreeMap::new();
                for (fname, fexpr) in fields {
                    fmap.insert(fname.clone(), self.eval_expr(unit, env, fexpr));
                }
                SmtVal::Struct {
                    unit: owner,
                    name: name.clone(),
                    fields: fmap,
                }
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && !env.contains_key(tname)
                    && let Some((resolved_t, disc)) =
                        self.prog.resolve_variant(unit, &format!("{tname}.{field}"))
                {
                    let owner = match self
                        .prog
                        .resolve_type(unit, &TypeRef::Named(resolved_t.clone()))
                    {
                        Ok(ResolvedType::Enum { unit: u, .. }) => u,
                        _ => unit.name.clone(),
                    };
                    return SmtVal::Enum {
                        unit: owner,
                        name: resolved_t,
                        sym: Self::bv32_const(disc),
                    };
                }
                let bv = self.eval_expr(unit, env, base);
                match bv {
                    SmtVal::Struct { fields, .. } => fields[field].clone(),
                    _ => panic!("field projection on non-struct in SMT encoder"),
                }
            }
        }
    }

    fn eval_op_body(
        &mut self,
        unit: &Unit,
        op: &OpDecl,
        mut env: BTreeMap<String, SmtVal>,
    ) -> SmtVal {
        let ret_ty = self.prog.resolve_type(unit, &op.ret).expect("ret ty");
        let mut ret_val = self.default_val(&ret_ty);
        let mut returned = "false".to_string();
        let OpBody::Native(stmts) = &op.body else {
            panic!("non-native op in SMT encoder");
        };
        self.exec_stmts(unit, stmts, &mut env, &mut returned, &mut ret_val);
        ret_val
    }

    fn exec_stmts(
        &mut self,
        unit: &Unit,
        stmts: &[Stmt],
        env: &mut BTreeMap<String, SmtVal>,
        returned: &mut String,
        ret_val: &mut SmtVal,
    ) {
        for stmt in stmts {
            if returned == "true" {
                break;
            }
            match stmt {
                Stmt::Let { name, expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { name, expr, .. } => {
                    let new_v = self.eval_expr(unit, env, expr);
                    let active = if returned == "false" {
                        "true".to_string()
                    } else {
                        self.def_bool(&format!("(not {returned})"))
                    };
                    let old_v = env[name].clone();
                    let merged = self.ite_val(&active, &new_v, &old_v);
                    env.insert(name.clone(), merged);
                }
                Stmt::Return { expr, .. } => {
                    let v = self.eval_expr(unit, env, expr);
                    let active = if returned == "false" {
                        "true".to_string()
                    } else {
                        self.def_bool(&format!("(not {returned})"))
                    };
                    *ret_val = self.ite_val(&active, &v, ret_val);
                    *returned = "true".to_string();
                }
                Stmt::Repeat { count, body, .. } => {
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    for _ in 0..*count {
                        let mut loop_env = env.clone();
                        self.exec_stmts(unit, body, &mut loop_env, returned, ret_val);
                        for k in &outer_keys {
                            if let Some(v) = loop_env.get(k) {
                                env.insert(k.clone(), v.clone());
                            }
                        }
                    }
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let c = self.eval_expr(unit, env, cond).as_scalar().to_string();
                    let outer_keys: Vec<String> = env.keys().cloned().collect();

                    let mut t_env = env.clone();
                    let mut t_ret = returned.clone();
                    let mut t_val = ret_val.clone();
                    self.exec_stmts(unit, then_body, &mut t_env, &mut t_ret, &mut t_val);

                    let mut e_env = env.clone();
                    let mut e_ret = returned.clone();
                    let mut e_val = ret_val.clone();
                    self.exec_stmts(unit, else_body, &mut e_env, &mut e_ret, &mut e_val);

                    for k in &outer_keys {
                        let tv = &t_env[k];
                        let ev = &e_env[k];
                        let merged = self.ite_val(&c, tv, ev);
                        env.insert(k.clone(), merged);
                    }
                    *ret_val = self.ite_val(&c, &t_val, &e_val);
                    *returned = if t_ret == "true" && e_ret == "true" {
                        "true".to_string()
                    } else if t_ret == "false" && e_ret == "false" {
                        "false".to_string()
                    } else {
                        self.def_bool(&format!("(ite {c} {t_ret} {e_ret})"))
                    };
                }
            }
        }
    }
}

fn declare_param(
    prog: &ResolvedProgram,
    unit: &Unit,
    prefix: &str,
    ty: &ResolvedType,
    decls: &mut String,
    leaves: &mut Vec<(String, String, ResolvedType)>,
) -> SmtVal {
    match ty {
        ResolvedType::Bool => {
            let sym = format!("p_{prefix}");
            let _ = writeln!(decls, "(declare-const {sym} Bool)");
            leaves.push((prefix.to_string(), sym.clone(), ResolvedType::Bool));
            SmtVal::Bool(sym)
        }
        ResolvedType::I32 => {
            let sym = format!("p_{prefix}");
            let _ = writeln!(decls, "(declare-const {sym} (_ BitVec 32))");
            leaves.push((prefix.to_string(), sym.clone(), ResolvedType::I32));
            SmtVal::I32(sym)
        }
        ResolvedType::Enum {
            unit: eunit,
            name: ename,
        } => {
            let sym = format!("p_{prefix}");
            let u = prog.units.iter().find(|u| &u.name == eunit).unwrap_or(unit);
            let vs = prog.enum_variants(u, ename).expect("enum variants");
            let _ = writeln!(decls, "(declare-const {sym} (_ BitVec 32))");
            let _ = writeln!(
                decls,
                "(assert (and (bvsge {sym} #x00000000) (bvslt {sym} #x{:08x})))",
                vs.len() as u32
            );
            leaves.push((prefix.to_string(), sym.clone(), ty.clone()));
            SmtVal::Enum {
                unit: eunit.clone(),
                name: ename.clone(),
                sym,
            }
        }
        ResolvedType::Struct {
            unit: sunit,
            name: sname,
        } => {
            let u = prog.units.iter().find(|u| &u.name == sunit).unwrap_or(unit);
            let fdecls = prog.struct_fields(u, sname).expect("struct fields");
            let mut fields = BTreeMap::new();
            for fd in fdecls {
                let fty = prog.resolve_type(u, &fd.ty).expect("field ty");
                let fp = format!("{prefix}__{}", fd.name);
                let fv = declare_param(prog, u, &fp, &fty, decls, leaves);
                fields.insert(fd.name.clone(), fv);
            }
            SmtVal::Struct {
                unit: sunit.clone(),
                name: sname.clone(),
                fields,
            }
        }
    }
}

fn collect_val_leaves(prefix: &str, val: &SmtVal, out: &mut Vec<(String, String)>) {
    match val {
        SmtVal::Bool(s) | SmtVal::I32(s) | SmtVal::Enum { sym: s, .. } => {
            out.push((prefix.to_string(), s.clone()));
        }
        SmtVal::Struct { fields, .. } => {
            for (k, v) in fields {
                collect_val_leaves(&format!("{prefix}.{k}"), v, out);
            }
        }
    }
}

fn verify_op_smt(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    solver: &SmtSolver,
) -> Result<(), String> {
    let mut header = String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n");
    let mut param_leaves = Vec::new();
    let mut env = BTreeMap::new();
    for p in &op.params {
        let pty = prog.resolve_type(unit, &p.ty).expect("param ty");
        let pval = declare_param(prog, unit, &p.name, &pty, &mut header, &mut param_leaves);
        env.insert(p.name.clone(), pval);
    }
    let mut builder = SmtBuilder::new(prog);
    let out_val = builder.eval_op_body(unit, op, env.clone());
    env.insert("out".to_string(), out_val.clone());

    let mut rule_checks = Vec::with_capacity(op.rules.len());
    for r in &op.rules {
        let when_sym = builder.eval_expr(unit, &env, &r.when).as_scalar().to_string();
        let assert_sym = builder
            .eval_expr(unit, &env, &r.assert)
            .as_scalar()
            .to_string();
        rule_checks.push((r.span.line, when_sym, assert_sym));
    }

    let mut out_leaves = Vec::new();
    collect_val_leaves("out", &out_val, &mut out_leaves);

    for (idx, (line, when_sym, assert_sym)) in rule_checks.iter().enumerate() {
        let mut script = String::with_capacity(header.len() + builder.decls.len() + 256);
        script.push_str(&header);
        script.push_str(&builder.decls);
        let _ = writeln!(script, "(assert (and {when_sym} (not {assert_sym})))");
        script.push_str("(check-sat)\n");
        let mut get_syms: Vec<String> = param_leaves.iter().map(|(_, s, _)| s.clone()).collect();
        for (_, s) in &out_leaves {
            get_syms.push(s.clone());
        }
        if !get_syms.is_empty() {
            let _ = writeln!(script, "(get-value ({}))", get_syms.join(" "));
        }
        let output = run_smt_solver(solver, &script).map_err(|e| {
            format!(
                "{e} (while verifying `{}.{}` rule #{idx} at line {line})",
                unit.name, op.name
            )
        })?;
        let first_line = output.lines().next().unwrap_or("").trim();
        match first_line {
            "unsat" => {}
            "sat" => {
                let witness = format_witness(&output, &param_leaves, &out_leaves);
                return Err(format!(
                    "VERIFICATION FAILED (no artifact or proof emitted):\n\n\
                     COUNTEREXAMPLE: rule #{idx} violated (line {line}, SMT QF_BV / {})\n  \
                     op: {}.{}\n  \
                     domain: smt_qfbv (full 2^32 bit-vector domain)\n{witness}",
                    solver.name, unit.name, op.name
                ));
            }
            other => {
                return Err(format!(
                    "SMT solver `{}` returned `{other}` for `{}.{}` rule #{idx}:\n{output}",
                    solver.name, unit.name, op.name
                ));
            }
        }
    }
    Ok(())
}

fn run_smt_solver(solver: &SmtSolver, script: &str) -> Result<String, String> {
    let mut cmd = Command::new(&solver.path);
    if solver.name == "bitwuzla" {
        cmd.args(["--smt2", "--produce-models"]);
    } else {
        cmd.args(["-in", "-T:15"]);
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to launch SMT solver `{}`: {e}", solver.path.display()))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(script.as_bytes())
            .map_err(|e| format!("failed writing SMT query: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("SMT solver wait failed: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let first = stdout.lines().next().unwrap_or("").trim();
    if first == "unsat" || first == "sat" {
        return Ok(stdout);
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    Err(format!(
        "SMT solver `{}` failed (status {:?}): {stdout} {stderr}",
        solver.name,
        out.status.code()
    ))
}

fn format_witness(
    stdout: &str,
    params: &[(String, String, ResolvedType)],
    outs: &[(String, String)],
) -> String {
    let mut vals: BTreeMap<String, String> = BTreeMap::new();
    for line in stdout.lines().skip(1) {
        let trimmed = line.trim().trim_matches(|c| c == '(' || c == ')');
        let mut parts = trimmed.split_whitespace();
        if let (Some(k), Some(v)) = (parts.next(), parts.next()) {
            vals.insert(k.to_string(), decode_smt_atom(v));
        }
    }
    let mut s = String::new();
    for (label, sym, _) in params {
        let v = vals.get(sym).map_or("?", String::as_str);
        let _ = writeln!(s, "  param {} = {v}", label.replace("__", "."));
    }
    for (label, sym) in outs {
        let v = vals.get(sym).map_or("?", String::as_str);
        let _ = writeln!(s, "  {label} = {v}");
    }
    s
}

fn decode_smt_atom(raw: &str) -> String {
    let clean = raw.trim_matches(|c| c == '(' || c == ')');
    if let Some(hex) = clean.strip_prefix("#x")
        && let Ok(u) = u32::from_str_radix(hex, 16)
    {
        return (u as i32).to_string();
    }
    if let Some(bin) = clean.strip_prefix("#b")
        && let Ok(u) = u32::from_str_radix(bin, 2)
    {
        return (u as i32).to_string();
    }
    clean.to_string()
}
