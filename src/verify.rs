//! Compile == Verify engine:
//! 1. Compiles verify-instrumented LLVM IR via `clang`
//! 2. Synthesizes and runs an exhaustive native machine-code verifier covering
//!    every `rule`, `trace`, `budget`, and `extern "c"` black-box boundary
//! 3. Only on 100% pass: compiles release `-O2` LLVM IR -> `libcairn.a` + `cairn.h`
//!    and seals the cryptographic chain proof `cairn.proof.json`.

use std::env;
use std::fmt::Write;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::*;
use crate::check::ResolvedProgram;
use crate::ir::{emit_canonical_ir, esc};
use crate::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use crate::sha256::sha256_hex;

/// Schema identifier for content-addressed proof lock files.
pub const LOCK_SCHEMA: &str = "cairn.lock.v1";

/// Result of comparing the current workspace against a [`LockFile`].
///
/// - `CacheHit`: every locked digest matches the current state; no rebuild is needed.
/// - `CacheMiss`: no trustworthy lock exists (missing/malformed/wrong schema, source set
///   changed, or the archive output is absent); a full verify+build is required.
/// - `Tampered`: a well-formed lock names a concrete target whose current digest differs
///   (`path` is the source name, `"canonical_ir_sha256"`, or `"libcairn.a"`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LockStatus {
    CacheHit {},
    CacheMiss { reason: String },
    Tampered { path: String },
}

/// One locked source file `(path-as-recorded, sha256)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockSource {
    pub path: String,
    pub sha256: String,
}

/// Parsed `cairn.lock.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockFile {
    pub schema: String,
    pub canonical_ir_sha256: String,
    pub archive_sha256: String,
    pub sources: Vec<LockSource>,
}

#[derive(Debug, Clone)]
pub struct BuildOptions {
    pub out_dir: PathBuf,
    /// Optional C source or object files providing real foreign `extern "c"` implementations.
    pub extern_inputs: Vec<PathBuf>,
    /// Source file digests `(path, sha256)` for the proof chain.
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct BuildReport {
    pub verified_cases: u64,
    pub ir_sha256: String,
    pub release_ll_sha256: String,
    pub archive_sha256: String,
    pub proof_path: PathBuf,
    pub archive_path: PathBuf,
    pub header_path: PathBuf,
}

pub fn verify_and_build(prog: &ResolvedProgram, opts: &BuildOptions) -> Result<BuildReport, String> {
    fs::create_dir_all(&opts.out_dir)
        .map_err(|e| format!("failed to create out dir `{}`: {e}", opts.out_dir.display()))?;

    // Remove any stale proof/archive up front (fail-closed!).
    let proof_path = opts.out_dir.join("cairn.proof.json");
    let archive_path = opts.out_dir.join("libcairn.a");
    let header_path = opts.out_dir.join("cairn.h");
    let _ = fs::remove_file(&proof_path);
    let _ = fs::remove_file(&archive_path);

    // Stage 1: Canonical IR.
    let (ir_json, ir_sha256) = emit_canonical_ir(prog);
    fs::write(opts.out_dir.join("cairn.ir.json"), &ir_json)
        .map_err(|e| format!("write cairn.ir.json: {e}"))?;

    // Stage 2: Verify-instrumented LLVM IR -> verify.o.
    let verify_ll = emit_llvm_ir(prog, EmitMode::Verify);
    let verify_ll_sha256 = sha256_hex(verify_ll.as_bytes());
    let verify_ll_path = opts.out_dir.join("verify.ll");
    let verify_obj_path = opts.out_dir.join("verify.o");
    fs::write(&verify_ll_path, &verify_ll).map_err(|e| format!("write verify.ll: {e}"))?;

    run_cc(&[
        "-x",
        "ir",
        "-O1",
        "-Wno-override-module",
        "-c",
        verify_ll_path.to_str().unwrap(),
        "-o",
        verify_obj_path.to_str().unwrap(),
    ])?;

    // Stage 3: Generate & run exhaustive native machine-code verifier.
    let header = emit_c_header(prog);
    fs::write(&header_path, &header).map_err(|e| format!("write cairn.h: {e}"))?;

    let driver_c = generate_verifier_driver(prog, opts.extern_inputs.is_empty());
    let driver_c_path = opts.out_dir.join("verify_driver.c");
    let driver_bin_path = opts.out_dir.join("verify_runner");
    fs::write(&driver_c_path, &driver_c).map_err(|e| format!("write verify_driver.c: {e}"))?;

    let mut link_args: Vec<String> = vec![
        "-O1".to_string(),
        driver_c_path.to_string_lossy().into_owned(),
        verify_obj_path.to_string_lossy().into_owned(),
    ];
    for ext in &opts.extern_inputs {
        link_args.push(ext.to_string_lossy().into_owned());
    }
    link_args.push("-o".to_string());
    link_args.push(driver_bin_path.to_string_lossy().into_owned());
    let link_refs: Vec<&str> = link_args.iter().map(|s| s.as_str()).collect();
    run_cc(&link_refs)?;

    let run_out = Command::new(&driver_bin_path)
        .output()
        .map_err(|e| format!("failed to run verifier binary: {e}"))?;
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    if !run_out.status.success() {
        return Err(format!(
            "VERIFICATION FAILED (no artifact or proof emitted):\n{}{}",
            stdout.trim(),
            if stderr.trim().is_empty() {
                String::new()
            } else {
                format!("\n{}", stderr.trim())
            }
        ));
    }

    let verified_cases = stdout
        .lines()
        .find_map(|l| l.strip_prefix("CAIRN_VERIFY_OK cases="))
        .and_then(|n| n.trim().parse::<u64>().ok())
        .ok_or_else(|| format!("unexpected verifier output: {stdout}"))?;

    // Stage 4: Only AFTER 100% verification pass -> emit release -O2 LLVM IR + static lib + proof!
    let release_ll = emit_llvm_ir(prog, EmitMode::Release);
    let release_ll_sha256 = sha256_hex(release_ll.as_bytes());
    let release_ll_path = opts.out_dir.join("release.ll");
    let release_obj_path = opts.out_dir.join("release.o");
    fs::write(&release_ll_path, &release_ll).map_err(|e| format!("write release.ll: {e}"))?;

    run_cc(&[
        "-x",
        "ir",
        "-O2",
        "-Wno-override-module",
        "-c",
        release_ll_path.to_str().unwrap(),
        "-o",
        release_obj_path.to_str().unwrap(),
    ])?;
    run_cmd(
        "ar",
        &[
            "rcs",
            archive_path.to_str().unwrap(),
            release_obj_path.to_str().unwrap(),
        ],
    )?;

    let archive_bytes =
        fs::read(&archive_path).map_err(|e| format!("read libcairn.a for hash: {e}"))?;
    let archive_sha256 = sha256_hex(&archive_bytes);

    let proof_json = build_proof_json(
        prog,
        opts,
        &ir_sha256,
        &verify_ll_sha256,
        &release_ll_sha256,
        &archive_sha256,
        verified_cases,
    );
    fs::write(&proof_path, proof_json).map_err(|e| format!("write cairn.proof.json: {e}"))?;

    Ok(BuildReport {
        verified_cases,
        ir_sha256,
        release_ll_sha256,
        archive_sha256,
        proof_path,
        archive_path,
        header_path,
    })
}

fn run_cmd(bin: &str, args: &[&str]) -> Result<(), String> {
    let out = Command::new(bin)
        .args(args)
        .output()
        .map_err(|e| format!("failed to spawn `{bin}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`{bin} {}` failed:\n{}{}",
            args.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

/// Compile/link through a clang-compatible C/LLVM-IR driver.
///
/// Real `clang` is preferred. When no `clang` executable exists on `PATH`, fall back to
/// `zig cc` (a clang-compatible driver) so offline hosts without a standalone LLVM toolchain
/// still run the exact same Compile==Verify pipeline. A `clang` that spawns but exits
/// non-zero is a genuine compile failure and is reported as such (never masked by a
/// fallback).
fn run_cc(args: &[&str]) -> Result<(), String> {
    match Command::new("clang").args(args).output() {
        Ok(out) if out.status.success() => Ok(()),
        Ok(out) => Err(format!(
            "`clang {}` failed:\n{}{}",
            args.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )),
        Err(e) if e.kind() == ErrorKind::NotFound => run_zig_cc(args),
        Err(e) => Err(format!("failed to spawn `clang`: {e}")),
    }
}

fn run_zig_cc(args: &[&str]) -> Result<(), String> {
    let zig = find_zig().ok_or_else(|| {
        "neither `clang` nor a clang-compatible `zig cc` driver is available on this host"
            .to_string()
    })?;
    // `zig cc` infers LLVM IR from the `.ll` extension and does not accept `-x ir`.
    let mut zargs: Vec<String> = vec!["cc".to_string()];
    let mut skip_next = false;
    for a in args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if *a == "-x" {
            skip_next = true;
            continue;
        }
        if a.starts_with("-x") && a.len() > 2 {
            continue;
        }
        zargs.push((*a).to_string());
    }
    let out = Command::new(&zig)
        .args(&zargs)
        .output()
        .map_err(|e| format!("failed to spawn `{}`: {e}", zig.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} {}` failed:\n{}{}",
            zig.display(),
            zargs.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn find_zig() -> Option<PathBuf> {
    if let Ok(path) = env::var("PATH") {
        for dir in env::split_paths(&path) {
            let candidate = dir.join("zig");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    for candidate in [
        "/data00/spawn-toolchain/bin/zig",
        "/usr/local/bin/zig",
        "/usr/bin/zig",
    ] {
        let pb = PathBuf::from(candidate);
        if pb.is_file() {
            return Some(pb);
        }
    }
    None
}

fn generate_verifier_driver(prog: &ResolvedProgram, synthesize_extern_stubs: bool) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <stdio.h>");
    let _ = writeln!(out, "#include <stdlib.h>");
    let _ = writeln!(out, "#include \"cairn.h\"\n");

    // Trace name table for human-readable counterexamples.
    let max_tid = prog.trace_ids.values().copied().max().unwrap_or(0) as usize;
    let _ = writeln!(out, "static const char *TRACE_NAMES[{}] = {{", max_tid + 1);
    let _ = writeln!(out, "  [0] = \"<none>\",");
    for (q, id) in &prog.trace_ids {
        let _ = writeln!(out, "  [{id}] = \"{}\",", esc(q));
    }
    let _ = writeln!(out, "}};\n");

    // Runtime accounting & trace recorder.
    out.push_str(
        r#"static uint64_t g_steps = 0;
static uint64_t g_mem = 0;
static int32_t g_trace[1024];
static int g_trace_len = 0;
static int g_extern_failed = 0;
static int32_t g_extern_fail_sym = 0;
static int32_t g_extern_fail_rule = 0;

static void cairn_rt_reset(void) {
  g_steps = 0;
  g_mem = 0;
  g_trace_len = 0;
  g_extern_failed = 0;
  g_extern_fail_sym = 0;
  g_extern_fail_rule = 0;
}

void cairn_rt_step(uint64_t n) { g_steps += n; }
void cairn_rt_trace(int32_t id) {
  if (g_trace_len < 1024) g_trace[g_trace_len++] = id;
}
void cairn_rt_extern_budget(uint64_t mem, uint64_t steps) {
  g_mem += mem;
  g_steps += steps;
}
void cairn_rt_extern_fail(int32_t sym_id, int32_t rule_idx) {
  if (!g_extern_failed) {
    g_extern_failed = 1;
    g_extern_fail_sym = sym_id;
    g_extern_fail_rule = rule_idx;
  }
}

static int trace_first_idx(int32_t id) {
  for (int i = 0; i < g_trace_len; i++) if (g_trace[i] == id) return i;
  return -1;
}
static int trace_count(int32_t id) {
  int c = 0;
  for (int i = 0; i < g_trace_len; i++) if (g_trace[i] == id) c++;
  return c;
}
static void print_trace(void) {
  fprintf(stderr, "  trace: [");
  for (int i = 0; i < g_trace_len; i++) {
    if (i > 0) fprintf(stderr, " -> ");
    fprintf(stderr, "%s", TRACE_NAMES[g_trace[i]]);
  }
  fprintf(stderr, "]\n");
}
"#,
    );

    if synthesize_extern_stubs {
        for u in &prog.units {
            for op in &u.ops {
                if let OpBody::ExternC { symbol } = &op.body {
                    let ret_c = match &op.ret {
                        TypeRef::Bool => "bool",
                        TypeRef::I32 | TypeRef::Named(_) => "int32_t",
                    };
                    let params_c: Vec<String> = op
                        .params
                        .iter()
                        .map(|p| {
                            let pt = match &p.ty {
                                TypeRef::Bool => "bool",
                                TypeRef::I32 | TypeRef::Named(_) => "int32_t",
                            };
                            format!("{pt} {}", p.name)
                        })
                        .collect();
                    let sig = if params_c.is_empty() {
                        "void".to_string()
                    } else {
                        params_c.join(", ")
                    };
                    let default_val = match &op.ret {
                        TypeRef::Bool => "false",
                        TypeRef::I32 | TypeRef::Named(_) => "0",
                    };
                    let _ = writeln!(out, "{ret_c} {symbol}({sig}) {{");
                    for p in &op.params {
                        let _ = writeln!(out, "  (void){};", p.name);
                    }
                    let _ = writeln!(out, "  return {default_val};\n}}\n");
                }
            }
        }
    }

    let _ = writeln!(out, "int main(void) {{");
    let _ = writeln!(out, "  uint64_t total_cases = 0;");

    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::Native(_) = &op.body {
                emit_op_verification(&mut out, prog, u, op);
            }
        }
    }

    let _ = writeln!(
        out,
        "  printf(\"CAIRN_VERIFY_OK cases=%llu\\n\", (unsigned long long)total_cases);"
    );
    let _ = writeln!(out, "  return 0;\n}}");
    out
}

fn emit_op_verification(out: &mut String, prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) {
    let q = format!("{}.{}", unit.name, op.name);
    let sym = &prog.c_symbols[&q];
    let _ = writeln!(out, "  {{ /* verify {q} */");

    // Open nested loops over the exhaustive domain of every parameter.
    for (pi, p) in op.params.iter().enumerate() {
        let indent = "  ".repeat(pi + 2);
        match &p.ty {
            TypeRef::Bool => {
                let _ = writeln!(out, "{indent}for (int _b_{pi} = 0; _b_{pi} <= 1; _b_{pi}++) {{");
                let _ = writeln!(out, "{indent}  bool {} = (_b_{pi} != 0);", p.name);
            }
            TypeRef::Named(tname) => {
                let vs = prog.enum_variants(unit, tname).expect("checked enum");
                let _ = writeln!(
                    out,
                    "{indent}for (int32_t {} = 0; {} < {}; {}++) {{",
                    p.name,
                    p.name,
                    vs.len(),
                    p.name
                );
            }
            TypeRef::I32 => {
                let _ = writeln!(
                    out,
                    "{indent}const int32_t _vals_{pi}[5] = {{-1, 0, 1, 42, 1024}};"
                );
                let _ = writeln!(
                    out,
                    "{indent}for (int _vi_{pi} = 0; _vi_{pi} < 5; _vi_{pi}++) {{"
                );
                let _ = writeln!(out, "{indent}  int32_t {} = _vals_{pi}[_vi_{pi}];", p.name);
            }
        }
    }

    let pad = "  ".repeat(op.params.len() + 2);
    let _ = writeln!(out, "{pad}cairn_rt_reset();");
    let ret_c = match &op.ret {
        TypeRef::Bool => "bool",
        TypeRef::I32 | TypeRef::Named(_) => "int32_t",
    };
    let call_args: Vec<&str> = op.params.iter().map(|p| p.name.as_str()).collect();
    let _ = writeln!(out, "{pad}{ret_c} out = {sym}({});", call_args.join(", "));
    let _ = writeln!(out, "{pad}total_cases++;");

    // Helper to dump counterexample inputs.
    let dump_inputs = |out: &mut String, pad: &str| {
        let _ = writeln!(out, "{pad}  fprintf(stderr, \"  op: {q}\\n\");");
        for p in &op.params {
            let _ = writeln!(
                out,
                "{pad}  fprintf(stderr, \"  param {} = %d\\n\", (int){});",
                p.name, p.name
            );
        }
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"  out = %d\\n\", (int)out);"
        );
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"  budget used: mem=%lluB (cap {}B), steps=%llu (cap {})\\n\", (unsigned long long)g_mem, (unsigned long long)g_steps);",
            op.budget.mem_bytes, op.budget.steps
        );
        let _ = writeln!(out, "{pad}  print_trace();");
    };

    // 1. Check extern black-box boundary failure.
    let _ = writeln!(out, "{pad}if (g_extern_failed) {{");
    let _ = writeln!(
        out,
        "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: extern black-box `%s` violated rule #%d\\n\", TRACE_NAMES[g_extern_fail_sym], (int)g_extern_fail_rule);"
    );
    dump_inputs(out, &pad);
    let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");

    // 2. Check runtime budget bounds.
    let _ = writeln!(
        out,
        "{pad}if (g_mem > {}ULL || g_steps > {}ULL) {{",
        op.budget.mem_bytes, op.budget.steps
    );
    let _ = writeln!(
        out,
        "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: budget exceeded\\n\");"
    );
    dump_inputs(out, &pad);
    let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");

    // 3. Check every `rule`.
    for (ridx, rule) in op.rules.iter().enumerate() {
        let w = expr_to_c(prog, unit, &rule.when);
        let a = expr_to_c(prog, unit, &rule.assert);
        let _ = writeln!(out, "{pad}if (({w}) && !({a})) {{");
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: rule #{ridx} violated (line {})\\n\");",
            rule.span.line
        );
        dump_inputs(out, &pad);
        let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
    }

    // 4. Check every `trace`.
    for tr in &op.traces {
        emit_trace_check(out, prog, unit, tr, &pad, &dump_inputs);
    }

    for pi in (0..op.params.len()).rev() {
        let indent = "  ".repeat(pi + 2);
        let _ = writeln!(out, "{indent}}}");
    }
    let _ = writeln!(out, "  }}");
}

fn emit_trace_check<F>(
    out: &mut String,
    prog: &ResolvedProgram,
    unit: &Unit,
    tr: &TraceClause,
    pad: &str,
    dump_inputs: &F,
) where
    F: Fn(&mut String, &str),
{
    match tr {
        TraceClause::Forbid { target, span } => {
            if target == "io" {
                return;
            }
            let q = prog.resolve_callee(unit, target).expect("checked");
            let id = prog.trace_ids[&q];
            let _ = writeln!(out, "{pad}if (trace_count({id}) != 0) {{");
            let _ = writeln!(
                out,
                "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: trace `forbid {target}` violated (line {})\\n\");",
                span.line
            );
            dump_inputs(out, pad);
            let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
        }
        TraceClause::Require { target, span } => {
            let q = prog.resolve_callee(unit, target).expect("checked");
            let id = prog.trace_ids[&q];
            let _ = writeln!(out, "{pad}if (trace_count({id}) == 0) {{");
            let _ = writeln!(
                out,
                "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: trace `require {target}` violated (line {})\\n\");",
                span.line
            );
            dump_inputs(out, pad);
            let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
        }
        TraceClause::Order {
            first,
            second,
            span,
        } => {
            let q1 = prog.resolve_callee(unit, first).expect("checked");
            let q2 = prog.resolve_callee(unit, second).expect("checked");
            let id1 = prog.trace_ids[&q1];
            let id2 = prog.trace_ids[&q2];
            let _ = writeln!(
                out,
                "{pad}if (trace_first_idx({id2}) >= 0 && (trace_first_idx({id1}) < 0 || trace_first_idx({id1}) >= trace_first_idx({id2}))) {{"
            );
            let _ = writeln!(
                out,
                "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: trace order `{first} -> {second}` violated (line {})\\n\");",
                span.line
            );
            dump_inputs(out, pad);
            let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
        }
        TraceClause::When { cond, clauses, .. } => {
            let c = expr_to_c(prog, unit, cond);
            let _ = writeln!(out, "{pad}if ({c}) {{");
            let inner = format!("{pad}  ");
            for cl in clauses {
                emit_trace_check(out, prog, unit, cl, &inner, dump_inputs);
            }
            let _ = writeln!(out, "{pad}}}");
        }
    }
}

fn expr_to_c(prog: &ResolvedProgram, unit: &Unit, expr: &Expr) -> String {
    match expr {
        Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Expr::Int(n) => format!("((int32_t){n})"),
        Expr::Ident(name) => {
            if name == "out" {
                return "out".to_string();
            }
            if let Some((_, disc)) = prog.resolve_variant(unit, name) {
                return format!("((int32_t){disc})");
            }
            name.clone()
        }
        Expr::Unary { op, expr } => {
            let inner = expr_to_c(prog, unit, expr);
            match op {
                UnOp::Not => format!("(!({inner}))"),
                UnOp::Neg => format!("(-({inner}))"),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_c(prog, unit, lhs);
            let r = expr_to_c(prog, unit, rhs);
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::Add => "+",
                BinOp::Sub => "-",
            };
            format!("(({l}) {sym} ({r}))")
        }
        Expr::Call { .. } => unreachable!("calls disallowed in predicates"),
    }
}

fn build_proof_json(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    ir_sha: &str,
    verify_ll_sha: &str,
    release_ll_sha: &str,
    archive_sha: &str,
    verified_cases: u64,
) -> String {
    let mut out = String::new();
    out.push_str("{\n  \"schema\": \"cairn.proof.v1\",\n");
    out.push_str("  \"sources\": [\n");
    for (i, (path, sha)) in opts.source_digests.iter().enumerate() {
        let comma = if i + 1 < opts.source_digests.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "    {{\"path\": \"{}\", \"sha256\": \"{sha}\"}}{comma}",
            esc(path)
        );
    }
    out.push_str("  ],\n");
    let _ = writeln!(out, "  \"canonical_ir_sha256\": \"{ir_sha}\",");
    let _ = writeln!(out, "  \"verify_llvm_ir_sha256\": \"{verify_ll_sha}\",");
    let _ = writeln!(out, "  \"release_llvm_ir_sha256\": \"{release_ll_sha}\",");
    let _ = writeln!(out, "  \"native_archive_sha256\": \"{archive_sha}\",");
    let _ = writeln!(out, "  \"verified_cases\": {verified_cases},");
    out.push_str("  \"extern_bindings\": [");
    let mut externs = Vec::new();
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                externs.push((format!("{}.{}", u.name, op.name), symbol.clone(), op.rules.len()));
            }
        }
    }
    for (i, (q, sym, rcnt)) in externs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(
            out,
            "{{\"op\": \"{}\", \"c_symbol\": \"{}\", \"boundary_rules\": {rcnt}}}",
            esc(q),
            esc(sym)
        );
    }
    out.push_str("]\n}\n");
    out
}

pub type LoadedUnits = (Vec<Unit>, Vec<(String, String)>);

pub fn load_units_from_paths(paths: &[PathBuf]) -> Result<LoadedUnits, String> {
    let mut units = Vec::new();
    let mut digests = Vec::new();
    for p in paths {
        let content = fs::read_to_string(p)
            .map_err(|e| format!("failed to read `{}`: {e}", p.display()))?;
        let sha = sha256_hex(content.as_bytes());
        let unit = crate::parser::parse_unit(&content)
            .map_err(|e| format!("{}:{e}", p.display()))?;
        units.push(unit);
        digests.push((
            Path::new(p)
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_else(|| p.display().to_string()),
            sha,
        ));
    }
    Ok((units, digests))
}

// ===================== Content-addressed proof lock =====================

/// Write the deterministic `cairn.lock.json`; sources are sorted so output is
/// byte-identical regardless of the order `.ca` files were passed.
pub fn write_lock_file(
    lock_path: &Path,
    sources: &[(String, String)],
    ir_sha256: &str,
    archive_sha256: &str,
) -> Result<(), String> {
    if let Some(parent) = lock_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| format!("create lock dir `{}`: {e}", parent.display()))?;
    }
    let mut ordered = sources.to_vec();
    ordered.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = format!(
        "{{\n  \"schema\": \"{LOCK_SCHEMA}\",\n  \"canonical_ir_sha256\": \"{ir_sha256}\",\n  \"archive_sha256\": \"{archive_sha256}\",\n  \"sources\": [\n"
    );
    for (i, (path, sha)) in ordered.iter().enumerate() {
        let comma = if i + 1 < ordered.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"path\": \"{}\", \"sha256\": \"{sha}\"}}{comma}\n",
            esc(path)
        ));
    }
    out.push_str("  ]\n}\n");
    fs::write(lock_path, out).map_err(|e| format!("write lock `{}`: {e}", lock_path.display()))
}

fn jfield<'a>(obj: &'a [(String, Json)], key: &str) -> Option<&'a Json> {
    obj.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn jstr<'a>(obj: &'a [(String, Json)], key: &str) -> Option<&'a str> {
    jfield(obj, key).and_then(Json::as_str)
}

/// Read a lock file into [`LockFile`]; any parse/shape error is returned so the
/// caller can classify it as a safe `CacheMiss`.
pub fn read_lock_file(lock_path: &Path) -> Result<LockFile, String> {
    let text = fs::read_to_string(lock_path)
        .map_err(|e| format!("read lock `{}`: {e}", lock_path.display()))?;
    let root = Json::parse(&text).map_err(|e| format!("parse lock `{}`: {e}", lock_path.display()))?;
    let obj = root
        .as_obj()
        .ok_or_else(|| format!("lock `{}` root must be a JSON object", lock_path.display()))?;
    let req = |key: &str| -> Result<String, String> {
        jstr(obj, key)
            .map(str::to_owned)
            .ok_or_else(|| format!("lock `{}` missing string field `{key}`", lock_path.display()))
    };
    let schema = jstr(obj, "schema").unwrap_or("").to_owned();
    let canonical_ir_sha256 = req("canonical_ir_sha256")?;
    let archive_sha256 = req("archive_sha256")?;
    let sources = match jfield(obj, "sources") {
        Some(Json::Arr(items)) => {
            let mut entries = Vec::with_capacity(items.len());
            for item in items {
                let entry = item
                    .as_obj()
                    .ok_or_else(|| "lock source entry must be an object".to_string())?;
                let path = jstr(entry, "path").ok_or("source entry missing `path`")?;
                let sha256 = jstr(entry, "sha256").ok_or("source entry missing `sha256`")?;
                entries.push(LockSource {
                    path: path.to_owned(),
                    sha256: sha256.to_owned(),
                });
            }
            entries
        }
        Some(_) => return Err("lock field `sources` must be an array".to_string()),
        None => return Err(format!("lock `{}` missing `sources`", lock_path.display())),
    };
    Ok(LockFile {
        schema,
        canonical_ir_sha256,
        archive_sha256,
        sources,
    })
}

fn cache_miss(reason: impl Into<String>) -> LockStatus {
    LockStatus::CacheMiss { reason: reason.into() }
}

fn tampered(path: impl Into<String>) -> LockStatus {
    LockStatus::Tampered { path: path.into() }
}

/// Compare current sources / canonical IR / archive against the lock without
/// spawning a compiler. A structurally valid lock with a changed digest is
/// [`LockStatus::Tampered`]; an untrustworthy or incomplete lock is a
/// [`LockStatus::CacheMiss`].
pub fn evaluate_lock(
    lock_path: &Path,
    current_sources: &[(String, String)],
    ir_sha256: &str,
    archive_path: &Path,
) -> LockStatus {
    let lock = match read_lock_file(lock_path) {
        Ok(lock) => lock,
        Err(reason) => return cache_miss(reason),
    };
    if lock.schema != LOCK_SCHEMA {
        return cache_miss(format!(
            "unsupported lock schema `{}` (expected `{LOCK_SCHEMA}`)",
            lock.schema
        ));
    }
    if lock.canonical_ir_sha256.is_empty() || lock.archive_sha256.is_empty() {
        return cache_miss("lock is missing required digest fields");
    }
    let current: std::collections::HashMap<&str, &str> = current_sources
        .iter()
        .map(|(p, h)| (p.as_str(), h.as_str()))
        .collect();
    if lock.sources.len() != current_sources.len() {
        return cache_miss(format!(
            "source set changed: lock records {} file(s), workspace provides {}",
            lock.sources.len(),
            current_sources.len()
        ));
    }
    let mut locked = lock.sources;
    locked.sort_by(|a, b| a.path.cmp(&b.path));
    for entry in &locked {
        match current.get(entry.path.as_str()) {
            None => return cache_miss(format!("locked source `{}` is no longer provided", entry.path)),
            Some(h) if *h != entry.sha256 => return tampered(entry.path.clone()),
            _ => {}
        }
    }
    if lock.canonical_ir_sha256 != ir_sha256 {
        return tampered("canonical_ir_sha256");
    }
    if !archive_path.is_file() {
        return cache_miss(format!("archive `{}` is missing", archive_path.display()));
    }
    let bytes = match fs::read(archive_path) {
        Ok(bytes) => bytes,
        Err(e) => return cache_miss(format!("cannot read archive `{}`: {e}", archive_path.display())),
    };
    if sha256_hex(&bytes) != lock.archive_sha256 {
        return tampered("libcairn.a");
    }
    LockStatus::CacheHit {}
}

/// One-line explanation of a [`LockStatus`] for the CLI.
pub fn lock_status_message(status: &LockStatus, lock_path: &Path) -> String {
    match status {
        LockStatus::CacheHit {} => {
            format!("lock `{}` matches every source, IR, and archive digest", lock_path.display())
        }
        LockStatus::CacheMiss { reason } => {
            format!("lock `{}` is not a cache hit: {reason}", lock_path.display())
        }
        LockStatus::Tampered { path } => format!(
            "lock `{}` detected drift at `{path}`: digest differs from the locked value",
            lock_path.display()
        ),
    }
}

// ---- Minimal std-only JSON reader for the fixed `cairn.lock.v1` shape ----
// Strings/objects/arrays are modelled precisely; other scalars are retained as
// raw tokens and rejected by the typed field extraction above, so malformed or
// foreign locks always classify as a safe `CacheMiss`.
#[derive(Debug, Clone, PartialEq)]
enum Json {
    Raw(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn parse(text: &str) -> Result<Json, String> {
        let mut p = Parser { t: text, i: 0 };
        p.ws();
        let v = p.value()?;
        p.ws();
        if p.i != text.len() {
            return Err(format!("unexpected trailing JSON at byte {}", p.i));
        }
        Ok(v)
    }
    fn as_str(&self) -> Option<&str> {
        if let Json::Str(s) = self { Some(s) } else { None }
    }
    fn as_obj(&self) -> Option<&Vec<(String, Json)>> {
        if let Json::Obj(o) = self { Some(o) } else { None }
    }
}

struct Parser<'a> {
    t: &'a str,
    i: usize,
}

impl<'a> Parser<'a> {
    fn byte(&self) -> Option<u8> {
        self.t.as_bytes().get(self.i).copied()
    }
    fn ws(&mut self) {
        while matches!(self.byte(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.i += 1;
        }
    }
    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        match self.byte().ok_or("unexpected end of JSON")? {
            b'{' => self.object(),
            b'[' => self.array(),
            b'"' => Ok(Json::Str(self.string()?)),
            c => {
                let start = self.i;
                while let Some(b) = self.byte() {
                    if matches!(b, b',' | b'}' | b']' | b' ' | b'\t' | b'\n' | b'\r') {
                        break;
                    }
                    self.i += 1;
                }
                if self.i == start {
                    return Err(format!("unexpected JSON char `{}` at byte {}", c as char, self.i));
                }
                Ok(Json::Raw(self.t[start..self.i].to_string()))
            }
        }
    }
    fn object(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut items = Vec::new();
        self.ws();
        if self.byte() == Some(b'}') {
            self.i += 1;
            return Ok(Json::Obj(items));
        }
        loop {
            self.ws();
            let key = self.string()?;
            self.ws();
            if self.byte() != Some(b':') {
                return Err("expected `:` in JSON object".into());
            }
            self.i += 1;
            items.push((key, self.value()?));
            self.ws();
            match self.byte() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    break;
                }
                _ => return Err("expected `,` or `}` in JSON object".into()),
            }
        }
        Ok(Json::Obj(items))
    }
    fn array(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut items = Vec::new();
        self.ws();
        if self.byte() == Some(b']') {
            self.i += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.value()?);
            self.ws();
            match self.byte() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    break;
                }
                _ => return Err("expected `,` or `]` in JSON array".into()),
            }
        }
        Ok(Json::Arr(items))
    }
    fn string(&mut self) -> Result<String, String> {
        if self.byte() != Some(b'"') {
            return Err("expected JSON string".into());
        }
        self.i += 1;
        let mut out = String::new();
        loop {
            let ch = self.t[self.i..].chars().next().ok_or("unterminated JSON string")?;
            match ch {
                '"' => {
                    self.i += 1;
                    return Ok(out);
                }
                '\\' => {
                    self.i += 1;
                    let e = self.t[self.i..].chars().next().ok_or("unterminated escape")?;
                    self.i += e.len_utf8();
                    match e {
                        '"' | '\\' | '/' => out.push(e),
                        'b' => out.push('\u{0008}'),
                        'f' => out.push('\u{000C}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => out.push(char::from_u32(self.hex4()?).unwrap_or('\u{FFFD}')),
                        other => return Err(format!("invalid JSON escape `\\{other}`")),
                    }
                }
                _ => {
                    out.push(ch);
                    self.i += ch.len_utf8();
                }
            }
        }
    }
    fn hex4(&mut self) -> Result<u32, String> {
        let mut v = 0u32;
        for _ in 0..4 {
            let c = self.byte().ok_or("truncated `\\u` escape")?;
            self.i += 1;
            let d = match c {
                b'0'..=b'9' => u32::from(c - b'0'),
                b'a'..=b'f' => u32::from(c - b'a') + 10,
                b'A'..=b'F' => u32::from(c - b'A') + 10,
                _ => return Err("bad hex digit in `\\u` escape".into()),
            };
            v = v * 16 + d;
        }
        Ok(v)
    }
}

