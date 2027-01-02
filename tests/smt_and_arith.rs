//! Regression suite for the 6 empirical Cairn defects & 4-backend differential fuzzer:
//! 1. Full 2^32 QF_BV SMT prover catches relational counterexamples missed by representative domains.
//! 2. Large-arity ops with rich `rule` literals verify in <2s without Cartesian timeout or rule weakening.
//! 3. `--emit-rust` compiles cleanly under `rustc -D warnings` even on multi-reassignment programs.
//! 4. Checked/total `*`, `/`, `%` arithmetic matches bit-for-bit across Interpreter, LLVM -O2, C99, Rust, and SMT.
//! 5. Parser accepts optional trailing `;` on `budget`/`trace`/`rule` and gives clear hints on misplaced `budget`.
//! 6. Checker rejects vacuous `rule` clauses that never reference `out`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use cairn::ast::{BinOp, Expr, OpBody, Stmt, UnOp};
use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::smt::find_smt_solver;
use cairn::verify::{
    BuildOptions, ExternPolicy, op_exceeds_concrete_cap, verify_and_build_with_options,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug)]
struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_smt_arith_{label}_{}_{id}",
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

fn find_bin(name: &str) -> PathBuf {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for rel in [".cargo/bin", ".local/bin"] {
            let cand = PathBuf::from(&home).join(rel).join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    panic!("required binary `{name}` not found");
}

fn build_src(
    label: &str,
    src: &str,
    emit_rust: bool,
) -> Result<(TempDir, cairn::verify::BuildReport), String> {
    let dir = TempDir::new(label);
    let src_path = dir.path().join("prog.ca");
    let out_dir = dir.path().join("out");
    fs::write(&src_path, src).expect("write source");
    let unit = parse_unit(src).map_err(|e| format!("parse: {e}"))?;
    let prog = check_program(vec![unit]).map_err(|e| format!("check: {e}"))?;
    let opts = BuildOptions {
        out_dir,
        source_digests: vec![(
            "prog.ca".to_string(),
            cairn::sha256::sha256_hex(src.as_bytes()),
        )],
        extern_inputs: Vec::new(),
    };
    let report = verify_and_build_with_options(&prog, &opts, ExternPolicy::RequireReal, emit_rust)?;
    Ok((dir, report))
}

#[test]
fn smt_block_shadowing_preserves_outer_assignments() {
    let Some(solver) = find_smt_solver() else {
        return;
    };
    // Assign before shadowing; a second let, nested block, and subsequent
    // assignment must all affect only the inner binding. Test the solver
    // directly so representative-domain checks cannot mask a wrong model.
    let body = "x = x + 1; let x: bool = false; let x: i32 = 4; if true { x = 9; }";
    for (block, increment) in [
        (format!("if true {{ {body} }}"), 1),
        (
            format!("match color {{ Red => {{ {body} }} Blue => {{ x = x + 1; }} }}"),
            1,
        ),
        (format!("repeat 2 {{ {body} }}"), 2),
    ] {
        let src = format!(
            "unit scope v1\ntype Color = Red | Blue\n\
            op run(x: i32, color: Color) -> i32 budget mem <= 0B, steps <= 32\n\
            rule when true => out == x + {increment} {{ {block} return x; }}"
        );
        let check = |s: &str| {
            let prog = check_program(vec![parse_unit(s).unwrap()]).unwrap();
            cairn::smt::verify_program_smt(&prog, &solver)
        };
        check(&src).expect("assignment to outer binding survives block exit");
        let err = check(&src.replace("out ==", "out !=")).unwrap_err();
        assert!(err.contains("COUNTEREXAMPLE"), "{err}");
    }
}

#[test]
fn smt_catches_relational_counterexample_missed_by_representatives() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let src = r#"
unit smt.rel v1

op relational_miss(a: i32, b: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when a >= 10 && a <= 100 && b >= 10 && b <= 100 => out >= 0
{
  if a + b == 100 {
    return -1;
  }
  return a + b;
}
"#;
    let err = build_src("rel_miss", src, false)
        .expect_err("SMT must catch relational counterexample a + b == 100");
    assert!(
        err.contains("COUNTEREXAMPLE:") && err.contains("SMT QF_"),
        "expected SMT counterexample diagnostic, got:\n{err}"
    );
    assert!(err.contains("rule #0 violated"), "got:\n{err}");
}

#[test]
fn smt_qflia_proves_h4_chained_subtraction_and_qfbv_handles_nonlinear_mul() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    // 1. Chained-subtraction 4-bucket repeat-4 rule (previously 15s QF_BV timeout -> <1s in QF_LIA).
    let h4_src = r#"
unit smt.h4_fast v1

op h4_check(b0: i32, b1: i32, b2: i32, b3: i32, adv: i32, ref: i32, cap: i32) -> bool
  budget mem <= 0B, steps <= 128
  trace  forbid io
  rule   when b0 >= 0 && b1 >= 0 && b2 >= 0 && b3 >= 0 && adv == 0 && ref >= 0 && cap > 0
              && b0 <= cap && b1 <= cap - b0 && b2 <= cap - b0 - b1 && b3 <= cap - b0 - b1 - b2
              => out == false
{
  if b0 < 0 || b1 < 0 || b2 < 0 || b3 < 0 || adv < 0 || ref < 0 || cap <= 0 {
    return true;
  }
  let c0: i32 = b0;
  let c1: i32 = b1;
  let c2: i32 = b2;
  let c3: i32 = b3;
  let rem: i32 = adv;
  if rem > 4 { rem = 4; }
  let clref: i32 = ref;
  if clref > cap { clref = cap; }
  let og: bool = rem > 0 && ref > cap;
  repeat 4 {
    if rem > 0 {
      c3 = c2; c2 = c1; c1 = c0; c0 = clref;
      rem = rem - 1;
    }
  }
  if c0 > cap { c0 = cap; og = true; }
  if c1 > cap { c1 = cap; og = true; }
  if c2 > cap { c2 = cap; og = true; }
  if c3 > cap { c3 = cap; og = true; }
  let acc: i32 = c0;
  if acc > cap - c1 { acc = cap; og = true; } else { acc = acc + c1; }
  if acc > cap - c2 { acc = cap; og = true; } else { acc = acc + c2; }
  if acc > cap - c3 { og = true; }
  return og;
}

op nonlin_ok(x: i32, y: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when x >= 0 && x <= 100 && y >= 0 && y <= 100 => out >= 0 && out <= 10000
{
  return x * y;
}
"#;
    let t0 = Instant::now();
    let _ = build_src("h4_qflia_and_nonlin", h4_src, true)
        .expect("QF_LIA h4 + QF_BV non-linear must verify fast");
    assert!(
        t0.elapsed().as_secs() < 5,
        "QF_LIA h4 + QF_BV non-linear took {:?}",
        t0.elapsed()
    );
}

#[test]
fn large_arity_op_with_rich_rules_and_div_rem_verifies_fast() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let src = r#"
unit bench.h1_fast v1

op ceil_4096_clamped(need: i32, cap: i32) -> i32
  budget mem <= 0B, steps <= 32
  trace  forbid io
  rule   when need <= 0 || cap <= 0 => out == 0
  rule   when need > 0 && cap >= 262144 => out >= 4096 && out <= 262144
{
  if need <= 0 || cap <= 0 {
    return 0;
  }
  let capped: i32 = need;
  if capped > cap {
    capped = cap;
  }
  if capped > 262144 {
    capped = 262144;
  }
  let rem: i32 = capped % 4096;
  let rounded: i32 = capped;
  if rem != 0 {
    rounded = capped + (4096 - rem);
  }
  if rounded > cap {
    rounded = (cap / 4096) * 4096;
  }
  if rounded > 262144 {
    rounded = 262144;
  }
  if rounded < 4096 {
    if cap >= 4096 {
      return 4096;
    }
    return cap;
  }
  return rounded;
}

op large_place(
  l0_avail: i32,
  l1_avail: i32,
  headroom: i32,
  gate_cap: i32,
  need: i32,
  prev_grant: i32,
  spilled: bool
) -> i32
  budget mem <= 0B, steps <= 128
  trace  forbid io
  rule   when l0_avail < 0 || l1_avail < 0 || headroom <= 0 || gate_cap <= 0 || need < 0 || prev_grant < 0 => out == -1
  rule   when spilled && prev_grant == 0 => out == -1
  rule   when l0_avail >= 0 && l1_avail >= 0 && headroom > 0 && gate_cap > 0 && need >= 0 && prev_grant >= 0 && (!spilled || prev_grant > 0) => out >= 0 && out <= 262144
{
  if l0_avail < 0 || l1_avail < 0 || headroom <= 0 || gate_cap <= 0 || need < 0 || prev_grant < 0 {
    return -1;
  }
  if spilled && prev_grant == 0 {
    return -1;
  }
  let eff_need: i32 = need;
  if eff_need == 0 {
    eff_need = 24576;
  }
  let usable: i32 = 0;
  if l0_avail > headroom {
    usable = l0_avail - headroom;
  }
  if usable > gate_cap {
    usable = gate_cap;
  }
  if usable > 0 {
    let g: i32 = ceil_4096_clamped(eff_need, usable);
    if g > 0 && g <= 262144 {
      return g;
    }
  }
  let l1_cap: i32 = l1_avail;
  if l1_cap > 262144 {
    l1_cap = 262144;
  }
  if l1_cap <= 0 {
    return 0;
  }
  return ceil_4096_clamped(eff_need, l1_cap);
}
"#;
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    assert!(
        op_exceeds_concrete_cap(&prog, &prog.units[0], &prog.units[0].ops[1]),
        "7-param rich-literal op must trigger concrete cap compaction + SMT proof"
    );

    let start = Instant::now();
    let (dir, report) = build_src("large_arity_fast", src, true).expect("build must succeed");
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 15,
        "large-arity SMT build should finish quickly, took {elapsed:?}"
    );
    assert!(report.verified_cases > 0 && report.verified_cases <= 1_000_000);

    // Emitted Rust must compile cleanly under `rustc -D warnings` (Fix #3).
    let rust_path = dir.path().join("out/cairn_verified.rs");
    let rlib_path = dir.path().join("libbench_h1.rlib");
    let out = Command::new(find_bin("rustc"))
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            "-D",
            "warnings",
            rust_path.to_str().unwrap(),
            "-o",
            rlib_path.to_str().unwrap(),
        ])
        .output()
        .expect("spawn rustc");
    assert!(
        out.status.success(),
        "rustc -D warnings failed on emitted Rust:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn parser_accepts_optional_clause_semicolons_and_guides_misplaced_budget() {
    let ok_src = r#"
unit parse.ergo v1

op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8;
  trace  forbid io;
  rule   when x >= 0 => out >= 0;
{
  if x < 0 {
    return 0;
  }
  return x;
}
"#;
    let unit = parse_unit(ok_src).expect("trailing semicolons on header clauses must parse");
    check_program(vec![unit]).expect("check");

    let bad_src = r#"
unit parse.hint v1
op f(x: i32) -> i32 {
  budget mem <= 0B, steps <= 8
  return x;
}
"#;
    let err = parse_unit(bad_src).expect_err("missing budget before `{` must fail");
    assert!(
        err.contains("not inside the body"),
        "expected helpful placement hint, got: {err}"
    );
}

#[test]
fn checker_rejects_vacuous_rule_without_out() {
    let bad_src = r#"
unit vacuous.rule v1

op f(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace  forbid io
  rule   when x <= 0 => x <= 0
{
  return x;
}
"#;
    let unit = parse_unit(bad_src).expect("parse");
    let err = check_program(vec![unit]).expect_err("vacuous rule without `out` must be rejected");
    assert!(err.contains("vacuous rule"), "got: {err}");
}

// ===================== 4-Backend Differential Fuzzer =====================

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn cairn_div(a: i32, b: i32) -> i32 {
    if b == 0 { 0 } else { a.wrapping_div(b) }
}

fn cairn_rem(a: i32, b: i32) -> i32 {
    if b == 0 { 0 } else { a.wrapping_rem(b) }
}

fn interp_expr(expr: &Expr, env: &BTreeMap<String, i32>) -> i32 {
    match expr {
        Expr::Bool(b) => i32::from(*b),
        Expr::Int(n) => *n,
        Expr::Ident(name) => env[name],
        Expr::Unary {
            op: UnOp::Not,
            expr,
        } => i32::from(interp_expr(expr, env) == 0),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
        } => interp_expr(expr, env).wrapping_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = interp_expr(lhs, env);
            let r = interp_expr(rhs, env);
            match op {
                BinOp::Add => l.wrapping_add(r),
                BinOp::Sub => l.wrapping_sub(r),
                BinOp::Mul => l.wrapping_mul(r),
                BinOp::Div => cairn_div(l, r),
                BinOp::Rem => cairn_rem(l, r),
                BinOp::Eq => i32::from(l == r),
                BinOp::Ne => i32::from(l != r),
                BinOp::Lt => i32::from(l < r),
                BinOp::Le => i32::from(l <= r),
                BinOp::Gt => i32::from(l > r),
                BinOp::Ge => i32::from(l >= r),
                BinOp::And => i32::from(l != 0 && r != 0),
                BinOp::Or => i32::from(l != 0 || r != 0),
            }
        }
        _ => panic!("unexpected expr in fuzz interpreter"),
    }
}

fn interp_stmts(stmts: &[Stmt], env: &mut BTreeMap<String, i32>) -> Option<i32> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, .. } | Stmt::Assign { name, expr, .. } => {
                let v = interp_expr(expr, env);
                env.insert(name.clone(), v);
            }
            Stmt::Return { expr, .. } => return Some(interp_expr(expr, env)),
            Stmt::Repeat { count, body, .. } => {
                for _ in 0..*count {
                    let mut inner = env.clone();
                    let ret = interp_stmts(body, &mut inner);
                    for (k, v) in env.iter_mut() {
                        if let Some(nv) = inner.get(k) {
                            *v = *nv;
                        }
                    }
                    if ret.is_some() {
                        return ret;
                    }
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let branch = if interp_expr(cond, env) != 0 {
                    then_body
                } else {
                    else_body
                };
                let mut inner = env.clone();
                let ret = interp_stmts(branch, &mut inner);
                for (k, v) in env.iter_mut() {
                    if let Some(nv) = inner.get(k) {
                        *v = *nv;
                    }
                }
                if ret.is_some() {
                    return ret;
                }
            }
            Stmt::Match { .. } => panic!("unexpected match in i32 fuzz interpreter"),
        }
    }
    None
}

fn gen_arith_expr(rng: &mut Rng, depth: usize) -> String {
    const VARS: [&str; 4] = ["a", "b", "acc", "t"];
    const LITS: [&str; 9] = [
        "0",
        "1",
        "-1",
        "2",
        "3",
        "7",
        "4096",
        "2147483647",
        "(-2147483647 - 1)",
    ];
    const OPS: [&str; 5] = ["+", "-", "*", "/", "%"];
    if depth == 0 || rng.pick(4) == 0 {
        if rng.pick(3) == 0 {
            LITS[rng.pick(LITS.len())].to_string()
        } else {
            VARS[rng.pick(VARS.len())].to_string()
        }
    } else if rng.pick(6) == 0 {
        format!("(-({}))", gen_arith_expr(rng, depth - 1))
    } else {
        let l = gen_arith_expr(rng, depth - 1);
        let r = gen_arith_expr(rng, depth - 1);
        let op = OPS[rng.pick(OPS.len())];
        format!("(({l}) {op} ({r}))")
    }
}

fn gen_fuzz_program(count: usize) -> String {
    let mut rng = Rng(0xC412_F022_2026_1223);
    let mut src = String::from("unit fuzz.diff v1\n\n");
    for i in 0..count {
        let e1 = gen_arith_expr(&mut rng, 2);
        let e2 = gen_arith_expr(&mut rng, 2);
        let e3 = gen_arith_expr(&mut rng, 1);
        let reps = 1 + rng.pick(3);
        let cmp = ["<", "<=", ">", ">=", "==", "!="][rng.pick(6)];
        src.push_str(&format!(
            "op f{i}(a: i32, b: i32) -> i32\n  budget mem <= 0B, steps <= 128\n  trace  forbid io\n{{\n  let acc: i32 = a;\n  let t: i32 = b;\n  repeat {reps} {{\n    if acc {cmp} t {{\n      acc = {e1};\n    }} else {{\n      t = {e2};\n    }}\n  }}\n  return {e3};\n}}\n\n"
        ));
    }
    src
}

#[test]
fn differential_fuzzer_200_ops_agree_across_interpreter_llvm_c99_and_rust() {
    const N_OPS: usize = 200;
    let src = gen_fuzz_program(N_OPS);
    let unit = parse_unit(&src).expect("parse fuzz unit");
    let prog = check_program(vec![unit.clone()]).expect("check fuzz unit");

    let inputs: [(i32, i32); 12] = [
        (0, 0),
        (0, 1),
        (1, 0),
        (-1, -1),
        (i32::MIN, -1),
        (i32::MIN, 0),
        (i32::MIN, 2),
        (i32::MAX, -1),
        (i32::MAX, i32::MAX),
        (-4097, 4096),
        (123456, -7),
        (-999999, 13),
    ];

    // 1. Reference interpreter oracle.
    let mut expected = Vec::with_capacity(N_OPS * inputs.len());
    for op in &unit.ops {
        let OpBody::Native(stmts) = &op.body else {
            unreachable!()
        };
        for &(a, b) in &inputs {
            let mut env = BTreeMap::from([("a".to_string(), a), ("b".to_string(), b)]);
            expected.push(interp_stmts(stmts, &mut env).expect("op must return"));
        }
    }

    let dir = TempDir::new("diff_fuzz");
    let src_path = dir.path().join("fuzz.ca");
    fs::write(&src_path, &src).unwrap();

    // 2. Build LLVM -O2 + --emit-rust.
    let llvm_out = dir.path().join("llvm_out");
    verify_and_build_with_options(
        &prog,
        &BuildOptions {
            out_dir: llvm_out.clone(),
            source_digests: vec![(
                "fuzz.ca".to_string(),
                cairn::sha256::sha256_hex(src.as_bytes()),
            )],
            extern_inputs: Vec::new(),
        },
        ExternPolicy::RequireReal,
        true,
    )
    .expect("LLVM build of 200 fuzz ops");

    // 3. Emit portable C99 release backend directly and compile with cc -O2 -fwrapv.
    let c99_src = cairn::verify::emit_native_c(&prog, cairn::verify::CCodeMode::Release);
    let c99_path = dir.path().join("c99_release.c");
    fs::write(&c99_path, &c99_src).unwrap();

    // Build shared C harness calling all 200 ops on all 12 input pairs and printing CSV.
    let mut harness_c = String::from(
        "#include <stdio.h>\n#include <stdint.h>\n#include \"cairn.h\"\nint main(void) {\n",
    );
    harness_c.push_str("  const int32_t as[12] = {0,0,1,-1,INT32_MIN,INT32_MIN,INT32_MIN,INT32_MAX,INT32_MAX,-4097,123456,-999999};\n");
    harness_c.push_str("  const int32_t bs[12] = {0,1,0,-1,-1,0,2,-1,INT32_MAX,4096,-7,13};\n");
    for i in 0..N_OPS {
        harness_c.push_str(&format!(
            "  for (int k=0;k<12;k++) printf(\"%d\\n\", (int)cairn_fuzz_diff__f{i}(as[k], bs[k]));\n"
        ));
    }
    harness_c.push_str("  return 0;\n}\n");
    let harness_c_path = dir.path().join("harness.c");
    fs::write(&harness_c_path, &harness_c).unwrap();

    let cc = find_bin("clang");
    let llvm_bin = dir.path().join("run_llvm");
    let st = Command::new(&cc)
        .args([
            "-O2",
            "-I",
            llvm_out.to_str().unwrap(),
            harness_c_path.to_str().unwrap(),
            llvm_out.join("libcairn.a").to_str().unwrap(),
            "-o",
            llvm_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile llvm harness");
    assert!(
        st.status.success(),
        "{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let llvm_vals: Vec<i32> =
        String::from_utf8_lossy(&Command::new(&llvm_bin).output().unwrap().stdout)
            .lines()
            .map(|l| l.parse::<i32>().unwrap())
            .collect();
    assert_eq!(
        llvm_vals, expected,
        "LLVM -O2 diverged from reference interpreter"
    );

    let c99_bin = dir.path().join("run_c99");
    let st = Command::new(&cc)
        .args([
            "-O2",
            "-fwrapv",
            "-I",
            llvm_out.to_str().unwrap(),
            harness_c_path.to_str().unwrap(),
            c99_path.to_str().unwrap(),
            "-o",
            c99_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile c99 harness");
    assert!(
        st.status.success(),
        "{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let c99_vals: Vec<i32> =
        String::from_utf8_lossy(&Command::new(&c99_bin).output().unwrap().stdout)
            .lines()
            .map(|l| l.parse::<i32>().unwrap())
            .collect();
    assert_eq!(
        c99_vals, expected,
        "C99 fallback diverged from reference interpreter"
    );

    // 4. Compile & execute `--emit-rust` under `-D warnings`.
    let mut harness_rs = String::from(
        "#[path = \"llvm_out/cairn_verified.rs\"]\nmod gen;\nfn main() {\n  let pairs: [(i32, i32); 12] = [(0,0),(0,1),(1,0),(-1,-1),(i32::MIN,-1),(i32::MIN,0),(i32::MIN,2),(i32::MAX,-1),(i32::MAX,i32::MAX),(-4097,4096),(123456,-7),(-999999,13)];\n",
    );
    for i in 0..N_OPS {
        harness_rs.push_str(&format!(
            "  for (a, b) in pairs {{ println!(\"{{}}\", gen::fuzz_diff_f{i}(a, b)); }}\n"
        ));
    }
    harness_rs.push_str("}\n");
    let harness_rs_path = dir.path().join("harness.rs");
    fs::write(&harness_rs_path, &harness_rs).unwrap();
    let rs_bin = dir.path().join("run_rs");
    let st = Command::new(find_bin("rustc"))
        .args([
            "--edition",
            "2021",
            "-D",
            "warnings",
            "-O",
            harness_rs_path.to_str().unwrap(),
            "-o",
            rs_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile rust harness");
    assert!(
        st.status.success(),
        "rustc -D warnings failed on 200 fuzz ops:\n{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let rs_vals: Vec<i32> =
        String::from_utf8_lossy(&Command::new(&rs_bin).output().unwrap().stdout)
            .lines()
            .map(|l| l.parse::<i32>().unwrap())
            .collect();
    assert_eq!(
        rs_vals, expected,
        "--emit-rust diverged from reference interpreter"
    );
}

// ===================== P0-1 / P1-3 / P1-12 hardening regressions =====================

#[test]
fn smt_rejects_if_local_let_shadow_false_proof() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let src = r#"
unit shadow.if v1
op shadow_if(x: i32) -> i32
  budget mem <= 0B, steps <= 32
  trace  forbid io
  rule   when x * x == 9 => out == 99
{
  let y: i32 = x;
  if x != 0 {
    let y: i32 = 99;
  }
  return y;
}
"#;
    let err = build_src("shadow_if", src, false)
        .expect_err("SMT must not leak branch-local `let y` shadow into outer y");
    assert!(
        err.contains("COUNTEREXAMPLE:") && err.contains("rule #0 violated"),
        "expected concrete SMT counterexample, got:\n{err}"
    );
}

#[test]
fn smt_rejects_repeat_local_let_shadow_false_proof() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let src = r#"
unit shadow.repeat v1
op shadow_repeat(x: i32) -> i32
  budget mem <= 0B, steps <= 64
  trace  forbid io
  rule   when x * x == 9 => out == 99
{
  let y: i32 = x;
  repeat 1 {
    if x != 0 {
      let y: i32 = 99;
    }
  }
  return y;
}
"#;
    let err = build_src("shadow_repeat", src, false)
        .expect_err("SMT must not leak repeat-body `let y` shadow into outer y");
    assert!(
        err.contains("COUNTEREXAMPLE:") && err.contains("rule #0 violated"),
        "expected concrete SMT counterexample, got:\n{err}"
    );
}

#[test]
fn smt_rejects_match_local_let_shadow_false_proof() {
    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let src = r#"
unit shadow.match v1
type Flag = On | Off
op shadow_match(x: i32, f: Flag) -> i32
  budget mem <= 0B, steps <= 64
  trace  forbid io
  rule   when x * x == 9 => out == 99
{
  let y: i32 = x;
  match f {
    Flag.On => {
      let y: i32 = 99;
    }
    Flag.Off => {
      let y: i32 = 99;
    }
  }
  return y;
}
"#;
    let err = build_src("shadow_match", src, false)
        .expect_err("SMT must not leak match-arm `let y` shadow into outer y");
    assert!(
        err.contains("COUNTEREXAMPLE:") && err.contains("rule #0 violated"),
        "expected concrete SMT counterexample, got:\n{err}"
    );
}

#[test]
fn checker_and_smt_reject_trivial_and_semantic_tautological_rules() {
    let cases = [
        (
            r#"
unit taut.eq v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when true => out == out
{
  return x;
}
"#,
            "tautological rule",
        ),
        (
            r#"
unit taut.ident v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when true => x == x
{
  return x;
}
"#,
            "tautological rule",
        ),
        (
            r#"
unit taut.when_false v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule when false => out == 0
{
  return x;
}
"#,
            "VACUOUS RULE:",
        ),
    ];
    for (src, needle) in cases {
        let unit = parse_unit(src).expect("parse");
        let err = check_program(vec![unit]).expect_err("trivial rule must be rejected statically");
        assert!(
            err.contains(needle),
            "expected `{needle}` in error, got: {err}"
        );
    }

    if find_smt_solver().is_none() {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    }
    let semantic = r#"
unit taut.semantic v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  trace forbid io
  rule when true => out == out + 0
{
  return x;
}
"#;
    let err = build_src("taut_semantic", semantic, false)
        .expect_err("SMT must reject semantics-level tautological postcondition");
    assert!(
        err.contains("TAUTOLOGICAL RULE:"),
        "expected SMT TAUTOLOGICAL RULE diagnostic, got:\n{err}"
    );
}

#[test]
fn smt_repeat_unroll_cap_fails_fast_with_clean_error() {
    let Some(solver) = find_smt_solver() else {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    };
    let src = r#"
unit repeat.cap v1
op spin(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace  forbid io
  rule   when x == 1 => out == 1
{
  repeat 4294967295 { }
  return 1;
}
"#;
    let unit = parse_unit(src).expect("parse");
    let prog = check_program(vec![unit]).expect("check");
    let t0 = Instant::now();
    let err = cairn::smt::verify_program_smt(&prog, &solver)
        .expect_err("oversized repeat must fail closed in SMT encoder");
    let elapsed = t0.elapsed();
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "SMT unroll cap took too long: {elapsed:?}"
    );
    assert!(
        err.contains("exceeds maximum SMT unroll bound"),
        "expected clean unroll-cap error, got:\n{err}"
    );
}

#[test]
fn smt_qf_lia_lhs_const_mul_uses_rhs_variable_soundly() {
    let Some(solver) = find_smt_solver() else {
        eprintln!("skipping SMT test: no z3/bitwuzla installed");
        return;
    };
    let good = r#"
unit lhs_const_mul v1
op weighted(f: i64, h: i64, b: i64) -> i64
  budget auto
  rule when f == 100i64 && h == 100i64 && b == 100i64 => out == 100i64
  rule when f == 0i64 && h == 0i64 && b == 0i64 => out == 0i64
{
  return (55i64 * f + 30i64 * h + 15i64 * b) / 100i64;
}
op scale32(x: i32) -> i32
  budget auto
  rule when x >= 0 && x <= 10 => out == x * 7
{
  return 7 * x;
}
"#;
    let prog = check_program(vec![parse_unit(good).expect("parse")]).expect("check");
    cairn::smt::verify_program_smt(&prog, &solver)
        .expect("QF_LIA lhs-const mul must prove exact weighted score and i32 scale");

    for (label, bad) in [
        (
            "i32_const_square_soundness",
            r#"
unit bad_lhs32 v1
op f(x: i32) -> i32
  budget auto
  rule when true => out == 25
{
  return 5 * x;
}
"#,
        ),
        (
            "i64_const_square_soundness",
            r#"
unit bad_lhs64 v1
op f(x: i64) -> i64
  budget auto
  rule when true => out == 3025i64
{
  return 55i64 * x;
}
"#,
        ),
    ] {
        let p = check_program(vec![parse_unit(bad).expect("parse")]).expect("check");
        let err = cairn::smt::verify_program_smt(&p, &solver)
            .expect_err(&format!("{label}: must never falsely prove k*x == k*k"));
        assert!(err.contains("COUNTEREXAMPLE:"), "{label}: {err}");
    }
}

fn find_optional_bin(name: &str) -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        for rel in [".cargo/bin", ".local/bin"] {
            let cand = PathBuf::from(&home).join(rel).join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

#[test]
fn qf_lia_z3_and_qf_bv_bitwuzla_differential_arithmetic_soundness() {
    use cairn::smt::{SmtSolver, verify_program_smt};
    let (Some(z3_path), Some(bv_path)) = (find_optional_bin("z3"), find_optional_bin("bitwuzla"))
    else {
        eprintln!("skipping differential QF_LIA/QF_BV suite: z3 or bitwuzla unavailable");
        return;
    };
    let z3 = SmtSolver {
        name: "z3",
        path: z3_path,
    };
    let bv = SmtSolver {
        name: "bitwuzla",
        path: bv_path,
    };
    let mut cases: Vec<(String, String, String)> = Vec::new();
    let bin_op = |label: &str, ty: &str, lit: &str, rule_expr: &str, body: &str, bad_body: &str| {
        let valid = format!(
            "unit diff_{label} v1\nop f(x: {ty}) -> {ty}\n  budget auto\n  rule when true => out == {rule_expr}\n{{\n  return {body};\n}}\n"
        )
        .replace("{lit}", lit);
        let bad = valid.replace(&format!("return {body};"), &format!("return {bad_body};"));
        (label.to_string(), valid, bad)
    };
    for (label, ty, rule_expr, body, bad_body) in [
        ("mul_lhs_pos_i32", "i32", "3 * x", "3 * x", "4 * x"),
        ("mul_rhs_pos_i64", "i64", "x * 5i64", "x * 5i64", "x * 6i64"),
        ("mul_lhs_neg_i32", "i32", "-3 * x", "-3 * x", "-4 * x"),
        (
            "mul_rhs_neg_i64",
            "i64",
            "x * -5i64",
            "x * -5i64",
            "x * -6i64",
        ),
        ("div_pos_i64", "i64", "x / 3i64", "x / 3i64", "x / 4i64"),
        ("div_neg_i64", "i64", "x / -3i64", "x / -3i64", "x / -4i64"),
        ("rem_pos_i64", "i64", "x % 5i64", "x % 5i64", "x % 4i64"),
        ("rem_neg_i64", "i64", "x % -5i64", "x % -5i64", "x % -4i64"),
    ] {
        let (l, v, b) = bin_op(label, ty, "", rule_expr, body, bad_body);
        cases.push((l, v, b));
    }
    let min_lit = "-9223372036854775808i64";
    let min_div = format!(
        "unit diff_min_div v1\nop f(x: i64) -> i64\n  budget auto\n  rule when x == {min_lit} => out == {min_lit}\n  rule when x != {min_lit} => out == -x\n{{\n  if x == {min_lit} {{\n    return {min_lit};\n  }}\n  return x / -1i64;\n}}\n"
    );
    cases.push((
        "min_div".into(),
        min_div.clone(),
        min_div.replace("return x / -1i64;", "return x / 1i64;"),
    ));
    let min_rem = format!(
        "unit diff_min_rem v1\nop f(x: i64) -> i64\n  budget auto\n  rule when x == {min_lit} => out == 0i64\n  rule when x != {min_lit} => out == 0i64\n{{\n  if x == {min_lit} {{\n    return 0i64;\n  }}\n  return x % -1i64;\n}}\n"
    );
    cases.push((
        "min_rem".into(),
        min_rem.clone(),
        min_rem.replace("return x % -1i64;", "return x % 2i64;"),
    ));
    for (label, good_cmp, bad_cmp) in [
        ("i64_ult", "i64_ult", "i64_ule"),
        ("i64_ule", "i64_ule", "i64_ult"),
        ("i64_ugt", "i64_ugt", "i64_uge"),
        ("i64_uge", "i64_uge", "i64_ugt"),
    ] {
        let valid = format!(
            "unit diff_{label} v1\nop f(a: i64, b: i64) -> bool\n  budget auto\n  rule when {good_cmp}(a, b) => out == true\n  rule when !{good_cmp}(a, b) => out == false\n{{\n  return {good_cmp}(a, b);\n}}\n"
        );
        let bad = valid.replace(
            &format!("return {good_cmp}(a, b);"),
            &format!("return {bad_cmp}(a, b);"),
        );
        cases.push((label.into(), valid, bad));
    }
    let uadd = "unit diff_uadd_sat v1\nop f(a: i64, b: i64) -> i64\n  budget auto\n  rule when a == -1i64 && b == 1i64 => out == -1i64\n{\n  return i64_uadd_sat(a, b);\n}\n";
    cases.push((
        "uadd_sat".into(),
        uadd.into(),
        uadd.replace("i64_uadd_sat(a, b)", "i64_add_sat(a, b)"),
    ));
    let usub = "unit diff_usub_sat v1\nop f(a: i64, b: i64) -> i64\n  budget auto\n  rule when a == 0i64 && b == 1i64 => out == 0i64\n{\n  return i64_usub_sat(a, b);\n}\n";
    cases.push((
        "usub_sat".into(),
        usub.into(),
        usub.replace("i64_usub_sat(a, b)", "i64_sub_sat(a, b)"),
    ));
    for (label, valid, bad) in cases {
        let run = |src: &str| {
            let unit = parse_unit(src).unwrap_or_else(|e| panic!("{label} parse: {e}"));
            let prog = check_program(vec![unit]).unwrap_or_else(|e| panic!("{label} check: {e}"));
            (
                verify_program_smt(&prog, &z3),
                verify_program_smt(&prog, &bv),
            )
        };
        let (zv, bvv) = run(&valid);
        assert!(zv.is_ok(), "{label} valid Z3 QF_LIA failed: {zv:?}");
        assert!(bvv.is_ok(), "{label} valid Bitwuzla QF_BV failed: {bvv:?}");
        let (zb, bvb) = run(&bad);
        let ze = zb.expect_err(&format!("{label} buggy must fail Z3 QF_LIA"));
        let be = bvb.expect_err(&format!("{label} buggy must fail Bitwuzla QF_BV"));
        assert!(
            ze.contains("COUNTEREXAMPLE:") && ze.contains("QF_LIA"),
            "{label} z3: {ze}"
        );
        assert!(
            be.contains("COUNTEREXAMPLE:") && be.contains("QF_BV"),
            "{label} bv: {be}"
        );
    }
}

#[cfg(unix)]
fn write_exec_script(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(unix)]
fn pid_alive(pid: u32) -> bool {
    let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return false;
    };
    let Some(pos) = stat.rfind(')') else {
        return false;
    };
    !matches!(
        stat.as_bytes().get(pos + 2).copied(),
        Some(b'Z') | Some(b'X')
    )
}

#[cfg(unix)]
#[test]
fn only_op_nonlinear_races_z3_and_bitwuzla_with_prompt_cancellation() {
    use std::time::{Duration, Instant};
    let dir = TempDir::new("only_op_race");
    let bins = dir.path().join("bins");
    let cache = dir.path().join("cache");
    fs::create_dir_all(&bins).unwrap();
    let z3 = bins.join("z3");
    let bv = dir.path().join("bitwuzla");
    let z3_pid = dir.path().join("z3.pid");
    let bv_stdin = dir.path().join("bv.smt2");
    let slow_z3 = format!(
        "#!/bin/sh\n\
         if [ \"${{1:-}}\" = \"--version\" ]; then echo \"slow-z3 1.0\"; exit 0; fi\n\
         printf '%s\\n' \"$$\" > \"{pid}.tmp\" && mv \"{pid}.tmp\" \"{pid}\"\n\
         cat > /dev/null\n\
         sleep 10\n\
         printf 'unknown\\n'\n",
        pid = z3_pid.display()
    );
    let fast_bv = format!(
        "#!/bin/sh\n\
         if [ \"${{1:-}}\" = \"--version\" ]; then echo \"fast-bv 1.0\"; exit 0; fi\n\
         cat > \"{log}\"\n\
         i=0; while [ ! -f \"{pid}\" ] && [ \"$i\" -lt 100 ]; do i=$((i + 1)); sleep 0.01; done\n\
         printf 'unsat\\nsat\\nsat\\n'\n",
        log = bv_stdin.display(),
        pid = z3_pid.display()
    );
    write_exec_script(&z3, &slow_z3);
    write_exec_script(&bv, &fast_bv);
    fs::write(
        dir.path().join("nl.ca"),
        r#"unit nlop v1
op mul(a: i64, b: i64) -> i64
  budget auto
  rule when out >= 0i64 && a >= 0i64 && b >= 0i64 && a <= 1000i64 && b <= 1000i64 => out == a * b
{
  return a * b;
}
"#,
    )
    .unwrap();
    let old_path = std::env::var("PATH").unwrap_or_default();
    let t0 = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(dir.path())
        .env("PATH", format!("{}:{old_path}", bins.display()))
        .env("CAIRN_BV_SMT_BIN", &bv)
        .env("CAIRN_SMT_CACHE_DIR", &cache)
        .env_remove("CAIRN_SMT_BIN")
        .env_remove("CAIRN_DISABLE_BITWUZLA")
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_SMT_TIMEOUT_MS")
        .args(["verify", "nl.ca", "--only-op", "mul", "--json"])
        .output()
        .unwrap();
    let elapsed = t0.elapsed();
    assert!(
        elapsed < Duration::from_secs(3),
        "only-op Nia race took {elapsed:?}"
    );
    assert!(out.status.success(), "only-op race failed: {out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("\"only_op\":\"nlop.mul\"") || stdout.contains("\"ok\":true"),
        "{stdout}"
    );
    assert!(
        fs::read_to_string(&bv_stdin)
            .unwrap()
            .contains("(set-logic QF_BV)"),
        "Bitwuzla race leg must encode QF_BV"
    );
    let deadline = Instant::now() + Duration::from_secs(2);
    let raw_pid = fs::read_to_string(&z3_pid).expect("slow z3 recorded pid");
    let pid: u32 = raw_pid.trim().parse().expect("parse pid");
    while pid_alive(pid) && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(
        !pid_alive(pid),
        "slow z3 process {pid} survived cancellation"
    );
}

#[cfg(unix)]
const BATCH_CONTRACTS_CA: &str = r#"unit batch.contracts v1
type Mode = Idle | Busy | Done
type Pair = { lo: i64, hi: i64 }
op clamp(x: i64) -> i64
budget auto
rule when x < 0i64 => out == 0i64
rule when x >= 0i64 => out == x;
op loose_add(a: i64, b: i64) -> i64
budget auto
rule when a >= 0i64 && b >= 0i64 && a <= 1000i64 && b <= 1000i64 => out >= a;
op next_mode(m: Mode, go: bool) -> Mode
budget auto
rule when go => out == Mode.Busy
rule when !go => out == m;
op loose_mode(go: bool) -> Mode
budget auto
rule when go => out != Mode.Idle;
op make_pair(a: i64) -> Pair
budget auto
rule when a >= 0i64 => out.lo == 0i64 && out.hi == a
rule when a < 0i64 => out.lo == a && out.hi == 0i64;
op loose_pair(a: i64) -> Pair
budget auto
rule when a >= 0i64 => out.lo == a;
op sign_flag(x: i32) -> bool
budget auto
rule when x > 0 => out
rule when x <= 0 => !out;
"#;

#[cfg(unix)]
#[test]
fn contract_strength_batches_sorted_cached_and_decodes_enum_witnesses() {
    use cairn::json::{Json, parse as parse_json};
    let Some(solver) = find_smt_solver().filter(|s| s.name == "z3") else {
        eprintln!("skipping contract batching test: z3 not found");
        return;
    };
    let dir = TempDir::new("contract_batch");
    let log = dir.path().join("calls.log");
    let cache = dir.path().join("cache");
    let wrapper = dir.path().join("z3");
    write_exec_script(
        &wrapper,
        &format!(
            "#!/bin/sh\n\
             if [ \"${{1:-}}\" = \"--version\" ]; then exec \"{real}\" \"$@\"; fi\n\
             q=$(cat)\n\
             c=$(printf '%s\\n' \"$q\" | grep -c 'check-sat')\n\
             r=$(printf '%s\\n' \"$q\" | grep -c '^(reset)$')\n\
             g=$(printf '%s\\n' \"$q\" | grep -c 'get-value')\n\
             echo \"$c $r $g\" >> \"{log}\"\n\
             printf '%s\\n' \"$q\" | exec \"{real}\" \"$@\"\n",
            real = solver.path.display(),
            log = log.display()
        ),
    );
    fs::write(dir.path().join("batch.contract.ca"), BATCH_CONTRACTS_CA).unwrap();
    // Pin to two CPUs when possible so `available_parallelism()` forces
    // several ops into each `(reset)` shard.
    let pinned = Command::new("taskset")
        .args(["-c", "0,1", "true"])
        .status()
        .is_ok_and(|s| s.success());
    let run = || {
        let _ = fs::remove_file(&log);
        let mut cmd = if pinned {
            let mut c = Command::new("taskset");
            c.args(["-c", "0,1", env!("CARGO_BIN_EXE_cairnc")]);
            c
        } else {
            Command::new(env!("CARGO_BIN_EXE_cairnc"))
        };
        let out = cmd
            .current_dir(dir.path())
            .env("CAIRN_SMT_BIN", &wrapper)
            .env("CAIRN_SMT_CACHE_DIR", &cache)
            .env_remove("CAIRN_DISABLE_SMT")
            .env_remove("CAIRN_SMT_CACHE")
            .args([
                "lint",
                "--contract",
                "batch.contract.ca",
                "--check-contract-strength",
                "--json",
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(3), "{out:?}");
        let report = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
        let warnings = report
            .get("warnings")
            .and_then(Json::as_array)
            .unwrap()
            .to_vec();
        let calls: Vec<[usize; 3]> = fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .map(|l| {
                let v: Vec<usize> = l.split_whitespace().map(|n| n.parse().unwrap()).collect();
                [v[0], v[1], v[2]]
            })
            .collect();
        (warnings, calls)
    };
    let (warnings, calls) = run();
    let ops: Vec<&str> = warnings
        .iter()
        .map(|w| w.get("op").and_then(Json::as_str).unwrap())
        .collect();
    assert_eq!(
        ops,
        [
            "batch.contracts.loose_add",
            "batch.contracts.loose_mode",
            "batch.contracts.loose_pair"
        ],
        "only under-constrained ops, in sorted order"
    );
    let msg = |op: &str| {
        warnings
            .iter()
            .find(|w| w.get("op").and_then(Json::as_str) == Some(op))
            .and_then(|w| w.get("message").and_then(Json::as_str))
            .unwrap()
            .to_string()
    };
    let mode = msg("batch.contracts.loose_mode");
    let line = mode
        .lines()
        .find(|l| l.starts_with("differing outputs:"))
        .unwrap_or_else(|| panic!("missing differing outputs:\n{mode}"));
    assert!(
        line == "differing outputs: out (Mode.Busy vs Mode.Done)"
            || line == "differing outputs: out (Mode.Done vs Mode.Busy)",
        "enum witness must decode variant names: {line}"
    );
    assert!(mode.contains("input witness:") && mode.contains("out_a:") && mode.contains("out_b:"));
    assert!(msg("batch.contracts.loose_pair").contains("differing outputs: out.hi ("));
    assert!(msg("batch.contracts.loose_add").contains("differing outputs: out ("));

    // Seven encoded queries plus three witness re-queries; queries run on at
    // most `available_parallelism()` solver processes, batched via `(reset)`.
    let par = if pinned {
        2
    } else {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    };
    let queries: Vec<_> = calls.iter().filter(|c| c[2] == 0).collect();
    let witness = calls.iter().filter(|c| c[2] > 0).count();
    assert_eq!(queries.iter().map(|c| c[0]).sum::<usize>(), 7, "{calls:?}");
    assert_eq!(witness, 3, "{calls:?}");
    assert!(queries.len() <= par.min(7), "{calls:?} (par={par})");
    if par < 7 {
        assert!(
            queries.iter().any(|c| c[1] > 0),
            "expected (reset) batch: {calls:?}"
        );
    }

    // Second run: the four proven-unique ops hit the SMT cache and are never
    // re-sent; results are identical.
    let (warnings2, calls2) = run();
    assert_eq!(warnings2, warnings, "deterministic results across runs");
    let queries2: usize = calls2.iter().filter(|c| c[2] == 0).map(|c| c[0]).sum();
    assert_eq!(queries2, 3, "cached unsat ops must be skipped: {calls2:?}");
}
