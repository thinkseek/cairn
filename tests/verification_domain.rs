//! Integration tests for boundary-complete `i32` verification domains and
//! reproducible counterexample witnesses (Objective 6).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use cairn::ast::{FieldDecl, TypeRef};
use cairn::check::{ResolvedProgram, check_program};
use cairn::parser::parse_unit;
use cairn::sha256::sha256_hex;
use cairn::verify::{
    BuildOptions, Domain, ExternPolicy, ParamDomain, i32_domain_representatives, op_param_domains,
    verify_and_build, verify_and_build_with_policy,
};

fn fresh_tmp(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir =
        std::env::temp_dir().join(format!("cairn_domain_{tag}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn check(src: &str) -> ResolvedProgram {
    let unit = parse_unit(src).expect("parse fixture");
    check_program(vec![unit]).expect("check fixture")
}

fn domain_leaf_product(domains: &[ParamDomain]) -> u64 {
    fn size(d: &Domain) -> u64 {
        match d {
            Domain::Exhaustive { variants } => *variants as u64,
            Domain::Representatives { values } => values.len() as u64,
            Domain::Representatives64 { values } => values.len() as u64,
            Domain::Product { fields } => fields.iter().map(|(_, fd)| size(fd)).product(),
        }
    }
    domains.iter().map(|pd| size(&pd.domain)).product()
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

#[test]
fn i32_domain_representatives_includes_neighbours_min_max_and_dedupes_deterministically() {
    assert_eq!(
        i32_domain_representatives(&[]),
        vec![i32::MIN, -1, 0, 1, i32::MAX]
    );

    assert_eq!(
        i32_domain_representatives(&[8]),
        vec![i32::MIN, -1, 0, 1, 7, 8, 9, i32::MAX]
    );

    let a = i32_domain_representatives(&[42, 8, -10, 8, 0, 42, 1, -1]);
    let b = i32_domain_representatives(&[-1, 1, 42, -10, 8]);
    assert_eq!(a, b);
    assert_eq!(
        a,
        vec![
            i32::MIN,
            -11,
            -10,
            -9,
            -2,
            -1,
            0,
            1,
            2,
            7,
            8,
            9,
            41,
            42,
            43,
            i32::MAX
        ]
    );

    let extremes = i32_domain_representatives(&[i32::MIN, i32::MAX]);
    assert_eq!(
        extremes,
        vec![i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX - 1, i32::MAX]
    );

    // No arbitrary cap: 60 spaced literals all contribute L-1, L, L+1.
    let many: Vec<i32> = (1..=60).map(|i| i * 10).collect();
    let reps = i32_domain_representatives(&many);
    assert!(
        reps.windows(2).all(|w| w[0] < w[1]),
        "must stay strictly sorted"
    );
    assert_eq!(reps.len(), 5 + 60 * 3);
    for l in many {
        assert!(reps.contains(&(l - 1)));
        assert!(reps.contains(&l));
        assert!(reps.contains(&(l + 1)));
    }
}

#[test]
fn op_param_domains_reports_exhaustive_and_representative_and_product_domains() {
    let prog = check(
        r#"
unit dom_unit v1
type Mode = Alpha | Beta | Gamma
type Req = { mode: Mode, flag: bool, x: i32 }
op extern "c" helper(n: i32) -> i32
  budget mem <= 0B, steps <= 4
op inspect(b: bool, m: Mode, n: i32, req: Req) -> i32
  budget mem <= 0B, steps <= 64
  trace when req.x == 17 => forbid helper
  rule when n == 3 + 5 => out >= 0
  rule when n == -12 => out <= 100
{
  let k: i32 = 25;
  repeat 1 {
    k = k + 0;
  }
  if b && m == Mode.Beta {
    return req.x + k;
  }
  return n;
}
"#,
    );
    let unit = &prog.units[0];
    let op = unit.ops.iter().find(|o| o.name == "inspect").unwrap();
    let domains = op_param_domains(&prog, unit, op);

    // Literals 3 and 5 appear in `3 + 5`; expression result 8 is NOT synthesized.
    let expected_i32 = i32_domain_representatives(&[-12, 0, 3, 5, 17, 25, 100]);
    assert!(
        !expected_i32.contains(&8),
        "must not synthesize expression result 8"
    );
    assert_eq!(
        domains,
        vec![
            ParamDomain {
                param: "b".to_string(),
                domain: Domain::Exhaustive { variants: 2 },
            },
            ParamDomain {
                param: "m".to_string(),
                domain: Domain::Exhaustive { variants: 3 },
            },
            ParamDomain {
                param: "n".to_string(),
                domain: Domain::Representatives {
                    values: expected_i32.clone(),
                },
            },
            ParamDomain {
                param: "req".to_string(),
                domain: Domain::Product {
                    fields: vec![
                        ("mode".to_string(), Domain::Exhaustive { variants: 3 }),
                        ("flag".to_string(), Domain::Exhaustive { variants: 2 }),
                        (
                            "x".to_string(),
                            Domain::Representatives {
                                values: expected_i32,
                            },
                        ),
                    ],
                },
            },
        ]
    );
}

#[test]
#[should_panic(expected = "recursive product")]
fn op_param_domains_rejects_recursive_product_instead_of_recursing_forever() {
    let mut prog = check(
        r#"
unit rec_unit v1
type Node = { val: i32 }
op f(n: Node) -> i32
  budget mem <= 0B, steps <= 8
{
  return n.val;
}
"#,
    );
    // Inject a self-referential struct directly into ResolvedProgram to verify
    // the cycle guard in `op_param_domains` even if upstream checks are bypassed.
    prog.structs.insert(
        ("rec_unit".to_string(), "Node".to_string()),
        vec![FieldDecl {
            name: "next".to_string(),
            ty: TypeRef::Named("Node".to_string()),
        }],
    );
    let unit = &prog.units[0];
    let op = &unit.ops[0];
    let _ = op_param_domains(&prog, unit, op);
}

#[test]
#[should_panic(expected = "recursive product")]
fn op_param_domains_rejects_mutually_recursive_product_instead_of_recursing_forever() {
    let mut prog = check(
        r#"
unit mrec_unit v1
type A = { val: i32 }
type B = { flag: bool }
op f(a: A) -> i32
  budget mem <= 0B, steps <= 8
{
  return a.val;
}
"#,
    );
    // Inject an indirect cycle A -> B -> A directly into ResolvedProgram.
    prog.structs.insert(
        ("mrec_unit".to_string(), "A".to_string()),
        vec![FieldDecl {
            name: "b".to_string(),
            ty: TypeRef::Named("B".to_string()),
        }],
    );
    prog.structs.insert(
        ("mrec_unit".to_string(), "B".to_string()),
        vec![FieldDecl {
            name: "a".to_string(),
            ty: TypeRef::Named("A".to_string()),
        }],
    );
    let unit = &prog.units[0];
    let op = &unit.ops[0];
    let _ = op_param_domains(&prog, unit, op);
}

#[test]
fn e2e_sampling_hole_fails_compile_verify_with_reproducible_witness() {
    let src = r#"
unit hole_pos v1
op id(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when x == 8 => out == 0
{
  return x;
}
"#;
    let prog = check(src);
    let dir = fresh_tmp("hole_pos");
    let out = dir.join("out");
    let err = verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("hole_pos.ca".to_string(), sha256_hex(src.as_bytes()))],
        },
    )
    .expect_err("rule when x == 8 => out == 0 over return x must fail");
    assert!(err.contains("domain: representatives[8]"), "got:\n{err}");
    assert!(err.contains("param x = 8"), "got:\n{err}");
    assert!(err.contains("out = 8"), "got:\n{err}");
    assert!(!out.join("cairn.proof.json").exists());
    assert!(!out.join("libcairn.a").exists());

    // Also confirm via `cairnc build` CLI.
    let ca_path = dir.join("hole_pos.ca");
    fs::write(&ca_path, src).unwrap();
    let cli = Command::new(cairnc_bin())
        .current_dir(&dir)
        .args(["build", "hole_pos.ca", "--out", "cli_out"])
        .output()
        .expect("spawn cairnc");
    assert!(
        !cli.status.success(),
        "cairnc build must fail on x == 8 hole"
    );
    let stderr = String::from_utf8_lossy(&cli.stderr);
    assert!(
        stderr.contains("domain: representatives[8]"),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains("param x = 8"), "stderr:\n{stderr}");
    assert!(stderr.contains("out = 8"), "stderr:\n{stderr}");
    assert!(!dir.join("cli_out/cairn.proof.json").exists());
    assert!(!dir.join("cli_out/libcairn.a").exists());

    // Negative literal `-8` (parsed as Unary Neg over Int(8)) must also be sampled.
    let neg_src = r#"
unit hole_neg v1
op id_neg(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when x == -8 => out == 0
{
  return x;
}
"#;
    let neg_prog = check(neg_src);
    let neg_out = dir.join("neg_out");
    let neg_err = verify_and_build(
        &neg_prog,
        &BuildOptions {
            out_dir: neg_out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect_err("rule when x == -8 => out == 0 over return x must fail");
    assert!(
        neg_err.contains("domain: representatives[8]"),
        "got:\n{neg_err}"
    );
    assert!(neg_err.contains("param x = -8"), "got:\n{neg_err}");
    assert!(neg_err.contains("out = -8"), "got:\n{neg_err}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn e2e_corrected_spec_passes_and_verified_cases_matches_domain_product() {
    let src = r#"
unit fixed_dom v1
type Mode = Quiet | Loud
op id_zero_at_8(x: i32) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when x == 8 => out == 0
{
  if x == 8 {
    return 0;
  }
  return x;
}
op extern "c" side(v: i32) -> i32
  budget mem <= 0B, steps <= 4
op choose(m: Mode, flag: bool, x: i32) -> i32
  budget mem <= 0B, steps <= 32
  trace when x == 20 => forbid side
  rule when x == 12 => out == 12
{
  if x == 12 {
    return 12;
  }
  if flag && m == Mode.Loud {
    return x + 1;
  }
  return x;
}
"#;
    let prog = check(src);
    let unit = &prog.units[0];
    let expected_cases: u64 = unit
        .ops
        .iter()
        .map(|op| domain_leaf_product(&op_param_domains(&prog, unit, op)))
        .sum();
    // id_zero_at_8: literals {0, 8} -> 8 reps.
    // choose: literals {1, 12, 20} -> {MIN, -1, 0, 1, 2, 11, 12, 13, 19, 20, 21, MAX} (12 reps) * 2 * 2 = 48.
    // side (extern "c"): 5 i32 reps.
    assert_eq!(expected_cases, 61);

    let dir = fresh_tmp("fixed_dom");
    let out = dir.join("out");
    let report = verify_and_build_with_policy(
        &prog,
        &BuildOptions {
            out_dir: out.clone(),
            extern_inputs: Vec::new(),
            source_digests: vec![("fixed_dom.ca".to_string(), sha256_hex(src.as_bytes()))],
        },
        ExternPolicy::AllowStubs,
    )
    .expect("corrected spec must pass Compile==Verify");
    assert_eq!(report.verified_cases, expected_cases);

    let proof = fs::read_to_string(&report.proof_path).unwrap();
    assert!(
        proof.contains(&format!("\"verified_cases\": {expected_cases}")),
        "proof:\n{proof}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn e2e_product_param_field_literal_gets_representatives_and_fails_at_field_witness() {
    let bad_src = r#"
unit prod_dom_bad v1
type Point = { flag: bool, x: i32 }
op read_x(p: Point) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when p.x == 8 => out == 0
{
  return p.x;
}
"#;
    let bad_prog = check(bad_src);
    let unit = &bad_prog.units[0];
    let op = &unit.ops[0];
    let domains = op_param_domains(&bad_prog, unit, op);
    assert_eq!(
        domains,
        vec![ParamDomain {
            param: "p".to_string(),
            domain: Domain::Product {
                fields: vec![
                    ("flag".to_string(), Domain::Exhaustive { variants: 2 }),
                    (
                        "x".to_string(),
                        Domain::Representatives {
                            values: vec![i32::MIN, -1, 0, 1, 7, 8, 9, i32::MAX],
                        },
                    ),
                ],
            },
        }]
    );

    let dir = fresh_tmp("prod_dom");
    let bad_out = dir.join("bad_out");
    let err = verify_and_build(
        &bad_prog,
        &BuildOptions {
            out_dir: bad_out.clone(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect_err("product param rule when p.x == 8 => out == 0 over return p.x must fail");
    assert!(err.contains("domain: representatives[8]"), "got:\n{err}");
    assert!(err.contains("param p.x = 8"), "got:\n{err}");
    assert!(err.contains("out = 8"), "got:\n{err}");
    assert!(!bad_out.join("cairn.proof.json").exists());
    assert!(!bad_out.join("libcairn.a").exists());

    let ok_src = r#"
unit prod_dom_ok v1
type Point = { flag: bool, x: i32 }
op read_x(p: Point) -> i32
  budget mem <= 0B, steps <= 16
  trace forbid io
  rule when p.x == 8 => out == 0
{
  if p.x == 8 {
    return 0;
  }
  return p.x;
}
"#;
    let ok_prog = check(ok_src);
    let ok_out = dir.join("ok_out");
    let report = verify_and_build(
        &ok_prog,
        &BuildOptions {
            out_dir: ok_out,
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .expect("corrected product param op must pass Compile==Verify");
    assert_eq!(report.verified_cases, 16);

    let _ = fs::remove_dir_all(&dir);
}
