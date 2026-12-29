//! CLI contract tests for `cairnc`:
//! error taxonomy, stable exit codes, `--help`/`-h`, `--json` (`cairn.cli.v1`),
//! lock/proof drift classification, and clean stdout/stderr separation.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::ir::emit_canonical_ir;
use cairn::json::{Json, parse as parse_json};
use cairn::sha256::sha256_hex;
use cairn::verify::{LOCK_SCHEMA, load_units_from_paths};

const CLI_SCHEMA: &str = "cairn.cli.v1";

const REQUIRED_USAGE_TOKENS: [&str; 10] = [
    "lint",
    "check",
    "build",
    "verify",
    "proof verify",
    "--out",
    "--extern",
    "--lock",
    "--allow-extern-stubs",
    "--json",
];

const VALID_CA: &str = r#"
unit demo v1

op inc(x: i32) -> i32
  budget mem <= 0B, steps <= 8
  rule   when x < 10 => out == x + 1
{
  if x < 10 {
    return x + 1;
  }
  return x;
}
"#;

const MALFORMED_CA: &str = r#"
unit broken v1

op oops(x: i32 -> {
"#;

const CHECK_ERROR_CA: &str = r#"
unit bad_check v1

op mismatch(x: i32) -> bool
  budget mem <= 0B, steps <= 4
{
  return x;
}
"#;

const EXTERN_CA: &str = r#"
unit extdemo v1

op extern "c" ext_id as "ext_test_id"(x: i32) -> i32
  budget mem <= 0B, steps <= 4
  rule   when x >= 0 => out >= 0
"#;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn_cli_contract_{label}_{}_{id}",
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

fn run_cairnc(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cairnc"))
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn cairnc")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn assert_usage_tokens(text: &str) {
    for token in REQUIRED_USAGE_TOKENS {
        assert!(
            text.contains(token),
            "usage text missing `{token}`:\n{text}"
        );
    }
}

fn parse_single_json_line(out: &Output) -> Json {
    let err = stderr_str(out);
    assert!(
        err.is_empty(),
        "expected empty stderr in --json mode, got:\n{err}"
    );
    let raw = stdout_str(out);
    let lines: Vec<&str> = raw.lines().collect();
    assert_eq!(
        lines.len(),
        1,
        "expected exactly one JSON line on stdout, got {} lines:\n{raw:?}",
        lines.len()
    );
    assert!(!lines[0].is_empty(), "expected non-empty JSON line");
    let parsed = parse_json(lines[0]).expect("stdout line must be valid JSON");
    let entries = parsed.as_object().expect("JSON root must be an object");
    assert_eq!(
        parsed.get("schema").and_then(Json::as_str),
        Some(CLI_SCHEMA)
    );
    for (k, v) in entries {
        assert_ne!(
            *v,
            Json::Null,
            "JSON field `{k}` must be omitted, not null: {raw}"
        );
    }
    parsed
}

fn canonical_ir_sha(path: &Path) -> String {
    let (units, _) = load_units_from_paths(&[path.to_path_buf()]).expect("load unit");
    let prog = check_program(units).expect("check program");
    emit_canonical_ir(&prog).1
}

fn write_lock(lock_path: &Path, src_name: &str, src_sha: &str, ir_sha: &str, archive_sha: &str) {
    let body = format!(
        "{{\n  \"schema\": \"{LOCK_SCHEMA}\",\n  \"canonical_ir_sha256\": \"{ir_sha}\",\n  \"archive_sha256\": \"{archive_sha}\",\n  \"sources\": [\n    {{\"path\": \"{src_name}\", \"sha256\": \"{src_sha}\"}}\n  ]\n}}\n"
    );
    fs::write(lock_path, body).expect("write lock");
}

#[test]
fn no_args_and_usage_errors_exit_2_with_clean_streams() {
    let dir = TempDir::new("usage");
    fs::write(dir.path().join("demo.ca"), VALID_CA).unwrap();

    let no_args = run_cairnc(dir.path(), &[]);
    assert_eq!(no_args.status.code(), Some(2));
    assert!(stdout_str(&no_args).is_empty());
    assert_usage_tokens(&stderr_str(&no_args));

    let json_only = run_cairnc(dir.path(), &["--json"]);
    assert_eq!(json_only.status.code(), Some(2));
    let j = parse_single_json_line(&json_only);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("usage"));
    assert_usage_tokens(j.get("message").and_then(Json::as_str).unwrap());

    let human_usage_cases: [&[&str]; 7] = [
        &["check", "--unknown-flag"],
        &["--unknown-flag"],
        &["bogus"],
        &["build", "demo.ca", "--out"],
        &["build", "demo.ca", "--lock"],
        &["build", "demo.ca", "--extern"],
        &["proof", "verify", "p.json", "--out"],
    ];
    for args in human_usage_cases {
        let out = run_cairnc(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        assert!(stdout_str(&out).is_empty(), "args={args:?}");
        assert!(!stderr_str(&out).is_empty(), "args={args:?}");
    }

    for args in [
        &["check", "--unknown-flag", "--json"][..],
        &["--json", "check", "--unknown-flag"][..],
    ] {
        let out = run_cairnc(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("check"));
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("usage"));
    }
}

#[test]
fn help_exits_0_and_lists_all_commands_and_flags() {
    let dir = TempDir::new("help");
    for args in [&["--help"][..], &["-h"][..], &["check", "--help"][..]] {
        let out = run_cairnc(dir.path(), args);
        assert_eq!(out.status.code(), Some(0), "args={args:?}");
        assert!(stderr_str(&out).is_empty(), "args={args:?}");
        assert_usage_tokens(&stdout_str(&out));
    }

    let help_json = run_cairnc(dir.path(), &["--help", "--json"]);
    assert_eq!(help_json.status.code(), Some(0));
    let j = parse_single_json_line(&help_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("help"));
    assert_usage_tokens(j.get("message").and_then(Json::as_str).unwrap());
}

#[test]
fn missing_malformed_and_static_check_errors_exit_3() {
    let dir = TempDir::new("check_errors");
    fs::write(dir.path().join("broken.ca"), MALFORMED_CA).unwrap();
    fs::write(dir.path().join("bad_check.ca"), CHECK_ERROR_CA).unwrap();

    // Missing input file (human + --json before/after).
    let missing_human = run_cairnc(dir.path(), &["check", "missing.ca"]);
    assert_eq!(missing_human.status.code(), Some(3));
    assert!(stdout_str(&missing_human).is_empty());
    assert!(!stderr_str(&missing_human).is_empty());

    for args in [
        &["check", "missing.ca", "--json"][..],
        &["--json", "check", "missing.ca"][..],
    ] {
        let out = run_cairnc(dir.path(), args);
        assert_eq!(out.status.code(), Some(3), "args={args:?}");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("check"));
        assert_eq!(j.get("kind").and_then(Json::as_str), Some("input"));
        assert!(j.get("verified_cases").is_none());
        assert!(j.get("ir_sha256").is_none());
    }

    // Malformed .ca (human + --json).
    let malformed_human = run_cairnc(dir.path(), &["check", "broken.ca"]);
    assert_eq!(malformed_human.status.code(), Some(3));
    assert!(stdout_str(&malformed_human).is_empty());
    assert!(!stderr_str(&malformed_human).is_empty());

    let malformed_json = run_cairnc(dir.path(), &["check", "broken.ca", "--json"]);
    assert_eq!(malformed_json.status.code(), Some(3));
    let j = parse_single_json_line(&malformed_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("input"));

    // Static type-check error (human + --json).
    let check_human = run_cairnc(dir.path(), &["check", "bad_check.ca"]);
    assert_eq!(check_human.status.code(), Some(3));
    assert!(stdout_str(&check_human).is_empty());
    assert!(!stderr_str(&check_human).is_empty());

    let check_json = run_cairnc(dir.path(), &["check", "bad_check.ca", "--json"]);
    assert_eq!(check_json.status.code(), Some(3));
    let j = parse_single_json_line(&check_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("check"));
}

#[test]
fn successful_check_emits_human_or_single_json_line() {
    let dir = TempDir::new("check_ok");
    let src = dir.path().join("demo.ca");
    fs::write(&src, VALID_CA).unwrap();
    let expected_ir = canonical_ir_sha(&src);

    let human = run_cairnc(dir.path(), &["check", "demo.ca"]);
    assert_eq!(human.status.code(), Some(0));
    assert!(stderr_str(&human).is_empty());
    assert!(stdout_str(&human).contains("cairnc check: OK"));

    for args in [
        &["check", "demo.ca", "--json"][..],
        &["--json", "check", "demo.ca"][..],
    ] {
        let out = run_cairnc(dir.path(), args);
        assert_eq!(out.status.code(), Some(0), "args={args:?}");
        let j = parse_single_json_line(&out);
        assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
        assert_eq!(j.get("command").and_then(Json::as_str), Some("check"));
        assert_eq!(
            j.get("ir_sha256").and_then(Json::as_str),
            Some(expected_ir.as_str())
        );
        assert!(j.get("kind").is_none());
        assert!(j.get("verified_cases").is_none());
    }
}

#[test]
fn verify_lock_digest_mismatch_exits_5_and_matching_lock_exits_0() {
    let dir = TempDir::new("lock");
    let src = dir.path().join("demo.ca");
    let out_dir = dir.path().join("out");
    let archive = out_dir.join("libcairn.a");
    let lock = dir.path().join("cairn.lock.json");
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(&src, VALID_CA).unwrap();
    let archive_bytes = b"dummy-archive-bytes";
    fs::write(&archive, archive_bytes).unwrap();

    let src_sha = sha256_hex(VALID_CA.as_bytes());
    let ir_sha = canonical_ir_sha(&src);
    let wrong_archive_sha = "0".repeat(64);
    write_lock(&lock, "demo.ca", &src_sha, &ir_sha, &wrong_archive_sha);

    let bad_human = run_cairnc(
        dir.path(),
        &[
            "verify",
            "demo.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
        ],
    );
    assert_eq!(bad_human.status.code(), Some(5));
    assert!(stdout_str(&bad_human).is_empty());
    assert!(stderr_str(&bad_human).contains("libcairn.a"));

    let bad_json = run_cairnc(
        dir.path(),
        &[
            "verify",
            "demo.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
    );
    assert_eq!(bad_json.status.code(), Some(5));
    let j = parse_single_json_line(&bad_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("verify"));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("lock"));
    assert!(
        j.get("message")
            .and_then(Json::as_str)
            .unwrap()
            .contains("libcairn.a")
    );

    let good_archive_sha = sha256_hex(archive_bytes);
    write_lock(&lock, "demo.ca", &src_sha, &ir_sha, &good_archive_sha);
    let ok_json = run_cairnc(
        dir.path(),
        &[
            "verify",
            "demo.ca",
            "--out",
            "out",
            "--lock",
            "cairn.lock.json",
            "--json",
        ],
    );
    assert_eq!(ok_json.status.code(), Some(0));
    let j = parse_single_json_line(&ok_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("verify"));
    assert_eq!(
        j.get("ir_sha256").and_then(Json::as_str),
        Some(ir_sha.as_str())
    );
    assert!(j.get("kind").is_none());
}

#[test]
fn build_out_failure_and_extern_refusal_exit_4_as_verify() {
    let dir = TempDir::new("verify_fail");
    fs::write(dir.path().join("demo.ca"), VALID_CA).unwrap();
    fs::write(dir.path().join("ext.ca"), EXTERN_CA).unwrap();

    let bad_out_human = run_cairnc(dir.path(), &["build", "demo.ca", "--out", "/dev/null/x"]);
    assert_eq!(bad_out_human.status.code(), Some(4));
    assert!(stdout_str(&bad_out_human).is_empty());
    assert!(!stderr_str(&bad_out_human).is_empty());

    let bad_out_json = run_cairnc(
        dir.path(),
        &["build", "demo.ca", "--out", "/dev/null/x", "--json"],
    );
    assert_eq!(bad_out_json.status.code(), Some(4));
    let j = parse_single_json_line(&bad_out_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("build"));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("verify"));

    let extern_refused = run_cairnc(
        dir.path(),
        &["build", "ext.ca", "--out", "out_ext", "--json"],
    );
    assert_eq!(extern_refused.status.code(), Some(4));
    let j = parse_single_json_line(&extern_refused);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(j.get("command").and_then(Json::as_str), Some("build"));
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("verify"));
}

#[test]
fn proof_verify_corrupted_valid_and_tampered_exit_codes() {
    let dir = TempDir::new("proof");
    let src = dir.path().join("demo.ca");
    let out_dir = dir.path().join("out");
    fs::write(&src, VALID_CA).unwrap();
    fs::create_dir_all(&out_dir).unwrap();

    let bad_proof = dir.path().join("bad.proof.json");
    fs::write(&bad_proof, "{not-valid-json").unwrap();

    let bad_human = run_cairnc(
        dir.path(),
        &["proof", "verify", "bad.proof.json", "--out", "out"],
    );
    assert_eq!(bad_human.status.code(), Some(5));
    assert!(stdout_str(&bad_human).is_empty());
    assert!(!stderr_str(&bad_human).is_empty());

    let bad_json = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "bad.proof.json",
            "--out",
            "out",
            "--json",
        ],
    );
    assert_eq!(bad_json.status.code(), Some(5));
    let j = parse_single_json_line(&bad_json);
    assert_eq!(j.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(
        j.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(j.get("kind").and_then(Json::as_str), Some("proof"));

    // End-to-end build + proof verify + tamper check in JSON mode.
    let expected_ir = canonical_ir_sha(&src);
    let build_json = run_cairnc(dir.path(), &["build", "demo.ca", "--out", "out", "--json"]);
    assert_eq!(build_json.status.code(), Some(0));
    let jb = parse_single_json_line(&build_json);
    assert_eq!(jb.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(jb.get("command").and_then(Json::as_str), Some("build"));
    assert_eq!(
        jb.get("ir_sha256").and_then(Json::as_str),
        Some(expected_ir.as_str())
    );
    assert!(jb.get("verified_cases").and_then(Json::as_u64).unwrap() > 0);
    assert!(jb.get("kind").is_none());

    let valid_proof = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--source-root",
            dir.path().to_str().unwrap(),
            "--json",
        ],
    );
    assert_eq!(valid_proof.status.code(), Some(0));
    let jp = parse_single_json_line(&valid_proof);
    assert_eq!(jp.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        jp.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(
        jp.get("ir_sha256").and_then(Json::as_str),
        Some(expected_ir.as_str())
    );
    assert!(jp.get("verified_cases").and_then(Json::as_u64).unwrap() > 0);
    assert!(jp.get("kind").is_none());

    let archive = out_dir.join("libcairn.a");
    let mut bytes = fs::read(&archive).unwrap();
    bytes[0] ^= 0xff;
    fs::write(&archive, bytes).unwrap();

    let tampered = run_cairnc(
        dir.path(),
        &[
            "proof",
            "verify",
            "out/cairn.proof.json",
            "--out",
            "out",
            "--source-root",
            dir.path().to_str().unwrap(),
            "--json",
        ],
    );
    assert_eq!(tampered.status.code(), Some(5));
    let jt = parse_single_json_line(&tampered);
    assert_eq!(jt.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(
        jt.get("command").and_then(Json::as_str),
        Some("proof verify")
    );
    assert_eq!(jt.get("kind").and_then(Json::as_str), Some("proof"));
}

#[test]
fn lint_reports_body_warnings_but_not_rules_or_spreads() {
    let dir = TempDir::new("lint");
    let src = r#"unit demo v1
    type S = { a: bool, b: bool, c: bool, d: bool }
    op copy(s: S) -> S
      budget mem <= 0B, steps <= 100
      rule when s.a == true => out.a == true
    {
      if true == s.a {
        return S { a: s.a, b: s.b, c: s.c, d: true };
      } else {
        return S { d: false, ..s };
      }
    }"#;
    fs::write(dir.path().join("demo.ca"), src).unwrap();

    let human = run_cairnc(dir.path(), &["lint", "demo.ca"]);
    assert_eq!(human.status.code(), Some(3));
    assert!(stdout_str(&human).is_empty());
    let herr = stderr_str(&human);
    for code in [
        "bool_verbosity",
        "lazy_budget",
        "redundant_else",
        "struct_copy_bloat",
    ] {
        assert!(herr.contains(code), "missing `{code}` in stderr:\n{herr}");
    }

    let out = run_cairnc(dir.path(), &["--json", "lint", "demo.ca"]);
    let report = parse_single_json_line(&out);
    assert_eq!(out.status.code(), Some(3));
    assert_eq!(report.get("command").and_then(Json::as_str), Some("lint"));
    assert_eq!(report.get("ok"), Some(&Json::Bool(false)));
    let warnings = report.get("warnings").unwrap().as_array().unwrap();
    let mut codes = Vec::new();
    for w in warnings {
        assert_eq!(w.get("op").and_then(Json::as_str), Some("demo.copy"));
        codes.push(w.get("code").unwrap().as_str().unwrap());
    }
    codes.sort();
    assert_eq!(
        codes,
        [
            "bool_verbosity",
            "lazy_budget",
            "redundant_else",
            "struct_copy_bloat"
        ]
    );

    fs::write(dir.path().join("demo.ca"), VALID_CA).unwrap();
    let clean_human = run_cairnc(dir.path(), &["lint", "demo.ca"]);
    assert!(clean_human.status.success());
    assert!(stderr_str(&clean_human).is_empty());
    assert!(stdout_str(&clean_human).contains("cairnc lint: OK"));

    let clean = run_cairnc(dir.path(), &["lint", "demo.ca", "--json"]);
    assert!(clean.status.success());
    assert_eq!(
        parse_single_json_line(&clean).get("warnings"),
        Some(&Json::Array(vec![]))
    );
}

#[test]
fn lint_skips_struct_copy_bloat_for_cross_struct_projections() {
    let dir = TempDir::new("lint_cross_struct");
    let src = r#"unit demo v1
    type State = { tracking: bool, mtime_ms: i64, now_ms: i64, rounds: i32 }
    type StepInput = { tracking: bool, mtime_ms: i64, now_ms: i64, grace_ms: i64 }

    op make_state(now_ms: i64) -> State
      budget mem <= 0B, steps <= 8
    {
      return State { tracking: true, mtime_ms: now_ms, now_ms: now_ms, rounds: 1 };
    }

    op consume(req: StepInput) -> bool
      budget mem <= 0B, steps <= 8
    {
      return req.tracking;
    }

    op project_param(s: State, grace_ms: i64) -> bool
      budget mem <= 0B, steps <= 32
    {
      return consume(StepInput {
        tracking: s.tracking,
        mtime_ms: s.mtime_ms,
        now_ms: s.now_ms,
        grace_ms: grace_ms
      });
    }

    op project_lets(s: State, grace_ms: i64) -> StepInput
      budget mem <= 0B, steps <= 48
    {
      let from_lit: State = State { tracking: false, mtime_ms: 1i64, now_ms: 2i64, rounds: 0 };
      let from_ident: State = s;
      let from_call: State = make_state(s.now_ms);
      let ok1: bool = consume(StepInput {
        tracking: from_lit.tracking,
        mtime_ms: from_lit.mtime_ms,
        now_ms: from_lit.now_ms,
        grace_ms: grace_ms
      });
      let ok2: bool = consume(StepInput {
        tracking: from_ident.tracking,
        mtime_ms: from_ident.mtime_ms,
        now_ms: from_ident.now_ms,
        grace_ms: grace_ms
      });
      if ok1 && ok2 {
        return StepInput {
          tracking: from_call.tracking,
          mtime_ms: from_call.mtime_ms,
          now_ms: from_call.now_ms,
          grace_ms: grace_ms
        };
      }
      let s: StepInput = StepInput {
        tracking: s.tracking,
        mtime_ms: s.mtime_ms,
        now_ms: s.now_ms,
        grace_ms: grace_ms
      };
      return s;
    }"#;
    fs::write(dir.path().join("demo.ca"), src).unwrap();

    let out = run_cairnc(dir.path(), &["lint", "demo.ca", "--json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={} stderr={}",
        stdout_str(&out),
        stderr_str(&out)
    );
    let report = parse_single_json_line(&out);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(report.get("warnings"), Some(&Json::Array(vec![])));
}

#[test]
fn lint_flags_same_struct_copy_bloat_for_params_lets_and_shadowing() {
    let dir = TempDir::new("lint_same_struct");
    let src = r#"unit demo v1
    type S = { a: i32, b: i32, c: i32, d: i32 }
    type Other = { a: i32, b: i32, c: i32, extra: i32 }

    op make_s(v: i32) -> S
      budget mem <= 0B, steps <= 8
    {
      return S { a: v, b: v, c: v, d: 0 };
    }

    op from_param(s: S) -> S
      budget mem <= 0B, steps <= 16
    {
      return S { a: s.a, b: s.b, c: s.c, d: 1 };
    }

    op from_let_lit(v: i32) -> S
      budget mem <= 0B, steps <= 16
    {
      let s: S = S { a: v, b: v, c: v, d: 0 };
      return S { a: s.a, b: s.b, c: s.c, d: 1 };
    }

    op from_let_ident(s: S) -> S
      budget mem <= 0B, steps <= 16
    {
      let alias: S = s;
      return S { a: alias.a, b: alias.b, c: alias.c, d: 1 };
    }

    op from_let_call(v: i32) -> S
      budget mem <= 0B, steps <= 32
    {
      let s: S = make_s(v);
      return S { a: s.a, b: s.b, c: s.c, d: 1 };
    }

    op shadow_restores_scope(s: S, flag: bool) -> S
      budget mem <= 0B, steps <= 32
    {
      if flag {
        let s: Other = Other { a: s.a, b: s.b, c: s.c, extra: 1 };
        return S { a: s.a, b: s.b, c: s.c, d: 2 };
      }
      return S { a: s.a, b: s.b, c: s.c, d: 3 };
    }"#;
    fs::write(dir.path().join("demo.ca"), src).unwrap();

    let out = run_cairnc(dir.path(), &["lint", "demo.ca", "--json"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "stdout={} stderr={}",
        stdout_str(&out),
        stderr_str(&out)
    );
    let report = parse_single_json_line(&out);
    assert_eq!(report.get("ok"), Some(&Json::Bool(false)));
    let warnings = report.get("warnings").unwrap().as_array().unwrap();
    let pairs: Vec<(&str, &str)> = warnings
        .iter()
        .map(|w| {
            (
                w.get("op").and_then(Json::as_str).unwrap(),
                w.get("code").and_then(Json::as_str).unwrap(),
            )
        })
        .collect();
    assert_eq!(
        pairs,
        vec![
            ("demo.from_param", "struct_copy_bloat"),
            ("demo.from_let_lit", "struct_copy_bloat"),
            ("demo.from_let_ident", "struct_copy_bloat"),
            ("demo.from_let_call", "struct_copy_bloat"),
            ("demo.shadow_restores_scope", "struct_copy_bloat"),
        ]
    );
}
