//! Integration tests for `--fast` / `--no-native-lib` in-process verification
//! and the content-addressed per-op/per-protocol SMT proof cache.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{Json, parse as parse_json};
use cairn::parser::parse_unit;
use cairn::proof::expected_verified_cases;
use cairn::smt::find_smt_solver;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_fast_{label}_{}_{id}", std::process::id()));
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

const POLY_CA: &str = r#"unit fast.poly v1

type Color = Red | Green | Blue

type Box = { n: i32, c: Color, tag: i64 }

op tri(x: i32) -> i32
  budget auto
  rule when true => out == x + x + x
{
  let acc: i32 = 0;
  repeat 3 {
    acc = acc + x;
  }
  return acc;
}

op color_weight(c: Color) -> i32
  budget auto
  rule when true => out >= 1 && out <= 3
{
  let w: i32 = 0;
  match c {
    Color.Red => { w = 1; }
    Color.Green => { w = 2; }
    _ => { w = 3; }
  }
  return w;
}

op bump(b: Box, up: bool) -> Box
  budget auto
  rule when up == true => out.n == b.n + 1 && out.c == b.c && out.tag == b.tag
  rule when up == false => out == b
{
  if up {
    return Box { n: b.n + 1, c: b.c, tag: b.tag };
  }
  return Box { n: b.n, c: b.c, tag: b.tag };
}

op use_tri(x: i32) -> i32
  budget auto
  rule when true => out == x + x + x
{
  let t: i32 = tri(x);
  return t;
}
"#;

const PROTO_CA: &str = r#"unit fast.proto v1

type Phase = Idle | Busy

type ProtoState = { phase: Phase, ok: bool }

op init_state() -> ProtoState
  budget auto
{
  return ProtoState { phase: Phase.Idle, ok: true };
}

op step_state(s: ProtoState) -> ProtoState
  budget auto
{
  if s.phase == Phase.Idle {
    return ProtoState { phase: Phase.Busy, ok: s.ok };
  }
  return ProtoState { phase: Phase.Idle, ok: s.ok };
}

protocol StableOk {
  state: ProtoState
  init: init_state
  bound: 4
  step: step_state
  invariant ok_holds: state.ok == true
}
"#;

const RULE_VIOLATION_CA: &str = r#"unit buggy.rule v1

op id(x: i32) -> i32
  budget auto
  rule when x >= 0 => out > 0
{
  return x;
}
"#;

const DEAD_BRANCH_CA: &str = r#"unit buggy.dead v1

op clamp2(x: i32) -> i32
  budget auto
  rule when x >= 0 => out >= 0
{
  if x > 10 {
    return 1;
  }
  if x > 20 {
    return 2;
  }
  return 0;
}
"#;

const VACUOUS_RULE_CA: &str = r#"unit buggy.vacuous v1

op id(x: i32) -> i32
  budget auto
  rule when x > 0 && x < 0 => out == 0
{
  return x;
}
"#;

const BUDGET_VIOLATION_CA: &str = r#"unit buggy.budget v1

op id(x: i32) -> i32
  budget mem <= 0B, steps <= 0
{
  return x;
}
"#;

const EXTERN_CA: &str = r#"unit buggy.ext v1

op extern "c" ext_id(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out == x
"#;

fn run_cairnc(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd)
        .args(args)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_SMT_CACHE")
        .env_remove("CAIRN_SMT_CACHE_DIR")
        .env_remove("CAIRN_REQUIRE_SMT")
        .env_remove("CAIRN_VERIFY_EMITTED");
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn cairnc")
}

fn assert_ok(out: &Output, label: &str) {
    assert!(
        out.status.success(),
        "{label} failed (code={:?}):\nSTDOUT:\n{}\nSTDERR:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn json_of(out: &Output) -> Json {
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    parse_json(text.trim()).unwrap_or_else(|e| panic!("invalid json ({e}): {text}"))
}

fn payload(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn build_both_emit_rust(label: &str, src: &str) -> (Json, Json, TempDir) {
    let root = TempDir::new(label);
    fs::write(root.path().join("prog.ca"), src).expect("write source");
    let fast_out = TempDir::new(&format!("{label}_fast_out"));
    let default_out = TempDir::new(&format!("{label}_default_out"));
    let default = run_cairnc(
        root.path(),
        &[
            "build",
            "prog.ca",
            "--out",
            default_out.path().to_str().unwrap(),
            "--emit-rust",
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0")],
    );
    assert_ok(&default, &format!("{label} default build"));
    let fast = run_cairnc(
        root.path(),
        &[
            "build",
            "prog.ca",
            "--out",
            fast_out.path().to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0")],
    );
    assert_ok(&fast, &format!("{label} fast build"));
    let dj = json_of(&default);
    let fj = json_of(&fast);
    assert_eq!(dj.get("backend").and_then(Json::as_str), Some("clang-llvm"));
    assert_eq!(
        fj.get("backend").and_then(Json::as_str),
        Some("inproc-eval-smt")
    );
    assert_eq!(
        dj.get("verified_cases").and_then(Json::as_u64),
        fj.get("verified_cases").and_then(Json::as_u64),
        "{label}: verified_cases mismatch"
    );
    assert_eq!(
        dj.get("rust_sha256").and_then(Json::as_str),
        fj.get("rust_sha256").and_then(Json::as_str),
        "{label}: emitted Rust digest mismatch"
    );
    assert_eq!(
        dj.get("protocols"),
        fj.get("protocols"),
        "{label}: protocol proof records mismatch"
    );
    let d_src = fs::read(default_out.path().join("cairn_verified.rs")).expect("default rust");
    let f_src = fs::read(fast_out.path().join("cairn_verified.rs")).expect("fast rust");
    assert_eq!(d_src, f_src, "{label}: emitted Rust bytes mismatch");
    assert!(
        !fast_out.path().join("libcairn.a").exists(),
        "{label}: fast build must not emit a native archive"
    );
    (dj, fj, root)
}

#[test]
fn fast_inproc_matches_clang_llvm_rust_and_cases_on_poly_and_protocol() {
    for (label, src) in [("poly", POLY_CA), ("proto", PROTO_CA)] {
        let _ = build_both_emit_rust(label, src);
    }

    // Direct library evaluator must match the native verifier's case count.
    for src in [POLY_CA, PROTO_CA] {
        let prog = check_program(vec![parse_unit(src).expect("parse")]).expect("check");
        let cases = cairn::eval::verify_program_inproc(&prog).expect("inproc eval");
        assert_eq!(cases, expected_verified_cases(&prog));
    }
}

#[test]
fn fast_matches_clang_llvm_on_repo_kernel_and_ledger() {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for (label, rel) in [
        ("kernel", "spec/intent/kernel.ca"),
        ("ledger", "examples/fintech-ledger/ledger.ca"),
    ] {
        let src = fs::read_to_string(manifest.join(rel)).expect("read fixture");
        let _ = build_both_emit_rust(label, &src);
    }
}

#[test]
fn fast_rejects_buggy_ops_and_extern_fail_closed() {
    let root = TempDir::new("buggy");
    let cases: [(&str, &str, &str); 4] = [
        ("rule.ca", RULE_VIOLATION_CA, "rule #0"),
        ("vacuous.ca", VACUOUS_RULE_CA, "VACUOUS RULE"),
        ("budget.ca", BUDGET_VIOLATION_CA, "budget violation"),
        ("extern.ca", EXTERN_CA, "extern"),
    ];
    for (name, src, needle) in cases {
        fs::write(root.path().join(name), src).expect("write fixture");
        let out_dir = TempDir::new("buggy_out");
        let out = run_cairnc(
            root.path(),
            &[
                "build",
                name,
                "--out",
                out_dir.path().to_str().unwrap(),
                "--emit-rust",
                "--fast",
                "--json",
            ],
            &[("CAIRN_SMT_CACHE", "0")],
        );
        assert!(!out.status.success(), "{name} must be rejected");
        let text = payload(&out);
        assert!(
            text.contains(needle),
            "{name}: expected `{needle}` in failure, got:\n{text}"
        );
    }

    if find_smt_solver().is_some() {
        fs::write(root.path().join("dead.ca"), DEAD_BRANCH_CA).expect("write dead branch");
        let out_dir = TempDir::new("dead_out");
        let out = run_cairnc(
            root.path(),
            &[
                "build",
                "dead.ca",
                "--out",
                out_dir.path().to_str().unwrap(),
                "--emit-rust",
                "--fast",
                "--json",
            ],
            &[("CAIRN_SMT_CACHE", "0")],
        );
        assert!(!out.status.success(), "dead branch must be rejected");
        let text = payload(&out);
        assert!(
            text.contains("DEAD BRANCH") && text.contains("clamp2"),
            "expected DEAD BRANCH diagnostic, got:\n{text}"
        );
    }

    // --fast requires at least one high-level emit target.
    fs::write(root.path().join("ok.ca"), POLY_CA).expect("write ok");
    let out_dir = TempDir::new("noemit_out");
    let out = run_cairnc(
        root.path(),
        &[
            "build",
            "ok.ca",
            "--out",
            out_dir.path().to_str().unwrap(),
            "--fast",
        ],
        &[("CAIRN_SMT_CACHE", "0")],
    );
    assert!(
        !out.status.success(),
        "--fast without emit target must fail"
    );
    assert!(payload(&out).contains("requires at least one emitted target"));
}

#[test]
fn fast_proof_verify_succeeds_and_detects_tampering() {
    let root = TempDir::new("proof");
    fs::write(root.path().join("prog.ca"), PROTO_CA).expect("write proto");
    let out_dir = TempDir::new("proof_out");
    let build = run_cairnc(
        root.path(),
        &[
            "build",
            "prog.ca",
            "--out",
            out_dir.path().to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0")],
    );
    assert_ok(&build, "fast proto build");
    let proof_path = out_dir.path().join("cairn.proof.json");
    let proof_text = fs::read_to_string(&proof_path).expect("read proof");
    assert!(proof_text.contains("\"backend\": \"inproc-eval-smt\""));
    assert!(!proof_text.contains("native_archive_sha256"));

    let verify = |label: &str| -> Output {
        run_cairnc(
            root.path(),
            &[
                "proof",
                "verify",
                proof_path.to_str().unwrap(),
                "--out",
                out_dir.path().to_str().unwrap(),
                "--source-root",
                root.path().to_str().unwrap(),
                "--json",
            ],
            &[("CAIRN_SMT_CACHE", "0")],
        )
        .tap_ok(label)
    };
    let ok = verify("fast proof verify");
    let report = json_of(&ok);
    assert_eq!(report.get("ok"), Some(&Json::Bool(true)));

    // Tamper with emitted Rust artifact.
    let rust_path = out_dir.path().join("cairn_verified.rs");
    let original_rust = fs::read(&rust_path).expect("read rust");
    let mut tampered = original_rust.clone();
    tampered.extend_from_slice(b"\n// tamper\n");
    fs::write(&rust_path, &tampered).expect("tamper rust");
    let bad = verify_raw(root.path(), &proof_path, out_dir.path());
    assert!(
        !bad.status.success(),
        "tampered Rust artifact must fail proof verify"
    );
    assert!(payload(&bad).contains("rust_sha256"));
    fs::write(&rust_path, &original_rust).expect("restore rust");

    // Tamper with proof manifest digest.
    let original_proof = proof_text.clone();
    let needle = "\"rust_sha256\": \"";
    let pos = original_proof.find(needle).expect("rust digest") + needle.len();
    let mut chars: Vec<char> = original_proof.chars().collect();
    let byte_off = original_proof[..pos].chars().count();
    chars[byte_off] = if chars[byte_off] == '0' { '1' } else { '0' };
    let mutated_proof: String = chars.into_iter().collect();
    fs::write(&proof_path, &mutated_proof).expect("tamper proof");
    let bad = verify_raw(root.path(), &proof_path, out_dir.path());
    assert!(
        !bad.status.success(),
        "tampered proof digest must fail proof verify"
    );
    fs::write(&proof_path, &original_proof).expect("restore proof");

    // Tamper with source file.
    let source_path = root.path().join("prog.ca");
    let original_src = fs::read_to_string(&source_path).expect("read source");
    fs::write(&source_path, format!("{original_src}\n")).expect("tamper source");
    let bad = verify_raw(root.path(), &proof_path, out_dir.path());
    assert!(
        !bad.status.success(),
        "tampered source must fail proof verify"
    );
    assert!(payload(&bad).contains("sources"));
    fs::write(&source_path, original_src).expect("restore source");

    let ok = verify("restored fast proof verify");
    assert_eq!(json_of(&ok).get("ok"), Some(&Json::Bool(true)));
}

trait TapOk {
    fn tap_ok(self, label: &str) -> Self;
}

impl TapOk for Output {
    fn tap_ok(self, label: &str) -> Self {
        assert_ok(&self, label);
        self
    }
}

fn verify_raw(root: &Path, proof: &Path, out_dir: &Path) -> Output {
    run_cairnc(
        root,
        &[
            "proof",
            "verify",
            proof.to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            root.to_str().unwrap(),
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0")],
    )
}

fn cache_entries(dir: &Path) -> Vec<PathBuf> {
    match fs::read_dir(dir) {
        Ok(rd) => rd
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_file())
            .collect(),
        Err(_) => Vec::new(),
    }
}

fn fast_build_in(
    root: &Path,
    src_name: &str,
    out_dir: &Path,
    cache_dir: &Path,
    extra_env: &[(&str, &str)],
) -> Output {
    let mut envs: Vec<(&str, &str)> = vec![("CAIRN_SMT_CACHE_DIR", cache_dir.to_str().unwrap())];
    envs.extend_from_slice(extra_env);
    run_cairnc(
        root,
        &[
            "build",
            src_name,
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        &envs,
    )
}

#[test]
fn smt_cache_hit_is_identical_and_invalidates_on_one_byte_op_edit() {
    let root = TempDir::new("cache");
    fs::write(root.path().join("prog.ca"), POLY_CA).expect("write poly");
    let cache = TempDir::new("cache_dir");
    let out1 = TempDir::new("cache_out1");
    let out2 = TempDir::new("cache_out2");

    let r1 = fast_build_in(root.path(), "prog.ca", out1.path(), cache.path(), &[]);
    assert_ok(&r1, "cache cold build");
    let files1 = cache_entries(cache.path());
    assert!(!files1.is_empty(), "cold build must populate SMT cache");
    for f in &files1 {
        let text = fs::read_to_string(f).unwrap_or_default();
        assert!(text.starts_with("ok\n"), "cache entry must be success-only");
    }
    let proof1 = fs::read(out1.path().join("cairn.proof.json")).expect("proof1");
    let rust1 = fs::read(out1.path().join("cairn_verified.rs")).expect("rust1");

    let r2 = fast_build_in(root.path(), "prog.ca", out2.path(), cache.path(), &[]);
    assert_ok(&r2, "cache warm build");
    let files2 = cache_entries(cache.path());
    assert_eq!(files1.len(), files2.len(), "cache hit must not add entries");
    let proof2 = fs::read(out2.path().join("cairn.proof.json")).expect("proof2");
    assert_eq!(
        proof1, proof2,
        "cache hit must produce identical proof bytes"
    );
    assert_eq!(
        rust1,
        fs::read(out2.path().join("cairn_verified.rs")).expect("rust2")
    );
    assert_eq!(json_of(&r1).get("protocols"), json_of(&r2).get("protocols"));

    // One-byte op edit changes the exact SMT query bytes -> immediate cache miss.
    let edited = POLY_CA.replace("acc = acc + x;", "acc = acc + x + 0;");
    assert_ne!(edited, POLY_CA);
    fs::write(root.path().join("prog2.ca"), &edited).expect("write edited");
    let out3 = TempDir::new("cache_out3");
    let r3 = fast_build_in(root.path(), "prog2.ca", out3.path(), cache.path(), &[]);
    assert_ok(&r3, "edited op build");
    let files3 = cache_entries(cache.path());
    assert!(
        files3.len() > files2.len(),
        "edited op must miss the previous cache key"
    );
    let rust3 = fs::read(out3.path().join("cairn_verified.rs")).expect("rust3");
    assert_ne!(rust1, rust3, "edited op must change emitted Rust");

    // Disabling the cache must not create cache entries.
    let disabled_dir = TempDir::new("cache_disabled");
    let out4 = TempDir::new("cache_out4");
    let r4 = fast_build_in(
        root.path(),
        "prog.ca",
        out4.path(),
        disabled_dir.path(),
        &[("CAIRN_SMT_CACHE", "0")],
    );
    assert_ok(&r4, "cache-disabled build");
    assert!(
        cache_entries(disabled_dir.path()).is_empty(),
        "CAIRN_SMT_CACHE=0 must not write cache entries"
    );
}

#[test]
fn smt_cache_protocol_records_and_xdg_dir_and_failures_uncached() {
    let root = TempDir::new("proto_cache");
    fs::write(root.path().join("proto.ca"), PROTO_CA).expect("write proto");
    let cache = TempDir::new("proto_cache_dir");
    let out1 = TempDir::new("proto_out1");
    let out2 = TempDir::new("proto_out2");
    let r1 = fast_build_in(root.path(), "proto.ca", out1.path(), cache.path(), &[]);
    assert_ok(&r1, "proto cold build");
    let count1 = cache_entries(cache.path()).len();
    assert!(count1 > 0, "protocol verification must populate cache");
    let r2 = fast_build_in(root.path(), "proto.ca", out2.path(), cache.path(), &[]);
    assert_ok(&r2, "proto warm build");
    assert_eq!(cache_entries(cache.path()).len(), count1);
    let p1 = json_of(&r1);
    let p2 = json_of(&r2);
    assert_eq!(p1.get("protocols"), p2.get("protocols"));
    assert!(
        p1.get("protocols").is_some(),
        "protocol proof record expected"
    );
    assert_eq!(
        fs::read(out1.path().join("cairn.proof.json")).unwrap(),
        fs::read(out2.path().join("cairn.proof.json")).unwrap()
    );

    // XDG_CACHE_HOME resolution + 0700 directory mode on Unix.
    let xdg = TempDir::new("xdg");
    let out3 = TempDir::new("xdg_out");
    let r3 = run_cairnc(
        root.path(),
        &[
            "build",
            "proto.ca",
            "--out",
            out3.path().to_str().unwrap(),
            "--emit-rust",
            "--fast",
            "--json",
        ],
        &[("XDG_CACHE_HOME", xdg.path().to_str().unwrap())],
    );
    assert_ok(&r3, "xdg cache build");
    let smt_dir = xdg.path().join("cairn").join("smt-v1");
    assert!(
        smt_dir.is_dir(),
        "expected XDG cache dir {}",
        smt_dir.display()
    );
    assert!(!cache_entries(&smt_dir).is_empty());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&smt_dir).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "SMT cache dir must be 0700, got {mode:o}");
    }

    // Failures/timeouts must never be cached.
    fs::write(root.path().join("bug.ca"), RULE_VIOLATION_CA).expect("write bug");
    let fail_cache = TempDir::new("fail_cache");
    let fail_out = TempDir::new("fail_out");
    let bad = fast_build_in(
        root.path(),
        "bug.ca",
        fail_out.path(),
        fail_cache.path(),
        &[],
    );
    assert!(!bad.status.success(), "buggy op must fail");
    assert!(
        cache_entries(fail_cache.path()).is_empty(),
        "failed SMT verification must not be cached"
    );
}

#[test]
fn smt_cache_is_concurrent_safe_and_reused_without_corruption() {
    let root = TempDir::new("concurrent");
    fs::write(root.path().join("prog.ca"), POLY_CA).expect("write poly");
    let cache = TempDir::new("concurrent_cache");
    let outs: Vec<TempDir> = (0..6).map(|_| TempDir::new("concurrent_out")).collect();
    let cache_str = cache.path().to_str().unwrap().to_owned();
    let results: Vec<Output> = std::thread::scope(|scope| {
        let handles: Vec<_> = outs
            .iter()
            .map(|out| {
                let root_path = root.path().to_path_buf();
                let out_path = out.path().to_path_buf();
                let cache_dir = cache_str.clone();
                scope.spawn(move || {
                    run_cairnc(
                        &root_path,
                        &[
                            "build",
                            "prog.ca",
                            "--out",
                            out_path.to_str().unwrap(),
                            "--emit-rust",
                            "--fast",
                            "--json",
                        ],
                        &[("CAIRN_SMT_CACHE_DIR", &cache_dir)],
                    )
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("concurrent build thread panicked"))
            .collect()
    });
    for (idx, out) in results.iter().enumerate() {
        assert_ok(out, &format!("concurrent build #{idx}"));
    }
    let first = fs::read(outs[0].path().join("cairn.proof.json")).expect("proof");
    for out in &outs[1..] {
        assert_eq!(
            first,
            fs::read(out.path().join("cairn.proof.json")).expect("proof"),
            "concurrent builds must emit identical proofs"
        );
    }
    let entries = cache_entries(cache.path());
    assert!(!entries.is_empty());
    for f in &entries {
        if f.extension().is_some_and(|e| e == "tmp") {
            panic!("leftover temp cache file {}", f.display());
        }
    }
    // A subsequent build hits the populated cache and succeeds identically.
    let final_out = TempDir::new("concurrent_final");
    let final_run = fast_build_in(root.path(), "prog.ca", final_out.path(), cache.path(), &[]);
    assert_ok(&final_run, "post-concurrency cache hit build");
    assert_eq!(
        first,
        fs::read(final_out.path().join("cairn.proof.json")).expect("final proof")
    );
}

const RICH_FAST_ORACLE_CA: &str = r#"unit fast.oracle v1

type Tier = Low | Mid | High

type Frame = { z_flag: bool, tier: Tier, a_val: i64, m_val: i32 }

op scale_i32(x: i32, d: i32) -> i32
  budget auto
{
  let acc: i32 = x / d;
  repeat 2 {
    acc = acc + (x % d);
  }
  return acc;
}

op eval_frame(f: Frame, b: i64, c: i64) -> Frame
  budget auto
  rule when f.tier == Tier.Low => out.tier == Tier.Low
{
  let qf: i64 = i64_mul_div_floor(f.a_val, b, c);
  let qc: i64 = i64_mul_div_ceil(f.a_val, b, c);
  let bonus: i32 = 0;
  match f.tier {
    Tier.Low => { bonus = 0; }
    Tier.Mid => { bonus = scale_i32(f.m_val, 3); }
    _ => { bonus = scale_i32(f.m_val, -2); }
  }
  if f.z_flag {
    return Frame { a_val: qf, m_val: f.m_val + bonus, ..f };
  }
  return Frame { a_val: qc, m_val: f.m_val - bonus, ..f };
}
"#;

fn find_tool_opt(name: &str, extras: &[&str]) -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path) {
            let p = dir.join(name);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    for d in extras {
        let p = Path::new(d).join(name);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

fn find_real_tool(name: &str, extras: &[&str]) -> PathBuf {
    find_tool_opt(name, extras).unwrap_or_else(|| panic!("required tool `{name}` not found"))
}

fn all_emitted_sources(prog: &cairn::check::ResolvedProgram) -> (String, String, String, String) {
    (
        cairn::rust_emit::emit_rust_module(prog).expect("emit rust"),
        cairn::go_emit::emit_go_module(prog, "fastpkg").expect("emit go"),
        cairn::ts_emit::emit_ts_module(prog).expect("emit ts"),
        cairn::py_emit::emit_py_module(prog).expect("emit py"),
    )
}

#[cfg(unix)]
fn write_exec_script(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).expect("write script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod script");
}

#[cfg(unix)]
fn write_trap_shim(bin: &Path, tool: &str, sentinel: &Path) {
    write_exec_script(
        &bin.join(tool),
        &format!(
            "#!/bin/sh\necho '{tool}' \"$@\" >> '{}'\nexit 99\n",
            sentinel.display()
        ),
    );
}

#[cfg(unix)]
fn write_forward_shim(bin: &Path, tool: &str, real: &Path) {
    write_exec_script(
        &bin.join(tool),
        &format!("#!/bin/sh\nexec '{}' \"$@\"\n", real.display()),
    );
}

#[cfg(unix)]
fn run_cairnc_with_path(cwd: &Path, args: &[&str], path: &Path, envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cairnc"));
    cmd.current_dir(cwd)
        .args(args)
        .env("PATH", path)
        .env_remove("CAIRN_DISABLE_SMT")
        .env_remove("CAIRN_SMT_CACHE")
        .env_remove("CAIRN_SMT_CACHE_DIR")
        .env_remove("CAIRN_REQUIRE_SMT")
        .env_remove("CAIRN_VERIFY_EMITTED");
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn cairnc")
}

fn extra_tool_dirs() -> [&'static str; 5] {
    [
        "/data00/spawn-gate-toolchain/current/bin",
        "/data00/spawn-toolchain/bin",
        "/usr/local/go/bin",
        "/opt/homebrew/bin",
        "/usr/bin",
    ]
}

fn oracle_path_env() -> String {
    let mut dirs: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    for extra in extra_tool_dirs() {
        let p = PathBuf::from(extra);
        if p.is_dir() && !dirs.contains(&p) {
            dirs.push(p);
        }
    }
    std::env::join_paths(dirs)
        .expect("join PATH")
        .to_string_lossy()
        .into_owned()
}

#[test]
fn fast_emit_all_verify_emitted_and_env_var_succeed_and_pass_proof_verify() {
    let root = TempDir::new("fast_emit_all_oracle");
    let ca_path = root.path().join("rich.ca");
    fs::write(&ca_path, RICH_FAST_ORACLE_CA).expect("write rich.ca");
    let out_flag = TempDir::new("fast_emit_all_flag");
    let out_env = TempDir::new("fast_emit_all_env");
    let path_env = oracle_path_env();

    let build_flag = run_cairnc(
        root.path(),
        &[
            "build",
            "rich.ca",
            "--out",
            out_flag.path().to_str().unwrap(),
            "--fast",
            "--emit-all",
            "--go-package=fastpkg",
            "--verify-emitted",
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0"), ("PATH", &path_env)],
    );
    assert_ok(&build_flag, "fast --emit-all --verify-emitted");
    let j_flag = json_of(&build_flag);
    assert_eq!(
        j_flag.get("backend").and_then(Json::as_str),
        Some("inproc-eval-smt")
    );
    assert!(!out_flag.path().join("libcairn.a").exists());
    for (field, file) in [
        ("rust_sha256", "cairn_verified.rs"),
        ("go_sha256", "cairn_verified.go"),
        ("ts_sha256", "cairn_verified.ts"),
        ("py_sha256", "cairn_verified.py"),
    ] {
        let bytes = fs::read(out_flag.path().join(file)).expect("read emitted target");
        let digest = cairn::sha256::sha256_hex(&bytes);
        assert_eq!(
            j_flag.get(field).and_then(Json::as_str),
            Some(digest.as_str()),
            "{file} sha256 mismatch"
        );
    }

    let proof_path = out_flag.path().join("cairn.proof.json");
    let pv = run_cairnc(
        root.path(),
        &[
            "proof",
            "verify",
            proof_path.to_str().unwrap(),
            "--out",
            out_flag.path().to_str().unwrap(),
            "--source-root",
            root.path().to_str().unwrap(),
            "--json",
        ],
        &[("CAIRN_SMT_CACHE", "0"), ("PATH", &path_env)],
    );
    assert_ok(&pv, "proof verify on fast --emit-all --verify-emitted");
    assert_eq!(json_of(&pv).get("ok"), Some(&Json::Bool(true)));

    let build_env = run_cairnc(
        root.path(),
        &[
            "build",
            "rich.ca",
            "--out",
            out_env.path().to_str().unwrap(),
            "--fast",
            "--emit-all",
            "--go-package=fastpkg",
            "--json",
        ],
        &[
            ("CAIRN_SMT_CACHE", "0"),
            ("CAIRN_VERIFY_EMITTED", "1"),
            ("PATH", &path_env),
        ],
    );
    assert_ok(&build_env, "fast --emit-all with CAIRN_VERIFY_EMITTED=1");
    assert!(!out_env.path().join("libcairn.a").exists());
    assert_eq!(
        fs::read(&proof_path).expect("flag proof"),
        fs::read(out_env.path().join("cairn.proof.json")).expect("env proof")
    );
}

#[test]
fn fast_verify_emitted_succeeds_without_c_compilers() {
    let prog = check_program(vec![parse_unit(RICH_FAST_ORACLE_CA).expect("parse")]).expect("check");
    let (rs_src, go_src, ts_src, py_src) = all_emitted_sources(&prog);
    let lib_out = TempDir::new("inproc_lib_only");
    let saved_path = std::env::var_os("PATH");
    let full_path = oracle_path_env();
    // Run direct library parity check using resolved tool dirs without touching libcairn.a.
    let _ = &saved_path;
    let _ = &full_path;
    let report = {
        #[cfg(unix)]
        {
            let root = TempDir::new("inproc_lib_cli");
            fs::write(root.path().join("rich.ca"), RICH_FAST_ORACLE_CA).expect("write rich.ca");
            let extras = extra_tool_dirs();
            let go_real = find_real_tool("go", &extras);
            let node_real = find_real_tool("node", &extras);
            let py_real = find_real_tool("python3", &extras);
            let rustc_real = find_real_tool("rustc", &extras);
            let z3_opt = find_tool_opt("z3", &extras);

            // 1. Strict zero-C-compiler/archiver PATH for --emit-ts/--emit-py and --emit-go/--emit-ts/--emit-py.
            let strict_bin = TempDir::new("strict_zero_cc_bin");
            let strict_sentinel = root.path().join("strict_trap.log");
            for bad in ["clang", "cc", "gcc", "zig", "ar"] {
                write_trap_shim(strict_bin.path(), bad, &strict_sentinel);
            }
            write_forward_shim(strict_bin.path(), "go", &go_real);
            write_forward_shim(strict_bin.path(), "node", &node_real);
            write_forward_shim(strict_bin.path(), "python3", &py_real);
            if let Some(ref z3) = z3_opt {
                write_forward_shim(strict_bin.path(), "z3", z3);
            }
            for (label, extra_flags, files) in [
                (
                    "ts_py",
                    vec!["--emit-ts", "--emit-py"],
                    vec!["cairn_verified.ts", "cairn_verified.py"],
                ),
                (
                    "go_ts_py",
                    vec![
                        "--emit-go",
                        "--go-package=fastpkg",
                        "--emit-ts",
                        "--emit-py",
                    ],
                    vec![
                        "cairn_verified.go",
                        "cairn_verified.ts",
                        "cairn_verified.py",
                    ],
                ),
            ] {
                let out_dir = TempDir::new(&format!("strict_{label}_out"));
                let mut args = vec![
                    "build",
                    "rich.ca",
                    "--out",
                    out_dir.path().to_str().unwrap(),
                    "--fast",
                ];
                args.extend(extra_flags);
                args.extend(["--verify-emitted", "--json"]);
                let out = run_cairnc_with_path(
                    root.path(),
                    &args,
                    strict_bin.path(),
                    &[("CAIRN_SMT_CACHE", "0")],
                );
                assert_ok(&out, &format!("strict zero-cc --fast {label}"));
                assert!(!strict_sentinel.exists(), "C compiler/archiver invoked");
                assert!(!out_dir.path().join("libcairn.a").exists());
                for f in files {
                    assert!(out_dir.path().join(f).is_file(), "missing {f}");
                }
            }

            // 2. --emit-all PATH: forbid clang/gcc/zig/ar and forbid cc compiling .c/.ll/.a.
            let all_bin = TempDir::new("all_zero_cc_bin");
            let all_sentinel = root.path().join("all_trap.log");
            for bad in ["clang", "gcc", "zig", "ar"] {
                write_trap_shim(all_bin.path(), bad, &all_sentinel);
            }
            let real_cc = find_real_tool("cc", &["/usr/bin"]);
            write_exec_script(
                &all_bin.path().join("cc"),
                &format!(
                    "#!/bin/sh\nfor a in \"$@\"; do\n  case \"$a\" in\n    *.c|*.ll|*.a|-c|-std=*) echo \"cc-compile $a\" >> '{}'; exit 99 ;;\n  esac\ndone\nexec '{}' \"$@\"\n",
                    all_sentinel.display(),
                    real_cc.display()
                ),
            );
            write_forward_shim(all_bin.path(), "rustc", &rustc_real);
            write_forward_shim(all_bin.path(), "go", &go_real);
            write_forward_shim(all_bin.path(), "node", &node_real);
            write_forward_shim(all_bin.path(), "python3", &py_real);
            if let Some(ref z3) = z3_opt {
                write_forward_shim(all_bin.path(), "z3", z3);
            }
            let all_out = TempDir::new("all_zero_cc_out");
            let out_all = run_cairnc_with_path(
                root.path(),
                &[
                    "build",
                    "rich.ca",
                    "--out",
                    all_out.path().to_str().unwrap(),
                    "--fast",
                    "--emit-all",
                    "--go-package=fastpkg",
                    "--verify-emitted",
                    "--json",
                ],
                all_bin.path(),
                &[("CAIRN_SMT_CACHE", "0")],
            );
            assert_ok(&out_all, "zero-cc-compile --fast --emit-all");
            assert!(
                !all_sentinel.exists(),
                "C/LLVM compiler or archiver invoked"
            );
            assert!(!all_out.path().join("libcairn.a").exists());
            for f in [
                "cairn_verified.rs",
                "cairn_verified.go",
                "cairn_verified.ts",
                "cairn_verified.py",
                "cairn.proof.json",
            ] {
                assert!(all_out.path().join(f).is_file(), "missing {f}");
            }
        }
        cairn::diff_oracle::verify_emitted_parity_inproc(
            &prog,
            lib_out.path(),
            &cairn::diff_oracle::EmittedSources {
                rust: Some(&rs_src),
                go: Some(("fastpkg", &go_src)),
                ts: Some(&ts_src),
                py: Some(&py_src),
            },
        )
        .expect("direct verify_emitted_parity_inproc must pass")
    };
    assert!(report.checked_rust && report.checked_go && report.checked_ts && report.checked_py);
    assert!(report.ops_checked >= 2);
    assert!(report.vectors_per_backend > 0);
    assert!(!lib_out.path().join("libcairn.a").exists());
}

#[test]
fn fast_verify_emitted_catches_tampering_and_cleans_up_on_failure() {
    let prog = check_program(vec![parse_unit(RICH_FAST_ORACLE_CA).expect("parse")]).expect("check");
    let (rs_src, go_src, ts_src, py_src) = all_emitted_sources(&prog);
    let out_dir = TempDir::new("inproc_tamper_lib");

    let empty_err = cairn::diff_oracle::verify_emitted_parity_inproc(
        &prog,
        out_dir.path(),
        &cairn::diff_oracle::EmittedSources {
            rust: None,
            go: None,
            ts: None,
            py: None,
        },
    )
    .expect_err("empty sources must fail");
    assert!(empty_err.contains("requires at least one emitted target"));

    let mut_rs = rs_src.replacen(
        "FastOracleTier::Low => {\n            0i32\n        }",
        "FastOracleTier::Low => {\n            1i32\n        }",
        1,
    );
    let mut_go = go_src.replacen("bonus = int32(0)", "bonus = int32(1)", 1);
    let mut_ts = ts_src.replacen("bonus = 0;", "bonus = 1;", 1);
    let mut_py = py_src.replacen("bonus = 0", "bonus = 1", 1);
    assert_ne!(mut_rs, rs_src);
    assert_ne!(mut_go, go_src);
    assert_ne!(mut_ts, ts_src);
    assert_ne!(mut_py, py_src);

    for (backend, sources) in [
        (
            "rust",
            cairn::diff_oracle::EmittedSources {
                rust: Some(&mut_rs),
                go: None,
                ts: None,
                py: None,
            },
        ),
        (
            "go",
            cairn::diff_oracle::EmittedSources {
                rust: None,
                go: Some(("fastpkg", &mut_go)),
                ts: None,
                py: None,
            },
        ),
        (
            "ts",
            cairn::diff_oracle::EmittedSources {
                rust: None,
                go: None,
                ts: Some(&mut_ts),
                py: None,
            },
        ),
        (
            "py",
            cairn::diff_oracle::EmittedSources {
                rust: None,
                go: None,
                ts: None,
                py: Some(&mut_py),
            },
        ),
    ] {
        let err = cairn::diff_oracle::verify_emitted_parity_inproc(&prog, out_dir.path(), &sources)
            .expect_err(&format!("tampered {backend} must fail"));
        assert!(
            err.contains("DIFFERENTIAL ORACLE FAILED")
                && err.contains(&format!("backend: {backend}"))
                && err.contains("fast.oracle.eval_frame")
                && err.contains("vector #"),
            "unexpected {backend} error:\n{err}"
        );
    }

    #[cfg(unix)]
    {
        let root = TempDir::new("inproc_tamper_cli");
        fs::write(root.path().join("rich.ca"), RICH_FAST_ORACLE_CA).expect("write rich.ca");
        let bad_node_bin = TempDir::new("bad_node_bin");
        write_exec_script(
            &bad_node_bin.path().join("node"),
            "#!/bin/sh\necho '0:0:999999999999'\n",
        );
        let cli_out = TempDir::new("inproc_tamper_out");
        fs::write(cli_out.path().join("cairn.proof.json"), "stale").expect("seed proof");
        fs::write(cli_out.path().join("cairn_verified.ts"), "stale").expect("seed ts");
        let bad_out = run_cairnc_with_path(
            root.path(),
            &[
                "build",
                "rich.ca",
                "--out",
                cli_out.path().to_str().unwrap(),
                "--fast",
                "--emit-ts",
                "--verify-emitted",
            ],
            bad_node_bin.path(),
            &[("CAIRN_SMT_CACHE", "0")],
        );
        assert_eq!(bad_out.status.code(), Some(4));
        assert!(payload(&bad_out).contains("DIFFERENTIAL ORACLE FAILED"));
        for artifact in [
            "cairn.proof.json",
            "cairn_verified.rs",
            "cairn_verified.go",
            "cairn_verified.ts",
            "cairn_verified.py",
            "cairn.ir.json",
            "verify.ll",
            "release.ll",
            "cairn.h",
            "libcairn.a",
        ] {
            assert!(
                !cli_out.path().join(artifact).exists(),
                "artifact {artifact} survived failed --fast --verify-emitted"
            );
        }

        let fail_node_bin = TempDir::new("fail_node_bin");
        write_exec_script(&fail_node_bin.path().join("node"), "#!/bin/sh\nexit 1\n");
        let env_out = run_cairnc_with_path(
            root.path(),
            &[
                "build",
                "rich.ca",
                "--out",
                cli_out.path().to_str().unwrap(),
                "--fast",
                "--emit-ts",
            ],
            fail_node_bin.path(),
            &[("CAIRN_SMT_CACHE", "0"), ("CAIRN_VERIFY_EMITTED", "1")],
        );
        assert_eq!(env_out.status.code(), Some(4));
        for artifact in [
            "cairn.proof.json",
            "cairn_verified.ts",
            "cairn.ir.json",
            "verify.ll",
            "release.ll",
            "cairn.h",
            "libcairn.a",
        ] {
            assert!(
                !cli_out.path().join(artifact).exists(),
                "artifact {artifact} survived failing CAIRN_VERIFY_EMITTED=1 build"
            );
        }
    }
}
