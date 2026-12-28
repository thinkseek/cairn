//! Objective 8: one shared `golden_vectors.json` corpus asserted by every FFI
//! consumer layer (C generated driver, standalone Rust, Python/ctypes CLI,
//! Swift, Kotlin/JNI).
//!
//! The PA units are built exactly once via `verify_and_build` + `extern_impl.c`;
//! every layer links the same verified `libcairn.a` / `release.o`. Layers whose
//! toolchain is absent (swiftc / kotlinc) report a clear skip while the C and
//! Rust/Python layers always run.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{self, Json};
use cairn::verify::{BuildOptions, load_units_from_paths, verify_and_build};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

// ---------------------------------------------------------------------------
// Golden corpus model + loader (uses the crate's own strict JSON parser).
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct Arg {
    ty: String,
    value: i64,
}

#[derive(Clone)]
struct GoldenVector {
    id: String,
    symbol: String,
    args: Vec<Arg>,
    expected: i64,
}

fn json_number(v: Option<&Json>, what: &str) -> i64 {
    match v {
        Some(Json::Number(n)) => *n,
        other => panic!("{what} must be an integer number, got {other:?}"),
    }
}

fn load_golden(path: &Path) -> Vec<GoldenVector> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {path:?}: {e}"));
    let root = json::parse(&text).unwrap_or_else(|e| panic!("parse {path:?}: {e}"));
    assert_eq!(
        root.get("schema").and_then(Json::as_str),
        Some("cairn.golden.v1"),
        "golden schema mismatch"
    );
    let vectors = root
        .get("vectors")
        .and_then(Json::as_array)
        .expect("golden vectors array");
    vectors
        .iter()
        .map(|item| {
            let id = item
                .get("id")
                .and_then(Json::as_str)
                .unwrap_or_else(|| panic!("vector missing id: {item:?}"))
                .to_string();
            let symbol = item
                .get("symbol")
                .and_then(Json::as_str)
                .unwrap_or_else(|| panic!("{id} missing symbol"))
                .to_string();
            let expected = json_number(item.get("expected"), &format!("{id} expected"));
            let args = item
                .get("args")
                .and_then(Json::as_array)
                .unwrap_or(&[])
                .iter()
                .map(|a| Arg {
                    ty: a
                        .get("ty")
                        .and_then(Json::as_str)
                        .unwrap_or("i32")
                        .to_string(),
                    value: json_number(a.get("value"), &format!("{id} arg value")),
                })
                .collect();
            GoldenVector {
                id,
                symbol,
                args,
                expected,
            }
        })
        .collect()
}

/// Source-level marker anchors for the C template/generator living in this file.
/// The marker-coverage test scans this very file, so every corpus id must appear
/// here as `golden:<id>`. The main test asserts this list stays in sync with the
/// JSON (it is a marker registry, never a table of expected values).
const C_LAYER_MARKERS: &[&str] = &[
    "golden:eval_low_auto_allow",
    "golden:eval_low_denied_match",
    "golden:eval_low_no_allowed_match",
    "golden:eval_medium_allowed",
    "golden:eval_medium_denied",
    "golden:eval_high_allowed",
    "golden:eval_high_denied",
    "golden:eval_high_no_matches",
    "golden:decide_pending_approve",
    "golden:decide_pending_deny",
    "golden:decide_pending_expired",
    "golden:decide_approved_sticky",
    "golden:decide_denied_sticky",
    "golden:decide_expired_sticky",
    "golden:guard_idle_begin",
    "golden:guard_confirm_match",
    "golden:guard_confirm_wrong_id",
    "golden:guard_reset_from_confirming",
    "golden:guard_cancel_confirming",
    "golden:guard_cancel_idle",
    "golden:guard_begin_blank_id",
    "golden:guard_begin_wrong_req_state",
    "golden:guard_submitted_begin_same",
    "golden:guard_submitted_begin_diff_id",
    "golden:dispatch_low_executed",
    "golden:dispatch_denied",
    "golden:dispatch_high_pending",
    "golden:dispatch_medium_pending",
    "golden:dispatch_low_not_allowed",
    "golden:dispatch_denied_high",
    "golden:dispatch_medium_no_match",
    "golden:dispatch_low_executed_negative_tool",
];

// ---------------------------------------------------------------------------
// Temp directory with drop-cleanup (works even when an assertion panics).
// ---------------------------------------------------------------------------

struct TempRoot {
    path: PathBuf,
}

impl TempRoot {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("cairn_ffi_golden_{tag}_{}_{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp root");
        TempRoot { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

// ---------------------------------------------------------------------------
// Toolchain discovery.
// ---------------------------------------------------------------------------

fn which(name: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|dir| dir.join(name))
        .find(|candidate| candidate.is_file())
}

fn find_rustc() -> Option<PathBuf> {
    which("rustc").or_else(|| {
        std::env::var_os("HOME")
            .map(|home| PathBuf::from(home).join(".cargo/bin/rustc"))
            .filter(|p| p.is_file())
    })
}

fn find_zig() -> Option<PathBuf> {
    if let Some(z) = which("zig") {
        return Some(z);
    }
    for candidate in [
        "/data00/spawn-toolchain/bin/zig",
        "/usr/local/bin/zig",
        "/usr/bin/zig",
    ] {
        let p = PathBuf::from(candidate);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

/// C compiler driver + optional prefix (zig needs `cc`). Prefers the system
/// `cc`/`gcc` after clang so the already-verified archive links with the same
/// portable C driver used by the baseline harness.
fn find_c_compiler() -> Option<(PathBuf, Vec<String>)> {
    if let Some(clang) = which("clang") {
        return Some((clang, Vec::new()));
    }
    for name in ["cc", "gcc"] {
        if let Some(cc) = which(name) {
            return Some((cc, Vec::new()));
        }
    }
    if let Some(zig) = find_zig() {
        return Some((zig, vec!["cc".to_string()]));
    }
    None
}

fn assert_command_ok(output: &std::process::Output, label: &str) {
    assert!(
        output.status.success(),
        "{label} failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn compile_c(cc: &(PathBuf, Vec<String>), args: &[&Path], label: &str) -> std::process::Output {
    let mut cmd = Command::new(&cc.0);
    cmd.args(&cc.1);
    for arg in args {
        cmd.arg(arg);
    }
    let output = cmd
        .output()
        .unwrap_or_else(|e| panic!("spawn {} ({label}): {e}", cc.0.display()));
    assert_command_ok(&output, label);
    output
}

// ---------------------------------------------------------------------------
// C driver generation from the JSON corpus.
// ---------------------------------------------------------------------------

fn c_arg_literal(arg: &Arg) -> String {
    if arg.ty == "bool" {
        format!("(bool){}", arg.value)
    } else {
        format!("(int32_t){}", arg.value)
    }
}

fn generate_c_driver(vectors: &[GoldenVector]) -> String {
    let mut src = String::new();
    src.push_str(
        "#include <stdbool.h>\n\
         #include <stdint.h>\n\
         #include <stdio.h>\n\
         #include \"cairn.h\"\n\n\
         int main(void) {\n\
         \x20\x20 int failures = 0;\n",
    );
    for v in vectors {
        let call = format!(
            "{}({})",
            v.symbol,
            v.args
                .iter()
                .map(c_arg_literal)
                .collect::<Vec<_>>()
                .join(", ")
        );
        src.push_str(&format!(
            "  {{\n\
             \x20\x20\x20\x20 int32_t got = {call};\n\
             \x20\x20\x20\x20 if (got != {expected}) {{\n\
             \x20\x20\x20\x20\x20\x20 printf(\"golden:{id} FAIL expected={expected} actual=%d\\n\", got);\n\
             \x20\x20\x20\x20\x20\x20 failures++;\n\
             \x20\x20\x20\x20 }} else {{\n\
             \x20\x20\x20\x20\x20\x20 printf(\"golden:{id} PASS actual=%d\\n\", got);\n\
             \x20\x20\x20\x20 }}\n\
             \x20\x20 }}\n",
            call = call,
            expected = v.expected,
            id = v.id
        ));
    }
    src.push_str(
        "  if (failures != 0) {\n\
         \x20\x20\x20\x20 printf(\"C_CAIRN_FFI_FAIL %d\\n\", failures);\n\
         \x20\x20\x20\x20 return 1;\n\
         \x20\x20 }\n",
    );
    src.push_str(&format!(
        "  printf(\"C_CAIRN_FFI_OK {n}\\n\");\n  return 0;\n}}\n",
        n = vectors.len()
    ));
    src
}

/// Targeted mutation of the FIRST vector's expected value in a JSON text copy.
fn mutate_first_expected(text: &str, replacement: i64) -> String {
    let id_idx = text.find("\"id\"").expect("json has id");
    let expected_rel = text[id_idx..]
        .find("\"expected\"")
        .expect("vector has expected");
    let key_idx = id_idx + expected_rel;
    let colon_rel = text[key_idx..].find(':').expect("expected colon");
    let colon_idx = key_idx + colon_rel;
    let after_colon = &text[colon_idx + 1..];
    let leading_ws = after_colon.len() - after_colon.trim_start().len();
    let num_start = colon_idx + 1 + leading_ws;
    let digit_len = text[num_start..]
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == '-')
        .count();
    let num_end = num_start + digit_len;
    assert!(digit_len > 0, "expected number found");
    let mut out = String::with_capacity(text.len() + 8);
    out.push_str(&text[..num_start]);
    out.push_str(&replacement.to_string());
    out.push_str(&text[num_end..]);
    out
}

// ---------------------------------------------------------------------------
// (a) Marker coverage: every id must appear as golden:<id> in all five sources.
// ---------------------------------------------------------------------------

#[test]
fn golden_marker_coverage_in_all_five_consumer_sources() {
    let repo = repo_root();
    let json_path = repo.join("examples/pa/golden_vectors.json");
    let vectors = load_golden(&json_path);
    assert!(!vectors.is_empty(), "golden corpus must not be empty");

    let sources = [
        "tests/ffi_golden.rs", // C template/generator (this file)
        "examples/pa/rust_consumer.rs",
        "examples/pa/golden_cli.py",
        "examples/pa/swift_consumer.swift",
        "examples/pa/kotlin/CairnFfi.kt",
    ];
    for source in sources {
        let text = std::fs::read_to_string(repo.join(source))
            .unwrap_or_else(|e| panic!("read consumer source {source}: {e}"));
        for v in &vectors {
            let marker = format!("golden:{}", v.id);
            assert!(
                text.contains(&marker),
                "marker `{marker}` missing from consumer source `{source}`"
            );
        }
    }

    // The C-layer anchor registry must match the corpus exactly.
    let json_markers: Vec<String> = vectors.iter().map(|v| format!("golden:{}", v.id)).collect();
    let mut anchors: Vec<&str> = C_LAYER_MARKERS.to_vec();
    anchors.sort_unstable();
    let mut expected = json_markers.iter().map(String::as_str).collect::<Vec<_>>();
    expected.sort_unstable();
    assert_eq!(anchors, expected, "C_LAYER_MARKERS must match JSON ids");
}

// ---------------------------------------------------------------------------
// (b)-(h) Build once and exercise every layer.
// ---------------------------------------------------------------------------

#[test]
fn all_ffi_layers_share_golden_vectors_and_drift_is_caught() {
    let repo = repo_root();
    let pa_dir = repo.join("examples/pa");
    let json_path = pa_dir.join("golden_vectors.json");
    let vectors = load_golden(&json_path);
    assert_eq!(vectors.len(), C_LAYER_MARKERS.len());

    let root = TempRoot::new("golden_layers");
    let build_dir = root.path().join("build");
    std::fs::create_dir_all(&build_dir).unwrap();

    // (b) Build the PA units exactly once through the verified pipeline.
    let unit_paths = vec![
        pa_dir.join("approval.ca"),
        pa_dir.join("tools.ca"),
        pa_dir.join("guard.ca"),
    ];
    let (units, digests) = load_units_from_paths(&unit_paths).expect("parse PA units");
    let program = check_program(units).expect("static check PA units");
    let report = verify_and_build(
        &program,
        &BuildOptions {
            out_dir: build_dir.clone(),
            extern_inputs: vec![pa_dir.join("extern_impl.c")],
            source_digests: digests,
        },
    )
    .expect("PA Compile==Verify build must succeed");
    assert_eq!(report.verified_cases, 295);

    let archive = report.archive_path.clone();
    let release_o = build_dir.join("release.o");
    assert!(archive.is_file(), "libcairn.a missing");
    assert!(release_o.is_file(), "release.o missing");

    let cc = find_c_compiler().expect("a C compiler (clang/cc/gcc/zig) is required");
    let extern_c = pa_dir.join("extern_impl.c");
    let extern_o = build_dir.join("extern_impl.o");
    compile_c(
        &cc,
        &[
            Path::new("-O2"),
            Path::new("-c"),
            &extern_c,
            Path::new("-o"),
            &extern_o,
        ],
        "compile extern_impl.o",
    );
    assert!(extern_o.is_file());

    // (c) Generate the C driver from the JSON, link against libcairn.a + ext, run.
    let c_dir = root.path().join("c");
    std::fs::create_dir_all(&c_dir).unwrap();
    let driver_c = c_dir.join("golden_driver.c");
    let driver_bin = c_dir.join("golden_driver");
    std::fs::write(&driver_c, generate_c_driver(&vectors)).unwrap();
    compile_c(
        &cc,
        &[
            Path::new("-O2"),
            Path::new("-I"),
            &build_dir,
            &driver_c,
            &archive,
            &extern_o,
            Path::new("-o"),
            &driver_bin,
        ],
        "link generated C golden driver",
    );
    let c_run = Command::new(&driver_bin).output().expect("run C driver");
    assert_command_ok(&c_run, "C golden driver");
    let c_stdout = String::from_utf8_lossy(&c_run.stdout);
    assert!(
        c_stdout.contains(&format!("C_CAIRN_FFI_OK {}", vectors.len())),
        "C driver missing OK token:\n{c_stdout}"
    );
    for v in &vectors {
        assert!(
            c_stdout.contains(&format!("golden:{} PASS", v.id)),
            "C driver did not pass marker golden:{}",
            v.id
        );
    }

    // (d) Compile + run the standalone Rust consumer against the same archive.
    let rustc = find_rustc().expect("rustc is required in the gate");
    let rust_rs = pa_dir.join("rust_consumer.rs");
    let rust_bin = root.path().join("rust_consumer_bin");
    let rust_compile = Command::new(&rustc)
        .args(["--edition", "2024", "-O", "-D", "warnings"])
        .arg(&rust_rs)
        .arg("-C")
        .arg(format!("link-arg={}", archive.display()))
        .arg("-C")
        .arg(format!("link-arg={}", extern_o.display()))
        .arg("-o")
        .arg(&rust_bin)
        .output()
        .expect("spawn rustc");
    assert_command_ok(&rust_compile, "rustc rust_consumer.rs");
    let rust_run = Command::new(&rust_bin)
        .arg(&json_path)
        .output()
        .expect("run rust_consumer");
    assert_command_ok(&rust_run, "rust golden consumer");
    let rust_stdout = String::from_utf8_lossy(&rust_run.stdout);
    assert!(
        rust_stdout.contains(&format!("RUST_CAIRN_FFI_OK {}", vectors.len())),
        "Rust consumer missing OK token:\n{rust_stdout}\n{}",
        String::from_utf8_lossy(&rust_run.stderr)
    );

    // (e) Build the Python ctypes shared library from release.o + extern_impl.o.
    let so_path = root.path().join("libgolden.so");
    compile_c(
        &cc,
        &[
            Path::new("-shared"),
            Path::new("-fPIC"),
            Path::new("-O2"),
            &release_o,
            &extern_o,
            Path::new("-o"),
            &so_path,
        ],
        "link libgolden.so",
    );
    let py_script = pa_dir.join("golden_cli.py");
    let py_run = Command::new("python3")
        .args(["-I"])
        .arg(&py_script)
        .arg(&json_path)
        .arg(&so_path)
        .output()
        .expect("spawn python3 golden_cli.py");
    assert_command_ok(&py_run, "python3 golden_cli.py");
    let py_stdout = String::from_utf8_lossy(&py_run.stdout);
    assert!(
        py_stdout.contains(&format!("CLI_CAIRN_FFI_OK {}", vectors.len())),
        "Python CLI missing OK token:\n{py_stdout}\n{}",
        String::from_utf8_lossy(&py_run.stderr)
    );

    // (f) Swift layer — run when swiftc exists, clear skip otherwise.
    match which("swiftc") {
        Some(swiftc) => {
            let swift_bin = root.path().join("swift_consumer_bin");
            let swift_src = pa_dir.join("swift_consumer.swift");
            let sc = Command::new(swiftc)
                .arg(&swift_src)
                .arg(&archive)
                .arg(&extern_o)
                .arg("-o")
                .arg(&swift_bin)
                .output()
                .expect("spawn swiftc");
            assert_command_ok(&sc, "swiftc golden consumer");
            let sr = Command::new(&swift_bin)
                .arg(&json_path)
                .output()
                .expect("run swift consumer");
            assert_command_ok(&sr, "swift golden consumer");
            let s_out = String::from_utf8_lossy(&sr.stdout);
            assert!(
                s_out.contains("SWIFT_CAIRN_FFI_OK"),
                "Swift missing SWIFT_CAIRN_FFI_OK:\n{s_out}"
            );
        }
        None => eprintln!("SKIP swift golden layer: swiftc not found on PATH"),
    }

    // (g) Kotlin/JNI layer — run only when kotlinc + javac + JNI headers exist.
    run_kotlin_layer(
        &pa_dir, &build_dir, &root, &cc, &release_o, &extern_o, &json_path,
    );

    // (h) Drift negative test: a wrong expectation in a temp JSON copy must fail C.
    let drift_dir = root.path().join("drift");
    std::fs::create_dir_all(&drift_dir).unwrap();
    let original = std::fs::read_to_string(&json_path).unwrap();
    let drifted = mutate_first_expected(&original, 777);
    assert_ne!(drifted, original, "mutation must change the corpus");
    let drift_json = drift_dir.join("golden_vectors_drift.json");
    std::fs::write(&drift_json, drifted).unwrap();
    let drift_vectors = load_golden(&drift_json);
    assert_eq!(drift_vectors[0].expected, 777);

    let drift_c = drift_dir.join("drift_driver.c");
    let drift_bin = drift_dir.join("drift_driver");
    std::fs::write(&drift_c, generate_c_driver(&drift_vectors)).unwrap();
    compile_c(
        &cc,
        &[
            Path::new("-O2"),
            Path::new("-I"),
            &build_dir,
            &drift_c,
            &archive,
            &extern_o,
            Path::new("-o"),
            &drift_bin,
        ],
        "compile drift C driver",
    );
    let drift_run = Command::new(&drift_bin).output().expect("run drift driver");
    assert!(
        !drift_run.status.success(),
        "mutated expectation must make the C layer fail closed"
    );
    let drift_output = format!(
        "{}{}",
        String::from_utf8_lossy(&drift_run.stdout),
        String::from_utf8_lossy(&drift_run.stderr)
    );
    assert!(
        drift_output.contains("golden:") && drift_output.contains("FAIL"),
        "drift failure must name the failing marker:\n{drift_output}"
    );
}

// ---------------------------------------------------------------------------
// (g) Kotlin/JNI toolchain detection + compile/run (clear skip otherwise).
// ---------------------------------------------------------------------------

struct KotlinToolchain {
    kotlinc: PathBuf,
    java: PathBuf,
    jni_include: PathBuf,
    jni_platform_include: Option<PathBuf>,
    stdlib_jar: PathBuf,
}

fn find_kotlin_toolchain() -> Option<KotlinToolchain> {
    let kotlinc = which("kotlinc")?;
    let javac = which("javac")?;
    let java = which("java").or_else(|| {
        std::fs::canonicalize(&javac)
            .ok()
            .and_then(|p| p.parent().map(|d| d.join("java")))
    })?;

    // Derive JAVA_HOME from the resolved javac symlink (.../jvm/bin/javac).
    let javac_real = std::fs::canonicalize(&javac).unwrap_or(javac.clone());
    let java_home = javac_real.parent()?.parent()?.to_path_buf();
    let jni_include = java_home.join("include");
    if !jni_include.join("jni.h").is_file() {
        return None;
    }
    let linux_md = jni_include.join("linux/jni_md.h");
    let darwin_md = jni_include.join("darwin/jni_md.h");
    let jni_platform_include = if linux_md.is_file() {
        Some(jni_include.join("linux"))
    } else if darwin_md.is_file() {
        Some(jni_include.join("darwin"))
    } else {
        None
    };

    let kotlin_real = std::fs::canonicalize(&kotlinc).unwrap_or(kotlinc.clone());
    let kotlin_home = kotlin_real.parent()?.parent()?.to_path_buf();
    let stdlib_jar = {
        let conventional = kotlin_home.join("lib/kotlin-stdlib.jar");
        if conventional.is_file() {
            conventional
        } else {
            // Some distributions lay the stdlib jar under a different lib name.
            let mut found = None;
            if let Ok(entries) = std::fs::read_dir(kotlin_home.join("lib")) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    let is_stdlib = p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.starts_with("kotlin-stdlib") && n.ends_with(".jar"));
                    if is_stdlib {
                        found = Some(p);
                        break;
                    }
                }
            }
            found?
        }
    };

    Some(KotlinToolchain {
        kotlinc,
        java,
        jni_include,
        jni_platform_include,
        stdlib_jar,
    })
}

fn run_kotlin_layer(
    pa_dir: &Path,
    build_dir: &Path,
    root: &TempRoot,
    cc: &(PathBuf, Vec<String>),
    release_o: &Path,
    extern_o: &Path,
    json_path: &Path,
) {
    let Some(kt) = find_kotlin_toolchain() else {
        eprintln!("SKIP kotlin/JNI golden layer: kotlinc/javac/JNI headers not all available");
        return;
    };

    let kt_dir = root.path().join("kotlin");
    let classes = kt_dir.join("classes");
    std::fs::create_dir_all(&classes).unwrap();
    let kt_src = pa_dir.join("kotlin/CairnFfi.kt");
    let jni_c = pa_dir.join("kotlin/cairn_jni.c");

    let kc = Command::new(&kt.kotlinc)
        .arg(&kt_src)
        .arg("-d")
        .arg(&classes)
        .output()
        .expect("spawn kotlinc");
    assert_command_ok(&kc, "kotlinc CairnFfi.kt");

    let jni_so = kt_dir.join("libcairn_jni.so");
    let mut jni_args: Vec<PathBuf> = vec![
        PathBuf::from("-shared"),
        PathBuf::from("-fPIC"),
        PathBuf::from("-O2"),
        PathBuf::from("-I"),
        build_dir.to_path_buf(),
        PathBuf::from("-I"),
        kt.jni_include.clone(),
    ];
    if let Some(platform) = &kt.jni_platform_include {
        jni_args.push(PathBuf::from("-I"));
        jni_args.push(platform.clone());
    }
    jni_args.extend([
        jni_c.clone(),
        release_o.to_path_buf(),
        extern_o.to_path_buf(),
    ]);
    jni_args.push(PathBuf::from("-o"));
    jni_args.push(jni_so.clone());
    let jni_args_str: Vec<&Path> = jni_args.iter().map(PathBuf::as_path).collect();
    compile_c(cc, &jni_args_str, "link libcairn_jni.so");
    assert!(jni_so.is_file(), "JNI shared library missing");

    let classpath = format!("{}:{}", classes.display(), kt.stdlib_jar.display());
    let run = Command::new(&kt.java)
        .args(["-cp", &classpath, "cairn.pa.CairnFfi"])
        .arg(json_path)
        .arg(&jni_so)
        .output()
        .expect("run kotlin CairnFfi");
    assert_command_ok(&run, "kotlin golden consumer");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.contains("KOTLIN_CAIRN_FFI_OK"),
        "Kotlin layer missing KOTLIN_CAIRN_FFI_OK:\n{stdout}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
}
