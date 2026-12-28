//! Objective 18: one shared `struct_golden_vectors.json` corpus
//! (`cairn.struct_golden.v1`) asserted by every product-struct FFI consumer
//! layer — a generated C driver, standalone Rust `#[repr(C)]`, Python
//! `ctypes.Structure`, Swift (bridging header), and Kotlin/JNI.
//!
//! The three product structs cover all SysV ABI tiers: `DecisionBadge` (8B,
//! <=8B register chunk), `AuditRequest` (12B, 9-16B two-chunk), and
//! `GuardEnvelope` (20B, >16B sret/stack-byval). The PA units are built exactly
//! once via `verify_and_build` under `ExternPolicy::RequireReal` with
//! `struct_extern_impl.c`. A spawned child re-runs the same build with
//! `CAIRN_FORCE_C99_FALLBACK=1` so the env var never leaks into parallel tests.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::check::check_program;
use cairn::json::{self, Json};
use cairn::verify::{BuildOptions, CompileBackend, load_units_from_paths, verify_and_build};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

// ---------------------------------------------------------------------------
// Golden corpus model + loader (uses the crate's own strict JSON parser).
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct StructVector {
    id: String,
    symbol: String,
    input_type: String,
    output_type: String,
    input: Vec<(String, Json)>,
    expected: Vec<(String, Json)>,
}

fn json_object<'a>(v: &'a Json, what: &str) -> &'a [(String, Json)] {
    v.as_object()
        .unwrap_or_else(|| panic!("{what} must be a JSON object"))
}

fn load_struct_corpus(path: &Path) -> Vec<StructVector> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {path:?}: {e}"));
    let root = json::parse(&text).unwrap_or_else(|e| panic!("parse {path:?}: {e}"));
    assert_eq!(
        root.get("schema").and_then(Json::as_str),
        Some("cairn.struct_golden.v1"),
        "struct golden schema mismatch"
    );
    let vectors = root
        .get("vectors")
        .and_then(Json::as_array)
        .expect("struct golden vectors array");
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
            let input_type = item
                .get("input_type")
                .and_then(Json::as_str)
                .unwrap_or_else(|| panic!("{id} missing input_type"))
                .to_string();
            let output_type = item
                .get("output_type")
                .and_then(Json::as_str)
                .unwrap_or_else(|| panic!("{id} missing output_type"))
                .to_string();
            let input = json_object(
                item.get("input")
                    .unwrap_or_else(|| panic!("{id} missing input")),
                &format!("{id} input"),
            )
            .to_vec();
            let expected = json_object(
                item.get("expected")
                    .unwrap_or_else(|| panic!("{id} missing expected")),
                &format!("{id} expected"),
            )
            .to_vec();
            StructVector {
                id,
                symbol,
                input_type,
                output_type,
                input,
                expected,
            }
        })
        .collect()
}

/// Source-level marker anchors for the C template/generator living in this file.
/// The marker-coverage test scans this very file, so every corpus id must appear
/// here as `golden_struct:<id>`. This is a marker registry, never a value table.
const C_LAYER_MARKERS: &[&str] = &[
    "golden_struct:eval_req_low_allowed",
    "golden_struct:eval_req_low_denied",
    "golden_struct:eval_req_medium_allowed",
    "golden_struct:eval_req_high_allowed",
    "golden_struct:eval_req_low_not_allowed",
    "golden_struct:eval_req_high_denied",
    "golden_struct:norm_env_steady",
    "golden_struct:norm_env_negative_attempts",
    "golden_struct:norm_env_zero",
    "golden_struct:norm_env_high_values",
    "golden_struct:check_env_steady",
    "golden_struct:check_env_clamp",
    "golden_struct:check_env_zero",
    "golden_struct:dispatch_low_allowed",
    "golden_struct:dispatch_denied",
    "golden_struct:dispatch_medium_pending",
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
        let path = std::env::temp_dir().join(format!(
            "cairn_struct_golden_{tag}_{}_{n}",
            std::process::id()
        ));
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

/// Live Swift 6.2.4 toolchain on this host, with PATH discovery first.
fn find_swiftc() -> Option<PathBuf> {
    if let Some(s) = which("swiftc") {
        return Some(s);
    }
    let candidates = [
        "/data01/swift-toolchain/current/usr/bin/swiftc",
        "/data01/swift-toolchain/swift-6.2.4-RELEASE-amazonlinux2/usr/bin/swiftc",
    ];
    for candidate in candidates {
        let p = PathBuf::from(candidate);
        if p.is_file() {
            return Some(p);
        }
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
// Build the PA struct units once through the verified pipeline.
// ---------------------------------------------------------------------------

fn build_struct_pa(repo: &Path, build_dir: &Path) -> cairn::verify::BuildReport {
    let pa_dir = repo.join("examples/pa");
    let unit_paths = vec![pa_dir.join("approval.ca"), pa_dir.join("policy_struct.ca")];
    let (units, digests) = load_units_from_paths(&unit_paths).expect("parse PA struct units");
    let program = check_program(units).expect("static check PA struct units");
    verify_and_build(
        &program,
        &BuildOptions {
            out_dir: build_dir.to_path_buf(),
            extern_inputs: vec![pa_dir.join("struct_extern_impl.c")],
            source_digests: digests,
        },
    )
    .expect("PA struct Compile==Verify build with RequireReal extern must succeed")
}

fn compile_extern_object(cc: &(PathBuf, Vec<String>), repo: &Path, build_dir: &Path, out: &Path) {
    let ext_c = repo.join("examples/pa/struct_extern_impl.c");
    compile_c(
        cc,
        &[
            Path::new("-O2"),
            Path::new("-I"),
            build_dir,
            Path::new("-c"),
            &ext_c,
            Path::new("-o"),
            out,
        ],
        "compile struct_extern_impl.o",
    );
    assert!(out.is_file(), "struct_extern_impl.o missing");
}

// ---------------------------------------------------------------------------
// C driver generation from the struct corpus.
// ---------------------------------------------------------------------------

fn c_type_name(input_type: &str) -> String {
    format!("cairn_pa_policy_struct_{input_type}")
}

fn c_field_literal(value: &Json) -> String {
    match value {
        Json::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Json::Number(n) => n.to_string(),
        other => panic!("unsupported struct field literal {other:?}"),
    }
}

fn generate_c_driver(vectors: &[StructVector]) -> String {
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
        let in_ty = c_type_name(&v.input_type);
        let out_ty = c_type_name(&v.output_type);
        let mut init = String::new();
        for (i, (name, value)) in v.input.iter().enumerate() {
            if i > 0 {
                init.push_str(", ");
            }
            init.push_str(&format!(".{name} = {}", c_field_literal(value)));
        }
        src.push_str(&format!(
            "  {{\n\
             \x20\x20\x20\x20 {in_ty} _in = {{ {init} }};\n\
             \x20\x20\x20\x20 {out_ty} _out = {sym}(_in);\n\
             \x20\x20\x20\x20 int _ok = 1;\n",
            in_ty = in_ty,
            init = init,
            out_ty = out_ty,
            sym = v.symbol,
        ));
        for (name, value) in &v.expected {
            let lit = c_field_literal(value);
            src.push_str(&format!(
                "    if (_out.{name} != {lit}) {{\n\
                 \x20\x20\x20\x20\x20\x20 _ok = 0;\n\
                 \x20\x20\x20\x20\x20\x20 printf(\"golden_struct:{id} FAIL field={name} expected={lit} actual=%d\\n\", (int)_out.{name});\n\
                 \x20\x20\x20\x20 }}\n",
                id = v.id,
                name = name,
                lit = lit,
            ));
        }
        src.push_str(&format!(
            "    if (_ok) {{ printf(\"golden_struct:{id} PASS\\n\"); }} else {{ failures++; }}\n\
             \x20\x20 }}\n",
            id = v.id
        ));
    }
    src.push_str(
        "  if (failures != 0) {\n\
         \x20\x20\x20\x20 printf(\"C_CAIRN_STRUCT_FFI_FAIL %d\\n\", failures);\n\
         \x20\x20\x20\x20 return 1;\n\
         \x20\x20 }\n",
    );
    src.push_str(&format!(
        "  printf(\"C_CAIRN_STRUCT_FFI_OK {n}\\n\");\n  return 0;\n}}\n",
        n = vectors.len()
    ));
    src
}

/// Mutate the first numeric expected field (the badge `code`) of the first
/// vector in a JSON text copy.
fn mutate_first_expected_code(text: &str, replacement: i64) -> String {
    let expected_idx = text.find("\"expected\"").expect("json has expected");
    let code_rel = text[expected_idx..]
        .find("\"code\"")
        .expect("first expected has code field");
    let code_key_idx = expected_idx + code_rel;
    let colon_rel = text[code_key_idx..].find(':').expect("code colon");
    let colon_idx = code_key_idx + colon_rel;
    let after = &text[colon_idx + 1..];
    let leading_ws = after.len() - after.trim_start().len();
    let num_start = colon_idx + 1 + leading_ws;
    let digit_len = text[num_start..]
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == '-')
        .count();
    assert!(digit_len > 0, "expected code number found");
    let num_end = num_start + digit_len;
    let mut out = String::with_capacity(text.len() + 8);
    out.push_str(&text[..num_start]);
    out.push_str(&replacement.to_string());
    out.push_str(&text[num_end..]);
    out
}

// ---------------------------------------------------------------------------
// (a) Marker coverage: every id must appear as golden_struct:<id> in all five
//     sources (the test's C template list + Rust/Python/Swift/Kotlin).
// ---------------------------------------------------------------------------

#[test]
fn struct_golden_marker_coverage_in_all_consumer_sources() {
    let repo = repo_root();
    let json_path = repo.join("examples/pa/struct_golden_vectors.json");
    let vectors = load_struct_corpus(&json_path);
    assert!(
        !vectors.is_empty(),
        "struct golden corpus must not be empty"
    );

    let sources = [
        "tests/ffi_struct_golden.rs",
        "examples/pa/struct_rust_consumer.rs",
        "examples/pa/struct_golden_cli.py",
        "examples/pa/struct_swift_consumer.swift",
        "examples/pa/kotlin/StructCairnFfi.kt",
    ];
    for source in sources {
        let text = std::fs::read_to_string(repo.join(source))
            .unwrap_or_else(|e| panic!("read consumer source {source}: {e}"));
        for v in &vectors {
            let marker = format!("golden_struct:{}", v.id);
            assert!(
                text.contains(&marker),
                "marker `{marker}` missing from consumer source `{source}`"
            );
        }
    }

    let json_markers: Vec<String> = vectors
        .iter()
        .map(|v| format!("golden_struct:{}", v.id))
        .collect();
    let mut anchors: Vec<&str> = C_LAYER_MARKERS.to_vec();
    anchors.sort_unstable();
    let mut expected = json_markers.iter().map(String::as_str).collect::<Vec<_>>();
    expected.sort_unstable();
    assert_eq!(anchors, expected, "C_LAYER_MARKERS must match JSON ids");
}

// ---------------------------------------------------------------------------
// (b)-(g) Build once and exercise every always-on + optional layer.
// ---------------------------------------------------------------------------

#[test]
fn all_struct_ffi_layers_share_corpus_and_drift_is_caught() {
    let repo = repo_root();
    let pa_dir = repo.join("examples/pa");
    let json_path = pa_dir.join("struct_golden_vectors.json");
    let vectors = load_struct_corpus(&json_path);
    assert_eq!(vectors.len(), C_LAYER_MARKERS.len());

    let root = TempRoot::new("struct_layers");
    let build_dir = root.path().join("build");
    std::fs::create_dir_all(&build_dir).unwrap();

    let report = build_struct_pa(&repo, &build_dir);
    let archive = report.archive_path.clone();
    let release_o = build_dir.join("release.o");
    assert!(archive.is_file(), "libcairn.a missing");
    assert!(release_o.is_file(), "release.o missing");

    let cc = find_c_compiler().expect("a C compiler (clang/cc/gcc/zig) is required");
    let extern_o = root.path().join("struct_extern_impl.o");
    compile_extern_object(&cc, &repo, &build_dir, &extern_o);

    // (c) Generated C driver linking libcairn.a + struct_extern_impl.o.
    let c_dir = root.path().join("c");
    std::fs::create_dir_all(&c_dir).unwrap();
    let driver_c = c_dir.join("struct_driver.c");
    let driver_bin = c_dir.join("struct_driver");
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
        "link generated struct C driver",
    );
    let c_run = Command::new(&driver_bin)
        .output()
        .expect("run struct C driver");
    assert_command_ok(&c_run, "struct C driver");
    let c_stdout = String::from_utf8_lossy(&c_run.stdout);
    assert!(
        c_stdout.contains(&format!("C_CAIRN_STRUCT_FFI_OK {}", vectors.len())),
        "C driver missing OK token:\n{c_stdout}"
    );
    for v in &vectors {
        assert!(
            c_stdout.contains(&format!("golden_struct:{} PASS", v.id)),
            "C driver did not pass marker golden_struct:{}",
            v.id
        );
    }

    // (d) Standalone Rust consumer.
    let rustc = find_rustc().expect("rustc is required in the gate");
    let rust_rs = pa_dir.join("struct_rust_consumer.rs");
    let rust_bin = root.path().join("struct_rust_consumer_bin");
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
    assert_command_ok(&rust_compile, "rustc struct_rust_consumer.rs");
    let rust_run = Command::new(&rust_bin)
        .arg(&json_path)
        .output()
        .expect("run struct rust consumer");
    assert_command_ok(&rust_run, "struct rust consumer");
    let rust_stdout = String::from_utf8_lossy(&rust_run.stdout);
    assert!(
        rust_stdout.contains(&format!("RUST_CAIRN_STRUCT_FFI_OK {}", vectors.len())),
        "Rust consumer missing OK token:\n{rust_stdout}\n{}",
        String::from_utf8_lossy(&rust_run.stderr)
    );

    // (e) Python ctypes shared library from release.o + struct_extern_impl.o.
    let so_path = root.path().join("libstructgolden.so");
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
        "link libstructgolden.so",
    );
    let py_script = pa_dir.join("struct_golden_cli.py");
    let py_run = Command::new("python3")
        .args(["-I"])
        .arg(&py_script)
        .arg(&json_path)
        .arg(&so_path)
        .output()
        .expect("spawn python3 struct_golden_cli.py");
    assert_command_ok(&py_run, "python3 struct_golden_cli.py");
    let py_stdout = String::from_utf8_lossy(&py_run.stdout);
    assert!(
        py_stdout.contains(&format!("CLI_CAIRN_STRUCT_FFI_OK {}", vectors.len())),
        "Python CLI missing OK token:\n{py_stdout}\n{}",
        String::from_utf8_lossy(&py_run.stderr)
    );

    // (f) Swift layer — live when swiftc exists, clear skip otherwise.
    run_swift_layer(&pa_dir, &root, &build_dir, &archive, &extern_o, &json_path);

    // (g) Kotlin/JNI layer — live when kotlinc + javac exist, clear skip otherwise.
    run_kotlin_layer(
        &pa_dir, &build_dir, &root, &cc, &release_o, &extern_o, &json_path,
    );

    // (h) Drift negative test: a mutated expected code must fail the C driver.
    let drift_dir = root.path().join("drift");
    std::fs::create_dir_all(&drift_dir).unwrap();
    let original = std::fs::read_to_string(&json_path).unwrap();
    let drifted = mutate_first_expected_code(&original, 777);
    assert_ne!(drifted, original, "mutation must change the corpus");
    let drift_json = drift_dir.join("struct_golden_drift.json");
    std::fs::write(&drift_json, drifted).unwrap();
    let drift_vectors = load_struct_corpus(&drift_json);
    assert_eq!(
        drift_vectors[0]
            .expected
            .iter()
            .find(|(k, _)| k == "code")
            .map(|(_, v)| v),
        Some(&Json::Number(777))
    );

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
        "compile drift struct C driver",
    );
    let drift_run = Command::new(&drift_bin)
        .output()
        .expect("run drift struct driver");
    assert!(
        !drift_run.status.success(),
        "mutated expected field must make the C layer fail closed"
    );
    let drift_output = format!(
        "{}{}",
        String::from_utf8_lossy(&drift_run.stdout),
        String::from_utf8_lossy(&drift_run.stderr)
    );
    assert!(
        drift_output.contains("golden_struct:") && drift_output.contains("FAIL"),
        "drift failure must name the failing marker:\n{drift_output}"
    );
}

// ---------------------------------------------------------------------------
// Swift layer.
// ---------------------------------------------------------------------------

fn run_swift_layer(
    pa_dir: &Path,
    root: &TempRoot,
    build_dir: &Path,
    archive: &Path,
    extern_o: &Path,
    json_path: &Path,
) {
    let Some(swiftc) = find_swiftc() else {
        eprintln!("SKIP swift struct layer: swiftc not found on PATH or /data01/swift-toolchain");
        return;
    };
    let swift_bin = root.path().join("struct_swift_consumer_bin");
    let swift_src = pa_dir.join("struct_swift_consumer.swift");
    let header = build_dir.join("cairn.h");

    // Ensure the Swift toolchain's own clang/SDK siblings are discoverable.
    let mut sc = Command::new(&swiftc);
    if let Some(dir) = swiftc.parent()
        && let Some(existing) = std::env::var_os("PATH")
    {
        let mut paths = std::env::split_paths(&existing).collect::<Vec<_>>();
        paths.insert(0, dir.to_path_buf());
        if let Ok(new_path) = std::env::join_paths(paths) {
            sc.env("PATH", new_path);
        }
    }
    sc.arg("-O")
        .arg("-import-objc-header")
        .arg(&header)
        .arg(&swift_src)
        .arg(archive)
        .arg(extern_o)
        .arg("-o")
        .arg(&swift_bin);
    let sc_out = sc.output().expect("spawn swiftc");
    assert_command_ok(&sc_out, "swiftc struct consumer");

    let sr = Command::new(&swift_bin)
        .arg(json_path)
        .output()
        .expect("run struct swift consumer");
    assert_command_ok(&sr, "struct swift consumer");
    let s_out = String::from_utf8_lossy(&sr.stdout);
    assert!(
        s_out.contains("SWIFT_CAIRN_STRUCT_FFI_OK"),
        "Swift missing SWIFT_CAIRN_STRUCT_FFI_OK:\n{s_out}\n{}",
        String::from_utf8_lossy(&sr.stderr)
    );
}

// ---------------------------------------------------------------------------
// Kotlin/JNI layer.
// ---------------------------------------------------------------------------

struct KotlinToolchain {
    kotlinc: PathBuf,
    java: PathBuf,
    jni_include: PathBuf,
    jni_platform_include: Option<PathBuf>,
    stdlib_jar: PathBuf,
}

fn find_kotlin_toolchain() -> Option<KotlinToolchain> {
    let kotlinc = which("kotlinc").or_else(|| {
        let p = PathBuf::from("/tmp/fakekotlin/bin/kotlinc");
        p.is_file().then_some(p)
    })?;
    let javac = which("javac")?;
    let java = which("java").or_else(|| {
        std::fs::canonicalize(&javac)
            .ok()
            .and_then(|p| p.parent().map(|d| d.join("java")))
    })?;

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
        eprintln!("SKIP kotlin/JNI struct layer: kotlinc/javac/JNI headers not all available");
        return;
    };

    let kt_dir = root.path().join("kotlin");
    let classes = kt_dir.join("classes");
    std::fs::create_dir_all(&classes).unwrap();
    let kt_src = pa_dir.join("kotlin/StructCairnFfi.kt");
    let jni_c = pa_dir.join("kotlin/cairn_struct_jni.c");

    let kc = Command::new(&kt.kotlinc)
        .arg(&kt_src)
        .arg("-d")
        .arg(&classes)
        .output()
        .expect("spawn kotlinc");
    assert_command_ok(&kc, "kotlinc StructCairnFfi.kt");

    let jni_so = kt_dir.join("libcairn_struct_jni.so");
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
    compile_c(cc, &jni_args_str, "link libcairn_struct_jni.so");
    assert!(jni_so.is_file(), "JNI struct shared library missing");

    let classpath = format!("{}:{}", classes.display(), kt.stdlib_jar.display());
    let run = Command::new(&kt.java)
        .args(["-cp", &classpath, "cairn.pa.StructCairnFfi"])
        .arg(json_path)
        .arg(&jni_so)
        .output()
        .expect("run kotlin StructCairnFfi");
    assert_command_ok(&run, "kotlin struct consumer");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.contains("KOTLIN_CAIRN_STRUCT_FFI_OK"),
        "Kotlin layer missing KOTLIN_CAIRN_STRUCT_FFI_OK:\n{stdout}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

// ---------------------------------------------------------------------------
// C99 fallback: spawn the same test binary as a child with the env var set, so
// the process-global backend selection never races the default-backend tests.
// ---------------------------------------------------------------------------

#[test]
fn c99_fallback_struct_build_passes_in_spawned_child() {
    let exe = std::env::current_exe().expect("current test exe");
    let out = Command::new(&exe)
        .args(["--exact", "c99_fallback_struct_worker", "--nocapture"])
        .env("CAIRN_FORCE_C99_FALLBACK", "1")
        .output()
        .expect("spawn C99 child test");
    assert!(
        out.status.success(),
        "C99 fallback child worker failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn c99_fallback_struct_worker() {
    // Only do the C99 build when explicitly spawned by the parent test.
    if std::env::var("CAIRN_FORCE_C99_FALLBACK").ok().as_deref() != Some("1") {
        return;
    }
    let repo = repo_root();
    let pa_dir = repo.join("examples/pa");
    let json_path = pa_dir.join("struct_golden_vectors.json");
    let vectors = load_struct_corpus(&json_path);

    let root = TempRoot::new("struct_c99_worker");
    let build_dir = root.path().join("build");
    std::fs::create_dir_all(&build_dir).unwrap();

    let report = build_struct_pa(&repo, &build_dir);
    assert_eq!(
        report.backend,
        CompileBackend::C99Fallback,
        "child must actually exercise the C99 fallback backend"
    );
    let archive = report.archive_path.clone();
    let release_o = build_dir.join("release.o");

    let cc = find_c_compiler().expect("a C compiler is required for the C99 worker");
    let extern_o = root.path().join("struct_extern_impl.o");
    compile_extern_object(&cc, &repo, &build_dir, &extern_o);

    // Generated C driver under the C99 release object/archive.
    let driver_c = root.path().join("c99_driver.c");
    let driver_bin = root.path().join("c99_driver");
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
        "link C99 struct driver",
    );
    let run = Command::new(&driver_bin)
        .output()
        .expect("run C99 struct driver");
    assert_command_ok(&run, "C99 struct driver");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.contains(&format!("C_CAIRN_STRUCT_FFI_OK {}", vectors.len())),
        "C99 driver missing OK token:\n{stdout}"
    );

    // Python ctypes against the C99-built release object too.
    let so_path = root.path().join("libc99struct.so");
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
        "link C99 libstruct.so",
    );
    let py = Command::new("python3")
        .args(["-I"])
        .arg(pa_dir.join("struct_golden_cli.py"))
        .arg(&json_path)
        .arg(&so_path)
        .output()
        .expect("spawn python C99 CLI");
    assert_command_ok(&py, "C99 python struct CLI");
    let py_stdout = String::from_utf8_lossy(&py.stdout);
    assert!(
        py_stdout.contains(&format!("CLI_CAIRN_STRUCT_FFI_OK {}", vectors.len())),
        "C99 Python missing OK token:\n{py_stdout}\n{}",
        String::from_utf8_lossy(&py.stderr)
    );
}
