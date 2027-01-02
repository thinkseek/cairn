//! Compile == Verify engine:
//! 1. Compiles verify-instrumented LLVM IR via `clang`
//! 2. Synthesizes and runs a native machine-code verifier covering every `rule`,
//!    `trace`, `budget`, and `extern "c"` black-box boundary. `bool` and closed
//!    sum `type` inputs are verified exhaustively; `i32` inputs (and `i32`
//!    product fields) use a deterministic representative domain that is
//!    boundary-complete over the integer literals appearing in the op (plus
//!    `i32::MIN`, `i32::MAX`, `-1`, `0`, `1`), not a proof over all `2^32` values.
//! 3. Only on 100% pass: compiles release `-O2` LLVM IR -> `libcairn.a` + `cairn.h`
//!    and seals the cryptographic chain proof `cairn.proof.json`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::{self, Write};
use std::fs;
use std::io::{ErrorKind, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::ast::*;
use crate::check::{CSymbolTable, ResolvedProgram, ResolvedType};
use crate::go_emit::{DEFAULT_GO_PACKAGE, emit_go_module};
use crate::ir::{emit_canonical_ir, esc};
use crate::json::{Json, parse as parse_json};
use crate::llvm::{
    EmitMode, c_ident, c_type_name_with, cairn_type_base, emit_c_header, emit_llvm_ir,
    has_extern_exec,
};
use crate::proof::collect_extern_defined_symbols;
use crate::py_emit::emit_py_module;
use crate::rust_emit::emit_rust_module;
use crate::sha256::sha256_hex;
use crate::ts_emit::emit_ts_module;

/// Maximum trace events buffered per verified op invocation before failing closed.
pub const TRACE_CAPACITY: usize = 4096;

/// Return `true` when `op` is an effectful IO source at runtime:
/// `extern "exec"` ops are always effectful; `extern "c"` ops are effectful
/// unless they declare a top-level `trace forbid io`; native ops are not
/// direct IO sources (their effectful callees record their own trace events).
pub fn op_is_io_source(op: &OpDecl) -> bool {
    match &op.body {
        OpBody::ExternExec { .. } => true,
        OpBody::ExternC { .. } => !op
            .traces
            .iter()
            .any(|t| matches!(t, TraceClause::Forbid { target, .. } if target == "io")),
        OpBody::Native(_) => false,
    }
}

/// Deterministic C helper name for field-by-field product struct equality.
pub fn struct_eq_helper_name(unit_name: &str, type_name: &str) -> String {
    format!("cairn_eq_{}", cairn_type_base(unit_name, type_name))
}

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

/// Zero-FFI source codegen targets requested during `cairnc build`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EmitTargets {
    pub rust: bool,
    pub go: bool,
    pub go_package: Option<String>,
    pub ts: bool,
    pub py: bool,
    /// When true (or `CAIRN_VERIFY_EMITTED=1`), compile and run emitted
    /// Rust/Go/TS/Python artifacts against native `libcairn.a` (default build)
    /// or the zero-`clang` in-process reference interpreter (`--fast`) across
    /// boundary + fuzz vectors before sealing any artifact or `cairn.proof.json`.
    pub verify_emitted: bool,
}

impl EmitTargets {
    pub fn effective_go_package(&self) -> &str {
        self.go_package.as_deref().unwrap_or(DEFAULT_GO_PACKAGE)
    }
}

/// Optional digests of emitted zero-FFI source artifacts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EmittedSourceDigests<'a> {
    pub rust_sha256: Option<&'a str>,
    pub go_package: Option<&'a str>,
    pub go_sha256: Option<&'a str>,
    pub ts_sha256: Option<&'a str>,
    pub py_sha256: Option<&'a str>,
}

/// Parsed `cairn.lock.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockFile {
    pub schema: String,
    pub canonical_ir_sha256: String,
    pub archive_sha256: String,
    pub sources: Vec<LockSource>,
    pub header_sha256: Option<String>,
    pub proof_sha256: Option<String>,
    pub rust_sha256: Option<String>,
    pub go_package: Option<String>,
    pub go_sha256: Option<String>,
    pub ts_sha256: Option<String>,
    pub py_sha256: Option<String>,
    pub extern_policy: Option<ExternPolicy>,
    pub extern_inputs: Vec<LockSource>,
}

/// Full workspace specification evaluated against or written to `cairn.lock.json`.
#[derive(Debug, Clone, Copy)]
pub struct LockSpec<'a> {
    pub sources: &'a [(String, String)],
    pub ir_sha256: &'a str,
    pub archive_path: &'a Path,
    pub header_path: &'a Path,
    pub extern_policy: ExternPolicy,
    pub extern_inputs: &'a [(String, String)],
    pub has_extern_c: bool,
}

#[derive(Debug, Clone)]
pub struct BuildOptions {
    pub out_dir: PathBuf,
    /// Optional C source or object files providing real foreign `extern "c"` implementations.
    pub extern_inputs: Vec<PathBuf>,
    /// Source file digests `(path, sha256)` for the proof chain.
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileBackend {
    ClangLlvm,
    ZigCcLlvm,
    C99Fallback,
    InprocEvalSmt,
}

type Stage3Output = Result<(CompileBackend, String, Option<PathBuf>), String>;

impl CompileBackend {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ClangLlvm => "clang-llvm",
            Self::ZigCcLlvm => "zig-cc-llvm",
            Self::C99Fallback => "c99-fallback",
            Self::InprocEvalSmt => "inproc-eval-smt",
        }
    }
}

/// Policy controlling whether `extern "c"` black-box ops require real linked
/// implementations during Compile==Verify.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternPolicy {
    RequireReal,
    AllowStubs,
}

impl ExternPolicy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RequireReal => "require_real",
            Self::AllowStubs => "allow_stubs",
        }
    }
}

/// Recorded `extern "c"` coverage for a Compile==Verify build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternCoverage {
    pub policy: ExternPolicy,
    pub linked_inputs: Vec<String>,
    pub stubbed_symbols: Vec<String>,
}

/// An `extern "c"` op left without a real implementation under [`ExternPolicy::RequireReal`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternRefusal {
    Uncovered {
        op: String,
        symbol: String,
    },
    /// An extern input path could not be read (missing/symlink/non-regular/oversized).
    Io {
        reason: String,
    },
}

impl fmt::Display for ExternRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Uncovered { op, symbol } => write!(f, "`{op}` (symbol `{symbol}`)"),
            Self::Io { reason } => write!(f, "extern input error: {reason}"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct BuildReport {
    pub protocols: Vec<crate::smt::ProtocolProofRecord>,
    pub verified_cases: u64,
    pub backend: CompileBackend,
    pub compiler_version: String,
    pub ir_sha256: String,
    pub release_ll_sha256: String,
    pub archive_sha256: String,
    pub proof_path: PathBuf,
    pub archive_path: PathBuf,
    pub header_path: PathBuf,
    pub rust_path: Option<PathBuf>,
    pub rust_sha256: Option<String>,
    pub go_path: Option<PathBuf>,
    pub go_package: Option<String>,
    pub go_sha256: Option<String>,
    pub ts_path: Option<PathBuf>,
    pub ts_sha256: Option<String>,
    pub py_path: Option<PathBuf>,
    pub py_sha256: Option<String>,
    pub extern_coverage: ExternCoverage,
}

/// SHA-256 digests of the five deterministic release artifacts emitted into
/// an output directory: `cairn.ir.json`, `verify.ll`, `release.ll`,
/// `cairn.h`, and `libcairn.a`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArtifactDigests {
    pub ir_sha256: String,
    pub verify_ll_sha256: String,
    pub release_ll_sha256: String,
    pub header_sha256: String,
    pub archive_sha256: String,
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes = read_regular_file_bounded(path, MAX_EXTERN_INPUT_BYTES, "artifact")?;
    Ok(sha256_hex(&bytes))
}

/// Compute SHA-256 digests for all five deterministic release artifacts in `out_dir`.
pub fn artifact_digests(out_dir: &Path) -> Result<ArtifactDigests, String> {
    Ok(ArtifactDigests {
        ir_sha256: sha256_file(&out_dir.join("cairn.ir.json"))?,
        verify_ll_sha256: sha256_file(&out_dir.join("verify.ll"))?,
        release_ll_sha256: sha256_file(&out_dir.join("release.ll"))?,
        header_sha256: sha256_file(&out_dir.join("cairn.h"))?,
        archive_sha256: sha256_file(&out_dir.join("libcairn.a"))?,
    })
}

/// Evaluate `extern "c"` coverage under `policy`.
///
/// Process-backed `extern "exec"` ops are executed via `cairn_rt_exec` and never
/// stubbed, so they are excluded from this check.
pub fn evaluate_extern_coverage(
    prog: &ResolvedProgram,
    extern_inputs: &[PathBuf],
    policy: ExternPolicy,
) -> Result<ExternCoverage, Vec<ExternRefusal>> {
    let mut extern_c_ops: Vec<(String, String)> = Vec::new();
    for u in &prog.units {
        for op in &u.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                extern_c_ops.push((format!("{}.{}", u.name, op.name), symbol.clone()));
            }
        }
    }

    let linked_inputs: Vec<String> = extern_inputs
        .iter()
        .map(|p| p.to_string_lossy().into_owned())
        .collect();

    if extern_c_ops.is_empty() {
        return Ok(ExternCoverage {
            policy,
            linked_inputs,
            stubbed_symbols: Vec::new(),
        });
    }

    let mut defined_symbols = BTreeSet::new();
    for p in extern_inputs {
        match read_regular_file_bounded(p, MAX_EXTERN_INPUT_BYTES, "extern input") {
            Ok(bytes) => {
                let _ = collect_extern_defined_symbols(&bytes, &mut defined_symbols);
            }
            Err(reason) => return Err(vec![ExternRefusal::Io { reason }]),
        }
    }
    let missing: Vec<(String, String)> = extern_c_ops
        .iter()
        .filter(|(_, symbol)| !defined_symbols.contains(symbol.as_str()))
        .cloned()
        .collect();

    match policy {
        ExternPolicy::RequireReal => {
            if missing.is_empty() {
                Ok(ExternCoverage {
                    policy,
                    linked_inputs,
                    stubbed_symbols: Vec::new(),
                })
            } else {
                Err(missing
                    .into_iter()
                    .map(|(op, symbol)| ExternRefusal::Uncovered { op, symbol })
                    .collect())
            }
        }
        ExternPolicy::AllowStubs => {
            let stubbed: BTreeSet<String> = missing.into_iter().map(|(_, symbol)| symbol).collect();
            Ok(ExternCoverage {
                policy,
                linked_inputs,
                stubbed_symbols: stubbed.into_iter().collect(),
            })
        }
    }
}

fn format_extern_refusals(refusals: &[ExternRefusal]) -> String {
    let items: Vec<String> = refusals.iter().map(ToString::to_string).collect();
    format!(
        "refusing to verify or emit artifacts without real `extern \"c\"` implementation(s): {}. Pass `--extern <file.c|file.o>` to link real implementations, or `--allow-extern-stubs` to explicitly allow synthesized stubs.",
        items.join(", ")
    )
}

pub fn verify_and_build(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
) -> Result<BuildReport, String> {
    verify_and_build_with_policy(prog, opts, ExternPolicy::RequireReal)
}

pub fn verify_and_build_with_policy(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
) -> Result<BuildReport, String> {
    verify_and_build_with_options(prog, opts, policy, false)
}

pub fn verify_and_build_with_options(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    emit_rust: bool,
) -> Result<BuildReport, String> {
    let targets = EmitTargets {
        rust: emit_rust,
        ..EmitTargets::default()
    };
    verify_and_build_with_targets(prog, opts, policy, &targets)
}

/// Every generated artifact `verify_and_build_with_targets` may write into
/// `--out`. All are removed up front and again on any failed build so stale
/// files from an earlier successful build can never survive a failed one.
const GENERATED_OUT_ARTIFACTS: &[&str] = &[
    "cairn.proof.json",
    "libcairn.a",
    "cairn.h",
    "cairn_verified.rs",
    "cairn_verified.go",
    "cairn_verified.ts",
    "cairn_verified.py",
    "cairn.ir.json",
    "verify.ll",
    "release.ll",
    "cairn_exec_rt.c",
    "cairn_native_verify.c",
    "cairn_native_verify.o",
    "verify_driver.c",
    "verify_runner",
    "verify.o",
    "cairn_exec_rt_verify.o",
    "cairn_native_release.c",
    "release.o",
    "cairn_exec_rt_release.o",
];

/// Reject control/option-like filesystem paths before they reach `clang`,
/// `cc`, `ar`, or file openers. A leading `-` or `@` could be interpreted as a
/// compiler response file or option; NUL bytes can never name a real path.
pub fn validate_safe_path(path: &Path, label: &str) -> Result<(), String> {
    let s = path
        .to_str()
        .ok_or_else(|| format!("{label} path `{}` is not valid UTF-8", path.display()))?;
    if s.is_empty() {
        return Err(format!("{label} path must not be empty"));
    }
    if s.contains('\0') {
        return Err(format!("{label} path contains a NUL byte"));
    }
    if s.starts_with('-') || s.starts_with('@') {
        return Err(format!("{label} path `{s}` must not start with `-` or `@`"));
    }
    Ok(())
}

/// Normalize a filesystem path for passing as a standalone argument to an
/// external compiler/archiver: absolute paths pass through, relative paths are
/// prefixed with `./` so they can never be mistaken for an option.
pub fn tool_path_arg(path: &Path) -> String {
    let s = path.to_string_lossy().into_owned();
    if path.is_absolute() || s.starts_with("./") {
        s
    } else {
        format!("./{s}")
    }
}

const MAX_SOURCE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_EXTERN_INPUT_BYTES: u64 = 256 * 1024 * 1024;
const MAX_LOCK_BYTES: u64 = 16 * 1024 * 1024;

#[cfg(target_os = "linux")]
pub(crate) fn nofollow_nonblock_flags() -> i32 {
    // O_NOFOLLOW | O_NONBLOCK (asm-generic fcntl.h)
    0o400000 | 0o4000
}

#[cfg(target_os = "macos")]
pub(crate) fn nofollow_nonblock_flags() -> i32 {
    // O_NOFOLLOW | O_NONBLOCK
    0x0100 | 0x0004
}

#[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
pub(crate) fn nofollow_nonblock_flags() -> i32 {
    0
}

/// Open `path` as a regular file without following symlinks or blocking on
/// FIFOs/devices, and read at most `max_bytes` bytes.
pub fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "refusing to follow symlink {label} `{}`",
            path.display()
        ));
    }
    if !meta.file_type().is_file() {
        return Err(format!(
            "refusing to read non-regular {label} `{}`",
            path.display()
        ));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "{label} `{}` exceeds size limit of {max_bytes} bytes",
            path.display()
        ));
    }
    #[cfg(unix)]
    let file = {
        use std::os::unix::fs::OpenOptionsExt;
        fs::OpenOptions::new()
            .read(true)
            .custom_flags(nofollow_nonblock_flags())
            .open(path)
            .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?
    };
    #[cfg(not(unix))]
    let file = fs::File::open(path)
        .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?;
    let opened_meta = file
        .metadata()
        .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?;
    if !opened_meta.file_type().is_file() {
        return Err(format!(
            "refusing to read non-regular {label} `{}`",
            path.display()
        ));
    }
    let mut buf = Vec::new();
    file.take(max_bytes + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?;
    if buf.len() as u64 > max_bytes {
        return Err(format!(
            "{label} `{}` exceeds size limit of {max_bytes} bytes",
            path.display()
        ));
    }
    Ok(buf)
}

/// Whether the caller requested emitted-target parity verification via
/// `--verify-emitted` or `CAIRN_VERIFY_EMITTED=1`.
pub fn verify_emitted_requested(targets: &EmitTargets) -> bool {
    targets.verify_emitted
        || env::var("CAIRN_VERIFY_EMITTED")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

fn cleanup_generated_artifacts(out_dir: &Path) {
    for name in GENERATED_OUT_ARTIFACTS {
        let _ = fs::remove_file(out_dir.join(name));
    }
}

pub fn verify_and_build_with_targets(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
) -> Result<BuildReport, String> {
    verify_and_build_with_targets_contracts(prog, opts, policy, targets, &[])
}

pub fn verify_and_build_with_targets_contracts(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
    contracts: &[(String, String)],
) -> Result<BuildReport, String> {
    verify_and_build_mode(prog, opts, policy, targets, false, contracts)
}

/// Zero-`clang`/`ar` pure-target build (`--fast` / `--no-native-lib`).
pub fn verify_and_build_fast_with_targets(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
) -> Result<BuildReport, String> {
    verify_and_build_fast_with_targets_contracts(prog, opts, policy, targets, &[])
}

pub fn verify_and_build_fast_with_targets_contracts(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
    contracts: &[(String, String)],
) -> Result<BuildReport, String> {
    verify_and_build_mode(prog, opts, policy, targets, true, contracts)
}

fn verify_and_build_mode(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
    fast: bool,
    contracts: &[(String, String)],
) -> Result<BuildReport, String> {
    validate_safe_path(&opts.out_dir, "out directory")?;
    for ext in &opts.extern_inputs {
        validate_safe_path(ext, "extern input")?;
        let meta = fs::symlink_metadata(ext)
            .map_err(|e| format!("failed to inspect extern input `{}`: {e}", ext.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing to follow symlink extern input `{}`",
                ext.display()
            ));
        }
        if !meta.file_type().is_file() {
            return Err(format!(
                "refusing to use non-regular extern input `{}`",
                ext.display()
            ));
        }
    }
    match fs::symlink_metadata(&opts.out_dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing to use symlink as out directory `{}`",
                    opts.out_dir.display()
                ));
            }
            if !meta.file_type().is_dir() {
                return Err(format!(
                    "out path `{}` exists and is not a directory",
                    opts.out_dir.display()
                ));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!(
                "failed to inspect out directory `{}`: {e}",
                opts.out_dir.display()
            ));
        }
    }
    cleanup_generated_artifacts(&opts.out_dir);
    let result = verify_and_build_with_targets_inner(prog, opts, policy, targets, fast, contracts);
    if result.is_err() {
        cleanup_generated_artifacts(&opts.out_dir);
    }
    result
}

fn verify_and_build_with_targets_inner(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    policy: ExternPolicy,
    targets: &EmitTargets,
    fast: bool,
    contracts: &[(String, String)],
) -> Result<BuildReport, String> {
    if fast {
        if !(targets.rust || targets.go || targets.ts || targets.py) {
            return Err("--fast/--no-native-lib requires at least one emitted target (--emit-rust|--emit-go|--emit-ts|--emit-py|--emit-all)".to_string());
        }
        for u in &prog.units {
            for op in &u.ops {
                if !matches!(op.body, OpBody::Native(_)) {
                    return Err(format!(
                        "--fast/--no-native-lib is fail-closed: op `{}.{}` is not a pure native op (extern \"c\"/\"exec\" unsupported)",
                        u.name, op.name
                    ));
                }
            }
        }
    }
    let proof_path = opts.out_dir.join("cairn.proof.json");
    let archive_path = opts.out_dir.join("libcairn.a");
    let header_path = opts.out_dir.join("cairn.h");
    let rust_out_path = opts.out_dir.join("cairn_verified.rs");
    let go_out_path = opts.out_dir.join("cairn_verified.go");
    let ts_out_path = opts.out_dir.join("cairn_verified.ts");
    let py_out_path = opts.out_dir.join("cairn_verified.py");

    let extern_coverage = evaluate_extern_coverage(prog, &opts.extern_inputs, policy)
        .map_err(|refusals| format_extern_refusals(&refusals))?;

    // Stage 0: Full 2^32 QF_BV SMT proof for pure native ops (closes relational
    // soundness gaps and enables bounded concrete smoke checking on large-arity ops).
    let smt_solver = crate::smt::find_smt_solver();
    let has_protocols = prog.units.iter().any(|u| !u.protocols.is_empty());
    let require_smt = env_flag_enabled("CAIRN_REQUIRE_SMT");
    if (require_smt || has_protocols) && smt_solver.is_none() {
        return Err(
            "SMT solver (`z3` or `bitwuzla`) required for `CAIRN_REQUIRE_SMT=1` or `protocol` verification, but none was found on PATH".to_string(),
        );
    }
    let mut any_compacted = false;
    let mut op_domains: BTreeMap<(&str, &str), Vec<ParamDomain>> = BTreeMap::new();
    for u in &prog.units {
        for op in &u.ops {
            let (domains, exceeds) = compute_op_param_domains(prog, u, op);
            op_domains.insert((u.name.as_str(), op.name.as_str()), domains);
            if exceeds {
                any_compacted = true;
                if !op.traces.is_empty() && !all_traces_statically_proven(prog, u, op) {
                    return Err(format!(
                        "op `{}.{}` exceeds concrete enumeration cap ({CONCRETE_EXHAUSTIVE_CAP} cases) and declares runtime trace contract(s) that cannot be exhaustively checked on the compacted smoke domain or statically proved (SMT proves rule clauses only, never runtime trace contracts)",
                        u.name, op.name
                    ));
                }
                if smt_solver.is_none() {
                    return Err(format!(
                        "op `{}.{}` exceeds concrete enumeration cap ({CONCRETE_EXHAUSTIVE_CAP} cases) and no SMT solver (`z3`/`bitwuzla`) was found; install `z3` to formally verify large-arity ops",
                        u.name, op.name
                    ));
                }
                if !crate::smt::op_is_smt_eligible(prog, u, op) {
                    return Err(format!(
                        "op `{}.{}` exceeds concrete enumeration cap ({CONCRETE_EXHAUSTIVE_CAP} cases) and cannot be proved via SMT (uses extern or non-native callee)",
                        u.name, op.name
                    ));
                }
            }
        }
    }
    fs::create_dir_all(&opts.out_dir)
        .map_err(|e| format!("failed to create out dir `{}`: {e}", opts.out_dir.display()))?;

    // Stage 1: Canonical IR.
    let (ir_json, ir_sha256) = emit_canonical_ir(prog);
    fs::write(opts.out_dir.join("cairn.ir.json"), &ir_json)
        .map_err(|e| format!("write cairn.ir.json: {e}"))?;

    // Stage 2: Emit the deterministic verify-instrumented LLVM IR artifact. It is
    // always written (and its digest sealed into the proof) even when the host
    // lacks an LLVM IR driver: such hosts use the portable C99 fallback below.
    let verify_ll = emit_llvm_ir(prog, EmitMode::Verify);
    let verify_ll_sha256 = sha256_hex(verify_ll.as_bytes());
    let verify_ll_path = opts.out_dir.join("verify.ll");
    fs::write(&verify_ll_path, &verify_ll).map_err(|e| format!("write verify.ll: {e}"))?;

    // Stage 3: Generate & run exhaustive native machine-code verifier.
    let header = emit_c_header(prog);
    let header_sha256 = sha256_hex(header.as_bytes());
    fs::write(&header_path, &header).map_err(|e| format!("write cairn.h: {e}"))?;

    let driver_c_path = opts.out_dir.join("verify_driver.c");
    let driver_bin_path = opts.out_dir.join("verify_runner");
    if !fast {
        let driver_c =
            generate_verifier_driver(prog, &extern_coverage.stubbed_symbols, &op_domains);
        fs::write(&driver_c_path, &driver_c).map_err(|e| format!("write verify_driver.c: {e}"))?;
    }

    let has_exec = has_extern_exec(prog);
    let exec_rt_c_path = opts.out_dir.join("cairn_exec_rt.c");
    let verified_cases = op_domains
        .values()
        .try_fold(0u64, |acc, d| acc.checked_add(params_cardinality(d)?))
        .ok_or("expected verifier case count overflowed u64")?;
    let (stage3_res, smt_res): (Stage3Output, Result<Option<crate::smt::SmtReport>, String>) =
        if fast {
            let (eval_res, smt_res) = std::thread::scope(|scope| {
                let eval_handle = scope.spawn(|| crate::eval::verify_program_inproc(prog));
                let smt_handle = scope.spawn(|| match &smt_solver {
                    Some(solver) => crate::smt::verify_program_smt(prog, solver).map(Some),
                    None => Ok(None),
                });
                (
                    eval_handle.join().expect("in-process eval thread panicked"),
                    smt_handle.join().expect("SMT stage thread panicked"),
                )
            });
            let eval_cases = eval_res?;
            if eval_cases != verified_cases {
                return Err(format!(
                    "in-process evaluator case count mismatch: evaluator={eval_cases} verifier={verified_cases}"
                ));
            }
            (
                Ok((
                    CompileBackend::InprocEvalSmt,
                    "inproc-eval-smt-v1".to_string(),
                    None,
                )),
                smt_res,
            )
        } else {
            std::thread::scope(|scope| {
                let stage3_handle = scope.spawn(|| -> Stage3Output {
                    // Backend selection. A present `clang` (even one that later fails) always
                    // takes the LLVM path so compiler shims and hard compile errors are never
                    // masked; only a host with neither clang nor zig (or explicit
                    // CAIRN_FORCE_C99_FALLBACK=1 for dual-path testing) uses the gcc/cc C99
                    // fallback, which lowers the same checked program through natural C ABI.
                    let require_llvm = env_flag_enabled("CAIRN_REQUIRE_LLVM");
                    let force_c99 = env_flag_enabled("CAIRN_FORCE_C99_FALLBACK");
                    let (backend, c_compiler, compiler_version) = if !force_c99
                        && find_on_path("clang").is_some()
                    {
                        (
                            CompileBackend::ClangLlvm,
                            None,
                            probe_compiler_version(Path::new("clang"), &["--version"]),
                        )
                    } else if !force_c99 && let Some(zig) = find_zig() {
                        (
                            CompileBackend::ZigCcLlvm,
                            None,
                            probe_compiler_version(&zig, &["version"]),
                        )
                    } else if require_llvm {
                        return Err(format!("CAIRN_REQUIRE_LLVM=1: {NO_LLVM_DRIVER_ERR}"));
                    } else {
                        let cc = find_c_compiler().ok_or_else(|| NO_LLVM_DRIVER_ERR.to_string())?;
                        let ver = probe_compiler_version(&cc, &["--version"]);
                        (CompileBackend::C99Fallback, Some(cc), ver)
                    };

                    if has_exec {
                        fs::write(&exec_rt_c_path, emit_exec_runtime_c())
                            .map_err(|e| format!("write cairn_exec_rt.c: {e}"))?;
                    }

                    if let Some(cc) = &c_compiler {
                        let native_c = emit_native_c(prog, CCodeMode::Verify);
                        let native_c_path = opts.out_dir.join("cairn_native_verify.c");
                        let native_obj_path = opts.out_dir.join("cairn_native_verify.o");
                        fs::write(&native_c_path, &native_c)
                            .map_err(|e| format!("write cairn_native_verify.c: {e}"))?;
                        run_c(
                            cc,
                            &opts.out_dir,
                            &[
                                "-O1".to_string(),
                                "-fwrapv".to_string(),
                                "-c".to_string(),
                                tool_path_arg(&native_c_path),
                                "-o".to_string(),
                                tool_path_arg(&native_obj_path),
                            ],
                        )?;

                        let mut link_args: Vec<String> = vec![
                            "-O0".to_string(),
                            "-I".to_string(),
                            tool_path_arg(&opts.out_dir),
                            tool_path_arg(&driver_c_path),
                            tool_path_arg(&native_obj_path),
                        ];
                        if has_exec {
                            let rt_obj = opts.out_dir.join("cairn_exec_rt_verify.o");
                            run_c(
                                cc,
                                &opts.out_dir,
                                &[
                                    "-O1".to_string(),
                                    "-DCAIRN_VERIFY_EXEC".to_string(),
                                    "-c".to_string(),
                                    tool_path_arg(&exec_rt_c_path),
                                    "-o".to_string(),
                                    tool_path_arg(&rt_obj),
                                ],
                            )?;
                            link_args.push(tool_path_arg(&rt_obj));
                        }
                        for ext in &opts.extern_inputs {
                            link_args.push(tool_path_arg(ext));
                        }
                        link_args.push("-o".to_string());
                        link_args.push(tool_path_arg(&driver_bin_path));
                        run_c(cc, &opts.out_dir, &link_args)?;
                    } else {
                        let verify_obj_path = opts.out_dir.join("verify.o");
                        run_cc(
                            &opts.out_dir,
                            &[
                                "-x",
                                "ir",
                                "-O1",
                                "-Wno-override-module",
                                "-c",
                                &tool_path_arg(&verify_ll_path),
                                "-o",
                                &tool_path_arg(&verify_obj_path),
                            ],
                        )?;

                        let mut link_args: Vec<String> = vec![
                            "-O0".to_string(),
                            "-I".to_string(),
                            tool_path_arg(&opts.out_dir),
                            tool_path_arg(&driver_c_path),
                            verify_obj_path.to_string_lossy().into_owned(),
                        ];
                        if has_exec {
                            let rt_obj = opts.out_dir.join("cairn_exec_rt_verify.o");
                            run_cc(
                                &opts.out_dir,
                                &[
                                    "-O1",
                                    "-DCAIRN_VERIFY_EXEC",
                                    "-c",
                                    &tool_path_arg(&exec_rt_c_path),
                                    "-o",
                                    &tool_path_arg(&rt_obj),
                                ],
                            )?;
                            link_args.push(tool_path_arg(&rt_obj));
                        }
                        for ext in &opts.extern_inputs {
                            link_args.push(tool_path_arg(ext));
                        }
                        link_args.push("-o".to_string());
                        link_args.push(tool_path_arg(&driver_bin_path));
                        let link_refs: Vec<&str> = link_args.iter().map(|s| s.as_str()).collect();
                        run_cc(&opts.out_dir, &link_refs)?;
                    }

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
                    validate_verifier_output(&stdout, verified_cases)?;
                    Ok((backend, compiler_version, c_compiler))
                });
                let smt_handle = scope.spawn(|| match &smt_solver {
                    Some(solver) => crate::smt::verify_program_smt(prog, solver).map(Some),
                    None => Ok(None),
                });
                (
                    stage3_handle.join().expect("verify stage thread panicked"),
                    smt_handle.join().expect("SMT stage thread panicked"),
                )
            })
        };
    let smt_report: Option<crate::smt::SmtReport>;
    let (backend, compiler_version, c_compiler) = if any_compacted {
        smt_report = smt_res?;
        stage3_res?
    } else {
        let built = stage3_res?;
        smt_report = smt_res?;
        built
    };

    // Stage 4: Only AFTER 100% verification pass -> emit release -O2 LLVM IR + static lib + proof!
    let rust_artifact = if targets.rust {
        let src = emit_rust_module(prog)?;
        let sha = sha256_hex(src.as_bytes());
        Some((src, sha))
    } else {
        None
    };
    let go_artifact = if targets.go {
        let pkg = targets.effective_go_package().to_owned();
        let src = emit_go_module(prog, &pkg)?;
        let sha = sha256_hex(src.as_bytes());
        Some((pkg, src, sha))
    } else {
        None
    };
    let ts_artifact = if targets.ts {
        let src = emit_ts_module(prog)?;
        let sha = sha256_hex(src.as_bytes());
        Some((src, sha))
    } else {
        None
    };
    let py_artifact = if targets.py {
        let src = emit_py_module(prog)?;
        let sha = sha256_hex(src.as_bytes());
        Some((src, sha))
    } else {
        None
    };

    let release_ll = emit_llvm_ir(prog, EmitMode::Release);
    let release_ll_sha256 = sha256_hex(release_ll.as_bytes());
    let release_ll_path = opts.out_dir.join("release.ll");
    let release_obj_path = opts.out_dir.join("release.o");
    fs::write(&release_ll_path, &release_ll).map_err(|e| format!("write release.ll: {e}"))?;

    let mut exec_rt_release_obj: Option<PathBuf> = None;
    if fast {
        // No native archive is compiled for the in-process backend.
    } else if let Some(cc) = &c_compiler {
        let release_c = emit_native_c(prog, CCodeMode::Release);
        let release_c_path = opts.out_dir.join("cairn_native_release.c");
        fs::write(&release_c_path, &release_c)
            .map_err(|e| format!("write cairn_native_release.c: {e}"))?;
        run_c(
            cc,
            &opts.out_dir,
            &[
                "-O2".to_string(),
                "-fwrapv".to_string(),
                "-c".to_string(),
                tool_path_arg(&release_c_path),
                "-o".to_string(),
                tool_path_arg(&release_obj_path),
            ],
        )?;
        if has_exec {
            let rt_obj = opts.out_dir.join("cairn_exec_rt_release.o");
            run_c(
                cc,
                &opts.out_dir,
                &[
                    "-O2".to_string(),
                    "-c".to_string(),
                    tool_path_arg(&exec_rt_c_path),
                    "-o".to_string(),
                    tool_path_arg(&rt_obj),
                ],
            )?;
            exec_rt_release_obj = Some(rt_obj);
        }
    } else {
        run_cc(
            &opts.out_dir,
            &[
                "-x",
                "ir",
                "-O2",
                "-Wno-override-module",
                "-c",
                &tool_path_arg(&release_ll_path),
                "-o",
                &tool_path_arg(&release_obj_path),
            ],
        )?;
        if has_exec {
            let rt_obj = opts.out_dir.join("cairn_exec_rt_release.o");
            run_cc(
                &opts.out_dir,
                &[
                    "-O2",
                    "-c",
                    &tool_path_arg(&exec_rt_c_path),
                    "-o",
                    &tool_path_arg(&rt_obj),
                ],
            )?;
            exec_rt_release_obj = Some(rt_obj);
        }
    }
    if !fast {
        let mut ar_objects: Vec<&Path> = vec![release_obj_path.as_path()];
        if let Some(rt_obj) = &exec_rt_release_obj {
            ar_objects.push(rt_obj.as_path());
        }
        create_deterministic_archive(&archive_path, &ar_objects)?;
    }

    if verify_emitted_requested(targets) {
        let sources = crate::diff_oracle::EmittedSources {
            rust: rust_artifact.as_ref().map(|(s, _)| s.as_str()),
            go: go_artifact
                .as_ref()
                .map(|(p, s, _)| (p.as_str(), s.as_str())),
            ts: ts_artifact.as_ref().map(|(s, _)| s.as_str()),
            py: py_artifact.as_ref().map(|(s, _)| s.as_str()),
        };
        let diff_res = if fast {
            crate::diff_oracle::verify_emitted_parity_inproc(prog, &opts.out_dir, &sources)
        } else {
            crate::diff_oracle::verify_emitted_parity_with_sources(
                prog,
                &opts.out_dir,
                &archive_path,
                &header_path,
                &sources,
            )
        };
        if let Err(e) = diff_res {
            if !fast {
                let _ = fs::remove_file(&archive_path);
            }
            return Err(e);
        }
    }

    let archive_sha256 = if fast {
        String::new()
    } else {
        let archive_bytes =
            read_regular_file_bounded(&archive_path, MAX_EXTERN_INPUT_BYTES, "archive")
                .map_err(|e| format!("read libcairn.a for hash: {e}"))?;
        sha256_hex(&archive_bytes)
    };

    let (rust_path, rust_sha256) = if let Some((src, sha)) = rust_artifact {
        fs::write(&rust_out_path, src).map_err(|e| format!("write cairn_verified.rs: {e}"))?;
        (Some(rust_out_path), Some(sha))
    } else {
        (None, None)
    };
    let (go_path, go_package, go_sha256) = if let Some((pkg, src, sha)) = go_artifact {
        fs::write(&go_out_path, src).map_err(|e| format!("write cairn_verified.go: {e}"))?;
        (Some(go_out_path), Some(pkg), Some(sha))
    } else {
        (None, None, None)
    };
    let (ts_path, ts_sha256) = if let Some((src, sha)) = ts_artifact {
        fs::write(&ts_out_path, src).map_err(|e| format!("write cairn_verified.ts: {e}"))?;
        (Some(ts_out_path), Some(sha))
    } else {
        (None, None)
    };
    let (py_path, py_sha256) = if let Some((src, sha)) = py_artifact {
        fs::write(&py_out_path, src).map_err(|e| format!("write cairn_verified.py: {e}"))?;
        (Some(py_out_path), Some(sha))
    } else {
        (None, None)
    };

    let emitted = EmittedSourceDigests {
        rust_sha256: rust_sha256.as_deref(),
        go_package: go_package.as_deref(),
        go_sha256: go_sha256.as_deref(),
        ts_sha256: ts_sha256.as_deref(),
        py_sha256: py_sha256.as_deref(),
    };
    let protocols = smt_report.map(|r| r.protocols).unwrap_or_default();
    let extern_input_hashes = hash_extern_inputs(&opts.extern_inputs)?;
    let proof_json = build_proof_json(
        prog,
        opts,
        backend,
        &compiler_version,
        &ir_sha256,
        &verify_ll_sha256,
        &release_ll_sha256,
        &header_sha256,
        &emitted,
        &archive_sha256,
        verified_cases,
        &extern_coverage,
        &extern_input_hashes,
        &protocols,
        contracts,
    );
    fs::write(&proof_path, proof_json).map_err(|e| format!("write cairn.proof.json: {e}"))?;

    Ok(BuildReport {
        protocols,
        verified_cases,
        backend,
        compiler_version,
        ir_sha256,
        release_ll_sha256,
        archive_sha256,
        proof_path,
        archive_path,
        header_path,
        rust_path,
        rust_sha256,
        go_path,
        go_package,
        go_sha256,
        ts_path,
        ts_sha256,
        py_path,
        py_sha256,
        extern_coverage,
    })
}

fn validate_verifier_output(stdout: &str, expected_cases: u64) -> Result<(), String> {
    // A real C extern may print diagnostics too. Require exactly one protocol
    // record, as the final line, with the independently derived case count.
    let expected = format!("CAIRN_VERIFY_OK cases={expected_cases}");
    let mut lines = stdout.lines();
    if lines.next_back() != Some(expected.as_str())
        || lines.any(|l| l.starts_with("CAIRN_VERIFY_OK"))
    {
        return Err(format!(
            "unexpected verifier output (expected `{expected}`): {stdout}"
        ));
    }
    Ok(())
}

/// Create a deterministic static archive at `archive_path` from `objects`.
///
/// Uses `ar rcsD` (GNU/LLVM deterministic mode) and falls back to `ar rcs`
/// with `ZERO_AR_DATE=1` when `D` is unsupported (e.g. BSD/macOS `ar`).
fn create_deterministic_archive(archive_path: &Path, objects: &[&Path]) -> Result<(), String> {
    validate_safe_path(archive_path, "archive")?;
    let archive_arg = tool_path_arg(archive_path);
    let object_args: Vec<String> = objects.iter().map(|p| tool_path_arg(p)).collect();
    let _ = fs::remove_file(archive_path);
    let out = Command::new("ar")
        .arg("rcsD")
        .arg(&archive_arg)
        .args(&object_args)
        .output()
        .map_err(|e| format!("failed to spawn `ar`: {e}"))?;
    if out.status.success() {
        return Ok(());
    }

    let _ = fs::remove_file(archive_path);
    let fallback = Command::new("ar")
        .env("ZERO_AR_DATE", "1")
        .arg("rcs")
        .arg(&archive_arg)
        .args(&object_args)
        .output()
        .map_err(|e| format!("failed to spawn `ar`: {e}"))?;
    if fallback.status.success() {
        return Ok(());
    }
    Err(format!(
        "`ar rcsD` and fallback `ZERO_AR_DATE=1 ar rcs` failed for `{}`:\n[rcsD]: {}{}\n[rcs]: {}{}",
        archive_path.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&fallback.stdout),
        String::from_utf8_lossy(&fallback.stderr),
    ))
}

fn prefix_map_dir(dir: &Path) -> String {
    let raw = dir.to_string_lossy();
    let trimmed = raw.trim_end_matches('/');
    if trimmed.is_empty() {
        raw.into_owned()
    } else {
        trimmed.to_string()
    }
}

/// Reproducibility flags prepended to every C / LLVM-IR compiler invocation.
///
/// Clang and GCC give higher priority to later `-ffile-prefix-map` flags, so
/// mapping `cwd` (and canonical `out_dir` when symlinks differ) before
/// `out_dir` strips `DW_AT_comp_dir` (e.g. under `zig cc`, which emits DWARF
/// by default) while ensuring `<out_dir>/file` always maps to `./file`.
fn repro_cc_flags(out_dir: &Path) -> Vec<String> {
    let out_str = prefix_map_dir(out_dir);
    let mut flags = Vec::with_capacity(4);
    if let Ok(cwd) = env::current_dir() {
        let cwd_str = prefix_map_dir(&cwd);
        if cwd_str != out_str {
            flags.push(format!("-ffile-prefix-map={cwd_str}=."));
        }
    }
    if let Ok(canon) = fs::canonicalize(out_dir) {
        let canon_str = prefix_map_dir(&canon);
        let canon_flag = format!("-ffile-prefix-map={canon_str}=.");
        if canon_str != out_str && !flags.contains(&canon_flag) {
            flags.push(canon_flag);
        }
    }
    flags.push(format!("-ffile-prefix-map={out_str}=."));
    flags.push("-frandom-seed=cairn".to_string());
    flags
}

/// Compile/link through a clang-compatible C/LLVM-IR driver.
///
/// Real `clang` is preferred. When no `clang` executable exists on `PATH`, fall back to
/// `zig cc` (a clang-compatible driver) so offline hosts without a standalone LLVM toolchain
/// still run the exact same Compile==Verify pipeline. A `clang` that spawns but exits
/// non-zero is a genuine compile failure and is reported as such (never masked by a
/// fallback).
fn run_cc(out_dir: &Path, args: &[&str]) -> Result<(), String> {
    let mut full_args = repro_cc_flags(out_dir);
    full_args.extend(args.iter().map(|a| (*a).to_string()));
    match Command::new("clang").args(&full_args).output() {
        Ok(out) if out.status.success() => Ok(()),
        Ok(out) => Err(format!(
            "`clang {}` failed:\n{}{}",
            full_args.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )),
        Err(e) if e.kind() == ErrorKind::NotFound => run_zig_cc(&full_args),
        Err(e) => Err(format!("failed to spawn `clang`: {e}")),
    }
}

fn run_zig_cc(args: &[String]) -> Result<(), String> {
    let zig = find_zig().ok_or_else(|| NO_LLVM_DRIVER_ERR.to_string())?;
    // `zig cc` infers LLVM IR from the `.ll` extension and does not accept `-x ir`.
    let mut zargs: Vec<String> = vec!["cc".to_string()];
    let mut skip_next = false;
    for a in args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if a == "-x" {
            skip_next = true;
            continue;
        }
        if a.starts_with("-x") && a.len() > 2 {
            continue;
        }
        zargs.push(a.clone());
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
            if let Some(candidate) = find_executable_in(&dir, "zig") {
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

/// Exact failure reported when no LLVM-capable driver exists. Kept stable so
/// host tooling and the supervisor gate can classify the missing-toolchain
/// condition.
const NO_LLVM_DRIVER_ERR: &str =
    "neither `clang` nor a clang-compatible `zig cc` driver is available on this host";

/// Locate an executable named `name` on `PATH` (first regular-file hit). This
/// mirrors the `Command::new(name)` resolution used by [`run_cc`] without
/// spawning the candidate, so a failing `clang` shim is still selected and its
/// hard failure preserved.
fn find_on_path(name: &str) -> Option<PathBuf> {
    let path = env::var("PATH").ok()?;
    for dir in env::split_paths(&path) {
        if let Some(candidate) = find_executable_in(&dir, name) {
            return Some(candidate);
        }
    }
    None
}

fn find_executable_in(dir: &Path, name: &str) -> Option<PathBuf> {
    let candidate = dir.join(name);
    if candidate.is_file() {
        return Some(candidate);
    }
    #[cfg(windows)]
    {
        let mut exe = candidate.into_os_string();
        exe.push(".exe");
        let exe = PathBuf::from(exe);
        if exe.is_file() {
            return Some(exe);
        }
    }
    None
}

/// Locate a plain C99 compiler for the portable fallback. `cc` is the POSIX
/// canonical driver and is present on gcc-only sandbox images; `gcc` is the
/// common fallback when `cc` is absent.
fn find_c_compiler() -> Option<PathBuf> {
    find_on_path("cc").or_else(|| find_on_path("gcc"))
}

fn env_flag_enabled(name: &str) -> bool {
    env::var(name)
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"))
}

fn probe_compiler_version(bin: &Path, args: &[&str]) -> String {
    Command::new(bin)
        .args(args)
        .output()
        .ok()
        .and_then(|out| {
            let text = String::from_utf8_lossy(&out.stdout);
            text.lines()
                .map(str::trim)
                .find(|l| !l.is_empty())
                .map(|l| l.chars().take(120).collect())
        })
        .unwrap_or_else(|| bin.display().to_string())
}

/// Run a native C compiler (`cc`/`gcc`) with owned string arguments. Unlike
/// [`run_cc`] this never speaks LLVM IR: every input is C source or an object.
fn run_c(bin: &Path, out_dir: &Path, args: &[String]) -> Result<(), String> {
    let mut full_args = repro_cc_flags(out_dir);
    full_args.extend(args.iter().cloned());
    let out = Command::new(bin)
        .args(&full_args)
        .output()
        .map_err(|e| format!("failed to spawn `{}`: {e}", bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} {}` failed:\n{}{}",
            bin.display(),
            full_args.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

/// Exit code returned by `cairn_rt_exec` when the child process exceeds
/// `CAIRN_EXEC_TIMEOUT_MS` and is terminated with `SIGKILL`.
pub const EXEC_TIMEOUT_EXIT: i32 = -124;

/// Exit code returned by `cairn_rt_exec` when spawning / `execv` fails
/// (e.g. `ENOENT` or `EACCES`), distinct from a child genuinely exiting `127`.
pub const EXEC_SPAWN_ERROR_EXIT: i32 = -127;

/// Exit code returned by `cairn_rt_exec` for internal runtime failures
/// (e.g. `pipe`, `fcntl`, `fork`, or `waitpid` failure).
pub const EXEC_INTERNAL_ERROR_EXIT: i32 = -1;

/// Typed outcome decoded from the `i32` return value of `cairn_rt_exec`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecOutcome {
    Exited { code: i32 },
    Signaled { signal: i32 },
    TimedOut,
    SpawnError,
    InternalError,
}

/// Decode a raw `cairn_rt_exec` exit code into a typed [`ExecOutcome`].
pub fn classify_exec_exit(code: i32) -> ExecOutcome {
    match code {
        EXEC_TIMEOUT_EXIT => ExecOutcome::TimedOut,
        EXEC_SPAWN_ERROR_EXIT => ExecOutcome::SpawnError,
        0..=128 => ExecOutcome::Exited { code },
        129..=255 => ExecOutcome::Signaled { signal: code - 128 },
        _ => ExecOutcome::InternalError,
    }
}

/// Shell-free POSIX `fork`/`execv`/`waitpid` runtime helper for `extern "exec"`.
pub fn emit_exec_runtime_c() -> &'static str {
    r#"/* Generated by cairnc — shell-free POSIX process exec runtime helper. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t cairn_parse_exec_timeout_ms(void) {
  const char *raw = getenv("CAIRN_EXEC_TIMEOUT_MS");
  if (raw == NULL || raw[0] < '0' || raw[0] > '9') {
    return 10000ULL;
  }
  errno = 0;
  char *end = NULL;
  unsigned long long parsed = strtoull(raw, &end, 10);
  if (errno != 0 || end == raw || *end != '\0' || parsed == 0ULL) {
    return 10000ULL;
  }
  return (uint64_t)parsed;
}

static uint64_t cairn_elapsed_ms(struct timespec start, struct timespec now) {
  if (now.tv_sec < start.tv_sec) {
    return 0ULL;
  }
  int64_t sec = (int64_t)now.tv_sec - (int64_t)start.tv_sec;
  int64_t nsec = (int64_t)now.tv_nsec - (int64_t)start.tv_nsec;
  if (nsec < 0) {
    if (sec <= 0) {
      return 0ULL;
    }
    sec -= 1;
    nsec += 1000000000LL;
  }
  if ((uint64_t)sec >= UINT64_MAX / 1000ULL) {
    return UINT64_MAX;
  }
  return (uint64_t)sec * 1000ULL + (uint64_t)(nsec / 1000000LL);
}

static int cairn_set_cloexec(int fd) {
  int flags = fcntl(fd, F_GETFD);
  if (flags < 0) {
    return -1;
  }
  if (fcntl(fd, F_SETFD, flags | FD_CLOEXEC) < 0) {
    return -1;
  }
  return 0;
}

static void cairn_write_exec_errno(int fd, int err_val) {
  const unsigned char *buf = (const unsigned char *)&err_val;
  size_t offset = 0;
  while (offset < sizeof(err_val)) {
    ssize_t n = write(fd, buf + offset, sizeof(err_val) - offset);
    if (n > 0) {
      offset += (size_t)n;
    } else if (n < 0 && errno == EINTR) {
      continue;
    } else {
      break;
    }
  }
}

int32_t cairn_rt_exec(const char *path, char *const argv[]) {
  int err_pipe[2] = { -1, -1 };
  if (pipe(err_pipe) != 0) {
    return -1;
  }
  if (cairn_set_cloexec(err_pipe[0]) != 0 || cairn_set_cloexec(err_pipe[1]) != 0) {
    close(err_pipe[0]);
    close(err_pipe[1]);
    return -1;
  }
  fflush(NULL);
  pid_t pid = fork();
  if (pid < 0) {
    close(err_pipe[0]);
    close(err_pipe[1]);
    return -1;
  }
  if (pid == 0) {
    close(err_pipe[0]);
    int devnull;
    do {
      devnull = open("/dev/null", O_RDONLY);
    } while (devnull < 0 && errno == EINTR);
    if (devnull < 0) {
      int err_val = errno != 0 ? errno : EIO;
      cairn_write_exec_errno(err_pipe[1], err_val);
      close(err_pipe[1]);
      _exit(127);
    }
    if (devnull != STDIN_FILENO) {
      int dup_rc;
      do {
        dup_rc = dup2(devnull, STDIN_FILENO);
      } while (dup_rc < 0 && errno == EINTR);
      int dup_err = errno;
      close(devnull);
      if (dup_rc < 0) {
        cairn_write_exec_errno(err_pipe[1], dup_err != 0 ? dup_err : EIO);
        close(err_pipe[1]);
        _exit(127);
      }
    }
#ifdef CAIRN_VERIFY_EXEC
    /* Child output is diagnostic, never part of the verifier stdout protocol. */
    int rc;
    do { rc = dup2(STDERR_FILENO, STDOUT_FILENO); } while (rc < 0 && errno == EINTR);
    if (rc < 0) {
      cairn_write_exec_errno(err_pipe[1], errno);
      _exit(127);
    }
#endif
    execv(path, argv);
    int err_val = errno != 0 ? errno : ENOENT;
    cairn_write_exec_errno(err_pipe[1], err_val);
    close(err_pipe[1]);
    _exit(127);
  }
  close(err_pipe[1]);
  uint64_t timeout_ms = cairn_parse_exec_timeout_ms();
  struct timespec start;
  int have_clock = (clock_gettime(CLOCK_MONOTONIC, &start) == 0);
  uint64_t fallback_ns = 0ULL;
  int status = 0;
  int timed_out = 0;
  long sleep_ns = 500000L;
  for (;;) {
    pid_t w = waitpid(pid, &status, WNOHANG);
    if (w == pid) {
      break;
    }
    if (w < 0) {
      if (errno == EINTR) {
        continue;
      }
      close(err_pipe[0]);
      return -1;
    }
    long step_ns = sleep_ns;
    if (have_clock) {
      struct timespec now;
      if (clock_gettime(CLOCK_MONOTONIC, &now) == 0) {
        uint64_t elapsed_ms = cairn_elapsed_ms(start, now);
        if (elapsed_ms >= timeout_ms) {
          timed_out = 1;
          break;
        }
        uint64_t rem_ms = timeout_ms - elapsed_ms;
        if (rem_ms <= 10ULL) {
          long rem_ns = (long)(rem_ms * 1000000ULL);
          if (rem_ns < step_ns) {
            step_ns = rem_ns;
          }
        }
      } else if (fallback_ns / 1000000ULL >= timeout_ms) {
        timed_out = 1;
        break;
      }
    } else if (fallback_ns / 1000000ULL >= timeout_ms) {
      timed_out = 1;
      break;
    }
    struct timespec req;
    req.tv_sec = 0;
    req.tv_nsec = step_ns;
    (void)nanosleep(&req, NULL);
    fallback_ns += (uint64_t)step_ns;
    if (sleep_ns < 10000000L) {
      sleep_ns *= 2L;
      if (sleep_ns > 10000000L) {
        sleep_ns = 10000000L;
      }
    }
  }
  if (timed_out) {
    (void)kill(pid, SIGKILL);
    pid_t w;
    do {
      w = waitpid(pid, &status, 0);
    } while (w < 0 && errno == EINTR);
    close(err_pipe[0]);
    return -124;
  }
  int child_err = 0;
  size_t total_read = 0;
  unsigned char *buf = (unsigned char *)&child_err;
  while (total_read < sizeof(child_err)) {
    ssize_t n = read(err_pipe[0], buf + total_read, sizeof(child_err) - total_read);
    if (n > 0) {
      total_read += (size_t)n;
    } else if (n == 0) {
      break;
    } else if (errno != EINTR) {
      break;
    }
  }
  close(err_pipe[0]);
  if (total_read > 0) {
    return -127;
  }
  if (WIFEXITED(status)) {
    return (int32_t)WEXITSTATUS(status);
  }
  if (WIFSIGNALED(status)) {
    return (int32_t)(128 + WTERMSIG(status));
  }
  return -1;
}
"#
}

fn c_i32_literal(v: i32) -> String {
    if v == i32::MIN {
        "(-2147483647 - 1)".to_string()
    } else {
        v.to_string()
    }
}

fn c_i64_literal(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807LL - 1LL)".to_string()
    } else {
        format!("{v}LL")
    }
}

/// Verification domain for a single parameter or product field.
///
/// # Honest coverage claim
///
/// - `bool` and closed sum `type` values use [`Domain::Exhaustive`] (every inhabitant).
/// - `i32` values use [`Domain::Representatives`], which is **boundary-complete over
///   the integer literals that appear in the op** (plus `i32::MIN`, `i32::MAX`, `-1`,
///   `0`, `1` and checked `L - 1`, `L`, `L + 1` neighbours), **not** an exhaustive
///   proof over all `2^32` values of `i32`.
/// - Product types use [`Domain::Product`], recursively applying the same rules to
///   each declared field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Domain {
    Exhaustive { variants: usize },
    Representatives { values: Vec<i32> },
    Representatives64 { values: Vec<i64> },
    Product { fields: Vec<(String, Domain)> },
}

/// One op parameter paired with its verification [`Domain`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamDomain {
    pub param: String,
    pub domain: Domain,
}

/// Build the sorted, deduplicated representative domain for an `i32` leaf.
///
/// Always includes `i32::MIN`, `-1`, `0`, `1`, and `i32::MAX`, plus checked
/// `L - 1`, `L`, and `L + 1` (skipping overflow) for every literal `L` in
/// `literals`. No arbitrary cap is applied.
///
/// This domain is **boundary-complete over the literals that appear in the
/// op**, not an exhaustive proof over all `2^32` values of `i32`.
pub fn i32_domain_representatives(literals: &[i32]) -> Vec<i32> {
    let mut set = BTreeSet::from([i32::MIN, -1, 0, 1, i32::MAX]);
    for &lit in literals {
        if let Some(prev) = lit.checked_sub(1) {
            set.insert(prev);
        }
        set.insert(lit);
        if let Some(next) = lit.checked_add(1) {
            set.insert(next);
        }
    }
    set.into_iter().collect()
}

pub fn i64_domain_representatives(literals: &[i64]) -> Vec<i64> {
    let mut set = BTreeSet::from([i64::MIN, -1, 0, 1, i64::MAX]);
    for &lit in literals {
        if let Some(prev) = lit.checked_sub(1) {
            set.insert(prev);
        }
        set.insert(lit);
        if let Some(next) = lit.checked_add(1) {
            set.insert(next);
        }
    }
    set.into_iter().collect()
}

pub(crate) fn collect_op_int_literals(op: &OpDecl) -> (BTreeSet<i32>, BTreeSet<i64>) {
    fn scan_expr(expr: &Expr, i32s: &mut BTreeSet<i32>, i64s: &mut BTreeSet<i64>) {
        match expr {
            Expr::Bool(_) | Expr::Ident(_) => {}
            Expr::Int(n) => {
                i32s.insert(*n);
            }
            Expr::Int64(n) => {
                i64s.insert(*n);
            }
            Expr::Unary {
                op: UnOp::Neg,
                expr,
            } => match expr.as_ref() {
                Expr::Int(n) => {
                    i32s.insert(n.checked_neg().unwrap_or(*n));
                }
                Expr::Int64(n) => {
                    i64s.insert(n.checked_neg().unwrap_or(*n));
                }
                inner => scan_expr(inner, i32s, i64s),
            },
            Expr::Unary {
                op: UnOp::Not,
                expr,
            }
            | Expr::Cast { expr, .. }
            | Expr::Field { base: expr, .. } => scan_expr(expr, i32s, i64s),
            Expr::Binary { lhs, rhs, .. } => {
                scan_expr(lhs, i32s, i64s);
                scan_expr(rhs, i32s, i64s);
            }
            Expr::Call { args, .. } => {
                for arg in args {
                    scan_expr(arg, i32s, i64s);
                }
            }
            Expr::StructLit { fields, spread, .. } => {
                for (_, e) in fields {
                    scan_expr(e, i32s, i64s);
                }
                if let Some(base) = spread {
                    scan_expr(base, i32s, i64s);
                }
            }
        }
    }
    fn scan_stmts(stmts: &[Stmt], i32s: &mut BTreeSet<i32>, i64s: &mut BTreeSet<i64>) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { expr, .. } | Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                    scan_expr(expr, i32s, i64s);
                }
                Stmt::Repeat { body, .. } => scan_stmts(body, i32s, i64s),
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    scan_expr(cond, i32s, i64s);
                    scan_stmts(then_body, i32s, i64s);
                    scan_stmts(else_body, i32s, i64s);
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    scan_expr(scrutinee, i32s, i64s);
                    for arm in arms {
                        scan_stmts(&arm.body, i32s, i64s);
                    }
                }
            }
        }
    }
    fn scan_trace(tr: &TraceClause, i32s: &mut BTreeSet<i32>, i64s: &mut BTreeSet<i64>) {
        if let TraceClause::When { cond, clauses, .. } = tr {
            scan_expr(cond, i32s, i64s);
            for cl in clauses {
                scan_trace(cl, i32s, i64s);
            }
        }
    }
    let (mut i32s, mut i64s) = (BTreeSet::new(), BTreeSet::new());
    for rule in &op.rules {
        scan_expr(&rule.when, &mut i32s, &mut i64s);
        scan_expr(&rule.assert, &mut i32s, &mut i64s);
    }
    for tr in &op.traces {
        scan_trace(tr, &mut i32s, &mut i64s);
    }
    if let OpBody::Native(stmts) = &op.body {
        scan_stmts(stmts, &mut i32s, &mut i64s);
    }
    (i32s, i64s)
}

/// Compute the verification [`Domain`] for every parameter of `op`.
///
/// `bool` parameters have 2 exhaustive variants, closed sum `type` parameters
/// have their declared variant count, `i32` parameters use
/// [`i32_domain_representatives`] over all integer literals appearing in the
/// op's rules, traces, and native body, and product types recursively produce
/// [`Domain::Product`]. Recursive product types panic rather than recursing
/// forever.
///
/// The `i32` representative domain is **boundary-complete over the literals
/// that appear in the op**, not a proof over all `2^32` values.
/// Maximum concrete Cartesian cases per op before compacting the concrete
/// smoke grid and delegating full `2^32` rule soundness to the `QF_BV` SMT
/// prover (`src/smt.rs`). Small/medium ops (`<= 1_000_000`) keep their exact
/// full literal-derived representative grid unchanged.
pub const CONCRETE_EXHAUSTIVE_CAP: u64 = 1_000_000;
const COMPACT_SMOKE_CAP: u64 = 65_536;

pub(crate) fn domain_cardinality(domain: &Domain) -> Option<u64> {
    match domain {
        Domain::Exhaustive { variants } => Some(*variants as u64),
        Domain::Representatives { values } => Some(values.len() as u64),
        Domain::Representatives64 { values } => Some(values.len() as u64),
        Domain::Product { fields } => {
            let mut prod: u64 = 1;
            for (_, d) in fields {
                prod = prod.checked_mul(domain_cardinality(d)?)?;
            }
            Some(prod)
        }
    }
}

fn params_cardinality(domains: &[ParamDomain]) -> Option<u64> {
    let mut prod: u64 = 1;
    for pd in domains {
        prod = prod.checked_mul(domain_cardinality(&pd.domain)?)?;
    }
    Some(prod)
}

fn build_param_domains_with_reps(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    i32_reps: &[i32],
    i64_reps: &[i64],
) -> Vec<ParamDomain> {
    op.params
        .iter()
        .map(|p| ParamDomain {
            param: p.name.clone(),
            domain: domain_for_type(prog, unit, &p.ty, i32_reps, i64_reps, &mut BTreeSet::new()),
        })
        .collect()
}

/// Collect the qualified names of `op` plus every op transitively invoked from
/// its native body (calls inside `rule` / `trace` predicates are not traced by
/// the verifier's runtime trace window).
fn reachable_trace_ops(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> BTreeSet<String> {
    let mut reachable = BTreeSet::new();
    let mut stack = vec![format!("{}.{}", unit.name, op.name)];
    while let Some(q) = stack.pop() {
        if !reachable.insert(q.clone()) {
            continue;
        }
        let Some((owner_name, _)) = prog.op_index.get(&q) else {
            continue;
        };
        let Some(owner) = prog.units.iter().find(|u| &u.name == owner_name) else {
            continue;
        };
        let Some(target) = prog.find_op(&q) else {
            continue;
        };
        if let OpBody::Native(stmts) = &target.body {
            let mut callees = BTreeSet::new();
            crate::check::collect_resolved_stmt_callees(prog, owner, stmts, &mut callees);
            for callee in callees {
                if !reachable.contains(&callee) {
                    stack.push(callee);
                }
            }
        }
    }
    reachable
}

/// Conservative static proof of one runtime `trace` clause for a compacted op.
/// Only clauses that hold independent of any concrete parameter value are
/// accepted: `forbid io` over a call graph with zero IO-source trace events,
/// or forbidding/ordering an op that is unreachable from the op body.
fn trace_clause_statically_proven(
    prog: &ResolvedProgram,
    unit: &Unit,
    reachable: &BTreeSet<String>,
    clause: &TraceClause,
) -> bool {
    if reachable.iter().any(|q| {
        prog.find_op(q)
            .is_some_and(|o| !matches!(o.body, OpBody::Native(_)))
    }) {
        return false;
    }
    match clause {
        TraceClause::Forbid { target, .. } => {
            if target == "io" {
                reachable.iter().all(|q| {
                    prog.find_op(q)
                        .map(|target_op| !op_is_io_source(target_op))
                        .unwrap_or(false)
                })
            } else {
                let Some(q) = prog.resolve_callee(unit, target) else {
                    return false;
                };
                !reachable.contains(&q)
            }
        }
        TraceClause::Require { .. } => false,
        TraceClause::Order { second, .. } => {
            let Some(q) = prog.resolve_callee(unit, second) else {
                return false;
            };
            !reachable.contains(&q)
        }
        TraceClause::When { clauses, .. } => clauses
            .iter()
            .all(|cl| trace_clause_statically_proven(prog, unit, reachable, cl)),
    }
}

pub(crate) fn all_traces_statically_proven(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
) -> bool {
    let reachable = reachable_trace_ops(prog, unit, op);
    op.traces
        .iter()
        .all(|tr| trace_clause_statically_proven(prog, unit, &reachable, tr))
}

fn raw_op_param_domains(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> Vec<ParamDomain> {
    let (lits32, lits64) = collect_op_int_literals(op);
    let lits: Vec<i32> = lits32.into_iter().collect();
    let lits64: Vec<i64> = lits64.into_iter().collect();
    let i32_reps = i32_domain_representatives(&lits);
    let i64_reps = i64_domain_representatives(&lits64);
    build_param_domains_with_reps(prog, unit, op, &i32_reps, &i64_reps)
}

fn compute_op_param_domains(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
) -> (Vec<ParamDomain>, bool) {
    let raw = raw_op_param_domains(prog, unit, op);
    if params_cardinality(&raw).is_some_and(|n| n <= CONCRETE_EXHAUSTIVE_CAP) {
        return (raw, false);
    }
    const COMPACT_ANCHORS: &[(&[i32], &[i64])] = &[
        (
            &[i32::MIN, -1, 0, 1, i32::MAX],
            &[i64::MIN, -1, 0, 1, i64::MAX],
        ),
        (&[-1, 0, 1], &[-1, 0, 1]),
        (&[0, 1], &[0, 1]),
        (&[0], &[0]),
    ];
    for (a32, a64) in COMPACT_ANCHORS {
        let compact = build_param_domains_with_reps(prog, unit, op, a32, a64);
        if params_cardinality(&compact).is_some_and(|n| n <= COMPACT_SMOKE_CAP) {
            return (compact, true);
        }
    }
    (
        build_param_domains_with_reps(prog, unit, op, &[0], &[0]),
        true,
    )
}

/// True when `op`'s uncompacted concrete Cartesian domain exceeds
/// [`CONCRETE_EXHAUSTIVE_CAP`] (requiring SMT verification).
pub fn op_exceeds_concrete_cap(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> bool {
    params_cardinality(&raw_op_param_domains(prog, unit, op))
        .is_none_or(|n| n > CONCRETE_EXHAUSTIVE_CAP)
}

pub fn op_param_domains(prog: &ResolvedProgram, unit: &Unit, op: &OpDecl) -> Vec<ParamDomain> {
    compute_op_param_domains(prog, unit, op).0
}

fn domain_for_type(
    prog: &ResolvedProgram,
    unit: &Unit,
    ty: &TypeRef,
    i32_reps: &[i32],
    i64_reps: &[i64],
    visiting: &mut BTreeSet<(String, String)>,
) -> Domain {
    match ty {
        TypeRef::Bool => Domain::Exhaustive { variants: 2 },
        TypeRef::I32 => Domain::Representatives {
            values: i32_reps.to_vec(),
        },
        TypeRef::I64 => Domain::Representatives64 {
            values: i64_reps.to_vec(),
        },
        TypeRef::Named(tname) => {
            if let Some(owner) = prog.struct_owner(unit, tname) {
                let key = (owner.to_string(), tname.clone());
                assert!(
                    visiting.insert(key.clone()),
                    "recursive product type `{owner}.{tname}` cannot be enumerated"
                );
                let fields = prog.struct_fields(unit, tname).expect("checked struct");
                let owner_unit = prog.units.iter().find(|u| u.name == owner).unwrap_or(unit);
                let mapped = fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            domain_for_type(prog, owner_unit, &f.ty, i32_reps, i64_reps, visiting),
                        )
                    })
                    .collect();
                visiting.remove(&key);
                Domain::Product { fields: mapped }
            } else {
                let vs = prog.enum_variants(unit, tname).expect("checked enum");
                Domain::Exhaustive { variants: vs.len() }
            }
        }
    }
}

fn domain_rep_size(domain: &Domain) -> Option<usize> {
    match domain {
        Domain::Exhaustive { .. } => None,
        Domain::Representatives { values } => Some(values.len()),
        Domain::Representatives64 { values } => Some(values.len()),
        Domain::Product { fields } => fields.iter().find_map(|(_, d)| domain_rep_size(d)),
    }
}

fn representative_domain_size(domains: &[ParamDomain]) -> Option<usize> {
    domains.iter().find_map(|pd| domain_rep_size(&pd.domain))
}

fn c_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for &b in s.as_bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                let _ = write!(out, "\\{b:03o}");
            }
        }
    }
    out.push('"');
    out
}

// ===================== Portable C99 fallback codegen =====================

/// Instrumentation level for the C fallback. `Verify` mirrors the
/// `EmitMode::Verify` LLVM output (trace/step/extern-boundary runtime calls);
/// `Release` is a zero-runtime-dependency implementation for `libcairn.a`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CCodeMode {
    Verify,
    Release,
}

fn emit_c_common_prologue(out: &mut String, prog: &ResolvedProgram, c_names: &CSymbolTable) {
    emit_extern_wrapper_prototypes(out, prog, c_names);
    // Strictly portable C99 unsigned -> signed reinterpretation helpers: no
    // implementation-defined out-of-range conversion, no `-fwrapv` needed.
    out.push_str(
        "static inline int32_t cairn_u32_to_i32(uint32_t u) {\n  return u <= 0x7fffffffU ? (int32_t)u : (int32_t)(u - 0x80000000U) + INT32_MIN;\n}\nstatic inline int64_t cairn_u64_to_i64(uint64_t u) {\n  return u <= 0x7fffffffffffffffULL ? (int64_t)u : (int64_t)(u - 0x8000000000000000ULL) + INT64_MIN;\n}\n",
    );
    let (uses_div, uses_rem) = crate::check::program_uses_div_rem(prog);
    let uses_i64 = crate::check::program_uses_i64(prog);
    if uses_div {
        out.push_str(
            "static inline int32_t cairn_i32_div(int32_t a, int32_t b) {\n  if (b == 0) return 0;\n  if (a == INT32_MIN && b == -1) return INT32_MIN;\n  return a / b;\n}\n",
        );
        if uses_i64 {
            out.push_str(
                "static inline int64_t cairn_i64_div(int64_t a, int64_t b) {\n  if (b == 0) return 0;\n  if (a == INT64_MIN && b == -1) return INT64_MIN;\n  return a / b;\n}\n",
            );
        }
    }
    if uses_rem {
        out.push_str(
            "static inline int32_t cairn_i32_rem(int32_t a, int32_t b) {\n  if (b == 0) return 0;\n  if (a == INT32_MIN && b == -1) return 0;\n  return a % b;\n}\n",
        );
        if uses_i64 {
            out.push_str(
                "static inline int64_t cairn_i64_rem(int64_t a, int64_t b) {\n  if (b == 0) return 0;\n  if (a == INT64_MIN && b == -1) return 0;\n  return a % b;\n}\n",
            );
        }
    }
    let (muldiv_floor, muldiv_ceil) = crate::check::program_i64_mul_div_usage(prog);
    if muldiv_floor || muldiv_ceil {
        out.push_str("#ifdef __SIZEOF_INT128__\n");
        if muldiv_floor {
            out.push_str("static inline int64_t cairn_i64_mul_div_floor(int64_t a, int64_t b, int64_t c) {\n  if (c == 0) return 0;\n  __int128 num = (__int128)a * (__int128)b;\n  __int128 den = (__int128)c;\n  if (den < 0) { num = -num; den = -den; }\n  __int128 q = num / den;\n  __int128 r = num % den;\n  if (r != 0 && num < 0) q -= 1;\n  if (q > (__int128)INT64_MAX) return INT64_MAX;\n  if (q < (__int128)INT64_MIN) return INT64_MIN;\n  return (int64_t)q;\n}\n");
        }
        if muldiv_ceil {
            out.push_str("static inline int64_t cairn_i64_mul_div_ceil(int64_t a, int64_t b, int64_t c) {\n  if (c == 0) return 0;\n  __int128 num = (__int128)a * (__int128)b;\n  __int128 den = (__int128)c;\n  if (den < 0) { num = -num; den = -den; }\n  __int128 q = num / den;\n  __int128 r = num % den;\n  if (r != 0 && num > 0) q += 1;\n  if (q > (__int128)INT64_MAX) return INT64_MAX;\n  if (q < (__int128)INT64_MIN) return INT64_MIN;\n  return (int64_t)q;\n}\n");
        }
        out.push_str("#else\nstatic inline void cairn_mul_u64(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {\n  uint64_t a0 = a & 0xffffffffULL, a1 = a >> 32;\n  uint64_t b0 = b & 0xffffffffULL, b1 = b >> 32;\n  uint64_t p0 = a0 * b0, p1 = a0 * b1, p2 = a1 * b0, p3 = a1 * b1;\n  uint64_t mid = (p0 >> 32) + (p1 & 0xffffffffULL) + (p2 & 0xffffffffULL);\n  *lo = (p0 & 0xffffffffULL) | (mid << 32);\n  *hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);\n}\nstatic inline void cairn_div_u128_u64(uint64_t nhi, uint64_t nlo, uint64_t d, uint64_t *qhi, uint64_t *qlo, uint64_t *rem) {\n  uint64_t qh = 0, ql = 0, r = 0;\n  for (int i = 127; i >= 0; i--) {\n    uint64_t bit = (i >= 64) ? ((nhi >> (i - 64)) & 1ULL) : ((nlo >> i) & 1ULL);\n    uint64_t next = (r << 1) | bit;\n    uint64_t qb = 0;\n    if (next >= d) { next -= d; qb = 1; }\n    r = next;\n    qh = (qh << 1) | (ql >> 63);\n    ql = (ql << 1) | qb;\n  }\n  *qhi = qh; *qlo = ql; *rem = r;\n}\nstatic inline int64_t cairn_i64_mul_div_common(int64_t a, int64_t b, int64_t c, int ceil_flag) {\n  if (c == 0) return 0;\n  uint64_t ma = a < 0 ? 0ULL - (uint64_t)a : (uint64_t)a;\n  uint64_t mb = b < 0 ? 0ULL - (uint64_t)b : (uint64_t)b;\n  uint64_t mc = c < 0 ? 0ULL - (uint64_t)c : (uint64_t)c;\n  uint64_t hi = 0, lo = 0, qhi = 0, qlo = 0, rem = 0;\n  cairn_mul_u64(ma, mb, &hi, &lo);\n  cairn_div_u128_u64(hi, lo, mc, &qhi, &qlo, &rem);\n  int neg = ((a < 0) != (b < 0)) != (c < 0);\n  int inc = (!neg && ceil_flag && rem != 0) || (neg && !ceil_flag && rem != 0);\n  if (inc) { qlo += 1; if (qlo == 0) qhi += 1; }\n  if (!neg) {\n    if (qhi != 0 || qlo > 0x7fffffffffffffffULL) return INT64_MAX;\n    return (int64_t)qlo;\n  }\n  if (qhi != 0 || qlo > 0x8000000000000000ULL) return INT64_MIN;\n  return cairn_u64_to_i64(0ULL - qlo);\n}\n");
        if muldiv_floor {
            out.push_str("static inline int64_t cairn_i64_mul_div_floor(int64_t a, int64_t b, int64_t c) { return cairn_i64_mul_div_common(a, b, c, 0); }\n");
        }
        if muldiv_ceil {
            out.push_str("static inline int64_t cairn_i64_mul_div_ceil(int64_t a, int64_t b, int64_t c) { return cairn_i64_mul_div_common(a, b, c, 1); }\n");
        }
        out.push_str("#endif\n");
    }
    if uses_div || uses_rem || muldiv_floor || muldiv_ceil {
        out.push('\n');
    }
    emit_struct_eq_helpers(out, prog, c_names);
}

/// Emit deterministic, natural-ABI C99 implementations of every native op and
/// every `extern "c"` boundary wrapper. Because the generated functions use the
/// exact `typedef struct` signatures from `cairn.h`, any C compiler's own SysV
/// lowering is ABI-consistent with the exhaustive C driver and with C
/// consumers — no hand-legalized integer chunking is required.
pub fn emit_native_c(prog: &ResolvedProgram, mode: CCodeMode) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "/* Generated by cairnc C99 fallback codegen (mode: {mode:?}); do not edit. */"
    );
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <stdlib.h>");
    let _ = writeln!(out, "#include \"cairn.h\"\n");

    let c_names = prog.c_symbol_table();
    emit_c_common_prologue(&mut out, prog, &c_names);

    if mode == CCodeMode::Verify {
        let _ = writeln!(
            out,
            "/* Runtime accounting implemented by verify_driver.c. */"
        );
        let _ = writeln!(out, "void cairn_rt_step(uint64_t n);");
        let _ = writeln!(out, "void cairn_rt_trace(int32_t id);");
        let _ = writeln!(
            out,
            "void cairn_rt_extern_budget(uint64_t mem, uint64_t steps);"
        );
        let _ = writeln!(
            out,
            "void cairn_rt_extern_fail(int32_t sym_id, int32_t rule_idx);"
        );
        let _ = writeln!(out, "void cairn_rt_suspend_rule_effects(void);");
        let _ = writeln!(out, "void cairn_rt_resume_rule_effects(void);\n");
    }
    if has_extern_exec(prog) {
        let _ = writeln!(
            out,
            "int32_t cairn_rt_exec(const char *path, char *const argv[]);\n"
        );
    }

    for u in &prog.units {
        for op in &u.ops {
            match &op.body {
                OpBody::ExternC { symbol } => {
                    emit_extern_wrapper_c(&mut out, prog, &c_names, u, op, symbol, mode);
                }
                OpBody::ExternExec { command } => {
                    emit_extern_exec_c(&mut out, prog, &c_names, u, op, command, mode);
                }
                OpBody::Native(stmts) => {
                    emit_native_op_c(&mut out, prog, &c_names, u, op, stmts, mode);
                }
            }
        }
    }
    out
}

fn emit_extern_wrapper_prototypes(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
) {
    let mut emitted_wrappers: BTreeSet<String> = BTreeSet::new();
    for u in &prog.units {
        for op in &u.ops {
            if matches!(op.body, OpBody::ExternC { .. }) {
                let wrap = c_names.extern_wrapper(&u.name, &op.name);
                if emitted_wrappers.insert(wrap.clone()) {
                    let ret_c = c_type_name_with(prog, c_names, u, &op.ret);
                    let sig = c_signature(&c_param_decls(prog, c_names, u, op));
                    let _ = writeln!(out, "{ret_c} {wrap}({sig});");
                }
            }
        }
    }
    if !emitted_wrappers.is_empty() {
        out.push('\n');
    }
}

fn c_param_decls(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
) -> Vec<String> {
    op.params
        .iter()
        .map(|p| {
            format!(
                "{} {}",
                c_type_name_with(prog, c_names, unit, &p.ty),
                c_ident(&p.name)
            )
        })
        .collect()
}

fn c_signature(params: &[String]) -> String {
    if params.is_empty() {
        "void".to_string()
    } else {
        params.join(", ")
    }
}

fn emit_struct_eq_helpers(out: &mut String, prog: &ResolvedProgram, c_names: &CSymbolTable) {
    let mut emitted_any = false;
    for u in &prog.units {
        for td in &u.types {
            let Some(fields) = td.fields() else {
                continue;
            };
            let cty = c_names.type_name(&u.name, &td.name);
            let helper = c_names.struct_eq_helper(&u.name, &td.name);
            let expr = if fields.is_empty() {
                "true".to_string()
            } else {
                fields
                    .iter()
                    .map(|f| {
                        let fname = c_ident(&f.name);
                        format!("(_a.{fname} == _b.{fname})")
                    })
                    .collect::<Vec<_>>()
                    .join(" && ")
            };
            let _ = writeln!(out, "static inline bool {helper}({cty} _a, {cty} _b) {{");
            let _ = writeln!(out, "  return {expr};");
            let _ = writeln!(out, "}}");
            emitted_any = true;
        }
    }
    if emitted_any {
        out.push('\n');
    }
}

// Source identifiers are already valid identifier tails. Prefix the raw name
// (not its keyword-escaped spelling) to keep this mapping injective.
fn driver_arg(name: &str) -> String {
    format!("drv_arg_{name}")
}

type CValueEnv = BTreeMap<String, (String, ResolvedType)>;

fn op_value_env_with_out(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    param: fn(&str) -> String,
    out_ident: &str,
) -> CValueEnv {
    let mut env: CValueEnv = op
        .params
        .iter()
        .map(|p| {
            let rty = prog.resolve_type(unit, &p.ty).expect("checked param type");
            (p.name.clone(), (param(&p.name), rty))
        })
        .collect();
    let ret_rty = prog.resolve_type(unit, &op.ret).expect("checked ret type");
    env.insert("out".to_string(), (out_ident.to_string(), ret_rty));
    env
}

fn op_value_env(
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    param: fn(&str) -> String,
) -> CValueEnv {
    op_value_env_with_out(prog, unit, op, param, "out")
}

fn field_resolved_type(
    prog: &ResolvedProgram,
    base_ty: &ResolvedType,
    field: &str,
) -> ResolvedType {
    let ResolvedType::Struct { unit: owner, name } = base_ty else {
        panic!("checked field projection requires struct, got `{base_ty:?}`");
    };
    let field_decls = prog
        .structs
        .get(&(owner.clone(), name.clone()))
        .expect("checked struct fields");
    let decl = field_decls
        .iter()
        .find(|f| f.name == field)
        .expect("checked struct field");
    let owner_unit = prog
        .units
        .iter()
        .find(|u| &u.name == owner)
        .expect("checked struct owner unit");
    prog.resolve_type(owner_unit, &decl.ty)
        .expect("checked field type")
}

fn c_type_for_resolved(c_names: &CSymbolTable, ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Bool => "bool".to_string(),
        ResolvedType::I32 | ResolvedType::Enum { .. } => "int32_t".to_string(),
        ResolvedType::I64 => "int64_t".to_string(),
        ResolvedType::Struct { unit, name } => c_names.type_name(unit, name),
    }
}

fn emit_native_op_c(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    stmts: &[Stmt],
    mode: CCodeMode,
) {
    let q = format!("{}.{}", unit.name, op.name);
    let sym = &prog.c_symbols[&q];
    let ret_c = c_type_name_with(prog, c_names, unit, &op.ret);
    let sig = c_signature(&c_param_decls(prog, c_names, unit, op));

    let _ = writeln!(out, "{ret_c} {sym}({sig}) {{");
    if mode == CCodeMode::Verify {
        let _ = writeln!(out, "  cairn_rt_trace({});", prog.trace_ids[&q]);
    }

    let mut cg = CGen::new(prog, c_names, unit);
    let mut env: BTreeMap<String, (String, ResolvedType)> = op
        .params
        .iter()
        .map(|p| {
            let rty = prog.resolve_type(unit, &p.ty).expect("checked param type");
            (p.name.clone(), (c_ident(&p.name), rty))
        })
        .collect();
    cg.emit_stmts(out, stmts, &mut env, 1, mode);

    let _ = writeln!(out, "}}\n");
}

fn emit_extern_rule_checks(
    out: &mut String,
    ctx: (&ResolvedProgram, &CSymbolTable),
    unit: &Unit,
    op: &OpDecl,
    op_env: &CValueEnv,
    trace_id: i32,
    mode: CCodeMode,
) {
    let (prog, c_names) = ctx;
    for (ridx, rule) in op.rules.iter().enumerate() {
        let when = expr_to_c(prog, c_names, unit, op_env, &rule.when);
        let assert = expr_to_c(prog, c_names, unit, op_env, &rule.assert);
        if mode == CCodeMode::Verify {
            let _ = writeln!(out, "  cairn_rt_suspend_rule_effects();");
            let _ = writeln!(
                out,
                "  bool _cairn_rule_bad_{ridx} = (({when}) && !({assert}));"
            );
            let _ = writeln!(out, "  cairn_rt_resume_rule_effects();");
            let _ = writeln!(
                out,
                "  if (_cairn_rule_bad_{ridx}) cairn_rt_extern_fail({trace_id}, {ridx});"
            );
        } else {
            let _ = writeln!(out, "  if (({when}) && !({assert})) abort();");
        }
    }
}

fn emit_extern_wrapper_c(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    symbol: &str,
    mode: CCodeMode,
) {
    let q = format!("{}.{}", unit.name, op.name);
    let trace_id = prog.trace_ids[&q];
    let wrap = c_names.extern_wrapper(&unit.name, &op.name);
    let ret_c = c_type_name_with(prog, c_names, unit, &op.ret);
    // Protected `cairn_` parameter/local names cannot shadow `abort()`, the
    // extern symbol itself, or the `out` rule binding.
    let sig = if op.params.is_empty() {
        "void".to_string()
    } else {
        op.params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                format!(
                    "{} cairn_p{i}",
                    c_type_name_with(prog, c_names, unit, &p.ty)
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    };

    let _ = writeln!(out, "{ret_c} {wrap}({sig}) {{");
    if mode == CCodeMode::Verify {
        let _ = writeln!(out, "  cairn_rt_trace({trace_id});");
        let _ = writeln!(
            out,
            "  cairn_rt_extern_budget({}ULL, {}ULL);",
            op.budget.mem_bytes, op.budget.steps
        );
    }

    let call_args = (0..op.params.len())
        .map(|i| format!("cairn_p{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let out_ident = "cairn_out";
    let _ = writeln!(out, "  {ret_c} {out_ident} = {symbol}({call_args});");

    let mut op_env: CValueEnv = op
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let rty = prog.resolve_type(unit, &p.ty).expect("checked param type");
            (p.name.clone(), (format!("cairn_p{i}"), rty))
        })
        .collect();
    let ret_rty = prog.resolve_type(unit, &op.ret).expect("checked ret type");
    op_env.insert("out".to_string(), (out_ident.to_string(), ret_rty));
    emit_extern_rule_checks(out, (prog, c_names), unit, op, &op_env, trace_id, mode);

    let _ = writeln!(out, "  return {out_ident};");
    let _ = writeln!(out, "}}\n");
}

fn emit_extern_exec_c(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    command: &str,
    mode: CCodeMode,
) {
    let q = format!("{}.{}", unit.name, op.name);
    let sym = &prog.c_symbols[&q];
    let trace_id = prog.trace_ids[&q];
    let parts = split_exec_command(command);
    let prog_lit = c_string_literal(parts[0]);
    let mut argv_lits: Vec<String> = parts
        .iter()
        .map(|p| format!("(char *){}", c_string_literal(p)))
        .collect();
    argv_lits.push("NULL".to_string());

    let _ = writeln!(out, "int32_t {sym}(void) {{");
    if mode == CCodeMode::Verify {
        let _ = writeln!(out, "  cairn_rt_trace({trace_id});");
        let _ = writeln!(
            out,
            "  cairn_rt_extern_budget({}ULL, {}ULL);",
            op.budget.mem_bytes, op.budget.steps
        );
    }
    let _ = writeln!(
        out,
        "  char *_cairn_argv[] = {{ {} }};",
        argv_lits.join(", ")
    );
    let _ = writeln!(
        out,
        "  int32_t out = cairn_rt_exec({prog_lit}, _cairn_argv);"
    );
    let op_env = op_value_env(prog, unit, op, c_ident);
    emit_extern_rule_checks(out, (prog, c_names), unit, op, &op_env, trace_id, mode);
    let _ = writeln!(out, "  return out;");
    let _ = writeln!(out, "}}\n");
}

/// Recursive Cairn-AST -> C statement/expression lowering for the fallback.
/// Local `let` bindings receive unique C identifiers so repeated names and
/// nested shadowing never collide; the environment maps Cairn names to the
/// currently visible C identifier paired with its canonical [`ResolvedType`].
struct CGen<'a> {
    prog: &'a ResolvedProgram,
    c_names: &'a CSymbolTable,
    unit: &'a Unit,
    next_tmp: usize,
}

impl<'a> CGen<'a> {
    fn new(prog: &'a ResolvedProgram, c_names: &'a CSymbolTable, unit: &'a Unit) -> Self {
        Self {
            prog,
            c_names,
            unit,
            next_tmp: 0,
        }
    }

    fn fresh_local(&mut self) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        format!("_cairn_l{id}")
    }

    fn emit_stmts(
        &mut self,
        out: &mut String,
        stmts: &[Stmt],
        env: &mut BTreeMap<String, (String, ResolvedType)>,
        indent: usize,
        mode: CCodeMode,
    ) {
        let pad = "  ".repeat(indent);
        for stmt in stmts {
            if mode == CCodeMode::Verify {
                let _ = writeln!(out, "{pad}cairn_rt_step(1);");
            }
            match stmt {
                Stmt::Let { name, ty, expr, .. } => {
                    let (value, _) = self.lower_expr(out, &pad, expr, env);
                    let rty = self
                        .prog
                        .resolve_type(self.unit, ty)
                        .expect("checked let type");
                    let cty = c_type_name_with(self.prog, self.c_names, self.unit, ty);
                    let cname = self.fresh_local();
                    let _ = writeln!(out, "{pad}{cty} {cname} = {value};");
                    env.insert(name.clone(), (cname, rty));
                }
                Stmt::Assign { name, expr, .. } => {
                    // Reassign the existing C binding (parameter or `let` slot).
                    let (value, _) = self.lower_expr(out, &pad, expr, env);
                    let cname = env
                        .get(name)
                        .map(|(c, _)| c.clone())
                        .expect("checked assignment target is a known local");
                    let _ = writeln!(out, "{pad}{cname} = {value};");
                }
                Stmt::Repeat { count, body, .. } => {
                    // Natural counted `for` loop; the static u32 bound makes
                    // termination manifest. A cloned env keeps body-local
                    // `let` C identifiers scoped to the loop body.
                    let loop_var = self.fresh_local();
                    let _ = writeln!(
                        out,
                        "{pad}for (int64_t {loop_var} = 0; {loop_var} < {count}; {loop_var}++) {{"
                    );
                    let mut body_env = env.clone();
                    self.emit_stmts(out, body, &mut body_env, indent + 1, mode);
                    let _ = writeln!(out, "{pad}}}");
                }
                Stmt::Return { expr, .. } => {
                    let (value, _) = self.lower_expr(out, &pad, expr, env);
                    let _ = writeln!(out, "{pad}return {value};");
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let (cond_c, _) = self.lower_expr(out, &pad, cond, env);
                    let _ = writeln!(out, "{pad}if ({cond_c}) {{");
                    let mut then_env = env.clone();
                    self.emit_stmts(out, then_body, &mut then_env, indent + 1, mode);
                    if else_body.is_empty() {
                        let _ = writeln!(out, "{pad}}}");
                    } else {
                        let _ = writeln!(out, "{pad}}} else {{");
                        let mut else_env = env.clone();
                        self.emit_stmts(out, else_body, &mut else_env, indent + 1, mode);
                        let _ = writeln!(out, "{pad}}}");
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let (scrut_c, st) = self.lower_expr(out, &pad, scrutinee, env);
                    let (enum_unit, enum_name) = match st {
                        ResolvedType::Enum { unit, name } => (unit, name),
                        _ => panic!("checked match scrutinee is enum"),
                    };
                    let _ = writeln!(out, "{pad}switch ({scrut_c}) {{");
                    for (idx, arm) in arms.iter().enumerate() {
                        let is_last = idx + 1 == arms.len();
                        if is_last
                            || arm
                                .patterns
                                .iter()
                                .any(|p| matches!(p, MatchPat::Wildcard { .. }))
                        {
                            // Exhaustive matches without `_` lower their final arm
                            // as `default:` (matching LLVM `default_idx` and the
                            // Go/TS/Python emitters), so out-of-range discriminants
                            // cannot fall off a non-void switch into UB.
                            let _ = writeln!(out, "{pad}default: {{");
                        } else {
                            for pat in &arm.patterns {
                                match self
                                    .prog
                                    .resolve_match_pattern(self.unit, &enum_unit, &enum_name, pat)
                                {
                                    Ok(Some((disc, _))) => {
                                        let _ = writeln!(out, "{pad}case {disc}:");
                                    }
                                    Ok(None) => {}
                                    Err(err) => {
                                        panic!("checked match pattern resolution failed: {err}")
                                    }
                                }
                            }
                            let _ = writeln!(out, "{pad}{{");
                        }
                        let mut arm_env = env.clone();
                        self.emit_stmts(out, &arm.body, &mut arm_env, indent + 1, mode);
                        let _ = writeln!(out, "{pad}  break;");
                        let _ = writeln!(out, "{pad}}}");
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
            }
        }
    }

    fn lower_expr(
        &mut self,
        out: &mut String,
        pad: &str,
        expr: &Expr,
        env: &BTreeMap<String, (String, ResolvedType)>,
    ) -> (String, ResolvedType) {
        match expr {
            Expr::Bool(b) => (
                if *b { "true" } else { "false" }.to_string(),
                ResolvedType::Bool,
            ),
            Expr::Int(n) => (
                format!("((int32_t){})", c_i32_literal(*n)),
                ResolvedType::I32,
            ),
            Expr::Int64(n) => (
                format!("((int64_t){})", c_i64_literal(*n)),
                ResolvedType::I64,
            ),
            Expr::Ident(name) => {
                if let Some((cname, rty)) = env.get(name) {
                    return (cname.clone(), rty.clone());
                }
                if let Some((rty, disc)) = self.prog.resolve_variant_resolved(self.unit, name) {
                    return (format!("((int32_t){disc})"), rty);
                }
                (name.clone(), ResolvedType::I32)
            }
            Expr::Unary { op, expr } => {
                let (inner, ty) = self.lower_expr(out, pad, expr, env);
                match op {
                    UnOp::Not => (format!("(!({inner}))"), ResolvedType::Bool),
                    UnOp::Neg if ty == ResolvedType::I64 => {
                        (format!("cairn_u64_to_i64(0ULL - (uint64_t)({inner}))"), ty)
                    }
                    UnOp::Neg => (format!("cairn_u32_to_i32(0U - (uint32_t)({inner}))"), ty),
                }
            }
            Expr::Cast { target, expr } => {
                let (inner, _) = self.lower_expr(out, pad, expr, env);
                match target {
                    CastTarget::I64 => (format!("((int64_t)({inner}))"), ResolvedType::I64),
                    CastTarget::I32 => (
                        format!("cairn_u32_to_i32((uint32_t)(uint64_t)({inner}))"),
                        ResolvedType::I32,
                    ),
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    // Short-circuit `&&` / `||` with real control flow so RHS
                    // side effects only execute when LHS does not decide.
                    let (lc, _) = self.lower_expr(out, pad, lhs, env);
                    let ltmp = self.fresh_local();
                    let _ = writeln!(out, "{pad}bool {ltmp} = {lc};");
                    let rtmp = self.fresh_local();
                    let _ = writeln!(out, "{pad}bool {rtmp};");
                    let inner_pad = format!("{pad}  ");
                    if matches!(op, BinOp::And) {
                        let _ = writeln!(out, "{pad}if ({ltmp}) {{");
                        let (rc, _) = self.lower_expr(out, &inner_pad, rhs, env);
                        let _ = writeln!(out, "{inner_pad}{rtmp} = {rc};");
                        let _ = writeln!(out, "{pad}}} else {{");
                        let _ = writeln!(out, "{inner_pad}{rtmp} = false;");
                        let _ = writeln!(out, "{pad}}}");
                    } else {
                        let _ = writeln!(out, "{pad}if ({ltmp}) {{");
                        let _ = writeln!(out, "{inner_pad}{rtmp} = true;");
                        let _ = writeln!(out, "{pad}}} else {{");
                        let (rc, _) = self.lower_expr(out, &inner_pad, rhs, env);
                        let _ = writeln!(out, "{inner_pad}{rtmp} = {rc};");
                        let _ = writeln!(out, "{pad}}}");
                    }
                    return (rtmp, ResolvedType::Bool);
                }
                let (l, lty) = self.lower_expr(out, pad, lhs, env);
                let (r, _) = self.lower_expr(out, pad, rhs, env);
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && let ResolvedType::Struct { unit: owner, name } = &lty
                {
                    let helper = self.c_names.struct_eq_helper(owner, name);
                    let call = format!("{helper}({l}, {r})");
                    return (
                        if matches!(op, BinOp::Ne) {
                            format!("(!({call}))")
                        } else {
                            call
                        },
                        ResolvedType::Bool,
                    );
                }
                if matches!(op, BinOp::Add) && lty == ResolvedType::I64 {
                    return (
                        format!("cairn_u64_to_i64((uint64_t)({l}) + (uint64_t)({r}))"),
                        ResolvedType::I64,
                    );
                }
                if matches!(op, BinOp::Add) && lty == ResolvedType::I32 {
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) + (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                if matches!(op, BinOp::Sub) && lty == ResolvedType::I64 {
                    return (
                        format!("cairn_u64_to_i64((uint64_t)({l}) - (uint64_t)({r}))"),
                        ResolvedType::I64,
                    );
                }
                if matches!(op, BinOp::Sub) && lty == ResolvedType::I32 {
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) - (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                if matches!(op, BinOp::Mul) {
                    if lty == ResolvedType::I64 {
                        return (
                            format!("cairn_u64_to_i64((uint64_t)({l}) * (uint64_t)({r}))"),
                            ResolvedType::I64,
                        );
                    }
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) * (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                if matches!(op, BinOp::Div) {
                    if lty == ResolvedType::I64 {
                        return (format!("cairn_i64_div(({l}), ({r}))"), ResolvedType::I64);
                    }
                    return (format!("cairn_i32_div(({l}), ({r}))"), ResolvedType::I32);
                }
                if matches!(op, BinOp::Rem) {
                    if lty == ResolvedType::I64 {
                        return (format!("cairn_i64_rem(({l}), ({r}))"), ResolvedType::I64);
                    }
                    return (format!("cairn_i32_rem(({l}), ({r}))"), ResolvedType::I32);
                }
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
                    BinOp::Mul | BinOp::Div | BinOp::Rem => unreachable!(),
                };
                let out_ty = if matches!(op, BinOp::Add | BinOp::Sub) {
                    ResolvedType::I32
                } else {
                    ResolvedType::Bool
                };
                (format!("(({l}) {sym} ({r}))"), out_ty)
            }
            Expr::Call { callee, args } => {
                if self.prog.resolve_callee(self.unit, callee).is_none()
                    && crate::check::is_i64_mul_div_builtin(callee)
                {
                    let helper = if callee == "i64_mul_div_floor" {
                        "cairn_i64_mul_div_floor"
                    } else {
                        "cairn_i64_mul_div_ceil"
                    };
                    let mut arg_exprs = Vec::with_capacity(args.len());
                    for a in args {
                        let (av, aty) = self.lower_expr(out, pad, a, env);
                        let tmp = self.fresh_local();
                        let cty = c_type_for_resolved(self.c_names, &aty);
                        let _ = writeln!(out, "{pad}{cty} {tmp} = {av};");
                        arg_exprs.push(tmp);
                    }
                    let rtmp = self.fresh_local();
                    let _ = writeln!(
                        out,
                        "{pad}int64_t {rtmp} = {helper}({});",
                        arg_exprs.join(", ")
                    );
                    return (rtmp, ResolvedType::I64);
                }
                let q = self
                    .prog
                    .resolve_callee(self.unit, callee)
                    .expect("checked callee");
                let target = self.prog.find_op(&q).expect("checked target");
                let (owner_name, _) = &self.prog.op_index[&q];
                let owner_unit = self
                    .prog
                    .units
                    .iter()
                    .find(|u| &u.name == owner_name)
                    .expect("checked callee owner unit");
                let ret_rty = self
                    .prog
                    .resolve_type(owner_unit, &target.ret)
                    .expect("checked callee return type");
                let sym = match &target.body {
                    OpBody::Native(_) | OpBody::ExternExec { .. } => {
                        self.prog.c_symbols[&q].clone()
                    }
                    OpBody::ExternC { .. } => self.c_names.extern_wrapper(owner_name, &target.name),
                };
                let mut arg_exprs = Vec::with_capacity(args.len());
                let multi_arg = args.len() > 1;
                for a in args {
                    let (av, aty) = self.lower_expr(out, pad, a, env);
                    if multi_arg {
                        let tmp = self.fresh_local();
                        let cty = c_type_for_resolved(self.c_names, &aty);
                        let _ = writeln!(out, "{pad}{cty} {tmp} = {av};");
                        arg_exprs.push(tmp);
                    } else {
                        arg_exprs.push(av);
                    }
                }
                let rtmp = self.fresh_local();
                let rcty = c_type_for_resolved(self.c_names, &ret_rty);
                let _ = writeln!(out, "{pad}{rcty} {rtmp} = {sym}({});", arg_exprs.join(", "));
                (rtmp, ret_rty)
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(tname) = base.as_ref()
                    && !env.contains_key(tname)
                    && let Some((rty, disc)) = self
                        .prog
                        .resolve_variant_resolved(self.unit, &format!("{tname}.{field}"))
                {
                    return (format!("((int32_t){disc})"), rty);
                }
                let (base_c, base_ty) = self.lower_expr(out, pad, base, env);
                let fty = field_resolved_type(self.prog, &base_ty, field);
                (format!("({base_c}).{}", c_ident(field)), fty)
            }
            Expr::StructLit { name, fields, .. } => {
                let owner = self
                    .prog
                    .struct_owner(self.unit, name)
                    .expect("checked struct literal");
                let cty = self.c_names.type_name(owner, name);
                let decls = self
                    .prog
                    .struct_fields(self.unit, name)
                    .expect("checked struct literal");
                let decl_names: Vec<String> = decls.iter().map(|fd| fd.name.clone()).collect();
                let mut inits = Vec::with_capacity(decl_names.len());
                // Evaluate field initializers in canonical declaration order.
                for fname in decl_names {
                    let value_expr = fields
                        .iter()
                        .find(|(n, _)| n == &fname)
                        .map(|(_, e)| e)
                        .expect("checked struct field");
                    let (v, _) = self.lower_expr(out, pad, value_expr, env);
                    inits.push(format!(".{} = {v}", c_ident(&fname)));
                }
                (
                    format!("(({cty}){{ {} }})", inits.join(", ")),
                    ResolvedType::Struct {
                        unit: owner.to_string(),
                        name: name.clone(),
                    },
                )
            }
        }
    }
}

fn generate_verifier_driver(
    prog: &ResolvedProgram,
    stubbed_symbols: &[String],
    op_domains: &BTreeMap<(&str, &str), Vec<ParamDomain>>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <stdio.h>");
    let _ = writeln!(out, "#include <stdlib.h>");
    let _ = writeln!(out, "#include \"cairn.h\"\n");

    let c_names = prog.c_symbol_table();
    emit_c_common_prologue(&mut out, prog, &c_names);

    // Trace name and IO-effect tables for human-readable counterexamples.
    let max_tid = prog.trace_ids.values().copied().max().unwrap_or(0) as usize;
    let _ = writeln!(out, "static const char *TRACE_NAMES[{}] = {{", max_tid + 1);
    let _ = writeln!(out, "  [0] = \"<none>\",");
    for (q, id) in &prog.trace_ids {
        let _ = writeln!(out, "  [{id}] = \"{}\",", esc(q));
    }
    let _ = writeln!(out, "}};\n");

    let _ = writeln!(out, "static const bool TRACE_IS_IO[{}] = {{", max_tid + 1);
    let _ = writeln!(out, "  [0] = false,");
    for (q, id) in &prog.trace_ids {
        let is_io = prog.find_op(q).is_some_and(op_is_io_source);
        let _ = writeln!(out, "  [{id}] = {is_io},");
    }
    let _ = writeln!(out, "}};\n");

    // Runtime accounting & trace recorder.
    out.push_str(
        &r#"static uint64_t g_steps = 0;
static uint64_t g_mem = 0;
static int32_t g_trace[__TRACE_CAP__];
static int g_trace_len = 0;
static int g_trace_overflow = 0;
static int g_extern_failed = 0;
static int32_t g_extern_fail_sym = 0;
static int32_t g_extern_fail_rule = 0;
static uint64_t g_rule_saved_steps = 0;
static int g_rule_saved_trace_len = 0;
static int g_rule_saved_trace_overflow = 0;

static void cairn_rt_reset(void) {
  g_steps = 0;
  g_mem = 0;
  g_trace_len = 0;
  g_trace_overflow = 0;
  g_extern_failed = 0;
  g_extern_fail_sym = 0;
  g_extern_fail_rule = 0;
}

void cairn_rt_step(uint64_t n) { g_steps += n; }
void cairn_rt_trace(int32_t id) {
  if (g_trace_len < __TRACE_CAP__) {
    g_trace[g_trace_len++] = id;
  } else {
    g_trace_overflow = 1;
  }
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
void cairn_rt_suspend_rule_effects(void) {
  g_rule_saved_steps = g_steps;
  g_rule_saved_trace_len = g_trace_len;
  g_rule_saved_trace_overflow = g_trace_overflow;
}
void cairn_rt_resume_rule_effects(void) {
  g_steps = g_rule_saved_steps;
  g_trace_len = g_rule_saved_trace_len;
  g_trace_overflow = g_rule_saved_trace_overflow;
}

static int trace_first_idx(int32_t id) {
  for (int i = 0; i < g_trace_len; i++) if (g_trace[i] == id) return i;
  return -1;
}
static int trace_first_io_idx(void) {
  for (int i = 0; i < g_trace_len; i++) if (TRACE_IS_IO[g_trace[i]]) return i;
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
  if (g_trace_overflow) fprintf(stderr, " -> <overflow>");
  fprintf(stderr, "]\n");
}
"#
        .replace("__TRACE_CAP__", &TRACE_CAPACITY.to_string()),
    );

    if !stubbed_symbols.is_empty() {
        let requested: BTreeSet<&str> = stubbed_symbols.iter().map(String::as_str).collect();
        let mut emitted: BTreeSet<&str> = BTreeSet::new();
        for u in &prog.units {
            for op in &u.ops {
                if let OpBody::ExternC { symbol } = &op.body
                    && requested.contains(symbol.as_str())
                    && emitted.insert(symbol.as_str())
                {
                    let ret_c = c_type_name_with(prog, &c_names, u, &op.ret);
                    let params_c: Vec<String> = op
                        .params
                        .iter()
                        .map(|p| {
                            format!(
                                "{} {}",
                                c_type_name_with(prog, &c_names, u, &p.ty),
                                driver_arg(&p.name)
                            )
                        })
                        .collect();
                    let sig = if params_c.is_empty() {
                        "void".to_string()
                    } else {
                        params_c.join(", ")
                    };
                    let default_val = match &op.ret {
                        TypeRef::Bool => "false".to_string(),
                        TypeRef::I32 => "0".to_string(),
                        TypeRef::I64 => "0LL".to_string(),
                        TypeRef::Named(n) => {
                            if prog.struct_owner(u, n).is_some() {
                                format!("({ret_c}){{0}}")
                            } else {
                                "0".to_string()
                            }
                        }
                    };
                    let _ = writeln!(out, "{ret_c} {symbol}({sig}) {{");
                    for p in &op.params {
                        let _ = writeln!(out, "  (void){};", driver_arg(&p.name));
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
            let param_domains = &op_domains[&(u.name.as_str(), op.name.as_str())];
            emit_op_verification(&mut out, prog, &c_names, u, op, param_domains);
        }
    }

    let _ = writeln!(
        out,
        "  printf(\"CAIRN_VERIFY_OK cases=%llu\\n\", (unsigned long long)total_cases);"
    );
    let _ = writeln!(out, "  return 0;\n}}");
    out
}

fn emit_op_verification(
    out: &mut String,
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    op: &OpDecl,
    param_domains: &[ParamDomain],
) {
    let q = format!("{}.{}", unit.name, op.name);
    let sym = match &op.body {
        OpBody::ExternC { .. } => c_names.extern_wrapper(&unit.name, &op.name),
        OpBody::Native(_) | OpBody::ExternExec { .. } => prog.c_symbols[&q].clone(),
    };
    let _ = writeln!(out, "  {{ /* verify {q} */");

    // Open nested loops over the verification domain of every parameter. Scalar
    // parameters contribute one loop; a struct parameter contributes one loop
    // per field domain (bool 0/1, closed enum 0..N, i32 boundary-complete
    // representatives from `op_param_domains`), after which the C struct
    // variable is assembled from the field bindings.
    // `header_indents` records the indent-repeat count of every opened loop so
    // braces close in reverse order at exactly the right indentation.
    let mut header_indents: Vec<usize> = Vec::new();
    let mut level: usize = 2;

    for (pi, (p, pd)) in op.params.iter().zip(param_domains).enumerate() {
        match (&p.ty, &pd.domain) {
            (TypeRef::Bool, Domain::Exhaustive { .. }) => {
                let ind = "  ".repeat(level);
                let _ = writeln!(
                    out,
                    "{ind}for (int _b_{pi} = 0; _b_{pi} <= 1; _b_{pi}++) {{"
                );
                let _ = writeln!(out, "{ind}  bool {} = (_b_{pi} != 0);", driver_arg(&p.name));
                header_indents.push(level);
                level += 1;
            }
            (
                TypeRef::Named(tname),
                Domain::Product {
                    fields: field_domains,
                },
            ) => {
                let fields = prog.struct_fields(unit, tname).expect("checked struct");
                let mut field_values: Vec<(String, String)> = Vec::with_capacity(fields.len());
                for (fi, (f, (_, fdom))) in fields.iter().zip(field_domains).enumerate() {
                    let ind = "  ".repeat(level);
                    let value = match (&f.ty, fdom) {
                        (TypeRef::Bool, Domain::Exhaustive { .. }) => {
                            let _ = writeln!(
                                out,
                                "{ind}for (int _fb_{pi}_{fi} = 0; _fb_{pi}_{fi} <= 1; _fb_{pi}_{fi}++) {{"
                            );
                            let _ =
                                writeln!(out, "{ind}  bool _fv_{pi}_{fi} = (_fb_{pi}_{fi} != 0);");
                            header_indents.push(level);
                            level += 1;
                            format!("_fv_{pi}_{fi}")
                        }
                        (TypeRef::I32, Domain::Representatives { values }) => {
                            let items = values
                                .iter()
                                .map(|v| c_i32_literal(*v))
                                .collect::<Vec<_>>()
                                .join(", ");
                            let len = values.len();
                            let _ = writeln!(
                                out,
                                "{ind}const int32_t _fvals_{pi}_{fi}[{len}] = {{ {items} }};"
                            );
                            let _ = writeln!(
                                out,
                                "{ind}for (int _fvi_{pi}_{fi} = 0; _fvi_{pi}_{fi} < {len}; _fvi_{pi}_{fi}++) {{"
                            );
                            let _ = writeln!(
                                out,
                                "{ind}  int32_t _fv_{pi}_{fi} = _fvals_{pi}_{fi}[_fvi_{pi}_{fi}];"
                            );
                            header_indents.push(level);
                            level += 1;
                            format!("_fv_{pi}_{fi}")
                        }
                        (TypeRef::I64, Domain::Representatives64 { values }) => {
                            let items = values
                                .iter()
                                .map(|v| c_i64_literal(*v))
                                .collect::<Vec<_>>()
                                .join(", ");
                            let len = values.len();
                            let _ = writeln!(
                                out,
                                "{ind}const int64_t _fvals_{pi}_{fi}[{len}] = {{ {items} }};"
                            );
                            let _ = writeln!(
                                out,
                                "{ind}for (int _fvi_{pi}_{fi} = 0; _fvi_{pi}_{fi} < {len}; _fvi_{pi}_{fi}++) {{"
                            );
                            let _ = writeln!(
                                out,
                                "{ind}  int64_t _fv_{pi}_{fi} = _fvals_{pi}_{fi}[_fvi_{pi}_{fi}];"
                            );
                            header_indents.push(level);
                            level += 1;
                            format!("_fv_{pi}_{fi}")
                        }
                        (TypeRef::Named(_), Domain::Exhaustive { variants }) => {
                            let _ = writeln!(
                                out,
                                "{ind}for (int32_t _fe_{pi}_{fi} = 0; _fe_{pi}_{fi} < {variants}; _fe_{pi}_{fi}++) {{"
                            );
                            header_indents.push(level);
                            level += 1;
                            format!("_fe_{pi}_{fi}")
                        }
                        (_, Domain::Product { .. }) => {
                            unreachable!(
                                "nested product structs are not supported in verifier codegen"
                            )
                        }
                        _ => unreachable!("param domain must match struct field type"),
                    };
                    field_values.push((c_ident(&f.name), value));
                }
                // Assemble the struct at the innermost field-loop leaf.
                let pad = "  ".repeat(level);
                let cty = c_type_name_with(prog, c_names, unit, &p.ty);
                let cname = driver_arg(&p.name);
                let _ = writeln!(out, "{pad}{cty} {cname};");
                for (fname, fval) in &field_values {
                    let _ = writeln!(out, "{pad}{cname}.{fname} = {fval};");
                }
            }
            (TypeRef::Named(_), Domain::Exhaustive { variants }) => {
                let ind = "  ".repeat(level);
                let cname = driver_arg(&p.name);
                let _ = writeln!(
                    out,
                    "{ind}for (int32_t {cname} = 0; {cname} < {variants}; {cname}++) {{"
                );
                header_indents.push(level);
                level += 1;
            }
            (TypeRef::I32, Domain::Representatives { values }) => {
                let items = values
                    .iter()
                    .map(|v| c_i32_literal(*v))
                    .collect::<Vec<_>>()
                    .join(", ");
                let len = values.len();
                let ind = "  ".repeat(level);
                let _ = writeln!(out, "{ind}const int32_t _vals_{pi}[{len}] = {{ {items} }};");
                let _ = writeln!(
                    out,
                    "{ind}for (int _vi_{pi} = 0; _vi_{pi} < {len}; _vi_{pi}++) {{"
                );
                let _ = writeln!(
                    out,
                    "{ind}  int32_t {} = _vals_{pi}[_vi_{pi}];",
                    driver_arg(&p.name)
                );
                header_indents.push(level);
                level += 1;
            }
            (TypeRef::I64, Domain::Representatives64 { values }) => {
                let items = values
                    .iter()
                    .map(|v| c_i64_literal(*v))
                    .collect::<Vec<_>>()
                    .join(", ");
                let len = values.len();
                let ind = "  ".repeat(level);
                let _ = writeln!(out, "{ind}const int64_t _vals_{pi}[{len}] = {{ {items} }};");
                let _ = writeln!(
                    out,
                    "{ind}for (int _vi_{pi} = 0; _vi_{pi} < {len}; _vi_{pi}++) {{"
                );
                let _ = writeln!(
                    out,
                    "{ind}  int64_t {} = _vals_{pi}[_vi_{pi}];",
                    driver_arg(&p.name)
                );
                header_indents.push(level);
                level += 1;
            }
            _ => unreachable!("param domain must match parameter type"),
        }
    }

    let pad = "  ".repeat(level);
    let _ = writeln!(out, "{pad}cairn_rt_reset();");
    let ret_c = c_type_name_with(prog, c_names, unit, &op.ret);
    let call_args: Vec<String> = op.params.iter().map(|p| driver_arg(&p.name)).collect();
    let _ = writeln!(out, "{pad}{ret_c} out = {sym}({});", call_args.join(", "));
    let _ = writeln!(out, "{pad}total_cases++;");

    // Helper to dump counterexample inputs (structs field-by-field).
    let dump_inputs = |out: &mut String, pad: &str| {
        dump_counterexample_inputs(out, prog, unit, op, param_domains, &q, pad);
    };

    // 1. Check extern black-box boundary failure.
    let _ = writeln!(out, "{pad}if (g_extern_failed) {{");
    let _ = writeln!(
        out,
        "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: extern black-box `%s` violated rule #%d\\n\", TRACE_NAMES[g_extern_fail_sym], (int)g_extern_fail_rule);"
    );
    dump_inputs(out, &pad);
    let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");

    // 1b. Fail closed if trace events overflowed the fixed buffer.
    let _ = writeln!(out, "{pad}if (g_trace_overflow) {{");
    let _ = writeln!(
        out,
        "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: trace buffer overflow (cap {TRACE_CAPACITY})\\n\");"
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

    let op_env = op_value_env(prog, unit, op, driver_arg);

    // 3. Check every `trace` BEFORE running `rule` predicates (which may call pure helper ops).
    for tr in &op.traces {
        emit_trace_check(out, (prog, c_names), unit, &op_env, tr, &pad, &dump_inputs);
    }

    // 4. Check every `rule` (resetting runtime counters first so pure rule helpers never trip trace cap).
    if !op.rules.is_empty() {
        let _ = writeln!(out, "{pad}cairn_rt_reset();");
    }
    for (ridx, rule) in op.rules.iter().enumerate() {
        let w = expr_to_c(prog, c_names, unit, &op_env, &rule.when);
        let a = expr_to_c(prog, c_names, unit, &op_env, &rule.assert);
        let _ = writeln!(out, "{pad}if (({w}) && !({a})) {{");
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: rule #{ridx} violated (line {})\\n\");",
            rule.span.line
        );
        dump_inputs(out, &pad);
        let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
    }

    for h in header_indents.iter().rev() {
        let indent = "  ".repeat(*h);
        let _ = writeln!(out, "{indent}}}");
    }
    let _ = writeln!(out, "  }}");
}

/// Emit human-readable counterexample input/output diagnostics including the
/// verification domain (`domain: representatives[<n>]` when any `i32` leaf is
/// present, or `domain: exhaustive` otherwise). Scalar parameters emit
/// `param <name> = <val>`; product structs emit one `param <name>.<field> = <val>`
/// line per field so failures are reproducible without casting structs.
fn dump_counterexample_inputs(
    out: &mut String,
    prog: &ResolvedProgram,
    unit: &Unit,
    op: &OpDecl,
    param_domains: &[ParamDomain],
    q: &str,
    pad: &str,
) {
    let _ = writeln!(out, "{pad}  fprintf(stderr, \"  op: {q}\\n\");");
    if let Some(n) = representative_domain_size(param_domains) {
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"  domain: representatives[{n}]\\n\");"
        );
    } else {
        let _ = writeln!(out, "{pad}  fprintf(stderr, \"  domain: exhaustive\\n\");");
    }
    for p in &op.params {
        let cname = driver_arg(&p.name);
        if let TypeRef::Named(tname) = &p.ty
            && let Some(fields) = prog.struct_fields(unit, tname)
        {
            for f in fields {
                let fname = c_ident(&f.name);
                let _ = writeln!(
                    out,
                    "{pad}  fprintf(stderr, \"  param {}.{fname} = %lld\\n\", (long long){cname}.{fname});",
                    p.name
                );
            }
        } else {
            let _ = writeln!(
                out,
                "{pad}  fprintf(stderr, \"  param {} = %lld\\n\", (long long){cname});",
                p.name
            );
        }
    }
    if let TypeRef::Named(tname) = &op.ret
        && let Some(fields) = prog.struct_fields(unit, tname)
    {
        let fmt = fields
            .iter()
            .map(|f| format!("{}=%lld", c_ident(&f.name)))
            .collect::<Vec<_>>()
            .join(", ");
        let args = fields
            .iter()
            .map(|f| format!("(long long)out.{}", c_ident(&f.name)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"  out = {{{fmt}}}\\n\", {args});"
        );
    } else {
        let _ = writeln!(
            out,
            "{pad}  fprintf(stderr, \"  out = %lld\\n\", (long long)out);"
        );
    }
    let _ = writeln!(
        out,
        "{pad}  fprintf(stderr, \"  budget used: mem=%lluB (cap {}B), steps=%llu (cap {})\\n\", (unsigned long long)g_mem, (unsigned long long)g_steps);",
        op.budget.mem_bytes, op.budget.steps
    );
    let _ = writeln!(out, "{pad}  print_trace();");
}

fn emit_trace_check<F>(
    out: &mut String,
    ctx: (&ResolvedProgram, &CSymbolTable),
    unit: &Unit,
    env: &CValueEnv,
    tr: &TraceClause,
    pad: &str,
    dump_inputs: &F,
) where
    F: Fn(&mut String, &str),
{
    let (prog, c_names) = ctx;
    match tr {
        TraceClause::Forbid { target, span } => {
            if target == "io" {
                let _ = writeln!(out, "{pad}if (trace_first_io_idx() >= 0) {{");
                let _ = writeln!(
                    out,
                    "{pad}  fprintf(stderr, \"COUNTEREXAMPLE: trace `forbid io` violated by `%s` (line {})\\n\", TRACE_NAMES[g_trace[trace_first_io_idx()]]);",
                    span.line
                );
                dump_inputs(out, pad);
                let _ = writeln!(out, "{pad}  return 1;\n{pad}}}");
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
            let c = expr_to_c(prog, c_names, unit, env, cond);
            let _ = writeln!(out, "{pad}if ({c}) {{");
            let inner = format!("{pad}  ");
            for cl in clauses {
                emit_trace_check(out, ctx, unit, env, cl, &inner, dump_inputs);
            }
            let _ = writeln!(out, "{pad}}}");
        }
    }
}

fn expr_to_c(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    env: &CValueEnv,
    expr: &Expr,
) -> String {
    expr_to_c_typed(prog, c_names, unit, env, expr).0
}

fn expr_to_c_typed(
    prog: &ResolvedProgram,
    c_names: &CSymbolTable,
    unit: &Unit,
    env: &CValueEnv,
    expr: &Expr,
) -> (String, ResolvedType) {
    match expr {
        Expr::Bool(b) => (
            if *b { "true" } else { "false" }.to_string(),
            ResolvedType::Bool,
        ),
        Expr::Int(n) => (
            format!("((int32_t){})", c_i32_literal(*n)),
            ResolvedType::I32,
        ),
        Expr::Int64(n) => (
            format!("((int64_t){})", c_i64_literal(*n)),
            ResolvedType::I64,
        ),
        Expr::Ident(name) => {
            if let Some(binding) = env.get(name) {
                return binding.clone();
            }
            if let Some((rty, disc)) = prog.resolve_variant_resolved(unit, name) {
                return (format!("((int32_t){disc})"), rty);
            }
            (name.clone(), ResolvedType::I32)
        }
        Expr::Unary { op, expr } => {
            let (inner, ty) = expr_to_c_typed(prog, c_names, unit, env, expr);
            match op {
                UnOp::Not => (format!("(!({inner}))"), ResolvedType::Bool),
                UnOp::Neg if ty == ResolvedType::I64 => {
                    (format!("cairn_u64_to_i64(0ULL - (uint64_t)({inner}))"), ty)
                }
                UnOp::Neg => (format!("cairn_u32_to_i32(0U - (uint32_t)({inner}))"), ty),
            }
        }
        Expr::Cast { target, expr } => {
            let (inner, _) = expr_to_c_typed(prog, c_names, unit, env, expr);
            match target {
                CastTarget::I64 => (format!("((int64_t)({inner}))"), ResolvedType::I64),
                CastTarget::I32 => (
                    format!("cairn_u32_to_i32((uint32_t)(uint64_t)({inner}))"),
                    ResolvedType::I32,
                ),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let (l, lty) = expr_to_c_typed(prog, c_names, unit, env, lhs);
            let (r, _) = expr_to_c_typed(prog, c_names, unit, env, rhs);
            match op {
                BinOp::Add => {
                    if lty == ResolvedType::I64 {
                        return (
                            format!("cairn_u64_to_i64((uint64_t)({l}) + (uint64_t)({r}))"),
                            ResolvedType::I64,
                        );
                    }
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) + (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                BinOp::Sub => {
                    if lty == ResolvedType::I64 {
                        return (
                            format!("cairn_u64_to_i64((uint64_t)({l}) - (uint64_t)({r}))"),
                            ResolvedType::I64,
                        );
                    }
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) - (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                BinOp::Mul => {
                    if lty == ResolvedType::I64 {
                        return (
                            format!("cairn_u64_to_i64((uint64_t)({l}) * (uint64_t)({r}))"),
                            ResolvedType::I64,
                        );
                    }
                    return (
                        format!("cairn_u32_to_i32((uint32_t)({l}) * (uint32_t)({r}))"),
                        ResolvedType::I32,
                    );
                }
                BinOp::Div => {
                    if lty == ResolvedType::I64 {
                        return (format!("cairn_i64_div(({l}), ({r}))"), ResolvedType::I64);
                    }
                    return (format!("cairn_i32_div(({l}), ({r}))"), ResolvedType::I32);
                }
                BinOp::Rem => {
                    if lty == ResolvedType::I64 {
                        return (format!("cairn_i64_rem(({l}), ({r}))"), ResolvedType::I64);
                    }
                    return (format!("cairn_i32_rem(({l}), ({r}))"), ResolvedType::I32);
                }
                BinOp::Eq | BinOp::Ne => {
                    if let ResolvedType::Struct { unit: owner, name } = &lty {
                        let helper = c_names.struct_eq_helper(owner, name);
                        let call = format!("{helper}({l}, {r})");
                        return (
                            if matches!(op, BinOp::Ne) {
                                format!("(!({call}))")
                            } else {
                                call
                            },
                            ResolvedType::Bool,
                        );
                    }
                }
                _ => {}
            }
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    unreachable!("handled above")
                }
            };
            (format!("(({l}) {sym} ({r}))"), ResolvedType::Bool)
        }
        Expr::Call { callee, args } => {
            if prog.resolve_callee(unit, callee).is_none()
                && crate::check::is_i64_mul_div_builtin(callee)
            {
                let helper = if callee == "i64_mul_div_floor" {
                    "cairn_i64_mul_div_floor"
                } else {
                    "cairn_i64_mul_div_ceil"
                };
                let c_args: Vec<String> = args
                    .iter()
                    .map(|a| expr_to_c(prog, c_names, unit, env, a))
                    .collect();
                return (
                    format!("{helper}({})", c_args.join(", ")),
                    ResolvedType::I64,
                );
            }
            let q = prog
                .resolve_callee(unit, callee)
                .expect("checked rule callee");
            let target = prog.find_op(&q).expect("checked rule target");
            let (owner_name, _) = &prog.op_index[&q];
            let owner_unit = prog
                .units
                .iter()
                .find(|u| &u.name == owner_name)
                .expect("checked rule callee owner unit");
            let ret_rty = prog
                .resolve_type(owner_unit, &target.ret)
                .expect("checked rule callee ret");
            let sym = &prog.c_symbols[&q];
            let c_args: Vec<String> = args
                .iter()
                .map(|a| expr_to_c(prog, c_names, unit, env, a))
                .collect();
            (format!("{sym}({})", c_args.join(", ")), ret_rty)
        }
        Expr::Field { base, field } => {
            // Qualified closed-enum variant `TypeName.VariantName`.
            if let Expr::Ident(tname) = base.as_ref()
                && !env.contains_key(tname)
                && let Some((rty, disc)) =
                    prog.resolve_variant_resolved(unit, &format!("{tname}.{field}"))
            {
                return (format!("((int32_t){disc})"), rty);
            }
            // Struct field projection; `out.field` / `param.field` are valid C.
            let (base_c, base_ty) = expr_to_c_typed(prog, c_names, unit, env, base);
            let fty = field_resolved_type(prog, &base_ty, field);
            (format!("({base_c}).{}", c_ident(field)), fty)
        }
        Expr::StructLit { name, fields, .. } => {
            let owner = prog
                .struct_owner(unit, name)
                .expect("checked struct literal");
            let cty = c_names.type_name(owner, name);
            let decls = prog
                .struct_fields(unit, name)
                .expect("checked struct literal");
            let mut inits = Vec::with_capacity(decls.len());
            for fd in decls {
                let expr = fields
                    .iter()
                    .find(|(n, _)| n == &fd.name)
                    .map(|(_, e)| e)
                    .expect("checked struct field");
                inits.push(format!(
                    ".{} = {}",
                    c_ident(&fd.name),
                    expr_to_c(prog, c_names, unit, env, expr)
                ));
            }
            (
                format!("(({cty}){{ {} }})", inits.join(", ")),
                ResolvedType::Struct {
                    unit: owner.to_string(),
                    name: name.clone(),
                },
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_proof_json(
    prog: &ResolvedProgram,
    opts: &BuildOptions,
    backend: CompileBackend,
    compiler_version: &str,
    ir_sha: &str,
    verify_ll_sha: &str,
    release_ll_sha: &str,
    header_sha: &str,
    emitted: &EmittedSourceDigests<'_>,
    archive_sha: &str,
    verified_cases: u64,
    extern_coverage: &ExternCoverage,
    extern_inputs: &[(String, String)],
    protocols: &[crate::smt::ProtocolProofRecord],
    contracts: &[(String, String)],
) -> String {
    let mut out = String::new();
    out.push_str("{\n  \"schema\": \"cairn.proof.v1\",\n");
    let _ = writeln!(out, "  \"backend\": \"{}\",", backend.as_str());
    let _ = writeln!(out, "  \"compiler\": \"{}\",", esc(compiler_version));
    let mut ordered_sources = opts.source_digests.clone();
    ordered_sources.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    out.push_str("  \"sources\": [\n");
    for (i, (path, sha)) in ordered_sources.iter().enumerate() {
        let comma = if i + 1 < ordered_sources.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "    {{\"path\": \"{}\", \"sha256\": \"{}\"}}{comma}",
            esc(path),
            esc(sha)
        );
    }
    out.push_str("  ],\n");
    if !contracts.is_empty() {
        let mut sorted = contracts.to_vec();
        sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        out.push_str("  \"contracts\": [\n");
        for (i, (path, sha)) in sorted.iter().enumerate() {
            let comma = if i + 1 < sorted.len() { "," } else { "" };
            let _ = writeln!(
                out,
                "    {{\"path\": \"{}\", \"sha256\": \"{}\"}}{comma}",
                esc(path),
                esc(sha)
            );
        }
        out.push_str("  ],\n");
    }
    let _ = writeln!(out, "  \"canonical_ir_sha256\": \"{ir_sha}\",");
    let _ = writeln!(out, "  \"verify_llvm_ir_sha256\": \"{verify_ll_sha}\",");
    let _ = writeln!(out, "  \"release_llvm_ir_sha256\": \"{release_ll_sha}\",");
    let _ = writeln!(out, "  \"header_sha256\": \"{header_sha}\",");
    let targets = [
        ("rust", emitted.rust_sha256),
        ("go", emitted.go_sha256),
        ("ts", emitted.ts_sha256),
        ("py", emitted.py_sha256),
    ]
    .into_iter()
    .filter_map(|(name, digest)| digest.map(|_| Json::String(name.into())))
    .collect();
    let _ = writeln!(
        out,
        "  \"emitted_targets\": {},",
        Json::Array(targets).to_json()
    );
    if let Some(rs) = emitted.rust_sha256 {
        let _ = writeln!(out, "  \"rust_sha256\": \"{rs}\",");
    }
    if let Some(go_pkg) = emitted.go_package {
        let _ = writeln!(out, "  \"go_package\": \"{}\",", esc(go_pkg));
    }
    if let Some(gs) = emitted.go_sha256 {
        let _ = writeln!(out, "  \"go_sha256\": \"{gs}\",");
    }
    if let Some(ts) = emitted.ts_sha256 {
        let _ = writeln!(out, "  \"ts_sha256\": \"{ts}\",");
    }
    if let Some(ps) = emitted.py_sha256 {
        let _ = writeln!(out, "  \"py_sha256\": \"{ps}\",");
    }
    if backend != CompileBackend::InprocEvalSmt {
        let _ = writeln!(out, "  \"native_archive_sha256\": \"{archive_sha}\",");
    }
    let _ = writeln!(out, "  \"verified_cases\": {verified_cases},");
    if !protocols.is_empty() {
        let _ = writeln!(
            out,
            "  \"protocols\": {},",
            crate::proof::protocols_json(protocols).to_json()
        );
    }
    let _ = writeln!(
        out,
        "  \"extern_policy\": \"{}\",",
        extern_coverage.policy.as_str()
    );
    let stubbed_json: Vec<String> = extern_coverage
        .stubbed_symbols
        .iter()
        .map(|s| format!("\"{}\"", esc(s)))
        .collect();
    let _ = writeln!(out, "  \"extern_stubbed\": [{}],", stubbed_json.join(", "));
    out.push_str("  \"extern_inputs\": [");
    for (i, (path, sha)) in extern_inputs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(
            out,
            "{{\"path\": \"{}\", \"sha256\": \"{}\"}}",
            esc(path),
            esc(sha)
        );
    }
    out.push_str("],\n");
    out.push_str("  \"extern_bindings\": [");
    let mut externs: Vec<String> = Vec::new();
    for u in &prog.units {
        for op in &u.ops {
            let q = format!("{}.{}", u.name, op.name);
            let rcnt = op.rules.len();
            match &op.body {
                OpBody::ExternC { symbol } => {
                    externs.push(format!(
                        "{{\"op\": \"{}\", \"c_symbol\": \"{}\", \"boundary_rules\": {rcnt}}}",
                        esc(&q),
                        esc(symbol)
                    ));
                }
                OpBody::ExternExec { command } => {
                    let c_sym = &prog.c_symbols[&q];
                    externs.push(format!(
                        "{{\"op\": \"{}\", \"c_symbol\": \"{}\", \"command\": \"{}\", \"boundary_rules\": {rcnt}}}",
                        esc(&q),
                        esc(c_sym),
                        esc(command)
                    ));
                }
                OpBody::Native(_) => {}
            }
        }
    }
    out.push_str(&externs.join(", "));
    out.push_str("]\n}\n");
    out
}

pub type LoadedUnits = (Vec<Unit>, Vec<(String, String)>);

pub fn load_units_from_paths(paths: &[PathBuf]) -> Result<LoadedUnits, String> {
    let mut units = Vec::new();
    let mut digests = Vec::new();
    let mut seen_names = BTreeSet::new();
    for p in paths {
        let name = Path::new(p)
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| p.display().to_string());
        if !seen_names.insert(name.clone()) {
            return Err(format!(
                "duplicate `.ca` source filename `{name}` (`{}` collides with an earlier input)",
                p.display()
            ));
        }
        validate_safe_path(p, "source")?;
        let bytes = read_regular_file_bounded(p, MAX_SOURCE_BYTES, "source")?;
        let content = String::from_utf8(bytes)
            .map_err(|e| format!("failed to read `{}`: {e}", p.display()))?;
        let sha = sha256_hex(content.as_bytes());
        let unit =
            crate::parser::parse_unit(&content).map_err(|e| format!("{}:{e}", p.display()))?;
        units.push(unit);
        digests.push((name, sha));
    }
    Ok((units, digests))
}

// ===================== Content-addressed proof lock =====================

/// Hash `--extern` input files (bytes) into deterministically sorted `(basename, sha256)` pairs,
/// rejecting duplicate basenames.
pub fn hash_extern_inputs(paths: &[PathBuf]) -> Result<Vec<(String, String)>, String> {
    let mut by_name: BTreeMap<String, String> = BTreeMap::new();
    for p in paths {
        let name = p
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("extern input `{}` has no valid filename", p.display()))?;
        if by_name.contains_key(&name) {
            return Err(format!(
                "duplicate extern input filename `{name}` (`{}` collides with an earlier `--extern` input)",
                p.display()
            ));
        }
        validate_safe_path(p, "extern input")?;
        let bytes = read_regular_file_bounded(p, MAX_EXTERN_INPUT_BYTES, "extern input")?;
        by_name.insert(name, sha256_hex(&bytes));
    }
    Ok(by_name.into_iter().collect())
}

fn ensure_lock_parent(lock_path: &Path) -> Result<(), String> {
    if let Some(parent) = lock_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("create lock dir `{}`: {e}", parent.display()))?;
    }
    Ok(())
}

static LOCK_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Write `contents` to `lock_path` atomically: reject symlink/directory
/// targets, write a unique `create_new` temp file in the same directory,
/// `sync_all`, `rename` into place, then sync the parent directory.
fn write_lock_atomic(lock_path: &Path, contents: &str) -> Result<(), String> {
    ensure_lock_parent(lock_path)?;
    match fs::symlink_metadata(lock_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing to follow symlink lock `{}`",
                    lock_path.display()
                ));
            }
            if meta.is_dir() {
                return Err(format!(
                    "refusing to overwrite directory lock `{}`",
                    lock_path.display()
                ));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!(
                "failed to inspect lock `{}`: {e}",
                lock_path.display()
            ));
        }
    }
    let parent = lock_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let file_name = lock_path
        .file_name()
        .ok_or_else(|| format!("lock path `{}` has no file name", lock_path.display()))?;
    let base = file_name.to_string_lossy();
    let (tmp_path, mut file) = loop {
        let seq = LOCK_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".{base}.tmp.{}.{}", std::process::id(), seq));
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(f) => break (candidate, f),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!("create lock temp `{}`: {e}", candidate.display()));
            }
        }
    };
    let write_res = (|| -> Result<(), String> {
        file.write_all(contents.as_bytes())
            .map_err(|e| format!("write lock temp `{}`: {e}", tmp_path.display()))?;
        file.sync_all()
            .map_err(|e| format!("sync lock temp `{}`: {e}", tmp_path.display()))?;
        drop(file);
        fs::rename(&tmp_path, lock_path)
            .map_err(|e| format!("rename lock temp to `{}`: {e}", lock_path.display()))?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    #[cfg(unix)]
    {
        let dir = fs::File::open(parent)
            .map_err(|e| format!("open lock dir `{}`: {e}", parent.display()))?;
        dir.sync_all()
            .map_err(|e| format!("sync lock dir `{}`: {e}", parent.display()))?;
    }
    Ok(())
}

fn format_lock_entries(entries: &[(String, String)]) -> String {
    if entries.is_empty() {
        return "[]".to_string();
    }
    let mut ordered = entries.to_vec();
    ordered.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut out = String::from("[\n");
    for (i, (path, sha)) in ordered.iter().enumerate() {
        let comma = if i + 1 < ordered.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "    {{\"path\": \"{}\", \"sha256\": \"{}\"}}{comma}",
            esc(path),
            esc(sha)
        );
    }
    out.push_str("  ]");
    out
}

/// Write the deterministic `cairn.lock.json`; sources are sorted so output is
/// byte-identical regardless of the order `.ca` files were passed.
pub fn write_lock_file(
    lock_path: &Path,
    sources: &[(String, String)],
    ir_sha256: &str,
    archive_sha256: &str,
) -> Result<(), String> {
    ensure_lock_parent(lock_path)?;
    let out = format!(
        "{{\n  \"schema\": \"{LOCK_SCHEMA}\",\n  \"canonical_ir_sha256\": \"{}\",\n  \"archive_sha256\": \"{}\",\n  \"sources\": {}\n}}\n",
        esc(ir_sha256),
        esc(archive_sha256),
        format_lock_entries(sources)
    );
    write_lock_atomic(lock_path, &out)
}

/// Write a hardened `cairn.lock.json` sealing `header_sha256`, `extern_policy`, and sorted
/// `extern_inputs` alongside the legacy fields.
pub fn write_lock_spec(
    lock_path: &Path,
    spec: &LockSpec<'_>,
    archive_sha256: &str,
    header_sha256: &str,
) -> Result<(), String> {
    write_lock_spec_with_targets(
        lock_path,
        spec,
        archive_sha256,
        header_sha256,
        &EmittedSourceDigests::default(),
    )
}

/// Write a hardened `cairn.lock.json`, sealing any emitted zero-FFI source digests.
pub fn write_lock_spec_with_targets(
    lock_path: &Path,
    spec: &LockSpec<'_>,
    archive_sha256: &str,
    header_sha256: &str,
    emitted: &EmittedSourceDigests<'_>,
) -> Result<(), String> {
    let mut extra = String::new();
    if let Some(s) = emitted.rust_sha256 {
        let _ = writeln!(extra, "  \"rust_sha256\": \"{}\",", esc(s));
    }
    if let Some(s) = emitted.go_package {
        let _ = writeln!(extra, "  \"go_package\": \"{}\",", esc(s));
    }
    if let Some(s) = emitted.go_sha256 {
        let _ = writeln!(extra, "  \"go_sha256\": \"{}\",", esc(s));
    }
    if let Some(s) = emitted.ts_sha256 {
        let _ = writeln!(extra, "  \"ts_sha256\": \"{}\",", esc(s));
    }
    if let Some(s) = emitted.py_sha256 {
        let _ = writeln!(extra, "  \"py_sha256\": \"{}\",", esc(s));
    }
    let proof_path = spec
        .archive_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
        .join("cairn.proof.json");
    let proof_sha256 = read_regular_file_bounded(&proof_path, MAX_LOCK_BYTES, "proof")
        .ok()
        .map(|bytes| sha256_hex(&bytes));
    if let Some(s) = &proof_sha256 {
        let _ = writeln!(extra, "  \"proof_sha256\": \"{}\",", esc(s));
    }
    let out = format!(
        "{{\n  \"schema\": \"{LOCK_SCHEMA}\",\n  \"canonical_ir_sha256\": \"{}\",\n  \"archive_sha256\": \"{}\",\n  \"header_sha256\": \"{}\",\n{extra}  \"extern_policy\": \"{}\",\n  \"sources\": {},\n  \"extern_inputs\": {}\n}}\n",
        esc(spec.ir_sha256),
        esc(archive_sha256),
        esc(header_sha256),
        spec.extern_policy.as_str(),
        format_lock_entries(spec.sources),
        format_lock_entries(spec.extern_inputs)
    );
    write_lock_atomic(lock_path, &out)
}

fn parse_lock_sources(val: &Json, field: &str) -> Result<Vec<LockSource>, String> {
    let items = val
        .as_array()
        .ok_or_else(|| format!("lock field `{field}` must be an array"))?;
    let mut entries = Vec::with_capacity(items.len());
    let mut seen = BTreeSet::new();
    for item in items {
        if item.as_object().is_none() {
            return Err(format!("lock `{field}` entry must be an object"));
        }
        let path = item
            .get("path")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("lock `{field}` entry missing `path`"))?;
        if !seen.insert(path.to_owned()) {
            return Err(format!("duplicate `{field}` entry path `{path}`"));
        }
        let sha256 = item
            .get("sha256")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("lock `{field}` entry missing `sha256`"))?;
        entries.push(LockSource {
            path: path.to_owned(),
            sha256: sha256.to_owned(),
        });
    }
    Ok(entries)
}

/// Read a lock file into [`LockFile`]; any parse/shape error is returned so the
/// caller can classify it as a safe `CacheMiss`.
pub fn read_lock_file(lock_path: &Path) -> Result<LockFile, String> {
    validate_safe_path(lock_path, "lock")?;
    let bytes = read_regular_file_bounded(lock_path, MAX_LOCK_BYTES, "lock")?;
    let text = String::from_utf8(bytes)
        .map_err(|e| format!("read lock `{}`: {e}", lock_path.display()))?;
    let root =
        parse_json(&text).map_err(|e| format!("parse lock `{}`: {e}", lock_path.display()))?;
    if root.as_object().is_none() {
        return Err(format!(
            "lock `{}` root must be a JSON object",
            lock_path.display()
        ));
    }
    let req = |key: &str| -> Result<String, String> {
        root.get(key)
            .and_then(Json::as_str)
            .map(str::to_owned)
            .ok_or_else(|| {
                format!(
                    "lock `{}` missing string field `{key}`",
                    lock_path.display()
                )
            })
    };
    let schema = root
        .get("schema")
        .and_then(Json::as_str)
        .unwrap_or("")
        .to_owned();
    let canonical_ir_sha256 = req("canonical_ir_sha256")?;
    let archive_sha256 = req("archive_sha256")?;
    let sources = match root.get("sources") {
        Some(val) => parse_lock_sources(val, "sources")?,
        None => return Err(format!("lock `{}` missing `sources`", lock_path.display())),
    };
    let opt_str = |key: &str| -> Result<Option<String>, String> {
        match root.get(key) {
            None => Ok(None),
            Some(Json::String(s)) if !s.is_empty() => Ok(Some(s.clone())),
            Some(_) => Err(format!(
                "lock `{}` has invalid or empty string field `{key}`",
                lock_path.display()
            )),
        }
    };
    let header_sha256 = opt_str("header_sha256")?;
    let proof_sha256 = opt_str("proof_sha256")?;
    let rust_sha256 = opt_str("rust_sha256")?;
    let go_package = opt_str("go_package")?;
    let go_sha256 = opt_str("go_sha256")?;
    let ts_sha256 = opt_str("ts_sha256")?;
    let py_sha256 = opt_str("py_sha256")?;
    let extern_policy = match root.get("extern_policy") {
        None => None,
        Some(Json::String(s)) if s == ExternPolicy::RequireReal.as_str() => {
            Some(ExternPolicy::RequireReal)
        }
        Some(Json::String(s)) if s == ExternPolicy::AllowStubs.as_str() => {
            Some(ExternPolicy::AllowStubs)
        }
        Some(_) => {
            return Err(format!(
                "lock `{}` has invalid `extern_policy` field",
                lock_path.display()
            ));
        }
    };
    let extern_inputs = match root.get("extern_inputs") {
        None => Vec::new(),
        Some(val) => parse_lock_sources(val, "extern_inputs")?,
    };
    Ok(LockFile {
        schema,
        canonical_ir_sha256,
        archive_sha256,
        sources,
        header_sha256,
        proof_sha256,
        rust_sha256,
        go_package,
        go_sha256,
        ts_sha256,
        py_sha256,
        extern_policy,
        extern_inputs,
    })
}

fn cache_miss(reason: impl Into<String>) -> LockStatus {
    LockStatus::CacheMiss {
        reason: reason.into(),
    }
}

fn tampered(path: impl Into<String>) -> LockStatus {
    LockStatus::Tampered { path: path.into() }
}

fn check_locked_entries(
    locked_entries: &[LockSource],
    current_entries: &[(String, String)],
    label: &str,
) -> Option<LockStatus> {
    let current: BTreeMap<&str, &str> = current_entries
        .iter()
        .map(|(p, h)| (p.as_str(), h.as_str()))
        .collect();
    if current.len() != current_entries.len() {
        return Some(cache_miss(format!("duplicate {label} filename")));
    }
    if locked_entries.len() != current_entries.len() {
        return Some(cache_miss(format!(
            "{label} set changed: lock records {} file(s), workspace provides {}",
            locked_entries.len(),
            current_entries.len()
        )));
    }
    let mut locked: Vec<&LockSource> = locked_entries.iter().collect();
    locked.sort_by(|a, b| a.path.cmp(&b.path));
    for entry in locked {
        match current.get(entry.path.as_str()) {
            None => {
                return Some(cache_miss(format!(
                    "locked {label} `{}` is no longer provided",
                    entry.path
                )));
            }
            Some(h) if *h != entry.sha256 => return Some(tampered(entry.path.clone())),
            _ => {}
        }
    }
    None
}

fn evaluate_lock_core(
    lock: &LockFile,
    current_sources: &[(String, String)],
    ir_sha256: &str,
    archive_path: &Path,
) -> Option<LockStatus> {
    if lock.schema != LOCK_SCHEMA {
        return Some(cache_miss(format!(
            "unsupported lock schema `{}` (expected `{LOCK_SCHEMA}`)",
            lock.schema
        )));
    }
    if lock.canonical_ir_sha256.is_empty() || lock.archive_sha256.is_empty() {
        return Some(cache_miss("lock is missing required digest fields"));
    }
    if let Some(status) = check_locked_entries(&lock.sources, current_sources, "source") {
        return Some(status);
    }
    if lock.canonical_ir_sha256 != ir_sha256 {
        return Some(tampered("canonical_ir_sha256"));
    }
    if !archive_path.is_file() {
        return Some(cache_miss(format!(
            "archive `{}` is missing",
            archive_path.display()
        )));
    }
    let bytes = match read_regular_file_bounded(archive_path, MAX_EXTERN_INPUT_BYTES, "archive") {
        Ok(bytes) => bytes,
        Err(e) => {
            return Some(cache_miss(format!(
                "cannot read archive `{}`: {e}",
                archive_path.display()
            )));
        }
    };
    if sha256_hex(&bytes) != lock.archive_sha256 {
        return Some(tampered("libcairn.a"));
    }
    if let Some(expected_proof) = &lock.proof_sha256 {
        let out_dir = archive_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let proof_path = out_dir.join("cairn.proof.json");
        if !proof_path.is_file() {
            return Some(cache_miss(format!(
                "proof `{}` is missing",
                proof_path.display()
            )));
        }
        let bytes = match read_regular_file_bounded(&proof_path, MAX_LOCK_BYTES, "proof") {
            Ok(bytes) => bytes,
            Err(e) => return Some(cache_miss(format!("cannot read {e}"))),
        };
        if sha256_hex(&bytes) != *expected_proof {
            return Some(tampered("cairn.proof.json"));
        }
    }
    None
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
    evaluate_lock_core(&lock, current_sources, ir_sha256, archive_path)
        .unwrap_or(LockStatus::CacheHit {})
}

/// Compare the full workspace specification (sources, IR, archive, `cairn.h`, `extern_policy`,
/// and `extern_inputs`) against `lock_path` without spawning a compiler.
pub fn evaluate_lock_spec(lock_path: &Path, spec: &LockSpec<'_>) -> LockStatus {
    evaluate_lock_spec_with_targets(lock_path, spec, &EmitTargets::default())
}

fn check_locked_emitted_file(
    out_dir: &Path,
    filename: &str,
    label: &str,
    field: &str,
    flag: &str,
    expected: Option<&str>,
    required: bool,
) -> Option<LockStatus> {
    if let Some(expected_sha) = expected {
        let path = out_dir.join(filename);
        if !path.is_file() {
            return Some(cache_miss(format!(
                "{label} `{}` is missing",
                path.display()
            )));
        }
        let bytes = match read_regular_file_bounded(&path, MAX_EXTERN_INPUT_BYTES, label) {
            Ok(bytes) => bytes,
            Err(e) => {
                return Some(cache_miss(format!(
                    "cannot read {label} `{}`: {e}",
                    path.display()
                )));
            }
        };
        if sha256_hex(&bytes) != expected_sha {
            return Some(tampered(filename));
        }
    } else if required {
        return Some(cache_miss(format!(
            "lock is missing `{field}` for `{flag}`"
        )));
    }
    None
}

/// Evaluate `lock_path` against `spec` and requested zero-FFI emit targets.
pub fn evaluate_lock_spec_with_targets(
    lock_path: &Path,
    spec: &LockSpec<'_>,
    targets: &EmitTargets,
) -> LockStatus {
    let lock = match read_lock_file(lock_path) {
        Ok(lock) => lock,
        Err(reason) => return cache_miss(reason),
    };
    if let Some(status) = evaluate_lock_core(&lock, spec.sources, spec.ir_sha256, spec.archive_path)
    {
        return status;
    }
    if let Some(expected_header) = &lock.header_sha256 {
        if !spec.header_path.is_file() {
            return cache_miss(format!(
                "header `{}` is missing",
                spec.header_path.display()
            ));
        }
        let bytes =
            match read_regular_file_bounded(spec.header_path, MAX_EXTERN_INPUT_BYTES, "header") {
                Ok(bytes) => bytes,
                Err(e) => {
                    return cache_miss(format!(
                        "cannot read header `{}`: {e}",
                        spec.header_path.display()
                    ));
                }
            };
        if sha256_hex(&bytes) != *expected_header {
            return tampered("cairn.h");
        }
    }
    let out_dir = spec
        .archive_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    for (filename, label, field, flag, expected, required) in [
        (
            "cairn_verified.rs",
            "rust module",
            "rust_sha256",
            "--emit-rust",
            lock.rust_sha256.as_deref(),
            targets.rust,
        ),
        (
            "cairn_verified.go",
            "go module",
            "go_sha256",
            "--emit-go",
            lock.go_sha256.as_deref(),
            targets.go,
        ),
        (
            "cairn_verified.ts",
            "typescript module",
            "ts_sha256",
            "--emit-ts",
            lock.ts_sha256.as_deref(),
            targets.ts,
        ),
        (
            "cairn_verified.py",
            "python module",
            "py_sha256",
            "--emit-py",
            lock.py_sha256.as_deref(),
            targets.py,
        ),
    ] {
        if let Some(status) =
            check_locked_emitted_file(out_dir, filename, label, field, flag, expected, required)
        {
            return status;
        }
    }
    if targets.go {
        let locked_pkg = lock.go_package.as_deref().unwrap_or(DEFAULT_GO_PACKAGE);
        if locked_pkg != targets.effective_go_package() {
            return cache_miss(format!(
                "go_package changed: lock records `{locked_pkg}`, requested `{}`",
                targets.effective_go_package()
            ));
        }
    }
    if spec.has_extern_c || !spec.extern_inputs.is_empty() {
        if lock.extern_policy.is_none() {
            return cache_miss("legacy lock is missing extern policy/input metadata");
        }
        if lock.extern_policy != Some(spec.extern_policy) {
            return tampered("extern_policy");
        }
        if let Some(status) =
            check_locked_entries(&lock.extern_inputs, spec.extern_inputs, "extern input")
        {
            return status;
        }
    } else if !lock.extern_inputs.is_empty() {
        return cache_miss(format!(
            "extern input set changed: lock records {} file(s), workspace provides 0",
            lock.extern_inputs.len()
        ));
    }
    LockStatus::CacheHit {}
}

/// One-line explanation of a [`LockStatus`] for the CLI.
pub fn lock_status_message(status: &LockStatus, lock_path: &Path) -> String {
    match status {
        LockStatus::CacheHit {} => {
            format!(
                "lock `{}` matches every source, IR, and archive digest",
                lock_path.display()
            )
        }
        LockStatus::CacheMiss { reason } => {
            format!(
                "lock `{}` is not a cache hit: {reason}",
                lock_path.display()
            )
        }
        LockStatus::Tampered { path } => format!(
            "lock `{}` detected drift at `{path}`: digest differs from the locked value",
            lock_path.display()
        ),
    }
}

#[cfg(test)]
mod c_fallback_tests {
    use super::*;
    use crate::check::check_program;
    use crate::parser::parse_unit;

    fn resolved(src: &str) -> ResolvedProgram {
        check_program(vec![parse_unit(src).expect("parse")]).expect("check")
    }

    #[test]
    fn verifier_requires_one_final_record_with_expected_case_count() {
        let ok = "CAIRN_VERIFY_OK cases=2\n";
        assert!(validate_verifier_output(&format!("ordinary diagnostic\n{ok}"), 2).is_ok());
        for invalid in [
            String::new(),
            ok.repeat(2),
            format!("{ok}trailing\n"),
            "CAIRN_VERIFY_OK cases=0".into(),
            "CAIRN_VERIFY_OK cases=3".into(),
        ] {
            assert!(
                validate_verifier_output(&invalid, 2).is_err(),
                "{invalid:?}"
            );
        }
    }

    #[test]
    fn c_fallback_emits_natural_struct_abi_and_statement_instrumentation() {
        let prog = resolved(
            r#"
unit cfbtest v1
type Risk = Low | High
type In = { risk: Risk, denied: bool, n: i32 }
type Out = { ok: bool, code: i32 }
op classify(in: In) -> Out
  budget mem <= 64B, steps <= 64
{
  if in.denied {
    return Out { ok: false, code: 0 };
  }
  return Out { ok: true, code: in.n };
}
"#,
        );
        let verify_c = emit_native_c(&prog, CCodeMode::Verify);
        // Natural by-value struct signatures matching cairn.h.
        assert!(
            verify_c.contains("cairn_cfbtest_Out cairn_cfbtest__classify(cairn_cfbtest_In in) {")
        );
        // Entry trace plus one step before the `if` and each executed statement.
        assert!(verify_c.contains("cairn_rt_trace(1);"));
        assert!(verify_c.contains("cairn_rt_step(1);"));
        // Field projection and struct literal lower to ordinary C.
        assert!(verify_c.contains("(in).denied"));
        assert!(verify_c.contains("(in).n"));
        assert!(verify_c.contains("((cairn_cfbtest_Out){ .ok = false, .code = ((int32_t)0) })"));
        // Verify build declares the runtime entry points it links against.
        assert!(verify_c.contains("void cairn_rt_extern_fail(int32_t sym_id, int32_t rule_idx);"));

        let release_c = emit_native_c(&prog, CCodeMode::Release);
        assert!(release_c.contains("cairn_cfbtest__classify("));
        assert!(!release_c.contains("cairn_rt_step"));
        assert!(!release_c.contains("cairn_rt_trace"));
    }

    #[test]
    fn c_fallback_lowers_cross_op_calls_to_c_symbols_and_extern_wrappers() {
        let prog = resolved(
            r#"
unit cfbcalls v1
op extern "c" ext(x: i32) -> i32
  budget mem <= 64B, steps <= 8
  rule when true => out >= 0
op double(x: i32) -> i32
  budget mem <= 64B, steps <= 16
{
  return x + x;
}
op run(x: i32) -> i32
  budget mem <= 512B, steps <= 256
{
  return ext(double(x));
}
"#,
        );
        let c = emit_native_c(&prog, CCodeMode::Verify);
        // The native-to-native call uses the cairn symbol.
        assert!(c.contains("cairn_cfbcalls__double(x)"));
        // The call into the foreign op goes through the boundary wrapper.
        assert!(c.contains("cairn_extwrap_cfbcalls__ext("));
        // The wrapper invokes the raw foreign symbol and reports rule failures.
        assert!(c.contains("int32_t cairn_out = ext(cairn_p0);"));
        assert!(c.contains("cairn_rt_extern_fail("));

        let release = emit_native_c(&prog, CCodeMode::Release);
        assert!(release.contains("cairn_extwrap_cfbcalls__ext("));
        assert!(release.contains("abort();"));
        assert!(!release.contains("cairn_rt_extern_fail"));
    }
}
