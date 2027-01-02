//! Independent falsifiable verifier for `cairn.proof.json` (zero compiler/archiver spawns).

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::{ErrorKind, Read as _};
use std::path::{Component, Path, PathBuf};

use crate::ast::{OpBody, Unit};
use crate::check::{ResolvedProgram, check_program};
use crate::go_emit::{DEFAULT_GO_PACKAGE, emit_go_module, validate_go_package_name};
use crate::ir::emit_canonical_ir;
use crate::json::{Json, parse as parse_json};
use crate::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use crate::py_emit::emit_py_module;
use crate::rust_emit::emit_rust_module;
use crate::sha256::sha256_hex;
use crate::smt::{ProtocolInvariantProof, ProtocolProofRecord};
use crate::ts_emit::emit_ts_module;
use crate::verified_kernel::{
    CairnKernelPolicyMode, CairnKernelProofStatus, cairn_kernel_check_extern_policy,
    cairn_kernel_decide_proof_verdict, embedded_kernel_sha256, verify_kernel_invariants,
};
#[cfg(unix)]
use crate::verify::nofollow_nonblock_flags;
use crate::verify::{Domain, ExternPolicy, op_param_domains};

pub const PROOF_SCHEMA: &str = "cairn.proof.v1";
pub const PROOF_SUMMARY_SCHEMA: &str = "cairn.proof-summary.v1";
pub const PROOF_MANIFEST_SCHEMA: &str = "cairn.manifest.v1";
const VALID_BACKENDS: [&str; 4] = [
    "clang-llvm",
    "zig-cc-llvm",
    "c99-fallback",
    "inproc-eval-smt",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofChain {
    pub sources: Vec<(String, String)>,
    pub contracts: Vec<(String, String)>,
    pub backend: String,
    pub compiler: String,
    pub canonical_ir_sha256: String,
    pub verify_llvm_ir_sha256: String,
    pub release_llvm_ir_sha256: String,
    pub native_archive_sha256: String,
    pub verified_cases: u64,
    pub header_sha256: Option<String>,
    pub rust_sha256: Option<String>,
    pub go_package: Option<String>,
    pub go_sha256: Option<String>,
    pub ts_sha256: Option<String>,
    pub py_sha256: Option<String>,
    pub extern_policy: Option<ExternPolicy>,
    pub extern_stubbed: Vec<String>,
    pub extern_inputs: Vec<(String, String)>,
    pub extern_bindings: Vec<ExternBinding>,
    has_stub_list: bool,
    pub protocols: Vec<ProtocolProofRecord>,
}

impl ProofChain {
    /// True when the parsed proof JSON explicitly carried `extern_stubbed`.
    pub fn has_stub_list(&self) -> bool {
        self.has_stub_list
    }
}

/// One `extern` declaration bound into the proof (`extern_bindings` entry).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternBinding {
    pub op: String,
    pub c_symbol: String,
    pub command: Option<String>,
    pub boundary_rules: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofField {
    ProofDigest,
    Sources,
    Protocols,
    Backend,
    Compiler,
    CanonicalIr,
    VerifyLlvmIr,
    ReleaseLlvmIr,
    NativeArchive,
    VerifiedCases,
    Header,
    RustModule,
    GoModule,
    TsModule,
    PyModule,
    ExternPolicy,
    ExternInputs,
    Contracts,
}

impl ProofField {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProofDigest => "proof_sha256",
            Self::Sources => "sources",
            Self::Protocols => "protocols",
            Self::Backend => "backend",
            Self::Compiler => "compiler",
            Self::CanonicalIr => "canonical_ir_sha256",
            Self::VerifyLlvmIr => "verify_llvm_ir_sha256",
            Self::ReleaseLlvmIr => "release_llvm_ir_sha256",
            Self::NativeArchive => "native_archive_sha256",
            Self::VerifiedCases => "verified_cases",
            Self::Header => "header_sha256",
            Self::RustModule => "rust_sha256",
            Self::GoModule => "go_sha256",
            Self::TsModule => "ts_sha256",
            Self::PyModule => "py_sha256",
            Self::ExternPolicy => "extern_policy",
            Self::ExternInputs => "extern_inputs",
            Self::Contracts => "contracts",
        }
    }
}

impl fmt::Display for ProofField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?} ({})", self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofStatus {
    Valid {
        verified_cases: u64,
        canonical_ir_sha256: String,
    },
    MissingArtifact {
        path: String,
    },
    DigestMismatch {
        field: ProofField,
        expected: String,
        actual: String,
    },
    Malformed {
        reason: String,
    },
}

/// Explicit paths for verifying committed in-tree artifacts without an `--out` directory.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TargetArtifactOverrides {
    pub rust: Option<PathBuf>,
    pub go: Option<PathBuf>,
    pub ts: Option<PathBuf>,
    pub py: Option<PathBuf>,
    pub header: Option<PathBuf>,
    pub release_ll: Option<PathBuf>,
}

impl TargetArtifactOverrides {
    pub fn is_empty(&self) -> bool {
        self.rust.is_none()
            && self.go.is_none()
            && self.ts.is_none()
            && self.py.is_none()
            && self.header.is_none()
            && self.release_ll.is_none()
    }
}

#[derive(Clone, Copy)]
enum ArtifactScope<'a> {
    OutDir(&'a Path),
    InTree(&'a TargetArtifactOverrides, bool),
}

impl<'a> ArtifactScope<'a> {
    fn artifact_path(
        self,
        default_name: &str,
        override_path: impl FnOnce(&'a TargetArtifactOverrides) -> &'a Option<PathBuf>,
    ) -> Option<PathBuf> {
        match self {
            Self::OutDir(dir) => Some(dir.join(default_name)),
            Self::InTree(targets, _) => override_path(targets).clone(),
        }
    }
}

fn req_str(obj: &Json, key: &str, ctx: &str) -> Result<String, String> {
    match obj.get(key).and_then(Json::as_str) {
        Some(s) if !s.is_empty() => Ok(s.to_owned()),
        _ => Err(format!("missing or invalid non-empty string field {ctx}")),
    }
}

fn req_digest(obj: &Json, key: &str, ctx: &str) -> Result<String, String> {
    let digest = req_str(obj, key, ctx)?;
    if digest.len() != 64
        || !digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(format!(
            "invalid SHA-256 digest in {ctx}: expected 64 lowercase hex digits"
        ));
    }
    Ok(digest)
}

fn validate_source_path(raw: &str, idx: usize) -> Result<PathBuf, String> {
    if raw.is_empty() {
        return Err(format!(
            "{} entry #{idx} `path` must not be empty",
            ProofField::Sources
        ));
    }
    let mut normalized = PathBuf::new();
    for comp in Path::new(raw).components() {
        match comp {
            Component::Normal(seg) => normalized.push(seg),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "unsafe {} entry #{idx} `path` `{raw}`: must be a relative path without `..`, root, or prefix components",
                    ProofField::Sources
                ));
            }
        }
    }
    if normalized.as_os_str().is_empty() {
        return Err(format!(
            "invalid {} entry #{idx} `path` `{raw}`: must name a file",
            ProofField::Sources
        ));
    }
    Ok(normalized)
}

pub fn protocols_json(protocols: &[ProtocolProofRecord]) -> Json {
    Json::Array(
        protocols
            .iter()
            .map(|p| {
                let invariants = p
                    .invariants
                    .iter()
                    .map(|inv| {
                        Json::Object(vec![
                            ("name".into(), Json::String(inv.name.clone())),
                            ("bmc".into(), Json::String(inv.bmc.clone())),
                            ("inductive".into(), Json::String(inv.inductive.clone())),
                        ])
                    })
                    .collect();
                Json::Object(vec![
                    ("unit".into(), Json::String(p.unit.clone())),
                    ("name".into(), Json::String(p.name.clone())),
                    ("bound".into(), Json::Number(p.bound.into())),
                    ("solver".into(), Json::String(p.solver.clone())),
                    ("logic".into(), Json::String(p.logic.clone())),
                    ("inductive".into(), Json::Bool(p.inductive)),
                    ("invariants".into(), Json::Array(invariants)),
                ])
            })
            .collect(),
    )
}

fn parse_protocols(root: &Json) -> Result<Vec<ProtocolProofRecord>, String> {
    let Some(value) = root.get(ProofField::Protocols.as_str()) else {
        return Ok(Vec::new());
    };
    let items = value
        .as_array()
        .filter(|a| !a.is_empty())
        .ok_or("protocols must be a non-empty array")?;
    let mut records = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let ctx = format!("protocols[{idx}]");
        let field = |key: &str| req_str(item, key, &format!("{ctx}.{key}"));
        let unit = field("unit")?;
        let name = field("name")?;
        let solver = field("solver")?;
        if !matches!(solver.as_str(), "z3" | "bitwuzla") {
            return Err(format!("invalid {ctx}.solver `{solver}`"));
        }
        let bound = item
            .get("bound")
            .and_then(Json::as_u64)
            .and_then(|n| u32::try_from(n).ok())
            .filter(|n| *n > 0)
            .ok_or_else(|| format!("{ctx}.bound must be a positive u32"))?;
        let logic = field("logic")?;
        if !matches!(logic.as_str(), "QF_LIA" | "QF_NIA" | "QF_BV") {
            return Err(format!("invalid {ctx}.logic"));
        }
        let Some(&Json::Bool(inductive)) = item.get("inductive") else {
            return Err(format!("{ctx}.inductive must be boolean"));
        };
        let entries = item
            .get("invariants")
            .and_then(Json::as_array)
            .filter(|a| !a.is_empty())
            .ok_or_else(|| format!("{ctx}.invariants must be a non-empty array"))?;
        let mut invariants = Vec::with_capacity(entries.len());
        for (i, inv) in entries.iter().enumerate() {
            let ctx = format!("{ctx}.invariants[{i}]");
            let name = req_str(inv, "name", &format!("{ctx}.name"))?;
            let bmc = req_str(inv, "bmc", &format!("{ctx}.bmc"))?;
            let status = req_str(inv, "inductive", &format!("{ctx}.inductive"))?;
            if bmc != "unsat"
                || !matches!(status.as_str(), "unsat" | "sat" | "unknown")
                || (inductive && status != "unsat")
            {
                return Err(format!("invalid or inconsistent proof status for {ctx}"));
            }
            invariants.push(ProtocolInvariantProof {
                name,
                bmc,
                inductive: status,
            });
        }
        records.push(ProtocolProofRecord {
            unit,
            name,
            bound,
            solver,
            logic,
            inductive,
            invariants,
        });
    }
    Ok(records)
}

fn parse_contracts(root: &Json) -> Result<Vec<(String, String)>, String> {
    let Some(value) = root.get(ProofField::Contracts.as_str()) else {
        return Ok(Vec::new());
    };
    let items = value
        .as_array()
        .filter(|a| !a.is_empty())
        .ok_or("contracts must be a non-empty array")?;
    let mut entries: Vec<(String, String)> = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!("contracts entry #{idx} must be a JSON object"));
        }
        let path = req_str(item, "path", &format!("contracts entry #{idx} `path`"))?;
        validate_source_path(&path, idx)?;
        let sha = req_digest(item, "sha256", &format!("contracts entry #{idx} `sha256`"))?;
        if let Some((prev_path, _)) = entries.last()
            && prev_path.as_str() >= path.as_str()
        {
            return Err(format!(
                "contracts entries must be sorted by unique `path` (entry #{idx} `{path}`)"
            ));
        }
        entries.push((path, sha));
    }
    Ok(entries)
}

fn parse_extern_inputs(root: &Json) -> Result<Vec<(String, String)>, String> {
    let Some(value) = root.get("extern_inputs") else {
        return Ok(Vec::new());
    };
    let items = value.as_array().ok_or("extern_inputs must be an array")?;
    let mut entries: Vec<(String, String)> = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!("extern_inputs entry #{idx} must be a JSON object"));
        }
        let path = req_str(item, "path", &format!("extern_inputs entry #{idx} `path`"))?;
        let normalized = validate_source_path(&path, idx)?;
        if normalized.components().count() != 1 {
            return Err(format!(
                "extern_inputs entry #{idx} `path` `{path}` must be a bare filename"
            ));
        }
        let sha = req_digest(
            item,
            "sha256",
            &format!("extern_inputs entry #{idx} `sha256`"),
        )?;
        if let Some((prev_path, _)) = entries.last()
            && prev_path.as_str() >= path.as_str()
        {
            return Err(format!(
                "extern_inputs entries must be sorted by unique `path` (entry #{idx} `{path}`)"
            ));
        }
        entries.push((path, sha));
    }
    Ok(entries)
}

fn parse_extern_bindings(root: &Json) -> Result<Vec<ExternBinding>, String> {
    let Some(value) = root.get("extern_bindings") else {
        return Ok(Vec::new());
    };
    let items = value.as_array().ok_or("extern_bindings must be an array")?;
    let mut entries = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!(
                "extern_bindings entry #{idx} must be a JSON object"
            ));
        }
        let op = req_str(item, "op", &format!("extern_bindings[{idx}].op"))?;
        let c_symbol = req_str(
            item,
            "c_symbol",
            &format!("extern_bindings[{idx}].c_symbol"),
        )?;
        let command = match item.get("command") {
            None => None,
            Some(Json::String(s)) if !s.is_empty() => Some(s.clone()),
            Some(_) => {
                return Err(format!(
                    "invalid or empty string field extern_bindings[{idx}].command"
                ));
            }
        };
        let boundary_rules = item
            .get("boundary_rules")
            .and_then(Json::as_u64)
            .ok_or_else(|| format!("extern_bindings[{idx}].boundary_rules must be a u64"))?;
        entries.push(ExternBinding {
            op,
            c_symbol,
            command,
            boundary_rules,
        });
    }
    Ok(entries)
}

pub fn parse_proof(text: &str) -> Result<ProofChain, String> {
    let root = parse_json(text)?;
    if root.as_object().is_none() {
        return Err("proof root must be a JSON object".to_string());
    }
    match root.get("schema").and_then(Json::as_str) {
        Some(PROOF_SCHEMA) => {}
        Some(other) => {
            return Err(format!(
                "unsupported schema `{other}` (expected `{PROOF_SCHEMA}`)"
            ));
        }
        None => return Err("missing or non-string field `schema`".to_string()),
    }
    let backend = match root
        .get(ProofField::Backend.as_str())
        .and_then(Json::as_str)
    {
        Some(b) if VALID_BACKENDS.contains(&b) => b.to_owned(),
        Some(other) => {
            return Err(format!(
                "invalid {} value `{other}` (expected one of {})",
                ProofField::Backend,
                VALID_BACKENDS.join(", ")
            ));
        }
        None => {
            return Err(format!(
                "missing or non-string field {}",
                ProofField::Backend
            ));
        }
    };
    let compiler = match root
        .get(ProofField::Compiler.as_str())
        .and_then(Json::as_str)
    {
        Some(c) if !c.trim().is_empty() => c.to_owned(),
        _ => {
            return Err(format!(
                "missing or empty string field {}",
                ProofField::Compiler
            ));
        }
    };
    let items = root
        .get(ProofField::Sources.as_str())
        .and_then(Json::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| format!("missing or empty array field {}", ProofField::Sources))?;
    let mut sources = Vec::with_capacity(items.len());
    let mut seen_paths = BTreeSet::new();
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!(
                "{} entry #{idx} must be a JSON object",
                ProofField::Sources
            ));
        }
        let path = req_str(
            item,
            "path",
            &format!("{} entry #{idx} `path`", ProofField::Sources),
        )?;
        let normalized = validate_source_path(&path, idx)?;
        if !seen_paths.insert(normalized) {
            return Err(format!(
                "duplicate {} entry `path` `{path}`",
                ProofField::Sources
            ));
        }
        let sha = req_digest(
            item,
            "sha256",
            &format!("{} entry #{idx} `sha256`", ProofField::Sources),
        )?;
        sources.push((path, sha));
    }
    let req_field = |f: ProofField| req_digest(&root, f.as_str(), &f.to_string());
    let canonical_ir_sha256 = req_field(ProofField::CanonicalIr)?;
    let verify_llvm_ir_sha256 = req_field(ProofField::VerifyLlvmIr)?;
    let release_llvm_ir_sha256 = req_field(ProofField::ReleaseLlvmIr)?;
    let native_archive_sha256 = if backend == "inproc-eval-smt" {
        match root.get(ProofField::NativeArchive.as_str()) {
            Some(_) => req_field(ProofField::NativeArchive)?,
            None => String::new(),
        }
    } else {
        req_field(ProofField::NativeArchive)?
    };
    let verified_cases = root
        .get(ProofField::VerifiedCases.as_str())
        .and_then(Json::as_u64)
        .ok_or_else(|| format!("missing or non-integer field {}", ProofField::VerifiedCases))?;
    let opt_field = |f: ProofField| root.get(f.as_str()).map(|_| req_field(f)).transpose();
    let header_sha256 = opt_field(ProofField::Header)?;
    let rust_sha256 = opt_field(ProofField::RustModule)?;
    let go_package = match root.get("go_package") {
        None => None,
        Some(Json::String(s)) => {
            validate_go_package_name(s)?;
            Some(s.clone())
        }
        Some(_) => return Err("invalid or non-string field `go_package`".to_string()),
    };
    let go_sha256 = opt_field(ProofField::GoModule)?;
    let ts_sha256 = opt_field(ProofField::TsModule)?;
    let py_sha256 = opt_field(ProofField::PyModule)?;
    // Target selection is a build option, not derivable from the Cairn source.
    // Never infer an empty selection from missing digests or missing files.
    let targets = root
        .get("emitted_targets")
        .and_then(Json::as_array)
        .ok_or("missing or invalid `emitted_targets` (rebuild pre-manifest proofs)")?;
    let mut declared = BTreeSet::new();
    for target in targets {
        match target.as_str() {
            Some(t @ ("rust" | "go" | "ts" | "py")) if declared.insert(t) => (),
            _ => return Err("unknown or duplicate entry in `emitted_targets`".into()),
        }
    }
    for (target, digest, field) in [
        ("rust", &rust_sha256, ProofField::RustModule),
        ("go", &go_sha256, ProofField::GoModule),
        ("ts", &ts_sha256, ProofField::TsModule),
        ("py", &py_sha256, ProofField::PyModule),
    ] {
        if declared.contains(target) != digest.is_some() {
            return Err(format!("`emitted_targets` inconsistent with {field}"));
        }
    }
    if go_sha256.is_some() != go_package.is_some() {
        return Err("Go target requires both `go_sha256` and `go_package`".into());
    }
    let extern_policy = match root.get(ProofField::ExternPolicy.as_str()) {
        None => None,
        Some(Json::String(s)) if s == ExternPolicy::RequireReal.as_str() => {
            Some(ExternPolicy::RequireReal)
        }
        Some(Json::String(s)) if s == ExternPolicy::AllowStubs.as_str() => {
            Some(ExternPolicy::AllowStubs)
        }
        Some(Json::String(other)) => {
            return Err(format!(
                "invalid {} value `{other}` (expected `{}` or `{}`)",
                ProofField::ExternPolicy,
                ExternPolicy::RequireReal.as_str(),
                ExternPolicy::AllowStubs.as_str()
            ));
        }
        Some(_) => return Err(format!("non-string field {}", ProofField::ExternPolicy)),
    };
    let extern_stubbed = match root.get("extern_stubbed") {
        None => Vec::new(),
        Some(Json::Array(arr)) => {
            let mut stubbed = Vec::with_capacity(arr.len());
            for (idx, item) in arr.iter().enumerate() {
                match item.as_str() {
                    Some(s) if !s.is_empty() => stubbed.push(s.to_owned()),
                    _ => {
                        return Err(format!(
                            "invalid or empty string in `extern_stubbed` entry #{idx}"
                        ));
                    }
                }
            }
            stubbed
        }
        Some(_) => return Err("non-array field `extern_stubbed`".to_string()),
    };
    if extern_policy == Some(ExternPolicy::RequireReal) && !extern_stubbed.is_empty() {
        return Err(format!(
            "inconsistent {}: `{}` cannot have non-empty `extern_stubbed`",
            ProofField::ExternPolicy,
            ExternPolicy::RequireReal.as_str()
        ));
    }
    let extern_inputs = parse_extern_inputs(&root)?;
    let extern_bindings = parse_extern_bindings(&root)?;
    Ok(ProofChain {
        protocols: parse_protocols(&root)?,
        sources,
        contracts: parse_contracts(&root)?,
        backend,
        compiler,
        canonical_ir_sha256,
        verify_llvm_ir_sha256,
        release_llvm_ir_sha256,
        native_archive_sha256,
        verified_cases,
        header_sha256,
        rust_sha256,
        go_package,
        go_sha256,
        ts_sha256,
        py_sha256,
        extern_policy,
        extern_stubbed,
        extern_inputs,
        extern_bindings,
        has_stub_list: root.get("extern_stubbed").is_some(),
    })
}

fn domain_case_count(domain: &Domain) -> Option<u64> {
    match domain {
        Domain::Exhaustive { variants } => u64::try_from(*variants).ok(),
        Domain::Representatives { values } => u64::try_from(values.len()).ok(),
        Domain::Representatives64 { values } => u64::try_from(values.len()).ok(),
        Domain::Product { fields } => fields.iter().try_fold(1u64, |acc, (_, fdom)| {
            acc.checked_mul(domain_case_count(fdom)?)
        }),
    }
}

pub(crate) fn try_expected_verified_cases(prog: &ResolvedProgram) -> Option<u64> {
    let mut total = 0u64;
    for unit in &prog.units {
        for op in &unit.ops {
            let domains = op_param_domains(prog, unit, op);
            let op_cases = domains.iter().try_fold(1u64, |acc, pd| {
                acc.checked_mul(domain_case_count(&pd.domain)?)
            })?;
            total = total.checked_add(op_cases)?;
        }
    }
    Some(total)
}

pub fn expected_verified_cases(prog: &ResolvedProgram) -> u64 {
    try_expected_verified_cases(prog).expect("expected verified case count overflowed u64")
}

/// Maximum size of any proof/source/artifact/extern input read by the
/// independent verifier. Prevents accidental or adversarial OOM from huge
/// files or special devices.
const MAX_PROOF_INPUT_BYTES: u64 = 64 * 1024 * 1024;

/// Read a regular file without following symlinks, rejecting FIFOs, sockets,
/// devices, and oversized inputs before opening/reading them.
fn read_regular_bytes(path: &Path, max_bytes: u64) -> Result<Result<Vec<u8>, ProofStatus>, String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => {
            return Ok(Err(ProofStatus::MissingArtifact {
                path: path.display().to_string(),
            }));
        }
        Err(e) => return Err(format!("failed to inspect `{}`: {e}", path.display())),
    };
    if meta.file_type().is_symlink() {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!("refusing to follow symlink `{}`", path.display()),
        }));
    }
    if !meta.file_type().is_file() {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!(
                "refusing to read non-regular file `{}` (FIFO/device/socket/directory)",
                path.display()
            ),
        }));
    }
    if meta.len() > max_bytes {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!(
                "file `{}` is {} bytes, exceeding maximum allowed size {max_bytes} bytes",
                path.display(),
                meta.len()
            ),
        }));
    }
    #[cfg(unix)]
    let opened = {
        use std::os::unix::fs::OpenOptionsExt;
        fs::OpenOptions::new()
            .read(true)
            .custom_flags(nofollow_nonblock_flags())
            .open(path)
    };
    #[cfg(not(unix))]
    let opened = fs::File::open(path);
    let file = match opened {
        Ok(f) => f,
        Err(e) if e.kind() == ErrorKind::NotFound => {
            return Ok(Err(ProofStatus::MissingArtifact {
                path: path.display().to_string(),
            }));
        }
        Err(e) => return Err(format!("failed to open `{}`: {e}", path.display())),
    };
    let fmeta = file
        .metadata()
        .map_err(|e| format!("failed to inspect opened `{}`: {e}", path.display()))?;
    if !fmeta.file_type().is_file() {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!(
                "refusing to read non-regular opened file `{}`",
                path.display()
            ),
        }));
    }
    if fmeta.len() > max_bytes {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!(
                "file `{}` exceeds maximum allowed size {max_bytes} bytes",
                path.display()
            ),
        }));
    }
    let mut bytes = Vec::new();
    file.take(max_bytes + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    if bytes.len() as u64 > max_bytes {
        return Ok(Err(ProofStatus::Malformed {
            reason: format!(
                "file `{}` grew beyond maximum allowed size {max_bytes} bytes",
                path.display()
            ),
        }));
    }
    Ok(Ok(bytes))
}

fn read_bytes(path: &Path) -> Result<Result<Vec<u8>, ProofStatus>, String> {
    read_regular_bytes(path, MAX_PROOF_INPUT_BYTES)
}

fn check_digest(field: ProofField, expected: &str, actual: String) -> Option<ProofStatus> {
    (actual != expected).then(|| ProofStatus::DigestMismatch {
        field,
        expected: expected.to_owned(),
        actual,
    })
}

fn check_file_digest(
    path: &Path,
    field: ProofField,
    expected: &str,
) -> Result<Option<ProofStatus>, String> {
    match read_bytes(path)? {
        Err(missing) => Ok(Some(missing)),
        Ok(bytes) => Ok(check_digest(field, expected, sha256_hex(&bytes))),
    }
}

fn record_file_digest(
    path: &Path,
    field: ProofField,
    expected: &str,
    slot: &mut Option<ProofStatus>,
) -> Result<Option<ProofStatus>, String> {
    match check_file_digest(path, field, expected)? {
        Some(missing @ ProofStatus::MissingArtifact { .. }) => Ok(Some(missing)),
        Some(mismatch) => {
            slot.get_or_insert(mismatch);
            Ok(None)
        }
        None => Ok(None),
    }
}

fn format_proof_status_error(status: ProofStatus, prefix: &str) -> String {
    match status {
        ProofStatus::MissingArtifact { path } => format!("{prefix} missing artifact `{path}`"),
        ProofStatus::DigestMismatch {
            field,
            expected,
            actual,
        } => {
            format!("{prefix} digest mismatch on {field}: expected {expected}, actual {actual}")
        }
        ProofStatus::Malformed { reason } => format!("{prefix} malformed: {reason}"),
        ProofStatus::Valid { .. } => unreachable!("valid status is not an error"),
    }
}

pub fn verify_proof(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
) -> Result<ProofStatus, String> {
    verify_proof_with_policy(proof_path, out_dir, source_root, ExternPolicy::AllowStubs)
}

pub fn verify_proof_with_policy(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> Result<ProofStatus, String> {
    verify_proof_with_chain(proof_path, out_dir, source_root, policy).map(|(status, _)| status)
}

/// Return the same proof snapshot used for verification to reporting callers.
pub fn verify_proof_with_chain(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> Result<(ProofStatus, Option<ProofChain>), String> {
    verify_proof_with_pin(proof_path, out_dir, source_root, policy, None)
}

/// Pin the exact manifest bytes to a digest obtained independently of the
/// bundle. Hash and parse the same read; a second open could verify other bytes.
pub fn verify_proof_with_pin(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
    trusted_sha256: Option<&str>,
) -> Result<(ProofStatus, Option<ProofChain>), String> {
    verify_proof_with_targets_chain(
        proof_path,
        Some(out_dir),
        source_root,
        policy,
        trusted_sha256,
        None,
    )
}

pub fn verify_proof_with_targets(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    proof_sha256: Option<&str>,
    targets: Option<&TargetArtifactOverrides>,
) -> Result<ProofStatus, String> {
    verify_proof_with_targets_chain(
        proof_path,
        out_dir,
        source_root,
        policy,
        proof_sha256,
        targets,
    )
    .map(|(status, _)| status)
}

pub fn verify_proof_with_targets_chain(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    proof_sha256: Option<&str>,
    targets: Option<&TargetArtifactOverrides>,
) -> Result<(ProofStatus, Option<ProofChain>), String> {
    verify_proof_with_options(
        proof_path,
        out_dir,
        source_root,
        policy,
        proof_sha256,
        targets,
        false,
    )
}

pub fn verify_proof_with_options(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    proof_sha256: Option<&str>,
    targets: Option<&TargetArtifactOverrides>,
    strict_targets: bool,
) -> Result<(ProofStatus, Option<ProofChain>), String> {
    verify_proof_inner(
        proof_path,
        out_dir,
        source_root,
        policy,
        proof_sha256,
        targets,
        strict_targets,
    )
    .map(|(status, chain, _)| (status, chain))
}

fn verify_proof_inner(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    trusted_sha256: Option<&str>,
    targets: Option<&TargetArtifactOverrides>,
    strict_targets: bool,
) -> Result<(ProofStatus, Option<ProofChain>, Option<ResolvedProgram>), String> {
    let scope = match (out_dir, targets.filter(|t| !t.is_empty())) {
        (Some(dir), None) => ArtifactScope::OutDir(dir),
        (None, Some(overrides)) => ArtifactScope::InTree(overrides, strict_targets),
        (Some(_), Some(_)) => {
            return Ok((
                ProofStatus::Malformed {
                    reason: "cannot combine out_dir with explicit target artifact overrides"
                        .to_owned(),
                },
                None,
                None,
            ));
        }
        (None, None) => {
            return Ok((
                ProofStatus::Malformed {
                    reason: "either out_dir or at least one explicit target artifact override is required"
                        .to_owned(),
                },
                None,
                None,
            ));
        }
    };
    let proof_bytes = match read_bytes(proof_path)? {
        Ok(bytes) => bytes,
        Err(missing) => return Ok((missing, None, None)),
    };
    if let Some(pin) = trusted_sha256
        && let Some(status) = check_digest(ProofField::ProofDigest, pin, sha256_hex(&proof_bytes))
    {
        return Ok((status, None, None));
    }
    let proof_text = match String::from_utf8(proof_bytes) {
        Ok(s) => s,
        Err(e) => {
            return Ok((
                ProofStatus::Malformed {
                    reason: format!("proof file is not valid UTF-8: {e}"),
                },
                None,
                None,
            ));
        }
    };
    let chain = match parse_proof(&proof_text) {
        Ok(chain) => chain,
        Err(reason) => return Ok((ProofStatus::Malformed { reason }, None, None)),
    };
    let mut units = match read_verified_sources(&chain, source_root)? {
        Ok(units) => units,
        Err(status) => return Ok((status, Some(chain), None)),
    };
    if !chain.contracts.is_empty() {
        let contracts = match read_verified_contracts(&chain, source_root)? {
            Ok(contracts) => contracts,
            Err(status) => return Ok((status, Some(chain), None)),
        };
        if let Err(reason) = crate::check::apply_contracts(&mut units, &contracts) {
            return Ok((ProofStatus::Malformed { reason }, Some(chain), None));
        }
    }
    let prog = check_program(units)?;
    let status = verify_chain(&chain, &prog, proof_path, scope, source_root, policy)?;
    Ok((status, Some(chain), Some(prog)))
}

/// Parse the same source bytes that passed the digest check (no second open).
fn read_verified_sources(
    chain: &ProofChain,
    root: &Path,
) -> Result<Result<Vec<Unit>, ProofStatus>, String> {
    let mut units = Vec::with_capacity(chain.sources.len());
    let mut names = BTreeSet::new();
    for (path, expected) in &chain.sources {
        let full = root.join(path);
        if !names.insert(Path::new(path).file_name()) {
            return Ok(Err(ProofStatus::Malformed {
                reason: format!("duplicate source filename `{path}`"),
            }));
        }
        let bytes = match read_bytes(&full)? {
            Ok(bytes) => bytes,
            Err(status) => return Ok(Err(status)),
        };
        let canon_root = fs::canonicalize(root)
            .map_err(|e| format!("failed to resolve source root `{}`: {e}", root.display()))?;
        let canon_full = fs::canonicalize(&full)
            .map_err(|e| format!("failed to resolve source `{}`: {e}", full.display()))?;
        if !canon_full.starts_with(&canon_root) {
            return Ok(Err(ProofStatus::Malformed {
                reason: format!(
                    "source `{path}` resolves to `{}` outside source root `{}`",
                    canon_full.display(),
                    canon_root.display()
                ),
            }));
        }
        if let Some(status) = check_digest(ProofField::Sources, expected, sha256_hex(&bytes)) {
            return Ok(Err(status));
        }
        let text = std::str::from_utf8(&bytes).map_err(|e| format!("{path}: {e}"))?;
        units.push(crate::parser::parse_unit(text).map_err(|e| format!("{path}: {e}"))?);
    }
    Ok(Ok(units))
}

/// Parse contract files bound by the proof, enforcing SHA-256 and source root.
fn read_verified_contracts(
    chain: &ProofChain,
    root: &Path,
) -> Result<Result<Vec<Unit>, ProofStatus>, String> {
    let mut units = Vec::with_capacity(chain.contracts.len());
    let canon_root = fs::canonicalize(root)
        .map_err(|e| format!("failed to resolve source root `{}`: {e}", root.display()))?;
    for (path, expected) in &chain.contracts {
        let full = root.join(path);
        let bytes = match read_bytes(&full)? {
            Ok(bytes) => bytes,
            Err(status) => return Ok(Err(status)),
        };
        let canon_full = fs::canonicalize(&full)
            .map_err(|e| format!("failed to resolve contract `{}`: {e}", full.display()))?;
        if !canon_full.starts_with(&canon_root) {
            return Ok(Err(ProofStatus::Malformed {
                reason: format!(
                    "contract `{path}` resolves to `{}` outside source root `{}`",
                    canon_full.display(),
                    canon_root.display()
                ),
            }));
        }
        if let Some(status) = check_digest(ProofField::Contracts, expected, sha256_hex(&bytes)) {
            return Ok(Err(status));
        }
        let text = std::str::from_utf8(&bytes).map_err(|e| format!("{path}: {e}"))?;
        units.push(crate::parser::parse_contract_unit(text).map_err(|e| format!("{path}: {e}"))?);
    }
    Ok(Ok(units))
}

fn expected_extern_bindings(prog: &ResolvedProgram) -> Vec<ExternBinding> {
    let mut out = Vec::new();
    for unit in &prog.units {
        for op in &unit.ops {
            let q = format!("{}.{}", unit.name, op.name);
            let boundary_rules = op.rules.len() as u64;
            match &op.body {
                OpBody::ExternC { symbol } => out.push(ExternBinding {
                    op: q,
                    c_symbol: symbol.clone(),
                    command: None,
                    boundary_rules,
                }),
                OpBody::ExternExec { command } => out.push(ExternBinding {
                    op: q.clone(),
                    c_symbol: prog.c_symbols[&q].clone(),
                    command: Some(command.clone()),
                    boundary_rules,
                }),
                OpBody::Native(_) => {}
            }
        }
    }
    out
}

fn protocol_semantics_match(
    rebuilt: &[ProtocolProofRecord],
    recorded: &[ProtocolProofRecord],
) -> bool {
    rebuilt.len() == recorded.len()
        && rebuilt.iter().zip(recorded).all(|(a, b)| {
            a.unit == b.unit
                && a.name == b.name
                && a.bound == b.bound
                && a.solver == b.solver
                && a.logic == b.logic
                && a.inductive == b.inductive
                && a.invariants.len() == b.invariants.len()
                && a.invariants
                    .iter()
                    .zip(&b.invariants)
                    .all(|(x, y)| x.name == y.name && x.bmc == y.bmc && x.inductive == y.inductive)
        })
}

fn strip_c_comments_and_strings(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }
        if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            if i + 1 < b.len() {
                out.push(b' ');
                out.push(b' ');
                i += 2;
            } else {
                i = b.len();
            }
            continue;
        }
        if b[i] == b'"' || b[i] == b'\'' {
            let quote = b[i];
            out.push(b' ');
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    out.push(b' ');
                    i += 1;
                    if i < b.len() {
                        out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                        i += 1;
                    }
                    continue;
                }
                if b[i] == quote {
                    out.push(b' ');
                    i += 1;
                    break;
                }
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            continue;
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// True for horizontal C whitespace characters accepted before/inside a
/// preprocessor directive (form-feed and vertical tab included).
fn is_c_hspace(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | 0x0b | 0x0c)
}

/// Length of a C newline sequence at `i` (`\r\n`, `\n`, or bare `\r`).
fn c_newline_len(bytes: &[u8], i: usize) -> Option<usize> {
    match bytes.get(i)? {
        b'\n' => Some(1),
        b'\r' => Some(if bytes.get(i + 1) == Some(&b'\n') {
            2
        } else {
            1
        }),
        _ => None,
    }
}

fn c_err<T>(m: &str) -> Result<T, String> {
    Err(m.to_string())
}

/// Unified fail-closed C preprocessor directive scanner shared by the proof
/// verifier and the semantic C interpreter. Only the four pure standard system
/// header `#include <...>` directives are accepted; every other directive,
/// comment-adjacent `#/*...*/include`, `%:` digraph, and backslash line
/// splice fails closed. Comments, strings, CR/LF endings, form-feed and
/// vertical tab are handled consistently.
pub(crate) fn validate_c_source_preprocessor(text: &str) -> Result<(), String> {
    let b = text.as_bytes();
    let (mut i, mut ls) = (0usize, true);
    while i < b.len() {
        let c = b[i];
        if c == b'\\' && matches!(b.get(i + 1), Some(b'\n' | b'\r')) {
            return c_err("backslash line continuation");
        }
        if let Some(n) = c_newline_len(b, i) {
            i += n;
            ls = true;
            continue;
        }
        if ls && is_c_hspace(c) {
            i += 1;
            continue;
        }
        if c == b'%' && b.get(i + 1) == Some(&b':') {
            return c_err("C `%:` digraph");
        }
        if ls && c == b'#' {
            let mut j = i + 1;
            while j < b.len() && is_c_hspace(b[j]) {
                j += 1;
            }
            if b.get(j) == Some(&b'/') && matches!(b.get(j + 1), Some(b'/') | Some(b'*')) {
                return c_err("comment-adjacent C directive");
            }
            let ds = j;
            while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                j += 1;
            }
            if &text[ds..j] != "include" {
                return c_err("unsupported C preprocessor directive");
            }
            let mut k = j;
            while k < b.len() && c_newline_len(b, k).is_none() {
                if b[k] == b'\\' && matches!(b.get(k + 1), Some(b'\n' | b'\r')) {
                    return c_err("backslash line continuation");
                }
                k += 1;
            }
            let r = text[j..k].trim_start_matches([' ', '\t', '\x0b', '\x0c']);
            if r.starts_with('"') {
                return c_err("quoted C include");
            }
            let Some(after) = r.strip_prefix('<') else {
                return c_err("malformed C include");
            };
            let Some(p) = after.find('>') else {
                return c_err("malformed C include");
            };
            if !matches!(
                &after[..p],
                "stdint.h" | "stdbool.h" | "stddef.h" | "limits.h"
            ) {
                return c_err("unsupported C system header");
            }
            let tb = &after.as_bytes()[p + 1..];
            let mut t = 0usize;
            loop {
                while t < tb.len() && is_c_hspace(tb[t]) {
                    t += 1;
                }
                if t == tb.len() {
                    break;
                }
                if tb[t] == b'/' && tb.get(t + 1) == Some(&b'/') {
                    break;
                }
                if tb[t] == b'/' && tb.get(t + 1) == Some(&b'*') {
                    let Some(q) = tb[t + 2..].windows(2).position(|w| w == b"*/") else {
                        return c_err("malformed C include");
                    };
                    t += q + 4;
                    continue;
                }
                return c_err("malformed C include");
            }
            i = k;
            ls = false;
            continue;
        }
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && c_newline_len(b, i).is_none() {
                if b[i] == b'\\' && matches!(b.get(i + 1), Some(b'\n' | b'\r')) {
                    return c_err("backslash line continuation");
                }
                i += 1;
            }
            continue;
        }
        if c == b'/' && b.get(i + 1) == Some(&b'*') {
            let mut closed = false;
            i += 2;
            while i < b.len() {
                if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                    i += 2;
                    closed = true;
                    break;
                }
                if b[i] == b'\\' && matches!(b.get(i + 1), Some(b'\n' | b'\r')) {
                    return c_err("backslash line continuation");
                }
                if let Some(n) = c_newline_len(b, i) {
                    i += n;
                } else {
                    i += 1;
                }
            }
            if !closed {
                return c_err("unterminated C comment");
            }
            ls = false;
            continue;
        }
        if c == b'#' {
            return c_err("stray C `#`");
        }
        if c == b'"' || c == b'\'' {
            let q = c;
            i += 1;
            let mut closed = false;
            while i < b.len() {
                if b[i] == b'\\' {
                    if matches!(b.get(i + 1), Some(b'\n' | b'\r')) {
                        return c_err("backslash line continuation");
                    }
                    i += 2;
                    continue;
                }
                if c_newline_len(b, i).is_some() {
                    return c_err("unterminated C literal");
                }
                if b[i] == q {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return c_err("unterminated C literal");
            }
            ls = false;
            continue;
        }
        ls = false;
        i += 1;
    }
    Ok(())
}

/// Blank out already-validated preprocessor directive lines in comment/string-stripped C text.
fn blank_preprocessor_lines(stripped: &str) -> String {
    let bytes = stripped.as_bytes();
    let mut out = String::with_capacity(stripped.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let start = i;
        while i < bytes.len() && !matches!(bytes[i], b'\n' | b'\r') {
            i += 1;
        }
        let line = &stripped[start..i];
        let mut j = 0usize;
        while j < line.len() && is_c_hspace(line.as_bytes()[j]) {
            j += 1;
        }
        if line.as_bytes().get(j) == Some(&b'#') {
            for _ in 0..line.len() {
                out.push(' ');
            }
        } else {
            out.push_str(line);
        }
        if i < bytes.len() {
            if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                out.push_str("\r\n");
                i += 2;
            } else {
                out.push(bytes[i] as char);
                i += 1;
            }
        }
    }
    out
}

fn prefix_has_static(prefix: &str) -> bool {
    let b = prefix.as_bytes();
    let is_start = |c: u8| c.is_ascii_alphabetic() || c == b'_';
    let is_ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = 0usize;
    while i < b.len() {
        if !is_start(b[i]) {
            i += 1;
            continue;
        }
        let start = i;
        while i < b.len() && is_ident(b[i]) {
            i += 1;
        }
        if &prefix[start..i] == "static" {
            return true;
        }
    }
    false
}

fn collect_text_defined_symbols(text: &str, out: &mut BTreeSet<String>) {
    let b = text.as_bytes();
    let is_start = |c: u8| c.is_ascii_alphabetic() || c == b'_';
    let is_ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = 0usize;
    let mut brace_depth = 0i32;
    let mut stmt_start = 0usize;
    while i < b.len() {
        if b[i] == b'{' {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if b[i] == b'}' {
            brace_depth -= 1;
            i += 1;
            if brace_depth <= 0 {
                brace_depth = 0;
                stmt_start = i;
            }
            continue;
        }
        if b[i] == b';' {
            i += 1;
            if brace_depth == 0 {
                stmt_start = i;
            }
            continue;
        }
        if !is_start(b[i]) {
            i += 1;
            continue;
        }
        let start = i;
        while i < b.len() && is_ident(b[i]) {
            i += 1;
        }
        if brace_depth != 0 || prefix_has_static(&text[stmt_start..start]) {
            continue;
        }
        let tok = &text[start..i];
        let mut j = i;
        while j < b.len() && b[j].is_ascii_whitespace() {
            j += 1;
        }
        // Assembly label definition: `sym:` (not `::`).
        if j < b.len() && b[j] == b':' && b.get(j + 1) != Some(&b':') {
            out.insert(tok.to_owned());
            continue;
        }
        // C function definition: `sym(<params>) { ... }` (not a prototype ending `;`).
        if j < b.len() && b[j] == b'(' {
            let mut depth = 0i32;
            let mut k = j;
            let mut closed = false;
            while k < b.len() {
                match b[k] {
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            k += 1;
                            closed = true;
                            break;
                        }
                    }
                    _ => {}
                }
                k += 1;
            }
            if closed {
                while k < b.len() && b[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < b.len() && b[k] == b'{' {
                    out.insert(tok.to_owned());
                    i = k;
                }
            }
        }
    }
}

fn collect_elf_defined_symbols(bytes: &[u8], out: &mut BTreeSet<String>) -> Option<()> {
    if bytes.len() < 52 || &bytes[..4] != b"\x7fELF" {
        return None;
    }
    let class = bytes[4];
    let data = bytes[5];
    if data != 1 && data != 2 {
        return None;
    }
    let le = data == 1;
    let rd16 = |off: usize| -> Option<u16> {
        let s = bytes.get(off..off.checked_add(2)?)?;
        Some(if le {
            u16::from_le_bytes([s[0], s[1]])
        } else {
            u16::from_be_bytes([s[0], s[1]])
        })
    };
    let rd32 = |off: usize| -> Option<u32> {
        let s = bytes.get(off..off.checked_add(4)?)?;
        Some(if le {
            u32::from_le_bytes([s[0], s[1], s[2], s[3]])
        } else {
            u32::from_be_bytes([s[0], s[1], s[2], s[3]])
        })
    };
    let rd64 = |off: usize| -> Option<u64> {
        let s = bytes.get(off..off.checked_add(8)?)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(s);
        Some(if le {
            u64::from_le_bytes(a)
        } else {
            u64::from_be_bytes(a)
        })
    };
    let (shoff, shentsize, shnum) = if class == 2 {
        (
            rd64(0x28)? as usize,
            rd16(0x3a)? as usize,
            rd16(0x3c)? as usize,
        )
    } else if class == 1 {
        (
            rd32(0x20)? as usize,
            rd16(0x2e)? as usize,
            rd16(0x30)? as usize,
        )
    } else {
        return None;
    };
    if shentsize == 0 || shnum == 0 {
        return None;
    }
    for idx in 0..shnum {
        let sh = shoff.checked_add(idx.checked_mul(shentsize)?)?;
        if sh
            .checked_add(shentsize)
            .is_none_or(|end| end > bytes.len())
        {
            return None;
        }
        let sh_type = rd32(sh.checked_add(4)?)?;
        if sh_type != 2 && sh_type != 11 {
            continue;
        }
        let (sh_offset, sh_size, sh_link, sh_entsize) = if class == 2 {
            (
                rd64(sh.checked_add(0x18)?)? as usize,
                rd64(sh.checked_add(0x20)?)? as usize,
                rd32(sh.checked_add(0x28)?)? as usize,
                rd64(sh.checked_add(0x38)?)? as usize,
            )
        } else {
            (
                rd32(sh.checked_add(0x10)?)? as usize,
                rd32(sh.checked_add(0x14)?)? as usize,
                rd32(sh.checked_add(0x18)?)? as usize,
                rd32(sh.checked_add(0x24)?)? as usize,
            )
        };
        if sh_entsize == 0 || sh_size > bytes.len() || sh_offset > bytes.len() {
            continue;
        }
        let Some(strsh) = sh_link
            .checked_mul(shentsize)
            .and_then(|x| shoff.checked_add(x))
        else {
            continue;
        };
        if strsh
            .checked_add(shentsize)
            .is_none_or(|end| end > bytes.len())
        {
            continue;
        }
        let (str_off, str_size) = if class == 2 {
            (
                rd64(strsh.checked_add(0x18)?)? as usize,
                rd64(strsh.checked_add(0x20)?)? as usize,
            )
        } else {
            (
                rd32(strsh.checked_add(0x10)?)? as usize,
                rd32(strsh.checked_add(0x14)?)? as usize,
            )
        };
        if str_off > bytes.len() || str_size > bytes.len() - str_off {
            continue;
        }
        let raw = &bytes[str_off..str_off + str_size];
        let count = sh_size / sh_entsize;
        for j in 0..count {
            let Some(entry) = sh_offset.checked_add(j.checked_mul(sh_entsize)?) else {
                continue;
            };
            if entry
                .checked_add(sh_entsize)
                .is_none_or(|end| end > bytes.len())
            {
                break;
            }
            let (st_info, st_shndx) = if class == 2 {
                (
                    *bytes.get(entry.checked_add(4)?)?,
                    rd16(entry.checked_add(6)?)? as usize,
                )
            } else {
                (
                    *bytes.get(entry.checked_add(12)?)?,
                    rd16(entry.checked_add(14)?)? as usize,
                )
            };
            let bind = st_info >> 4;
            if st_shndx == 0 || (bind != 1 && bind != 2) {
                continue;
            }
            let st_name = rd32(entry)? as usize;
            if st_name >= str_size {
                continue;
            }
            let Some(end) = raw[st_name..].iter().position(|&c| c == 0) else {
                continue;
            };
            if let Ok(name) = std::str::from_utf8(&raw[st_name..st_name + end])
                && !name.is_empty()
            {
                out.insert(name.to_owned());
            }
        }
    }
    Some(())
}

/// Preprocess/scan one extern input once and collect every defined global/weak
/// ELF symbol or top-level non-static C/asm symbol into `out`.
/// Returns `Err` when a UTF-8 C source violates the fail-closed preprocessor
/// allowlist.
pub(crate) fn collect_extern_defined_symbols(
    bytes: &[u8],
    out: &mut BTreeSet<String>,
) -> Result<(), String> {
    if bytes.starts_with(b"\x7fELF") {
        let _ = collect_elf_defined_symbols(bytes, out);
        return Ok(());
    }
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Ok(());
    };
    validate_c_source_preprocessor(text)?;
    let stripped = strip_c_comments_and_strings(text);
    let cleaned = blank_preprocessor_lines(&stripped);
    collect_text_defined_symbols(&cleaned, out);
    Ok(())
}

pub fn extern_symbol_defined_in_input(bytes: &[u8], sym: &str) -> bool {
    if sym.is_empty() {
        return false;
    }
    let mut defined = BTreeSet::new();
    collect_extern_defined_symbols(bytes, &mut defined).is_ok() && defined.contains(sym)
}

fn verify_emitted_target(
    expected: Option<&str>,
    disk_path: Option<PathBuf>,
    field: ProofField,
    mismatch_slot: &mut Option<ProofStatus>,
    emit: impl FnOnce() -> Result<String, String>,
) -> Result<Option<ProofStatus>, String> {
    let Some(expected) = expected else {
        return Ok(None);
    };
    let regen = match emit() {
        Ok(src) => src,
        Err(reason) => return Ok(Some(ProofStatus::Malformed { reason })),
    };
    if let Some(mismatch) = check_digest(field, expected, sha256_hex(regen.as_bytes())) {
        mismatch_slot.get_or_insert(mismatch);
    }
    if let Some(path) = disk_path {
        return record_file_digest(&path, field, expected, mismatch_slot);
    }
    Ok(None)
}

fn verify_chain(
    chain: &ProofChain,
    prog: &ResolvedProgram,
    proof_path: &Path,
    scope: ArtifactScope<'_>,
    source_root: &Path,
    policy: ExternPolicy,
) -> Result<ProofStatus, String> {
    let mut records = chain.protocols.iter();
    for unit in &prog.units {
        for proto in &unit.protocols {
            if !records.next().is_some_and(|p| {
                p.unit == unit.name
                    && p.name == proto.name
                    && p.bound == proto.bound
                    && p.invariants
                        .iter()
                        .map(|i| &i.name)
                        .eq(proto.invariants.iter().map(|i| &i.name))
            }) {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "protocols missing or mismatched declaration for {}.{}",
                        unit.name, proto.name
                    ),
                });
            }
        }
    }
    if records.next().is_some() {
        return Ok(ProofStatus::Malformed {
            reason: "unexpected extra protocols in proof".into(),
        });
    }
    let expected_bindings = expected_extern_bindings(prog);
    if chain.extern_bindings != expected_bindings {
        return Ok(ProofStatus::Malformed {
            reason: "extern_bindings missing or mismatched declared extern ops/rules".into(),
        });
    }
    let (mut ir_mismatch, mut header_mismatch, mut rust_mismatch, mut archive_mismatch) =
        (None, None, None, None);
    let (mut go_mismatch, mut ts_mismatch, mut py_mismatch) = (None, None, None);

    let (_, actual_ir) = emit_canonical_ir(prog);
    if let Some(mismatch) = check_digest(
        ProofField::CanonicalIr,
        &chain.canonical_ir_sha256,
        actual_ir,
    ) {
        ir_mismatch.get_or_insert(mismatch);
    }
    if let ArtifactScope::OutDir(out_dir) = scope
        && let Some(missing) = record_file_digest(
            &out_dir.join("cairn.ir.json"),
            ProofField::CanonicalIr,
            &chain.canonical_ir_sha256,
            &mut ir_mismatch,
        )?
    {
        return Ok(missing);
    }

    let regen_header = emit_c_header(prog);
    let regen_header_sha = sha256_hex(regen_header.as_bytes());
    if let Some(expected_header) = &chain.header_sha256
        && let Some(mismatch) = check_digest(
            ProofField::Header,
            expected_header,
            regen_header_sha.clone(),
        )
    {
        header_mismatch.get_or_insert(mismatch);
    }
    let expected_header_disk = chain.header_sha256.as_deref().unwrap_or(&regen_header_sha);
    if let Some(path) = scope.artifact_path("cairn.h", |t| &t.header)
        && let Some(missing) = record_file_digest(
            &path,
            ProofField::Header,
            expected_header_disk,
            &mut header_mismatch,
        )?
    {
        return Ok(missing);
    }
    match scope {
        ArtifactScope::OutDir(out_dir) => {
            for (file, digest) in [
                ("cairn_verified.rs", &chain.rust_sha256),
                ("cairn_verified.go", &chain.go_sha256),
                ("cairn_verified.ts", &chain.ts_sha256),
                ("cairn_verified.py", &chain.py_sha256),
            ] {
                if digest.is_none() {
                    match fs::symlink_metadata(out_dir.join(file)) {
                        Err(e) if e.kind() == ErrorKind::NotFound => (),
                        Err(e) => return Err(format!("cannot inspect {file}: {e}")),
                        Ok(_) => {
                            return Ok(ProofStatus::Malformed {
                                reason: format!("undeclared emitted file `{file}`"),
                            });
                        }
                    }
                }
            }
        }
        ArtifactScope::InTree(targets, strict_targets) => {
            let mut missing_strict = Vec::new();
            for (flag, path, expected, label) in [
                ("--rust", &targets.rust, &chain.rust_sha256, "rust"),
                ("--go", &targets.go, &chain.go_sha256, "go"),
                ("--ts", &targets.ts, &chain.ts_sha256, "ts"),
                ("--py", &targets.py, &chain.py_sha256, "py"),
            ] {
                if path.is_some() && expected.is_none() {
                    return Ok(ProofStatus::Malformed {
                        reason: format!(
                            "cannot verify `{flag}` target: proof does not seal emitted target `{label}`"
                        ),
                    });
                }
                if strict_targets && expected.is_some() && path.is_none() {
                    missing_strict.push(flag);
                }
            }
            if !missing_strict.is_empty() {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "strict target check failed: proof seals emitted target(s) missing explicit flag(s): {}",
                        missing_strict.join(", ")
                    ),
                });
            }
        }
    }
    if let Some(status) = verify_emitted_target(
        chain.rust_sha256.as_deref(),
        scope.artifact_path("cairn_verified.rs", |t| &t.rust),
        ProofField::RustModule,
        &mut rust_mismatch,
        || emit_rust_module(prog),
    )? {
        return Ok(status);
    }
    if let Some(status) = verify_emitted_target(
        chain.go_sha256.as_deref(),
        scope.artifact_path("cairn_verified.go", |t| &t.go),
        ProofField::GoModule,
        &mut go_mismatch,
        || {
            let pkg = chain.go_package.as_deref().unwrap_or(DEFAULT_GO_PACKAGE);
            emit_go_module(prog, pkg)
        },
    )? {
        return Ok(status);
    }
    if let Some(status) = verify_emitted_target(
        chain.ts_sha256.as_deref(),
        scope.artifact_path("cairn_verified.ts", |t| &t.ts),
        ProofField::TsModule,
        &mut ts_mismatch,
        || emit_ts_module(prog),
    )? {
        return Ok(status);
    }
    if let Some(status) = verify_emitted_target(
        chain.py_sha256.as_deref(),
        scope.artifact_path("cairn_verified.py", |t| &t.py),
        ProofField::PyModule,
        &mut py_mismatch,
        || emit_py_module(prog),
    )? {
        return Ok(status);
    }

    if let ArtifactScope::OutDir(out_dir) = scope
        && let Some(missing) = record_file_digest(
            &out_dir.join("verify.ll"),
            ProofField::VerifyLlvmIr,
            &chain.verify_llvm_ir_sha256,
            &mut ir_mismatch,
        )?
    {
        return Ok(missing);
    }
    if let Some(path) = scope.artifact_path("release.ll", |t| &t.release_ll)
        && let Some(missing) = record_file_digest(
            &path,
            ProofField::ReleaseLlvmIr,
            &chain.release_llvm_ir_sha256,
            &mut ir_mismatch,
        )?
    {
        return Ok(missing);
    }
    for (mode, field, expected) in [
        (
            EmitMode::Verify,
            ProofField::VerifyLlvmIr,
            &chain.verify_llvm_ir_sha256,
        ),
        (
            EmitMode::Release,
            ProofField::ReleaseLlvmIr,
            &chain.release_llvm_ir_sha256,
        ),
    ] {
        let regen = emit_llvm_ir(prog, mode);
        if let Some(mismatch) = check_digest(field, expected, sha256_hex(regen.as_bytes())) {
            ir_mismatch.get_or_insert(mismatch);
        }
    }
    if let ArtifactScope::OutDir(out_dir) = scope
        && chain.backend != "inproc-eval-smt"
        && let Some(missing) = record_file_digest(
            &out_dir.join("libcairn.a"),
            ProofField::NativeArchive,
            &chain.native_archive_sha256,
            &mut archive_mismatch,
        )?
    {
        return Ok(missing);
    }

    let Some(expected_cases) = try_expected_verified_cases(prog) else {
        return Ok(ProofStatus::Malformed {
            reason: "expected verified case count overflowed u64".to_owned(),
        });
    };
    if chain.verified_cases == 0 && expected_cases > 0 {
        return Ok(ProofStatus::Malformed {
            reason: format!(
                "invalid {} value 0 for program expecting {expected_cases} verified cases",
                ProofField::VerifiedCases.as_str()
            ),
        });
    }
    let cases_ok = chain.verified_cases == expected_cases;

    if prog
        .units
        .iter()
        .flat_map(|u| &u.ops)
        .any(|op| !matches!(op.body, OpBody::Native(_)))
        && (chain.extern_policy.is_none() || !chain.has_stub_list)
    {
        return Ok(ProofStatus::Malformed {
            reason: "extern declarations require both `extern_policy` and `extern_stubbed`".into(),
        });
    }
    let mut declared_externs: BTreeSet<&str> = BTreeSet::new();
    for unit in &prog.units {
        for op in &unit.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                declared_externs.insert(symbol.as_str());
            }
        }
    }
    for sym in &chain.extern_stubbed {
        if !declared_externs.contains(sym.as_str()) {
            return Ok(ProofStatus::Malformed {
                reason: format!(
                    "unknown stubbed symbol `{sym}` in `extern_stubbed` is not declared as `extern \"c\"`"
                ),
            });
        }
    }

    // Re-verify SMT rules and protocol BMC/induction proofs. Hash-only
    // consistency cannot detect forged rule bodies or forged protocol statuses
    // whose digests were recomputed, so fail closed when a solver is required
    // (including CAIRN_DISABLE_SMT=1 or an empty PATH) instead of skipping.
    let hashes_clean = ir_mismatch.is_none()
        && header_mismatch.is_none()
        && rust_mismatch.is_none()
        && go_mismatch.is_none()
        && ts_mismatch.is_none()
        && py_mismatch.is_none()
        && archive_mismatch.is_none();
    let needs_smt = prog.units.iter().any(|u| {
        u.ops
            .iter()
            .any(|op| !op.rules.is_empty() && crate::smt::op_is_smt_eligible(prog, u, op))
            || !u.protocols.is_empty()
    });
    if hashes_clean && needs_smt {
        let Some(solver) = crate::smt::find_smt_solver() else {
            return Ok(ProofStatus::Malformed {
                reason: "SMT re-verification required for rule-bearing native ops/protocols, but no SMT solver (`z3`/`bitwuzla`) is available (CAIRN_DISABLE_SMT/PATH); refusing to return VALID without semantic re-verification"
                    .into(),
            });
        };
        match crate::smt::verify_program_smt(prog, &solver) {
            Ok(report) => {
                if !protocol_semantics_match(&report.protocols, &chain.protocols) {
                    return Ok(ProofStatus::Malformed {
                        reason: "protocol proof records do not match re-verified SMT results"
                            .into(),
                    });
                }
            }
            Err(reason) => {
                return Ok(ProofStatus::Malformed {
                    reason: format!("SMT re-verification of rules/protocols failed: {reason}"),
                });
            }
        }
    }

    // Bind recorded `extern_inputs` digests to real files when present and
    // fail closed for `--require-real-externs` proofs of `extern "c"` programs.
    let require_real_chain = chain.extern_policy == Some(ExternPolicy::RequireReal);
    let (fallback_base, base_desc) = match scope {
        ArtifactScope::OutDir(out_dir) => (out_dir, "out dir"),
        ArtifactScope::InTree(_, _) => (
            proof_path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new(".")),
            "proof dir",
        ),
    };
    let mut extern_bases = vec![source_root];
    if fallback_base != source_root {
        extern_bases.push(fallback_base);
    }
    let mut resolved_inputs: Vec<Vec<u8>> = Vec::new();
    for (name, expected) in &chain.extern_inputs {
        let rel = validate_source_path(name, 0)?;
        let mut found: Option<(PathBuf, PathBuf)> = None;
        for &base in &extern_bases {
            let candidate = base.join(&rel);
            match fs::symlink_metadata(&candidate) {
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to inspect extern input `{}`: {e}",
                        candidate.display()
                    ));
                }
                Ok(meta) => {
                    if meta.file_type().is_symlink() {
                        return Ok(ProofStatus::Malformed {
                            reason: format!(
                                "refusing to follow symlink extern input `{name}` (`{}`)",
                                candidate.display()
                            ),
                        });
                    }
                    if !meta.file_type().is_file() {
                        return Ok(ProofStatus::Malformed {
                            reason: format!(
                                "refusing to read non-regular extern input `{name}` (`{}`)",
                                candidate.display()
                            ),
                        });
                    }
                    found = Some((base.to_path_buf(), candidate));
                    break;
                }
            }
        }
        let Some((base, path)) = found else {
            if require_real_chain && !declared_externs.is_empty() {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "require_real proof for `extern \"c\"` ops cannot resolve recorded extern input `{name}` under source root or {base_desc}"
                    ),
                });
            }
            continue;
        };
        let bytes = match read_regular_bytes(&path, MAX_PROOF_INPUT_BYTES)? {
            Ok(bytes) => bytes,
            Err(status) => return Ok(status),
        };
        if let (Ok(canon_base), Ok(canon_path)) = (fs::canonicalize(&base), fs::canonicalize(&path))
            && !canon_path.starts_with(&canon_base)
        {
            return Ok(ProofStatus::Malformed {
                reason: format!(
                    "extern input `{name}` resolves to `{}` outside base directory `{}`",
                    canon_path.display(),
                    canon_base.display()
                ),
            });
        }
        let actual = sha256_hex(&bytes);
        if actual != *expected {
            return Ok(ProofStatus::DigestMismatch {
                field: ProofField::ExternInputs,
                expected: expected.clone(),
                actual,
            });
        }
        resolved_inputs.push(bytes);
    }
    // Preprocess and index each bound extern input once.
    let mut defined_extern_symbols = BTreeSet::new();
    let mut first_include_err: Option<String> = None;
    for bytes in &resolved_inputs {
        if let Err(err) = collect_extern_defined_symbols(bytes, &mut defined_extern_symbols) {
            first_include_err.get_or_insert(err);
        }
    }
    // P0-6: an `extern_stubbed` declaration must never shadow a symbol that
    // is actually defined in a bound extern input (fail closed regardless of
    // the recorded extern policy).
    for sym in &chain.extern_stubbed {
        if defined_extern_symbols.contains(sym.as_str()) {
            return Ok(ProofStatus::Malformed {
                reason: format!(
                    "stubbed symbol `{sym}` in `extern_stubbed` is actually defined in a bound extern input"
                ),
            });
        }
    }
    // Fail closed on any bound C source with quoted/non-allowlisted includes
    // before symbol/coverage or semantic checks can ignore them.
    if let Some(err) = first_include_err {
        return Ok(ProofStatus::Malformed {
            reason: format!("unsupported C preprocessor include in extern input: {err}"),
        });
    }
    if require_real_chain && !declared_externs.is_empty() {
        if chain.extern_inputs.is_empty() {
            return Ok(ProofStatus::Malformed {
                reason: "require_real proof for `extern \"c\"` ops must bind non-empty `extern_inputs` digests".into(),
            });
        }
        for sym in &declared_externs {
            if !defined_extern_symbols.contains(*sym) {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "require_real proof does not bind declared extern symbol `{sym}` as a real C/asm definition or ELF symbol in any recorded extern input"
                    ),
                });
            }
        }
    }

    // Independently re-verify rules, runtime trace contracts, extern boundary
    // rules, and native ops calling extern callees over the same deterministic
    // representative domains used by the native verifier (in-process, zero
    // compiler spawns). Anything not coverable fails closed.
    if hashes_clean {
        let stubbed: BTreeSet<String> = chain.extern_stubbed.iter().cloned().collect();
        if let Err(reason) =
            crate::proof_semantics::verify_proof_semantics(prog, &stubbed, &resolved_inputs)
        {
            let reason = if reason.contains("semantic re-verification") {
                reason
            } else {
                format!("semantic re-verification failed: {reason}")
            };
            return Ok(ProofStatus::Malformed { reason });
        }
    }

    let kernel_policy = match policy {
        ExternPolicy::RequireReal => CairnKernelPolicyMode::RequireReal,
        ExternPolicy::AllowStubs => CairnKernelPolicyMode::AllowStubs,
    };
    let has_stubs =
        chain.extern_policy == Some(ExternPolicy::AllowStubs) || !chain.extern_stubbed.is_empty();
    let extern_ok =
        cairn_kernel_check_extern_policy(kernel_policy, !declared_externs.is_empty(), has_stubs);

    let emitted_sources_ok = rust_mismatch.is_none()
        && go_mismatch.is_none()
        && ts_mismatch.is_none()
        && py_mismatch.is_none();

    match cairn_kernel_decide_proof_verdict(
        ir_mismatch.is_none(),
        archive_mismatch.is_none(),
        header_mismatch.is_none(),
        emitted_sources_ok,
        extern_ok,
        cases_ok,
    ) {
        CairnKernelProofStatus::Verified => Ok(ProofStatus::Valid {
            verified_cases: chain.verified_cases,
            canonical_ir_sha256: chain.canonical_ir_sha256.clone(),
        }),
        CairnKernelProofStatus::TamperedHash => Ok(ir_mismatch
            .or(header_mismatch)
            .or(rust_mismatch)
            .or(go_mismatch)
            .or(ts_mismatch)
            .or(py_mismatch)
            .or(archive_mismatch)
            .unwrap_or_else(|| ProofStatus::Malformed {
                reason: "verified kernel reported tampered hash without mismatch detail".to_owned(),
            })),
        CairnKernelProofStatus::MissingArtifact => Ok(ProofStatus::MissingArtifact {
            path: proof_path.display().to_string(),
        }),
        CairnKernelProofStatus::ExternPolicyViolation => Ok(ProofStatus::DigestMismatch {
            field: ProofField::ExternPolicy,
            expected: ExternPolicy::RequireReal.as_str().to_owned(),
            actual: ExternPolicy::AllowStubs.as_str().to_owned(),
        }),
        CairnKernelProofStatus::CaseCountMismatch => Ok(ProofStatus::DigestMismatch {
            field: ProofField::VerifiedCases,
            expected: chain.verified_cases.to_string(),
            actual: expected_cases.to_string(),
        }),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelfVerifyReport {
    pub verified_cases: u64,
    pub backend: String,
    pub canonical_ir_sha256: String,
    pub header_sha256: String,
    pub release_llvm_ir_sha256: String,
    pub rust_sha256: String,
}

pub fn verify_self_bootstrap(spec_dir: &Path) -> Result<SelfVerifyReport, String> {
    let proof_path = spec_dir.join("cairn.proof.json");
    let proof_bytes = match read_bytes(&proof_path)? {
        Ok(bytes) => bytes,
        Err(missing) => return Err(format_proof_status_error(missing, "self-verify")),
    };
    let proof_text = String::from_utf8(proof_bytes)
        .map_err(|e| format!("self-verify malformed: proof file is not valid UTF-8: {e}"))?;
    let chain =
        parse_proof(&proof_text).map_err(|reason| format!("self-verify malformed: {reason}"))?;

    let expected_header = chain.header_sha256.clone().ok_or_else(|| {
        format!(
            "self-verify malformed: missing `{}`",
            ProofField::Header.as_str()
        )
    })?;
    let expected_rust = chain.rust_sha256.clone().ok_or_else(|| {
        format!(
            "self-verify malformed: missing `{}`",
            ProofField::RustModule.as_str()
        )
    })?;
    if !chain.sources.iter().any(|(p, _)| p == "kernel.ca") {
        return Err("self-verify malformed: `sources` must include `kernel.ca`".to_owned());
    }

    let units = read_verified_sources(&chain, spec_dir)?
        .map_err(|status| format_proof_status_error(status, "self-verify"))?;
    let prog = check_program(units)?;
    let (mut ir_mismatch, mut header_mismatch, mut rust_mismatch) = (None, None, None);

    let (_, actual_ir) = emit_canonical_ir(&prog);
    if let Some(mismatch) = check_digest(
        ProofField::CanonicalIr,
        &chain.canonical_ir_sha256,
        actual_ir,
    ) {
        ir_mismatch.get_or_insert(mismatch);
    }
    for (mode, field, expected) in [
        (
            EmitMode::Verify,
            ProofField::VerifyLlvmIr,
            &chain.verify_llvm_ir_sha256,
        ),
        (
            EmitMode::Release,
            ProofField::ReleaseLlvmIr,
            &chain.release_llvm_ir_sha256,
        ),
    ] {
        let regen = emit_llvm_ir(&prog, mode);
        if let Some(mismatch) = check_digest(field, expected, sha256_hex(regen.as_bytes())) {
            ir_mismatch.get_or_insert(mismatch);
        }
    }
    if let Some(missing) = record_file_digest(
        &spec_dir.join("cairn.release.ll"),
        ProofField::ReleaseLlvmIr,
        &chain.release_llvm_ir_sha256,
        &mut ir_mismatch,
    )? {
        return Err(format_proof_status_error(missing, "self-verify"));
    }

    let regen_header = emit_c_header(&prog);
    if let Some(mismatch) = check_digest(
        ProofField::Header,
        &expected_header,
        sha256_hex(regen_header.as_bytes()),
    ) {
        header_mismatch.get_or_insert(mismatch);
    }
    if let Some(missing) = record_file_digest(
        &spec_dir.join("cairn.h"),
        ProofField::Header,
        &expected_header,
        &mut header_mismatch,
    )? {
        return Err(format_proof_status_error(missing, "self-verify"));
    }

    let regen_rust = emit_rust_module(&prog)?;
    if let Some(mismatch) = check_digest(
        ProofField::RustModule,
        &expected_rust,
        sha256_hex(regen_rust.as_bytes()),
    ) {
        rust_mismatch.get_or_insert(mismatch);
    }
    if let Some(missing) = record_file_digest(
        &spec_dir.join("cairn_verified.rs"),
        ProofField::RustModule,
        &expected_rust,
        &mut rust_mismatch,
    )? {
        return Err(format_proof_status_error(missing, "self-verify"));
    }
    if let Some(mismatch) = check_digest(
        ProofField::RustModule,
        &expected_rust,
        embedded_kernel_sha256(),
    ) {
        rust_mismatch.get_or_insert(mismatch);
    }

    let invariant_cases = verify_kernel_invariants()?;
    let expected_cases = try_expected_verified_cases(&prog).ok_or_else(|| {
        "self-verify malformed: expected verified case count overflowed u64".to_owned()
    })?;
    let cases_ok =
        chain.verified_cases == expected_cases && chain.verified_cases == invariant_cases;

    let mut declared_externs: BTreeSet<&str> = BTreeSet::new();
    for unit in &prog.units {
        for op in &unit.ops {
            if let OpBody::ExternC { symbol } = &op.body {
                declared_externs.insert(symbol.as_str());
            }
        }
    }
    for sym in &chain.extern_stubbed {
        if !declared_externs.contains(sym.as_str()) {
            return Err(format!(
                "self-verify malformed: unknown stubbed symbol `{sym}` in `extern_stubbed`"
            ));
        }
    }
    let has_stubs =
        chain.extern_policy == Some(ExternPolicy::AllowStubs) || !chain.extern_stubbed.is_empty();
    let extern_ok = cairn_kernel_check_extern_policy(
        CairnKernelPolicyMode::RequireReal,
        !declared_externs.is_empty(),
        has_stubs,
    );

    match cairn_kernel_decide_proof_verdict(
        ir_mismatch.is_none(),
        true,
        header_mismatch.is_none(),
        rust_mismatch.is_none(),
        extern_ok,
        cases_ok,
    ) {
        CairnKernelProofStatus::Verified => Ok(SelfVerifyReport {
            verified_cases: chain.verified_cases,
            backend: chain.backend,
            canonical_ir_sha256: chain.canonical_ir_sha256,
            header_sha256: expected_header,
            release_llvm_ir_sha256: chain.release_llvm_ir_sha256,
            rust_sha256: expected_rust,
        }),
        CairnKernelProofStatus::TamperedHash => Err(format_proof_status_error(
            ir_mismatch
                .or(header_mismatch)
                .or(rust_mismatch)
                .unwrap_or_else(|| ProofStatus::Malformed {
                    reason: "verified kernel reported tampered hash without mismatch detail"
                        .to_owned(),
                }),
            "self-verify",
        )),
        CairnKernelProofStatus::MissingArtifact => Err(format!(
            "self-verify missing artifact under `{}`",
            spec_dir.display()
        )),
        CairnKernelProofStatus::ExternPolicyViolation => Err(format!(
            "self-verify digest mismatch on {}: expected {}, actual {}",
            ProofField::ExternPolicy,
            ExternPolicy::RequireReal.as_str(),
            ExternPolicy::AllowStubs.as_str(),
        )),
        CairnKernelProofStatus::CaseCountMismatch => Err(format!(
            "self-verify digest mismatch on {}: expected {}, actual {} (kernel invariants={invariant_cases})",
            ProofField::VerifiedCases,
            chain.verified_cases,
            expected_cases,
        )),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofSummary {
    pub schema: &'static str,
    pub verified_ok: bool,
    pub units: Vec<String>,
    pub ops_count: u64,
    pub exhaustive_ops: u64,
    pub representative_ops: u64,
    pub verified_cases: Option<u64>,
    pub backend: Option<String>,
    pub extern_policy: Option<String>,
    pub extern_stubbed: Vec<String>,
    pub protocols: Vec<ProtocolProofRecord>,
    pub ir_sha256: Option<String>,
    pub header_sha256: Option<String>,
    pub rust_sha256: Option<String>,
    pub go_sha256: Option<String>,
    pub ts_sha256: Option<String>,
    pub py_sha256: Option<String>,
    pub error_kind: Option<String>,
    pub error_field: Option<String>,
    pub error_message: Option<String>,
}

impl ProofSummary {
    pub fn to_json(&self) -> String {
        let mut entries = vec![
            ("schema".to_owned(), Json::String(self.schema.to_owned())),
            ("verified_ok".to_owned(), Json::Bool(self.verified_ok)),
            (
                "units".to_owned(),
                Json::Array(self.units.iter().cloned().map(Json::String).collect()),
            ),
            (
                "ops_count".to_owned(),
                Json::Number(i64::try_from(self.ops_count).unwrap_or(i64::MAX)),
            ),
            (
                "exhaustive_ops".to_owned(),
                Json::Number(i64::try_from(self.exhaustive_ops).unwrap_or(i64::MAX)),
            ),
            (
                "representative_ops".to_owned(),
                Json::Number(i64::try_from(self.representative_ops).unwrap_or(i64::MAX)),
            ),
        ];
        if let Some(n) = self.verified_cases {
            entries.push((
                "verified_cases".to_owned(),
                Json::Number(i64::try_from(n).unwrap_or(i64::MAX)),
            ));
        }
        if let Some(b) = &self.backend {
            entries.push(("backend".to_owned(), Json::String(b.clone())));
        }
        if let Some(ep) = &self.extern_policy {
            entries.push(("extern_policy".to_owned(), Json::String(ep.clone())));
        }
        if !self.extern_stubbed.is_empty() {
            entries.push((
                "extern_stubbed".to_owned(),
                Json::Array(
                    self.extern_stubbed
                        .iter()
                        .cloned()
                        .map(Json::String)
                        .collect(),
                ),
            ));
        }
        if !self.protocols.is_empty() {
            entries.push(("protocols".into(), protocols_json(&self.protocols)));
        }
        if let Some(ir) = &self.ir_sha256 {
            entries.push(("ir_sha256".to_owned(), Json::String(ir.clone())));
        }
        if let Some(h) = &self.header_sha256 {
            entries.push(("header_sha256".to_owned(), Json::String(h.clone())));
        }
        if let Some(r) = &self.rust_sha256 {
            entries.push(("rust_sha256".to_owned(), Json::String(r.clone())));
        }
        if let Some(g) = &self.go_sha256 {
            entries.push(("go_sha256".to_owned(), Json::String(g.clone())));
        }
        if let Some(t) = &self.ts_sha256 {
            entries.push(("ts_sha256".to_owned(), Json::String(t.clone())));
        }
        if let Some(p) = &self.py_sha256 {
            entries.push(("py_sha256".to_owned(), Json::String(p.clone())));
        }
        if let Some(k) = &self.error_kind {
            entries.push(("error_kind".to_owned(), Json::String(k.clone())));
        }
        if let Some(f) = &self.error_field {
            entries.push(("error_field".to_owned(), Json::String(f.clone())));
        }
        if let Some(m) = &self.error_message {
            entries.push(("error_message".to_owned(), Json::String(m.clone())));
        }
        Json::Object(entries).to_json()
    }
}

fn domain_is_representative(domain: &Domain) -> bool {
    match domain {
        Domain::Exhaustive { .. } => false,
        Domain::Representatives { .. } | Domain::Representatives64 { .. } => true,
        Domain::Product { fields } => fields
            .iter()
            .any(|(_, fdom)| domain_is_representative(fdom)),
    }
}

fn summarize_program(prog: &ResolvedProgram) -> (Vec<String>, u64, u64, u64) {
    let mut units: Vec<String> = prog.units.iter().map(|u| u.name.clone()).collect();
    units.sort();
    let mut exhaustive_ops = 0u64;
    let mut representative_ops = 0u64;
    for unit in &prog.units {
        for op in &unit.ops {
            if !matches!(op.body, OpBody::Native(_) | OpBody::ExternExec { .. }) {
                continue;
            }
            let domains = op_param_domains(prog, unit, op);
            if domains
                .iter()
                .any(|pd| domain_is_representative(&pd.domain))
            {
                representative_ops = representative_ops.saturating_add(1);
            } else {
                exhaustive_ops = exhaustive_ops.saturating_add(1);
            }
        }
    }
    let ops_count = exhaustive_ops.saturating_add(representative_ops);
    (units, ops_count, exhaustive_ops, representative_ops)
}

pub fn summarize_proof(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> ProofSummary {
    summarize_proof_with_targets(proof_path, Some(out_dir), source_root, policy, None)
}

pub fn summarize_proof_with_targets(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    targets: Option<&TargetArtifactOverrides>,
) -> ProofSummary {
    summarize_proof_with_options(proof_path, out_dir, source_root, policy, targets, false)
}

pub fn summarize_proof_with_options(
    proof_path: &Path,
    out_dir: Option<&Path>,
    source_root: &Path,
    policy: ExternPolicy,
    targets: Option<&TargetArtifactOverrides>,
    strict_targets: bool,
) -> ProofSummary {
    let (verification, chain, prog) = match verify_proof_inner(
        proof_path,
        out_dir,
        source_root,
        policy,
        None,
        targets,
        strict_targets,
    ) {
        Ok((status, chain, prog)) => (Ok(status), chain, prog),
        Err(e) => (Err(e), None, None),
    };
    let (units, ops_count, exhaustive_ops, representative_ops) =
        prog.as_ref().map(summarize_program).unwrap_or_default();

    let (verified_ok, error_kind, error_field, error_message) = match verification {
        Ok(ProofStatus::Valid { .. }) => (true, None, None, None),
        Ok(ProofStatus::MissingArtifact { path }) => (
            false,
            Some("missing_artifact".to_owned()),
            None,
            Some(format!("proof missing artifact `{path}`")),
        ),
        Ok(ProofStatus::DigestMismatch {
            field,
            expected,
            actual,
        }) => {
            let kind = if field == ProofField::ExternPolicy {
                "extern_policy"
            } else {
                "digest_mismatch"
            };
            (
                false,
                Some(kind.to_owned()),
                Some(field.as_str().to_owned()),
                Some(format!(
                    "proof digest mismatch on {field}: expected {expected}, actual {actual}"
                )),
            )
        }
        Ok(ProofStatus::Malformed { reason }) => (
            false,
            Some("malformed".to_owned()),
            None,
            Some(format!("malformed proof: {reason}")),
        ),
        Err(reason) => (
            false,
            Some("verification_error".to_owned()),
            None,
            Some(reason),
        ),
    };

    let verified_cases = chain.as_ref().map(|c| c.verified_cases);
    let backend = chain.as_ref().map(|c| c.backend.clone());
    let extern_policy = chain.as_ref().and_then(|c| {
        c.extern_policy.map(|p| p.as_str().to_owned()).or_else(|| {
            (!c.extern_stubbed.is_empty()).then(|| ExternPolicy::AllowStubs.as_str().to_owned())
        })
    });
    let extern_stubbed = chain
        .as_ref()
        .map(|c| c.extern_stubbed.clone())
        .unwrap_or_default();
    let ir_sha256 = chain.as_ref().map(|c| c.canonical_ir_sha256.clone());
    let header_sha256 = chain.as_ref().and_then(|c| c.header_sha256.clone());
    let rust_sha256 = chain.as_ref().and_then(|c| c.rust_sha256.clone());
    let go_sha256 = chain.as_ref().and_then(|c| c.go_sha256.clone());
    let ts_sha256 = chain.as_ref().and_then(|c| c.ts_sha256.clone());
    let py_sha256 = chain.as_ref().and_then(|c| c.py_sha256.clone());

    ProofSummary {
        schema: PROOF_SUMMARY_SCHEMA,
        protocols: chain.map(|c| c.protocols).unwrap_or_default(),
        verified_ok,
        units,
        ops_count,
        exhaustive_ops,
        representative_ops,
        verified_cases,
        backend,
        extern_policy,
        extern_stubbed,
        ir_sha256,
        header_sha256,
        rust_sha256,
        go_sha256,
        ts_sha256,
        py_sha256,
        error_kind,
        error_field,
        error_message,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestEntry {
    pub name: String,
    pub proof: PathBuf,
    pub source_root: PathBuf,
    pub targets: TargetArtifactOverrides,
    pub proof_sha256: Option<String>,
    pub require_real_externs: bool,
    pub strict_targets: bool,
    /// Declared `.ca` sources (resolved under `source_root`); empty = read from `proof`.
    pub sources: Vec<PathBuf>,
    /// Declared contract files (resolved under `source_root`); only valid with `sources`.
    pub contracts: Vec<PathBuf>,
    pub go_package: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofManifest {
    pub entries: Vec<ManifestEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestEntryResult {
    pub name: String,
    pub ok: bool,
    pub status: String,
    pub verified_cases: Option<u64>,
    pub ir_sha256: Option<String>,
    pub protocols_total: usize,
    pub protocols_inductive: usize,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestVerifyReport {
    pub schema: &'static str,
    pub ok: bool,
    pub total: usize,
    pub verified: usize,
    pub failed: usize,
    pub verified_cases: u64,
    pub protocols_total: usize,
    pub protocols_inductive: usize,
    pub results: Vec<ManifestEntryResult>,
}

/// Result of `cairnc build --manifest` (rows reuse the manifest row shape).
pub type ManifestBuildEntryResult = ManifestEntryResult;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestBuildReport {
    pub schema: &'static str,
    pub ok: bool,
    pub total: usize,
    pub built: usize,
    pub failed: usize,
    pub verified_cases: u64,
    pub protocols_total: usize,
    pub protocols_inductive: usize,
    pub results: Vec<ManifestBuildEntryResult>,
}

fn jnum(n: u64) -> Json {
    Json::Number(i64::try_from(n).unwrap_or(i64::MAX))
}

/// `(ok_rows, verified_cases of ok rows, protocols_total, protocols_inductive)`.
fn manifest_totals(results: &[ManifestEntryResult]) -> (usize, u64, usize, usize) {
    let ok = results.iter().filter(|r| r.ok);
    (
        ok.clone().count(),
        ok.filter_map(|r| r.verified_cases)
            .fold(0u64, u64::saturating_add),
        results.iter().map(|r| r.protocols_total).sum(),
        results.iter().map(|r| r.protocols_inductive).sum(),
    )
}

impl ManifestBuildReport {
    pub fn from_results(results: Vec<ManifestBuildEntryResult>) -> Self {
        let (built, verified_cases, protocols_total, protocols_inductive) =
            manifest_totals(&results);
        Self {
            schema: PROOF_MANIFEST_SCHEMA,
            ok: built == results.len(),
            total: results.len(),
            built,
            failed: results.len() - built,
            verified_cases,
            protocols_total,
            protocols_inductive,
            results,
        }
    }

    pub fn to_json(&self) -> String {
        manifest_report_json(
            vec![
                ("schema", Json::String(self.schema.to_owned())),
                ("ok", Json::Bool(self.ok)),
                ("total", jnum(self.total as u64)),
                ("built", jnum(self.built as u64)),
                ("failed", jnum(self.failed as u64)),
                ("verified_cases", jnum(self.verified_cases)),
                ("protocols_total", jnum(self.protocols_total as u64)),
                ("protocols_inductive", jnum(self.protocols_inductive as u64)),
            ],
            &self.results,
        )
    }
}

fn manifest_report_json(head: Vec<(&str, Json)>, results: &[ManifestEntryResult]) -> String {
    let rows = results
        .iter()
        .map(|r| {
            let mut fields = vec![
                ("name".to_owned(), Json::String(r.name.clone())),
                ("ok".to_owned(), Json::Bool(r.ok)),
                ("status".to_owned(), Json::String(r.status.clone())),
            ];
            if let Some(cases) = r.verified_cases {
                fields.push(("verified_cases".to_owned(), jnum(cases)));
            }
            if let Some(ir) = &r.ir_sha256 {
                fields.push(("ir_sha256".to_owned(), Json::String(ir.clone())));
            }
            fields.push(("protocols_total".to_owned(), jnum(r.protocols_total as u64)));
            fields.push((
                "protocols_inductive".to_owned(),
                jnum(r.protocols_inductive as u64),
            ));
            fields.push(("message".to_owned(), Json::String(r.message.clone())));
            Json::Object(fields)
        })
        .collect();
    let mut fields: Vec<(String, Json)> =
        head.into_iter().map(|(k, v)| (k.to_owned(), v)).collect();
    fields.push(("results".to_owned(), Json::Array(rows)));
    Json::Object(fields).to_json()
}

impl ManifestVerifyReport {
    pub fn to_json(&self) -> String {
        manifest_report_json(
            vec![
                ("schema", Json::String(self.schema.to_owned())),
                ("ok", Json::Bool(self.ok)),
                ("total", jnum(self.total as u64)),
                ("verified", jnum(self.verified as u64)),
                ("failed", jnum(self.failed as u64)),
                ("verified_cases", jnum(self.verified_cases)),
                ("protocols_total", jnum(self.protocols_total as u64)),
                ("protocols_inductive", jnum(self.protocols_inductive as u64)),
            ],
            &self.results,
        )
    }
}

fn resolve_manifest_path(
    base_dir: &Path,
    canon_base: &Path,
    raw: &str,
    ctx: &str,
    allow_dot: bool,
) -> Result<PathBuf, String> {
    if raw.is_empty() {
        return Err(format!("manifest {ctx} path must not be empty"));
    }
    let mut normalized = PathBuf::new();
    for comp in Path::new(raw).components() {
        match comp {
            Component::Normal(seg) => normalized.push(seg),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "unsafe manifest {ctx} path `{raw}`: escapes manifest dir"
                ));
            }
        }
    }
    if normalized.as_os_str().is_empty() {
        return allow_dot
            .then(|| base_dir.to_path_buf())
            .ok_or_else(|| format!("invalid manifest {ctx} path `{raw}`: must name a file"));
    }
    let full = base_dir.join(&normalized);
    match fs::symlink_metadata(&full) {
        Ok(meta) => {
            if !allow_dot && meta.file_type().is_symlink() {
                return Err(format!("manifest {ctx} path `{raw}` refuses symlink"));
            }
            let canon = fs::canonicalize(&full)
                .map_err(|e| format!("resolve manifest {ctx} path `{raw}`: {e}"))?;
            if !canon.starts_with(canon_base) {
                return Err(format!("manifest {ctx} path `{raw}` escapes manifest dir"));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {
            let mut probe = full.parent();
            while let Some(dir) = probe {
                if let Ok(canon) = fs::canonicalize(dir) {
                    if !canon.starts_with(canon_base) {
                        return Err(format!("manifest {ctx} path `{raw}` escapes manifest dir"));
                    }
                    break;
                }
                probe = dir.parent();
            }
        }
        Err(e) => return Err(format!("inspect manifest {ctx} path `{raw}`: {e}")),
    }
    Ok(full)
}

fn manifest_opt_str(obj: &Json, key: &str, ctx: &str) -> Result<Option<String>, String> {
    match obj.get(key) {
        None => Ok(None),
        Some(Json::String(s)) if !s.is_empty() => Ok(Some(s.clone())),
        Some(_) => Err(format!("manifest {ctx} `{key}` must be a non-empty string")),
    }
}

fn manifest_opt_bool(obj: &Json, key: &str, ctx: &str) -> Result<bool, String> {
    match obj.get(key) {
        None => Ok(false),
        Some(Json::Bool(b)) => Ok(*b),
        Some(_) => Err(format!("manifest {ctx} `{key}` must be a boolean")),
    }
}

const MANIFEST_ENTRY_KEYS: &[&str] = &[
    "name",
    "proof",
    "source_root",
    "rust",
    "go",
    "ts",
    "py",
    "header",
    "release_ll",
    "proof_sha256",
    "require_real_externs",
    "strict_targets",
    "sources",
    "contracts",
    "go_package",
];

pub fn parse_manifest(text: &str, manifest_path: &Path) -> Result<ProofManifest, String> {
    let root = parse_json(text).map_err(|e| format!("invalid manifest JSON: {e}"))?;
    if !matches!(root, Json::Object(_)) {
        return Err("manifest root must be a JSON object".to_owned());
    }
    let schema = req_str(&root, "schema", "manifest `schema`")?;
    if schema != PROOF_MANIFEST_SCHEMA {
        return Err(format!("unsupported manifest schema `{schema}`"));
    }
    let Some(Json::Array(raw_entries)) = root.get("entries") else {
        return Err("manifest missing array field `entries`".to_owned());
    };
    if raw_entries.is_empty() {
        return Err("manifest `entries` must not be empty".to_owned());
    }
    let base_dir = manifest_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let canon_base = fs::canonicalize(base_dir)
        .map_err(|e| format!("resolve manifest dir `{}`: {e}", base_dir.display()))?;
    let mut seen_names = BTreeSet::new();
    let mut entries = Vec::with_capacity(raw_entries.len());
    for (idx, item) in raw_entries.iter().enumerate() {
        let ctx = format!("entry #{idx}");
        let Json::Object(pairs) = item else {
            return Err(format!("manifest {ctx} must be a JSON object"));
        };
        if let Some((bad, _)) = pairs
            .iter()
            .find(|(k, _)| !MANIFEST_ENTRY_KEYS.contains(&k.as_str()))
        {
            return Err(format!("manifest {ctx} has unknown field `{bad}`"));
        }
        let name = req_str(item, "name", &format!("manifest {ctx} `name`"))?;
        if !seen_names.insert(name.clone()) {
            return Err(format!("duplicate manifest entry name `{name}`"));
        }
        let proof_raw = req_str(item, "proof", &format!("manifest `{name}` `proof`"))?;
        let proof = resolve_manifest_path(base_dir, &canon_base, &proof_raw, "proof", false)?;
        let sr = manifest_opt_str(item, "source_root", &name)?.unwrap_or_else(|| ".".to_owned());
        let source_root = resolve_manifest_path(base_dir, &canon_base, &sr, "source_root", true)?;
        let resolve_opt = |key: &str| -> Result<Option<PathBuf>, String> {
            manifest_opt_str(item, key, &name)?
                .map(|raw| resolve_manifest_path(base_dir, &canon_base, &raw, key, false))
                .transpose()
        };
        let targets = TargetArtifactOverrides {
            rust: resolve_opt("rust")?,
            go: resolve_opt("go")?,
            ts: resolve_opt("ts")?,
            py: resolve_opt("py")?,
            header: resolve_opt("header")?,
            release_ll: resolve_opt("release_ll")?,
        };
        if targets.is_empty() {
            return Err(format!(
                "manifest entry `{name}` needs at least one target artifact"
            ));
        }
        let proof_sha256 = manifest_opt_str(item, "proof_sha256", &name)?
            .map(|pin| {
                if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return Err(format!("manifest `{name}` invalid `proof_sha256`"));
                }
                Ok(pin.to_ascii_lowercase())
            })
            .transpose()?;
        let path_list = |key: &str| -> Result<Vec<PathBuf>, String> {
            let bad = || format!("manifest `{name}` `{key}` must be a non-empty array of paths");
            let items = match item.get(key) {
                None => return Ok(Vec::new()),
                Some(Json::Array(items)) if !items.is_empty() => items,
                Some(_) => return Err(bad()),
            };
            let canon_root = fs::canonicalize(&source_root).map_err(|e| {
                format!("manifest `{name}` resolve source_root `{sr}` for `{key}`: {e}")
            })?;
            let ctx = format!("`{name}` {key}");
            items
                .iter()
                .map(|v| match v {
                    Json::String(raw) => {
                        resolve_manifest_path(&source_root, &canon_root, raw, &ctx, false)
                    }
                    _ => Err(bad()),
                })
                .collect()
        };
        let (sources, contracts) = (path_list("sources")?, path_list("contracts")?);
        if sources.is_empty() && !contracts.is_empty() {
            return Err(format!("manifest `{name}` `contracts` requires `sources`"));
        }
        let go_package = manifest_opt_str(item, "go_package", &name)?
            .map(|pkg| validate_go_package_name(&pkg).map(|()| pkg))
            .transpose()
            .map_err(|e| format!("manifest `{name}` `go_package`: {e}"))?;
        entries.push(ManifestEntry {
            require_real_externs: manifest_opt_bool(item, "require_real_externs", &name)?,
            strict_targets: manifest_opt_bool(item, "strict_targets", &name)?,
            sources,
            contracts,
            go_package,
            name,
            proof,
            source_root,
            targets,
            proof_sha256,
        });
    }
    Ok(ProofManifest { entries })
}

pub fn read_manifest(manifest_path: &Path) -> Result<ProofManifest, String> {
    let bytes = match read_regular_bytes(manifest_path, MAX_PROOF_INPUT_BYTES)? {
        Ok(b) => b,
        Err(status) => return Err(format_proof_status_error(status, "manifest")),
    };
    let text = String::from_utf8(bytes).map_err(|e| {
        format!(
            "manifest `{}` is not valid UTF-8: {e}",
            manifest_path.display()
        )
    })?;
    parse_manifest(&text, manifest_path)
}

/// Go package for a manifest entry: explicit `go_package`, else the one sealed
/// in an existing `entry.proof` (`None` when neither is present).
pub fn resolve_manifest_entry_go_package(entry: &ManifestEntry) -> Result<Option<String>, String> {
    if entry.go_package.is_some() {
        return Ok(entry.go_package.clone());
    }
    let Ok(bytes) = read_regular_bytes(&entry.proof, MAX_PROOF_INPUT_BYTES)? else {
        return Ok(None);
    };
    let text = String::from_utf8(bytes).map_err(|e| {
        format!(
            "manifest entry `{}` proof is not valid UTF-8: {e}",
            entry.name
        )
    })?;
    let chain = parse_proof(&text)
        .map_err(|reason| format!("manifest entry `{}` proof malformed: {reason}", entry.name))?;
    Ok(chain.go_package)
}

pub fn resolve_manifest_entry_sources(
    entry: &ManifestEntry,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    if !entry.sources.is_empty() {
        return resolve_entry_files(entry, entry.sources.clone(), entry.contracts.clone());
    }
    let bytes = match read_regular_bytes(&entry.proof, MAX_PROOF_INPUT_BYTES)? {
        Ok(b) => b,
        Err(status) => return Err(format_proof_status_error(status, "proof")),
    };
    if let Some(pin) = &entry.proof_sha256 {
        let got = sha256_hex(&bytes);
        if &got != pin {
            return Err(format!(
                "manifest entry `{}` proof digest mismatch: expected {pin}, got {got}",
                entry.name
            ));
        }
    }
    let text = String::from_utf8(bytes).map_err(|e| {
        format!(
            "manifest entry `{}` proof is not valid UTF-8: {e}",
            entry.name
        )
    })?;
    let chain = parse_proof(&text)
        .map_err(|reason| format!("manifest entry `{}` proof malformed: {reason}", entry.name))?;
    let join = |items: &[(String, String)]| -> Vec<PathBuf> {
        items
            .iter()
            .map(|(rel, _)| entry.source_root.join(rel))
            .collect()
    };
    resolve_entry_files(entry, join(&chain.sources), join(&chain.contracts))
}

/// Fail closed on symlinked, non-regular, or `source_root`-escaping inputs.
fn resolve_entry_files(
    entry: &ManifestEntry,
    sources: Vec<PathBuf>,
    contracts: Vec<PathBuf>,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    let root = fs::canonicalize(&entry.source_root).map_err(|e| {
        format!(
            "manifest entry `{}` resolve source_root `{}`: {e}",
            entry.name,
            entry.source_root.display()
        )
    })?;
    let resolve = |items: Vec<PathBuf>, kind: &str| -> Result<Vec<PathBuf>, String> {
        for full in &items {
            let rel = full
                .strip_prefix(&entry.source_root)
                .unwrap_or(full)
                .display();
            let meta = fs::symlink_metadata(full)
                .map_err(|e| format!("manifest entry `{}` {kind} `{rel}`: {e}", entry.name))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "manifest entry `{}` {kind} `{rel}` refuses symlink",
                    entry.name
                ));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "manifest entry `{}` {kind} `{rel}` is not a regular file",
                    entry.name
                ));
            }
            let canon = fs::canonicalize(full).map_err(|e| {
                format!(
                    "manifest entry `{}` resolve {kind} `{rel}`: {e}",
                    entry.name
                )
            })?;
            if !canon.starts_with(&root) {
                return Err(format!(
                    "manifest entry `{}` {kind} `{rel}` escapes source_root `{}`",
                    entry.name,
                    entry.source_root.display()
                ));
            }
        }
        Ok(items)
    };
    Ok((resolve(sources, "source")?, resolve(contracts, "contract")?))
}

fn manifest_entry_result(
    name: String,
    res: Result<(ProofStatus, Option<ProofChain>), String>,
) -> ManifestEntryResult {
    let counts = |chain: Option<&ProofChain>| -> (usize, usize) {
        chain.map_or((0, 0), |c| {
            (
                c.protocols.len(),
                c.protocols.iter().filter(|p| p.inductive).count(),
            )
        })
    };
    match res {
        Ok((
            ProofStatus::Valid {
                verified_cases,
                canonical_ir_sha256,
            },
            chain,
        )) => {
            let (protocols_total, protocols_inductive) = counts(chain.as_ref());
            ManifestEntryResult {
                name,
                ok: true,
                status: "valid".to_owned(),
                verified_cases: Some(verified_cases),
                ir_sha256: Some(canonical_ir_sha256),
                protocols_total,
                protocols_inductive,
                message: format!("valid ({verified_cases} cases)"),
            }
        }
        Ok((st, chain)) => {
            let (protocols_total, protocols_inductive) = counts(chain.as_ref());
            let status = match &st {
                ProofStatus::MissingArtifact { .. } => "missing_artifact",
                ProofStatus::DigestMismatch { .. } => "digest_mismatch",
                ProofStatus::Malformed { .. } => "malformed",
                ProofStatus::Valid { .. } => unreachable!(),
            };
            ManifestEntryResult {
                name,
                ok: false,
                status: status.to_owned(),
                verified_cases: chain.as_ref().map(|c| c.verified_cases),
                ir_sha256: chain.map(|c| c.canonical_ir_sha256),
                protocols_total,
                protocols_inductive,
                message: format_proof_status_error(st, "proof"),
            }
        }
        Err(message) => ManifestEntryResult {
            name,
            ok: false,
            status: "error".to_owned(),
            verified_cases: None,
            ir_sha256: None,
            protocols_total: 0,
            protocols_inductive: 0,
            message,
        },
    }
}

pub fn verify_manifest(
    manifest_path: &Path,
    require_real_externs: bool,
    strict_targets: bool,
) -> Result<ManifestVerifyReport, String> {
    let manifest = read_manifest(manifest_path)?;
    let mut results: Vec<ManifestEntryResult> = std::thread::scope(|scope| {
        let handles: Vec<_> = manifest
            .entries
            .iter()
            .map(|entry| {
                scope.spawn(move || {
                    let policy = if require_real_externs || entry.require_real_externs {
                        ExternPolicy::RequireReal
                    } else {
                        ExternPolicy::AllowStubs
                    };
                    let res = verify_proof_with_options(
                        &entry.proof,
                        None,
                        &entry.source_root,
                        policy,
                        entry.proof_sha256.as_deref(),
                        Some(&entry.targets),
                        strict_targets || entry.strict_targets,
                    );
                    manifest_entry_result(entry.name.clone(), res)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("manifest verification worker panicked"))
            .collect()
    });
    results.sort_by(|a, b| a.name.cmp(&b.name));
    let total = results.len();
    let (verified, verified_cases, protocols_total, protocols_inductive) =
        manifest_totals(&results);
    Ok(ManifestVerifyReport {
        schema: PROOF_MANIFEST_SCHEMA,
        ok: verified == total,
        total,
        verified,
        failed: total - verified,
        verified_cases,
        protocols_total,
        protocols_inductive,
        results,
    })
}
