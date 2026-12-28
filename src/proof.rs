//! Independent falsifiable verifier for `cairn.proof.json` (zero compiler/archiver spawns).

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::ErrorKind;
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
use crate::verify::{Domain, ExternPolicy, op_param_domains};

pub const PROOF_SCHEMA: &str = "cairn.proof.v1";
pub const PROOF_SUMMARY_SCHEMA: &str = "cairn.proof-summary.v1";
const VALID_BACKENDS: [&str; 3] = ["clang-llvm", "zig-cc-llvm", "c99-fallback"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofChain {
    pub sources: Vec<(String, String)>,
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
    let native_archive_sha256 = req_field(ProofField::NativeArchive)?;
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

fn read_bytes(path: &Path) -> Result<Result<Vec<u8>, ProofStatus>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Ok(bytes)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(Err(ProofStatus::MissingArtifact {
            path: path.display().to_string(),
        })),
        Err(e) => Err(format!("failed to read `{}`: {e}", path.display())),
    }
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
    let proof_bytes = match read_bytes(proof_path)? {
        Ok(bytes) => bytes,
        Err(missing) => return Ok((missing, None)),
    };
    if let Some(pin) = trusted_sha256
        && let Some(status) = check_digest(ProofField::ProofDigest, pin, sha256_hex(&proof_bytes))
    {
        return Ok((status, None));
    }
    let proof_text = match String::from_utf8(proof_bytes) {
        Ok(s) => s,
        Err(e) => {
            return Ok((
                ProofStatus::Malformed {
                    reason: format!("proof file is not valid UTF-8: {e}"),
                },
                None,
            ));
        }
    };
    let chain = match parse_proof(&proof_text) {
        Ok(chain) => chain,
        Err(reason) => return Ok((ProofStatus::Malformed { reason }, None)),
    };

    let status = verify_chain(&chain, proof_path, out_dir, source_root, policy)?;
    Ok((status, Some(chain)))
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
            Err(missing) => return Ok(Err(missing)),
        };
        if let Some(status) = check_digest(ProofField::Sources, expected, sha256_hex(&bytes)) {
            return Ok(Err(status));
        }
        let text = std::str::from_utf8(&bytes).map_err(|e| format!("{path}: {e}"))?;
        units.push(crate::parser::parse_unit(text).map_err(|e| format!("{path}: {e}"))?);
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
                && a.inductive == b.inductive
                && a.invariants.len() == b.invariants.len()
                && a.invariants
                    .iter()
                    .zip(&b.invariants)
                    .all(|(x, y)| x.name == y.name && x.bmc == y.bmc && x.inductive == y.inductive)
        })
}

fn bytes_contain_ident(haystack: &[u8], needle: &str) -> bool {
    let n = needle.as_bytes();
    if n.is_empty() || haystack.len() < n.len() {
        return false;
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    haystack.windows(n.len()).enumerate().any(|(i, w)| {
        w == n
            && (i == 0 || !is_ident(haystack[i - 1]))
            && (i + n.len() >= haystack.len() || !is_ident(haystack[i + n.len()]))
    })
}

fn verify_chain(
    chain: &ProofChain,
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> Result<ProofStatus, String> {
    let units = match read_verified_sources(chain, source_root)? {
        Ok(units) => units,
        Err(status) => return Ok(status),
    };
    let prog = check_program(units)?;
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
    let expected_bindings = expected_extern_bindings(&prog);
    if chain.extern_bindings != expected_bindings {
        return Ok(ProofStatus::Malformed {
            reason: "extern_bindings missing or mismatched declared extern ops/rules".into(),
        });
    }
    let (mut ir_mismatch, mut header_mismatch, mut rust_mismatch, mut archive_mismatch) =
        (None, None, None, None);
    let (mut go_mismatch, mut ts_mismatch, mut py_mismatch) = (None, None, None);

    let (_, actual_ir) = emit_canonical_ir(&prog);
    if let Some(mismatch) = check_digest(
        ProofField::CanonicalIr,
        &chain.canonical_ir_sha256,
        actual_ir,
    ) {
        ir_mismatch.get_or_insert(mismatch);
    }
    if let Some(missing) = record_file_digest(
        &out_dir.join("cairn.ir.json"),
        ProofField::CanonicalIr,
        &chain.canonical_ir_sha256,
        &mut ir_mismatch,
    )? {
        return Ok(missing);
    }

    let regen_header = emit_c_header(&prog);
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
    if let Some(missing) = record_file_digest(
        &out_dir.join("cairn.h"),
        ProofField::Header,
        expected_header_disk,
        &mut header_mismatch,
    )? {
        return Ok(missing);
    }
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
    if let Some(expected_rust) = &chain.rust_sha256 {
        let regen_rust = match emit_rust_module(&prog) {
            Ok(src) => src,
            Err(reason) => return Ok(ProofStatus::Malformed { reason }),
        };
        if let Some(mismatch) = check_digest(
            ProofField::RustModule,
            expected_rust,
            sha256_hex(regen_rust.as_bytes()),
        ) {
            rust_mismatch.get_or_insert(mismatch);
        }
        if let Some(missing) = record_file_digest(
            &out_dir.join("cairn_verified.rs"),
            ProofField::RustModule,
            expected_rust,
            &mut rust_mismatch,
        )? {
            return Ok(missing);
        }
    }
    if let Some(expected_go) = &chain.go_sha256 {
        let pkg = chain.go_package.as_deref().unwrap_or(DEFAULT_GO_PACKAGE);
        let regen_go = match emit_go_module(&prog, pkg) {
            Ok(src) => src,
            Err(reason) => return Ok(ProofStatus::Malformed { reason }),
        };
        if let Some(mismatch) = check_digest(
            ProofField::GoModule,
            expected_go,
            sha256_hex(regen_go.as_bytes()),
        ) {
            go_mismatch.get_or_insert(mismatch);
        }
        if let Some(missing) = record_file_digest(
            &out_dir.join("cairn_verified.go"),
            ProofField::GoModule,
            expected_go,
            &mut go_mismatch,
        )? {
            return Ok(missing);
        }
    }
    if let Some(expected_ts) = &chain.ts_sha256 {
        let regen_ts = match emit_ts_module(&prog) {
            Ok(src) => src,
            Err(reason) => return Ok(ProofStatus::Malformed { reason }),
        };
        if let Some(mismatch) = check_digest(
            ProofField::TsModule,
            expected_ts,
            sha256_hex(regen_ts.as_bytes()),
        ) {
            ts_mismatch.get_or_insert(mismatch);
        }
        if let Some(missing) = record_file_digest(
            &out_dir.join("cairn_verified.ts"),
            ProofField::TsModule,
            expected_ts,
            &mut ts_mismatch,
        )? {
            return Ok(missing);
        }
    }
    if let Some(expected_py) = &chain.py_sha256 {
        let regen_py = match emit_py_module(&prog) {
            Ok(src) => src,
            Err(reason) => return Ok(ProofStatus::Malformed { reason }),
        };
        if let Some(mismatch) = check_digest(
            ProofField::PyModule,
            expected_py,
            sha256_hex(regen_py.as_bytes()),
        ) {
            py_mismatch.get_or_insert(mismatch);
        }
        if let Some(missing) = record_file_digest(
            &out_dir.join("cairn_verified.py"),
            ProofField::PyModule,
            expected_py,
            &mut py_mismatch,
        )? {
            return Ok(missing);
        }
    }

    if let Some(missing) = record_file_digest(
        &out_dir.join("verify.ll"),
        ProofField::VerifyLlvmIr,
        &chain.verify_llvm_ir_sha256,
        &mut ir_mismatch,
    )? {
        return Ok(missing);
    }
    if let Some(missing) = record_file_digest(
        &out_dir.join("release.ll"),
        ProofField::ReleaseLlvmIr,
        &chain.release_llvm_ir_sha256,
        &mut ir_mismatch,
    )? {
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
        let regen = emit_llvm_ir(&prog, mode);
        if let Some(mismatch) = check_digest(field, expected, sha256_hex(regen.as_bytes())) {
            ir_mismatch.get_or_insert(mismatch);
        }
    }
    if let Some(missing) = record_file_digest(
        &out_dir.join("libcairn.a"),
        ProofField::NativeArchive,
        &chain.native_archive_sha256,
        &mut archive_mismatch,
    )? {
        return Ok(missing);
    }

    let Some(expected_cases) = try_expected_verified_cases(&prog) else {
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

    // Re-verify SMT rules and protocol BMC/induction proofs when a solver is
    // available. Hash-only consistency cannot detect forged rule bodies or
    // forged protocol statuses whose digests were recomputed. Static `trace`
    // checks were already re-run by `check_program` above.
    let hashes_clean = ir_mismatch.is_none()
        && header_mismatch.is_none()
        && rust_mismatch.is_none()
        && go_mismatch.is_none()
        && ts_mismatch.is_none()
        && py_mismatch.is_none()
        && archive_mismatch.is_none();
    if hashes_clean && let Some(solver) = crate::smt::find_smt_solver() {
        let needs_smt = prog.units.iter().any(|u| {
            u.ops
                .iter()
                .any(|op| !op.rules.is_empty() && crate::smt::op_is_smt_eligible(&prog, u, op))
                || !u.protocols.is_empty()
        });
        if needs_smt {
            match crate::smt::verify_program_smt(&prog, &solver) {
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
    }

    // Bind recorded `extern_inputs` digests to real files when present and
    // fail closed for `--require-real-externs` proofs of `extern "c"` programs.
    let require_real_chain = chain.extern_policy == Some(ExternPolicy::RequireReal);
    let mut resolved_inputs: Vec<Vec<u8>> = Vec::new();
    for (name, expected) in &chain.extern_inputs {
        let mut found: Option<PathBuf> = None;
        for base in [source_root, out_dir] {
            let candidate = base.join(name);
            if candidate.is_file() {
                found = Some(candidate);
                break;
            }
        }
        let Some(path) = found else {
            if require_real_chain && !declared_externs.is_empty() {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "require_real proof for `extern \"c\"` ops cannot resolve recorded extern input `{name}` under source root or out dir"
                    ),
                });
            }
            continue;
        };
        let bytes = fs::read(&path)
            .map_err(|e| format!("failed to read extern input `{}`: {e}", path.display()))?;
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
    if require_real_chain && !declared_externs.is_empty() {
        if chain.extern_inputs.is_empty() {
            return Ok(ProofStatus::Malformed {
                reason: "require_real proof for `extern \"c\"` ops must bind non-empty `extern_inputs` digests".into(),
            });
        }
        for sym in &declared_externs {
            if !resolved_inputs
                .iter()
                .any(|bytes| bytes_contain_ident(bytes, sym))
            {
                return Ok(ProofStatus::Malformed {
                    reason: format!(
                        "require_real proof does not bind declared extern symbol `{sym}` in any recorded extern input"
                    ),
                });
            }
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

fn load_verified_sources_stats(
    chain: &ProofChain,
    source_root: &Path,
) -> Option<(Vec<String>, u64, u64, u64)> {
    let units = read_verified_sources(chain, source_root).ok()?.ok()?;
    let prog = check_program(units).ok()?;
    Some(summarize_program(&prog))
}

pub fn summarize_proof(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> ProofSummary {
    let (verification, chain) =
        match verify_proof_with_chain(proof_path, out_dir, source_root, policy) {
            Ok((status, chain)) => (Ok(status), chain),
            Err(e) => (Err(e), None),
        };
    let (units, ops_count, exhaustive_ops, representative_ops) = chain
        .as_ref()
        .and_then(|c| load_verified_sources_stats(c, source_root))
        .unwrap_or_default();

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
