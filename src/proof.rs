//! Independent falsifiable verifier for `cairn.proof.json` (zero compiler/archiver spawns).

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};

use crate::ast::OpBody;
use crate::check::{ResolvedProgram, check_program};
use crate::ir::emit_canonical_ir;
use crate::json::{Json, parse as parse_json};
use crate::llvm::{EmitMode, emit_c_header, emit_llvm_ir};
use crate::rust_emit::emit_rust_module;
use crate::sha256::sha256_hex;
use crate::verify::{Domain, ExternPolicy, load_units_from_paths, op_param_domains};

pub const PROOF_SCHEMA: &str = "cairn.proof.v1";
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
    pub extern_policy: Option<ExternPolicy>,
    pub extern_stubbed: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofField {
    Sources,
    Backend,
    Compiler,
    CanonicalIr,
    VerifyLlvmIr,
    ReleaseLlvmIr,
    NativeArchive,
    VerifiedCases,
    Header,
    RustModule,
    ExternPolicy,
}

impl ProofField {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sources => "sources",
            Self::Backend => "backend",
            Self::Compiler => "compiler",
            Self::CanonicalIr => "canonical_ir_sha256",
            Self::VerifyLlvmIr => "verify_llvm_ir_sha256",
            Self::ReleaseLlvmIr => "release_llvm_ir_sha256",
            Self::NativeArchive => "native_archive_sha256",
            Self::VerifiedCases => "verified_cases",
            Self::Header => "header_sha256",
            Self::RustModule => "rust_sha256",
            Self::ExternPolicy => "extern_policy",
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
    Valid { verified_cases: u64, canonical_ir_sha256: String },
    MissingArtifact { path: String },
    DigestMismatch { field: ProofField, expected: String, actual: String },
    Malformed { reason: String },
}

fn req_str(obj: &Json, key: &str, ctx: &str) -> Result<String, String> {
    match obj.get(key).and_then(Json::as_str) {
        Some(s) if !s.is_empty() => Ok(s.to_owned()),
        _ => Err(format!("missing or invalid non-empty string field {ctx}")),
    }
}

fn validate_source_path(raw: &str, idx: usize) -> Result<PathBuf, String> {
    if raw.is_empty() {
        return Err(format!("{} entry #{idx} `path` must not be empty", ProofField::Sources));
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

pub fn parse_proof(text: &str) -> Result<ProofChain, String> {
    let root = parse_json(text)?;
    if root.as_object().is_none() {
        return Err("proof root must be a JSON object".to_string());
    }
    match root.get("schema").and_then(Json::as_str) {
        Some(PROOF_SCHEMA) => {}
        Some(other) => return Err(format!("unsupported schema `{other}` (expected `{PROOF_SCHEMA}`)")),
        None => return Err("missing or non-string field `schema`".to_string()),
    }
    let backend = match root.get(ProofField::Backend.as_str()).and_then(Json::as_str) {
        Some(b) if VALID_BACKENDS.contains(&b) => b.to_owned(),
        Some(other) => return Err(format!("invalid {} value `{other}` (expected one of {})", ProofField::Backend, VALID_BACKENDS.join(", "))),
        None => return Err(format!("missing or non-string field {}", ProofField::Backend)),
    };
    let compiler = match root.get(ProofField::Compiler.as_str()).and_then(Json::as_str) {
        Some(c) if !c.trim().is_empty() => c.to_owned(),
        _ => return Err(format!("missing or empty string field {}", ProofField::Compiler)),
    };
    let items = root.get(ProofField::Sources.as_str()).and_then(Json::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| format!("missing or empty array field {}", ProofField::Sources))?;
    let mut sources = Vec::with_capacity(items.len());
    let mut seen_paths = BTreeSet::new();
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!("{} entry #{idx} must be a JSON object", ProofField::Sources));
        }
        let path = req_str(item, "path", &format!("{} entry #{idx} `path`", ProofField::Sources))?;
        let normalized = validate_source_path(&path, idx)?;
        if !seen_paths.insert(normalized) {
            return Err(format!("duplicate {} entry `path` `{path}`", ProofField::Sources));
        }
        let sha = req_str(item, "sha256", &format!("{} entry #{idx} `sha256`", ProofField::Sources))?;
        sources.push((path, sha));
    }
    let req_field = |f: ProofField| req_str(&root, f.as_str(), &f.to_string());
    let canonical_ir_sha256 = req_field(ProofField::CanonicalIr)?;
    let verify_llvm_ir_sha256 = req_field(ProofField::VerifyLlvmIr)?;
    let release_llvm_ir_sha256 = req_field(ProofField::ReleaseLlvmIr)?;
    let native_archive_sha256 = req_field(ProofField::NativeArchive)?;
    let verified_cases = root.get(ProofField::VerifiedCases.as_str()).and_then(Json::as_u64)
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("missing, zero, or non-integer field {}", ProofField::VerifiedCases))?;
    let header_sha256 = match root.get(ProofField::Header.as_str()) {
        None => None,
        Some(Json::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(_) => return Err(format!("invalid or empty string field {}", ProofField::Header)),
    };
    let rust_sha256 = match root.get(ProofField::RustModule.as_str()) {
        None => None,
        Some(Json::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(_) => return Err(format!("invalid or empty string field {}", ProofField::RustModule)),
    };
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
    Ok(ProofChain {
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
        extern_policy,
        extern_stubbed,
    })
}

fn domain_case_count(domain: &Domain) -> Option<u64> {
    match domain {
        Domain::Exhaustive { variants } => u64::try_from(*variants).ok(),
        Domain::Representatives { values } => u64::try_from(values.len()).ok(),
        Domain::Product { fields } => fields
            .iter()
            .try_fold(1u64, |acc, (_, fdom)| acc.checked_mul(domain_case_count(fdom)?)),
    }
}

fn try_expected_verified_cases(prog: &ResolvedProgram) -> Option<u64> {
    let mut total = 0u64;
    for unit in &prog.units {
        for op in &unit.ops {
            if !matches!(op.body, OpBody::Native(_) | OpBody::ExternExec { .. }) {
                continue;
            }
            let domains = op_param_domains(prog, unit, op);
            let op_cases = domains
                .iter()
                .try_fold(1u64, |acc, pd| acc.checked_mul(domain_case_count(&pd.domain)?))?;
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
    (actual != expected).then(|| ProofStatus::DigestMismatch { field, expected: expected.to_owned(), actual })
}

fn check_file_digest(path: &Path, field: ProofField, expected: &str) -> Result<Option<ProofStatus>, String> {
    match read_bytes(path)? {
        Err(missing) => Ok(Some(missing)),
        Ok(bytes) => Ok(check_digest(field, expected, sha256_hex(&bytes))),
    }
}

pub fn verify_proof(proof_path: &Path, out_dir: &Path, source_root: &Path) -> Result<ProofStatus, String> {
    verify_proof_with_policy(proof_path, out_dir, source_root, ExternPolicy::AllowStubs)
}

pub fn verify_proof_with_policy(
    proof_path: &Path,
    out_dir: &Path,
    source_root: &Path,
    policy: ExternPolicy,
) -> Result<ProofStatus, String> {
    let proof_bytes = match read_bytes(proof_path)? {
        Ok(bytes) => bytes,
        Err(missing) => return Ok(missing),
    };
    let proof_text = match String::from_utf8(proof_bytes) {
        Ok(s) => s,
        Err(e) => return Ok(ProofStatus::Malformed { reason: format!("proof file is not valid UTF-8: {e}") }),
    };
    let chain = match parse_proof(&proof_text) {
        Ok(chain) => chain,
        Err(reason) => return Ok(ProofStatus::Malformed { reason }),
    };

    let mut source_paths: Vec<PathBuf> = Vec::with_capacity(chain.sources.len());
    for (rel_path, expected_sha) in &chain.sources {
        let full = source_root.join(rel_path);
        if let Some(err_status) = check_file_digest(&full, ProofField::Sources, expected_sha)? {
            return Ok(err_status);
        }
        source_paths.push(full);
    }

    let (units, _) = load_units_from_paths(&source_paths)?;
    let prog = check_program(units)?;
    let (_, actual_ir) = emit_canonical_ir(&prog);
    if let Some(mismatch) = check_digest(ProofField::CanonicalIr, &chain.canonical_ir_sha256, actual_ir) {
        return Ok(mismatch);
    }
    if let Some(s) = check_file_digest(&out_dir.join("cairn.ir.json"), ProofField::CanonicalIr, &chain.canonical_ir_sha256)? {
        return Ok(s);
    }

    let regen_header = emit_c_header(&prog);
    let regen_header_sha = sha256_hex(regen_header.as_bytes());
    if let Some(expected_header) = &chain.header_sha256
        && let Some(mismatch) = check_digest(ProofField::Header, expected_header, regen_header_sha.clone())
    {
        return Ok(mismatch);
    }
    let expected_header_disk = chain.header_sha256.as_deref().unwrap_or(&regen_header_sha);
    if let Some(s) = check_file_digest(&out_dir.join("cairn.h"), ProofField::Header, expected_header_disk)? {
        return Ok(s);
    }
    if let Some(expected_rust) = &chain.rust_sha256 {
        let regen_rust = match emit_rust_module(&prog) {
            Ok(src) => src,
            Err(reason) => return Ok(ProofStatus::Malformed { reason }),
        };
        if let Some(mismatch) = check_digest(ProofField::RustModule, expected_rust, sha256_hex(regen_rust.as_bytes())) {
            return Ok(mismatch);
        }
        if let Some(s) = check_file_digest(&out_dir.join("cairn_verified.rs"), ProofField::RustModule, expected_rust)? {
            return Ok(s);
        }
    }

    if let Some(s) = check_file_digest(&out_dir.join("verify.ll"), ProofField::VerifyLlvmIr, &chain.verify_llvm_ir_sha256)? {
        return Ok(s);
    }
    if let Some(s) = check_file_digest(&out_dir.join("release.ll"), ProofField::ReleaseLlvmIr, &chain.release_llvm_ir_sha256)? {
        return Ok(s);
    }
    for (mode, field, expected) in [
        (EmitMode::Verify, ProofField::VerifyLlvmIr, &chain.verify_llvm_ir_sha256),
        (EmitMode::Release, ProofField::ReleaseLlvmIr, &chain.release_llvm_ir_sha256),
    ] {
        let regen = emit_llvm_ir(&prog, mode);
        if let Some(mismatch) = check_digest(field, expected, sha256_hex(regen.as_bytes())) {
            return Ok(mismatch);
        }
    }
    if let Some(s) = check_file_digest(&out_dir.join("libcairn.a"), ProofField::NativeArchive, &chain.native_archive_sha256)? {
        return Ok(s);
    }

    let Some(expected_cases) = try_expected_verified_cases(&prog) else {
        return Ok(ProofStatus::Malformed {
            reason: "expected verified case count overflowed u64".to_owned(),
        });
    };
    if chain.verified_cases != expected_cases {
        return Ok(ProofStatus::DigestMismatch {
            field: ProofField::VerifiedCases,
            expected: chain.verified_cases.to_string(),
            actual: expected_cases.to_string(),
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

    if policy == ExternPolicy::RequireReal
        && (chain.extern_policy == Some(ExternPolicy::AllowStubs) || !chain.extern_stubbed.is_empty())
    {
        return Ok(ProofStatus::DigestMismatch {
            field: ProofField::ExternPolicy,
            expected: ExternPolicy::RequireReal.as_str().to_owned(),
            actual: ExternPolicy::AllowStubs.as_str().to_owned(),
        });
    }

    Ok(ProofStatus::Valid {
        verified_cases: chain.verified_cases,
        canonical_ir_sha256: chain.canonical_ir_sha256,
    })
}
