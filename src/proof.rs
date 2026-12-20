//! Independent falsifiable verifier for `cairn.proof.json` (zero compiler/archiver spawns).

use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use crate::check::check_program;
use crate::ir::emit_canonical_ir;
use crate::json::{Json, parse as parse_json};
use crate::llvm::{EmitMode, emit_llvm_ir};
use crate::sha256::sha256_hex;
use crate::verify::load_units_from_paths;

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
    for (idx, item) in items.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(format!("{} entry #{idx} must be a JSON object", ProofField::Sources));
        }
        let path = req_str(item, "path", &format!("{} entry #{idx} `path`", ProofField::Sources))?;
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
    Ok(ProofChain {
        sources,
        backend,
        compiler,
        canonical_ir_sha256,
        verify_llvm_ir_sha256,
        release_llvm_ir_sha256,
        native_archive_sha256,
        verified_cases,
    })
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

    Ok(ProofStatus::Valid {
        verified_cases: chain.verified_cases,
        canonical_ir_sha256: chain.canonical_ir_sha256,
    })
}
