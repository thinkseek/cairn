//! `cairnc` CLI:
//!   cairnc lint [<file.ca...> | --contract <file.ca>] [--contract <file.ca>] [--manifest <cairn.manifest.json>] [--check-total-rules|--require-total-rules|--smt] [--check-contract-strength] [--json]
//!   cairnc check <file.ca...> [--contract <file.ca>] [--json]
//!   cairnc build <file.ca...> --out <dir> [--contract <file.ca>] [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--emit-rust] [--emit-go] [--go-package <pkg>] [--emit-ts] [--emit-py] [--emit-all] [--fast|--no-native-lib] [--verify-emitted] [--require-total-rules] [--require-strong-contracts] [--json]
//!   cairnc build --manifest <cairn.manifest.json> [--entry <name>...] [--fast|--no-native-lib] [--verify-emitted] [--allow-extern-stubs] [--require-total-rules] [--require-strong-contracts] [--json]
//!   cairnc verify <file.ca...> [--out <dir>] [--contract <file.ca>] [--only-op <op|unit.op>] [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--require-total-rules] [--require-strong-contracts] [--json]
//!   cairnc proof verify (<cairn.proof.json> (--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>] [--header <file>] [--release-ll <file>]) [--source-root <dir>] [--proof-sha256 <hex>] | --manifest <file>) [--require-real-externs] [--strict-targets] [--json]
//!   cairnc proof summary (<cairn.proof.json> [--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>] [--header <file>] [--release-ll <file>]] [--source-root <dir>] | --manifest <file>) [--require-real-externs] [--strict-targets] [--json]
//!   cairnc proof diff <old.proof.json> <new.proof.json> [--json]
//!   cairnc self-verify [--json]
//!   cairnc --help | -h | --version | -V

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicU64, Ordering};

use cairn::ast::{BinOp, Expr, OpBody, OpDecl, Stmt, TypeRef, Unit};
use cairn::check::{
    ResolvedProgram, ResolvedType, apply_contracts, check_op_budget, check_program,
};
use cairn::go_emit::validate_go_package_name;
use cairn::ir::emit_canonical_ir;
use cairn::json::Json;
use cairn::parser::parse_contract_unit;
use cairn::proof::{
    ManifestBuildReport, ManifestEntry, ManifestEntryResult, ManifestVerifyReport, PROOF_SCHEMA,
    ProofStatus, ProofSummary, ProofSummaryOutcome, TargetArtifactOverrides, parse_proof,
    protocols_json, read_manifest, resolve_manifest_entry_go_package,
    resolve_manifest_entry_sources, summarize_proof_with_options, verify_manifest,
    verify_proof_with_options, verify_self_bootstrap,
};
use cairn::sha256::sha256_hex;
use cairn::smt::{
    ProtocolProofRecord, SmtSolver, check_op_contract_strength, check_op_rule_totality,
    check_program_contract_strength, check_program_rule_totality, find_smt_solver, verify_op_smt,
};
use cairn::verify::{
    BuildOptions, BuildReport, EmitTargets, EmittedSourceDigests, ExternPolicy, LockSpec,
    LockStatus, evaluate_lock_spec, evaluate_lock_spec_with_targets, hash_extern_inputs,
    load_units_from_paths, lock_status_message, read_regular_file_bounded, validate_safe_path,
    verify_and_build_fast_with_targets_contracts, verify_and_build_with_policy,
    verify_and_build_with_targets_contracts, verify_emitted_requested,
    write_lock_spec_with_targets,
};

pub const CLI_SCHEMA: &str = "cairn.cli.v1";

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitStatus {
    Ok = 0,
    Usage = 2,
    Check = 3,
    Verify = 4,
    Drift = 5,
}

impl ExitStatus {
    pub fn to_exit_code(self) -> ExitCode {
        ExitCode::from(self as u8)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CliErrorKind {
    Usage,
    Input,
    Check,
    Verify,
    Lock,
    Proof,
}

impl CliErrorKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::Input => "input",
            Self::Check => "check",
            Self::Verify => "verify",
            Self::Lock => "lock",
            Self::Proof => "proof",
        }
    }

    pub const fn exit_status(self) -> ExitStatus {
        match self {
            Self::Usage => ExitStatus::Usage,
            Self::Input | Self::Check => ExitStatus::Check,
            Self::Verify => ExitStatus::Verify,
            Self::Lock | Self::Proof => ExitStatus::Drift,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliError {
    pub kind: CliErrorKind,
    pub message: String,
}

impl CliError {
    pub fn new(kind: CliErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
    pub fn usage(message: impl Into<String>) -> Self {
        Self::new(CliErrorKind::Usage, message)
    }
    pub const fn exit_status(&self) -> ExitStatus {
        self.kind.exit_status()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LintSource {
    Units {
        files: Vec<PathBuf>,
        contracts: Vec<PathBuf>,
    },
    Manifest {
        path: PathBuf,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofTarget {
    OutDir { dir: PathBuf },
    InTree { targets: TargetArtifactOverrides },
}

impl ProofTarget {
    fn as_parts(&self) -> (Option<&Path>, Option<&TargetArtifactOverrides>) {
        match self {
            Self::OutDir { dir } => (Some(dir.as_path()), None),
            Self::InTree { targets } => (None, Some(targets)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofManifestMode {
    Verify {},
    Summary {},
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestBuildFlags {
    pub extern_policy: ExternPolicy,
    pub verify_emitted: bool,
    pub fast: bool,
    pub require_total_rules: bool,
    pub require_strong_contracts: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    Lint {
        source: LintSource,
        json: bool,
        check_total_rules: bool,
        check_contract_strength: bool,
    },
    Check {
        files: Vec<PathBuf>,
        contracts: Vec<PathBuf>,
        json: bool,
    },
    Build {
        files: Vec<PathBuf>,
        contracts: Vec<PathBuf>,
        out_dir: PathBuf,
        extern_inputs: Vec<PathBuf>,
        extern_policy: ExternPolicy,
        lock_path: Option<PathBuf>,
        emit_targets: EmitTargets,
        fast: bool,
        require_total_rules: bool,
        require_strong_contracts: bool,
        json: bool,
    },
    BuildManifest {
        manifest_path: PathBuf,
        entries: Vec<String>,
        flags: ManifestBuildFlags,
        json: bool,
    },
    Verify {
        files: Vec<PathBuf>,
        contracts: Vec<PathBuf>,
        out_dir: PathBuf,
        extern_inputs: Vec<PathBuf>,
        extern_policy: ExternPolicy,
        lock_path: Option<PathBuf>,
        only_op: Option<String>,
        require_total_rules: bool,
        require_strong_contracts: bool,
        json: bool,
    },
    ProofDiff {
        old: PathBuf,
        new: PathBuf,
        json: bool,
    },
    ProofVerify {
        proof_path: PathBuf,
        target: ProofTarget,
        source_root: PathBuf,
        proof_sha256: Option<String>,
        require_real_externs: bool,
        strict_targets: bool,
        json: bool,
    },
    ProofSummary {
        proof_path: PathBuf,
        target: ProofTarget,
        source_root: PathBuf,
        require_real_externs: bool,
        strict_targets: bool,
        json: bool,
    },
    ProofManifest {
        mode: ProofManifestMode,
        manifest_path: PathBuf,
        require_real_externs: bool,
        strict_targets: bool,
        json: bool,
    },
    SelfVerify {
        json: bool,
    },
    Help {
        json: bool,
    },
}

impl Command {
    pub const fn command_name(&self) -> &'static str {
        match self {
            Self::Lint { .. } => "lint",
            Self::Check { .. } => "check",
            Self::Build { .. } | Self::BuildManifest { .. } => "build",
            Self::Verify { .. } => "verify",
            Self::ProofDiff { .. } => "proof diff",
            Self::ProofVerify { .. }
            | Self::ProofManifest {
                mode: ProofManifestMode::Verify {},
                ..
            } => "proof verify",
            Self::ProofSummary { .. }
            | Self::ProofManifest {
                mode: ProofManifestMode::Summary {},
                ..
            } => "proof summary",
            Self::SelfVerify { .. } => "self-verify",
            Self::Help { .. } => "help",
        }
    }

    pub const fn is_json(&self) -> bool {
        match self {
            Self::Lint { json, .. }
            | Self::Check { json, .. }
            | Self::Build { json, .. }
            | Self::BuildManifest { json, .. }
            | Self::Verify { json, .. }
            | Self::ProofDiff { json, .. }
            | Self::ProofVerify { json, .. }
            | Self::ProofSummary { json, .. }
            | Self::ProofManifest { json, .. }
            | Self::SelfVerify { json }
            | Self::Help { json } => *json,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CliOkPayload {
    pub message: Option<String>,
    pub verified_cases: Option<u64>,
    pub ir_sha256: Option<String>,
    pub rust_sha256: Option<String>,
    pub go_sha256: Option<String>,
    pub ts_sha256: Option<String>,
    pub py_sha256: Option<String>,
    pub backend: Option<String>,
    pub extern_policy: Option<String>,
    pub cache_hit: Option<bool>,
    pub only_op: Option<String>,
    pub protocols: Vec<ProtocolProofRecord>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CliReportOutcome {
    Ok(Box<CliOkPayload>),
    Err { kind: CliErrorKind, message: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliReport {
    pub schema: &'static str,
    pub command: String,
    pub outcome: CliReportOutcome,
}

impl CliReport {
    pub fn ok(
        command: &str,
        message: Option<String>,
        verified_cases: Option<u64>,
        ir_sha256: Option<String>,
    ) -> Self {
        Self {
            schema: CLI_SCHEMA,
            command: command.to_owned(),
            outcome: CliReportOutcome::Ok(Box::new(CliOkPayload {
                message,
                verified_cases,
                ir_sha256,
                ..CliOkPayload::default()
            })),
        }
    }

    pub fn err(command: &str, err: &CliError) -> Self {
        Self {
            schema: CLI_SCHEMA,
            command: command.to_owned(),
            outcome: CliReportOutcome::Err {
                kind: err.kind,
                message: err.message.clone(),
            },
        }
    }

    pub fn with_telemetry(
        mut self,
        backend: Option<String>,
        extern_policy: Option<String>,
        cache_hit: Option<bool>,
    ) -> Self {
        if let CliReportOutcome::Ok(ok) = &mut self.outcome {
            ok.backend = backend;
            ok.extern_policy = extern_policy;
            ok.cache_hit = cache_hit;
        }
        self
    }

    pub fn to_json(&self) -> String {
        let mut entries = vec![
            ("schema".to_owned(), Json::String(self.schema.to_owned())),
            (
                "ok".to_owned(),
                Json::Bool(matches!(self.outcome, CliReportOutcome::Ok(_))),
            ),
            ("command".to_owned(), Json::String(self.command.clone())),
        ];
        match &self.outcome {
            CliReportOutcome::Err { kind, message } => {
                entries.push(("kind".to_owned(), Json::String(kind.as_str().to_owned())));
                entries.push(("message".to_owned(), Json::String(message.clone())));
            }
            CliReportOutcome::Ok(ok) => {
                if let Some(msg) = &ok.message {
                    entries.push(("message".to_owned(), Json::String(msg.clone())));
                }
                if let Some(n) = ok.verified_cases {
                    entries.push((
                        "verified_cases".to_owned(),
                        Json::Number(i64::try_from(n).unwrap_or(i64::MAX)),
                    ));
                }
                for (key, val) in [
                    ("ir_sha256", &ok.ir_sha256),
                    ("rust_sha256", &ok.rust_sha256),
                    ("go_sha256", &ok.go_sha256),
                    ("ts_sha256", &ok.ts_sha256),
                    ("py_sha256", &ok.py_sha256),
                    ("backend", &ok.backend),
                    ("extern_policy", &ok.extern_policy),
                ] {
                    if let Some(s) = val {
                        entries.push((key.to_owned(), Json::String(s.clone())));
                    }
                }
                if let Some(hit) = ok.cache_hit {
                    entries.push(("cache_hit".to_owned(), Json::Bool(hit)));
                }
                if let Some(op) = &ok.only_op {
                    entries.push(("only_op".to_owned(), Json::String(op.clone())));
                }
                if !ok.protocols.is_empty() {
                    entries.push(("protocols".into(), protocols_json(&ok.protocols)));
                }
            }
        }
        Json::Object(entries).to_json()
    }
}

struct CliOutcome {
    human_stdout: String,
    report: CliReport,
}

impl CliOutcome {
    fn ok(
        command: &str,
        human_stdout: String,
        cases: Option<u64>,
        ir_sha256: Option<String>,
    ) -> Self {
        let report = CliReport::ok(command, Some(human_stdout.clone()), cases, ir_sha256);
        Self {
            human_stdout,
            report,
        }
    }

    fn ok_mut(&mut self) -> &mut CliOkPayload {
        match &mut self.report.outcome {
            CliReportOutcome::Ok(ok) => ok,
            CliReportOutcome::Err { .. } => unreachable!("CliOutcome always wraps Ok"),
        }
    }

    fn with_telemetry(
        mut self,
        backend: Option<String>,
        extern_policy: Option<String>,
        cache_hit: Option<bool>,
    ) -> Self {
        self.report = self
            .report
            .with_telemetry(backend, extern_policy, cache_hit);
        self
    }

    fn with_protocols(mut self, protocols: Vec<ProtocolProofRecord>) -> Self {
        self.ok_mut().protocols = protocols;
        self
    }

    fn with_rust_sha256(mut self, rust_sha256: Option<String>) -> Self {
        self.ok_mut().rust_sha256 = rust_sha256;
        self
    }

    fn with_only_op(mut self, only_op: String) -> Self {
        self.ok_mut().only_op = Some(only_op);
        self
    }

    fn with_emitted_digests(
        mut self,
        rust: Option<String>,
        go: Option<String>,
        ts: Option<String>,
        py: Option<String>,
    ) -> Self {
        let ok = self.ok_mut();
        ok.rust_sha256 = rust;
        ok.go_sha256 = go;
        ok.ts_sha256 = ts;
        ok.py_sha256 = py;
        self
    }
}

enum ExecOutcome {
    Standard(CliOutcome),
    Lint(Vec<LintWarning>),
    ProofDiff(ProofDiffReport),
    ProofSummary(Box<ProofSummary>),
    ProofManifest {
        report: ManifestVerifyReport,
        mode: ProofManifestMode,
    },
    ManifestBuild(ManifestBuildReport, ExitStatus),
}

fn format_manifest_report_human(report: &ManifestVerifyReport, mode: ProofManifestMode) -> String {
    let summary = matches!(mode, ProofManifestMode::Summary {});
    let tag = if summary {
        "cairnc proof summary"
    } else {
        "cairnc proof"
    };
    let status = if report.ok { "VALID" } else { "FAILED" };
    let proto_summary = if report.protocols_total > 0 {
        format!(
            ", protocols={} (inductive={}/{})",
            report.protocols_total, report.protocols_inductive, report.protocols_total
        )
    } else {
        String::new()
    };
    let mut out = format!(
        "{tag}: {status} (schema={}, verified={}/{}, failed={}, cases={}{proto_summary})",
        report.schema, report.verified, report.total, report.failed, report.verified_cases
    );
    if summary || !report.ok {
        for r in &report.results {
            let mark = if r.ok { "OK" } else { "FAIL" };
            let ir = r
                .ir_sha256
                .as_deref()
                .map(|s| if s.len() > 12 { &s[..12] } else { s })
                .unwrap_or("none");
            let row_proto = if r.protocols_total > 0 {
                format!(
                    ", protocols={} (inductive={}/{})",
                    r.protocols_total, r.protocols_inductive, r.protocols_total
                )
            } else {
                String::new()
            };
            out.push_str(&format!(
                "\n  [{mark}] {} ({}, ir={}{row_proto}): {}",
                r.name, r.status, ir, r.message
            ));
        }
    }
    out
}

fn protocol_status(protocols: &[ProtocolProofRecord]) -> String {
    let total = protocols.len();
    if total == 0 {
        return String::new();
    }
    let ind = protocols.iter().filter(|p| p.inductive).count();
    format!(", protocols={total} (inductive={ind}/{total})")
}

fn format_proof_summary_human(summary: &ProofSummary) -> String {
    let status = if summary.is_verified() {
        "VERIFIED"
    } else {
        "FAILED"
    };
    let policy = summary.extern_policy.as_deref().unwrap_or("unspecified");
    let ir_part = match summary.ir_sha256.as_deref() {
        Some(ir) if ir.len() > 12 => &ir[..12],
        Some(ir) => ir,
        None => "none",
    };
    let base = format!(
        "cairnc proof summary: {status} (schema={}, units={}, ops={}, exhaustive={}, representative={}, extern_policy={policy}, ir={ir_part}{})",
        summary.schema,
        summary.units.len(),
        summary.ops_count,
        summary.exhaustive_ops,
        summary.representative_ops,
        protocol_status(&summary.protocols)
    );
    match &summary.outcome {
        ProofSummaryOutcome::Verified {} => base,
        ProofSummaryOutcome::Failed { message, .. } => format!("{base} — {message}"),
    }
}

fn main() -> ExitCode {
    let raw: Vec<std::ffi::OsString> = env::args_os().skip(1).collect();
    if matches!(
        raw.first().and_then(|a| a.to_str()),
        Some("--version" | "-V")
    ) {
        println!("cairnc {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    let lossy: Vec<String> = raw
        .iter()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let json_hint = detect_json_flag(&lossy);
    let cmd_hint = detect_command_name(&lossy);
    let args = match raw
        .into_iter()
        .map(std::ffi::OsString::into_string)
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(args) => args,
        Err(bad) => {
            let err = CliError::usage(format!(
                "command-line argument is not valid UTF-8: {}",
                bad.to_string_lossy()
            ));
            emit_error(&cmd_hint, &err, json_hint);
            return err.exit_status().to_exit_code();
        }
    };
    match parse_args(&args) {
        Ok(cmd) => {
            let (json, name) = (cmd.is_json(), cmd.command_name());
            match execute(cmd) {
                Ok(ExecOutcome::Lint(warnings)) => report_lint(warnings, json).to_exit_code(),
                Ok(ExecOutcome::ProofDiff(diff)) => report_proof_diff(&diff, json).to_exit_code(),
                Ok(ExecOutcome::Standard(out)) => {
                    println!(
                        "{}",
                        if json {
                            out.report.to_json()
                        } else {
                            out.human_stdout
                        }
                    );
                    ExitStatus::Ok.to_exit_code()
                }
                Ok(ExecOutcome::ProofSummary(summary)) => {
                    if json {
                        println!("{}", summary.to_json());
                    } else if summary.is_verified() {
                        println!("{}", format_proof_summary_human(&summary));
                    } else {
                        eprintln!("{}", format_proof_summary_human(&summary));
                    }
                    if summary.is_verified() {
                        ExitStatus::Ok.to_exit_code()
                    } else {
                        ExitStatus::Drift.to_exit_code()
                    }
                }
                Ok(ExecOutcome::ProofManifest { report, mode }) => {
                    if json {
                        println!("{}", report.to_json());
                    } else if report.ok {
                        println!("{}", format_manifest_report_human(&report, mode));
                    } else {
                        eprintln!("{}", format_manifest_report_human(&report, mode));
                    }
                    if report.ok {
                        ExitStatus::Ok.to_exit_code()
                    } else {
                        ExitStatus::Drift.to_exit_code()
                    }
                }
                Ok(ExecOutcome::ManifestBuild(report, status)) => {
                    if json {
                        println!("{}", report.to_json());
                    } else if report.ok {
                        println!("{}", format_manifest_build_human(&report));
                    } else {
                        eprintln!("{}", format_manifest_build_human(&report));
                    }
                    status.to_exit_code()
                }
                Err(err) => {
                    emit_error(name, &err, json);
                    err.exit_status().to_exit_code()
                }
            }
        }
        Err(err) => {
            emit_error(&cmd_hint, &err, json_hint);
            err.exit_status().to_exit_code()
        }
    }
}

fn emit_error(command: &str, err: &CliError, json: bool) {
    if json {
        println!("{}", CliReport::err(command, err).to_json());
    } else {
        eprintln!("cairnc error: {}", err.message);
    }
}

fn is_value_flag(arg: &str) -> bool {
    matches!(
        arg,
        "--out"
            | "--lock"
            | "--extern"
            | "--contract"
            | "--source-root"
            | "--go-package"
            | "--proof-sha256"
            | "--only-op"
            | "--rust"
            | "--go"
            | "--ts"
            | "--py"
            | "--header"
            | "--release-ll"
            | "--manifest"
            | "--entry"
    )
}

fn detect_json_flag(args: &[String]) -> bool {
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--json" {
            return true;
        }
        i += if is_value_flag(arg) { 2 } else { 1 };
    }
    false
}

fn detect_command_name(args: &[String]) -> String {
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => i += 1,
            a if is_value_flag(a) => i += 2,
            "--help" | "-h" => return "help".to_owned(),
            "proof" => {
                let mut j = i + 1;
                while j < args.len() && args[j] == "--json" {
                    j += 1;
                }
                return match args.get(j).map(String::as_str) {
                    Some("diff") => "proof diff",
                    Some("verify") => "proof verify",
                    Some("summary") => "proof summary",
                    _ => "proof",
                }
                .to_owned();
            }
            a @ ("lint" | "check" | "build" | "verify" | "self-verify") => return a.to_owned(),
            _ => break,
        }
    }
    "cairnc".to_owned()
}

fn take_or_eq(
    args: &[String],
    i: &mut usize,
    flag: &str,
    what: &str,
) -> Result<Option<PathBuf>, CliError> {
    let arg = args[*i].as_str();
    if arg == flag {
        *i += 1;
        let v = args
            .get(*i)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| CliError::usage(format!("{flag} requires {what}")))?;
        return Ok(Some(PathBuf::from(v)));
    }
    if let Some(rest) = arg.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        if rest.is_empty() {
            return Err(CliError::usage(format!("{flag} requires {what}")));
        }
        return Ok(Some(PathBuf::from(rest)));
    }
    Ok(None)
}

fn unknown_flag_error(flag: &str) -> CliError {
    CliError::usage(format!("unknown flag `{flag}`\n{}", usage()))
}

pub fn parse_args(args: &[String]) -> Result<Command, CliError> {
    if args.is_empty() {
        return Err(CliError::usage(usage()));
    }
    let mut json = detect_json_flag(args);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                json = true;
                i += 1;
            }
            "--help" | "-h" => return Ok(Command::Help { json }),
            other if other.starts_with('-') => return Err(unknown_flag_error(other)),
            _ => break,
        }
    }
    let Some(cmd) = args.get(i).map(String::as_str) else {
        return Err(CliError::usage(usage()));
    };
    let rest = &args[i + 1..];
    match cmd {
        "proof" => parse_proof_args(rest, json),
        "self-verify" => parse_self_verify_args(rest, json),
        "lint" | "check" | "build" | "verify" => parse_unit_command(cmd, rest, json),
        _ => Err(CliError::usage(format!(
            "unknown subcommand `{cmd}`\n{}",
            usage()
        ))),
    }
}

fn parse_self_verify_args(args: &[String], mut json: bool) -> Result<Command, CliError> {
    for arg in args {
        match arg.as_str() {
            "--json" => json = true,
            "--help" | "-h" => return Ok(Command::Help { json }),
            other if other.starts_with('-') => return Err(unknown_flag_error(other)),
            other => {
                return Err(CliError::usage(format!(
                    "unexpected argument `{other}`\n{}",
                    usage()
                )));
            }
        }
    }
    Ok(Command::SelfVerify { json })
}

fn parse_unit_command(cmd: &str, args: &[String], mut json: bool) -> Result<Command, CliError> {
    let (mut files, mut extern_inputs, mut contracts) = (Vec::new(), Vec::new(), Vec::new());
    let (mut out_dir, mut lock_path, mut manifest) = (None, None, None);
    let mut extern_policy = ExternPolicy::RequireReal;
    let mut emit_targets = EmitTargets::default();
    let mut fast = false;
    let mut check_total_rules = false;
    let mut check_contract_strength = false;
    let mut require_strong_contracts = false;
    let mut only_op = None;
    let mut manifest_entries: Vec<String> = Vec::new();
    let build_flags = matches!(cmd, "build" | "verify");
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--json" {
            json = true;
        } else if matches!(arg, "--help" | "-h") {
            return Ok(Command::Help { json });
        } else if build_flags
            && let Some(v) = take_or_eq(args, &mut i, "--out", "a directory path")?
        {
            validate_safe_path(&v, "--out").map_err(CliError::usage)?;
            out_dir = Some(v);
        } else if build_flags
            && let Some(v) = take_or_eq(args, &mut i, "--lock", "a lock file path")?
        {
            validate_safe_path(&v, "--lock").map_err(CliError::usage)?;
            lock_path = Some(v);
        } else if build_flags && let Some(v) = take_or_eq(args, &mut i, "--extern", "a file path")?
        {
            validate_safe_path(&v, "--extern").map_err(CliError::usage)?;
            extern_inputs.push(v);
        } else if let Some(v) = take_or_eq(args, &mut i, "--contract", "a contract file path")? {
            validate_safe_path(&v, "--contract").map_err(CliError::usage)?;
            contracts.push(v);
        } else if matches!(cmd, "lint" | "build")
            && let Some(v) = take_or_eq(args, &mut i, "--manifest", "a manifest file path")?
        {
            if manifest.is_some() {
                return Err(CliError::usage("duplicate --manifest flag"));
            }
            validate_safe_path(&v, "--manifest").map_err(CliError::usage)?;
            manifest = Some(v);
        } else if cmd == "build"
            && let Some(v) = take_or_eq(args, &mut i, "--entry", "a manifest entry name")?
        {
            let name = v.to_string_lossy().into_owned();
            if manifest_entries.contains(&name) {
                return Err(CliError::usage(format!("duplicate --entry `{name}`")));
            }
            manifest_entries.push(name);
        } else if build_flags && arg == "--allow-extern-stubs" {
            extern_policy = ExternPolicy::AllowStubs;
        } else if cmd == "verify"
            && let Some(v) = take_or_eq(args, &mut i, "--only-op", "an op name")?
        {
            only_op = Some(v.to_string_lossy().into_owned());
        } else if cmd == "build" && arg == "--emit-rust" {
            emit_targets.rust = true;
        } else if cmd == "build" && arg == "--emit-go" {
            emit_targets.go = true;
        } else if cmd == "build"
            && let Some(v) = take_or_eq(args, &mut i, "--go-package", "a Go package name")?
        {
            let pkg = v.to_string_lossy().into_owned();
            validate_go_package_name(&pkg).map_err(CliError::usage)?;
            emit_targets.go = true;
            emit_targets.go_package = Some(pkg);
        } else if cmd == "build" && arg == "--emit-ts" {
            emit_targets.ts = true;
        } else if cmd == "build" && arg == "--emit-py" {
            emit_targets.py = true;
        } else if cmd == "build" && arg == "--verify-emitted" {
            emit_targets.verify_emitted = true;
        } else if cmd == "build" && matches!(arg, "--fast" | "--no-native-lib") {
            fast = true;
        } else if cmd == "build" && arg == "--emit-all" {
            emit_targets.rust = true;
            emit_targets.go = true;
            emit_targets.ts = true;
            emit_targets.py = true;
        } else if (cmd == "lint"
            && matches!(
                arg,
                "--check-total-rules" | "--require-total-rules" | "--smt"
            ))
            || (build_flags && arg == "--require-total-rules")
        {
            check_total_rules = true;
        } else if cmd == "lint" && arg == "--check-contract-strength" {
            check_contract_strength = true;
        } else if build_flags && arg == "--require-strong-contracts" {
            require_strong_contracts = true;
        } else if arg.starts_with('-') {
            return Err(unknown_flag_error(arg));
        } else {
            let p = PathBuf::from(arg);
            validate_safe_path(&p, "source").map_err(CliError::usage)?;
            files.push(p);
        }
        i += 1;
    }
    let t = &emit_targets;
    if manifest.is_some()
        && cmd == "build"
        && (!files.is_empty()
            || !contracts.is_empty()
            || out_dir.is_some()
            || lock_path.is_some()
            || !extern_inputs.is_empty()
            || t.rust
            || t.go
            || t.ts
            || t.py)
    {
        return Err(CliError::usage(
            "--manifest cannot be combined with positional `.ca` files, --out, --lock, --contract, --extern, --emit-*, or --go-package (targets come from the manifest)",
        ));
    }
    if !manifest_entries.is_empty() && manifest.is_none() {
        return Err(CliError::usage("--entry requires --manifest"));
    }
    if manifest.is_some() && (!files.is_empty() || !contracts.is_empty()) {
        return Err(CliError::usage(
            "--manifest cannot be combined with positional `.ca` files or --contract flags",
        ));
    }
    if manifest.is_none() && files.is_empty() && (cmd != "lint" || contracts.is_empty()) {
        return Err(CliError::usage(format!(
            "no `.ca` input files provided\n{}",
            usage()
        )));
    }
    if only_op.is_some() && lock_path.is_some() {
        return Err(CliError::usage(
            "--only-op is an incremental partial check and cannot be combined with --lock",
        ));
    }
    if !contracts.is_empty() && lock_path.is_some() {
        return Err(CliError::usage("--contract cannot be combined with --lock"));
    }
    let out_dir = out_dir.unwrap_or_else(|| PathBuf::from("cairn-out"));
    Ok(match cmd {
        "lint" => Command::Lint {
            source: match manifest {
                Some(path) => LintSource::Manifest { path },
                None => LintSource::Units { files, contracts },
            },
            json,
            check_total_rules,
            check_contract_strength,
        },
        "check" => Command::Check {
            files,
            contracts,
            json,
        },
        "build" => match manifest {
            Some(manifest_path) => Command::BuildManifest {
                manifest_path,
                entries: manifest_entries,
                flags: ManifestBuildFlags {
                    extern_policy,
                    verify_emitted: emit_targets.verify_emitted,
                    fast,
                    require_total_rules: check_total_rules,
                    require_strong_contracts,
                },
                json,
            },
            None => Command::Build {
                files,
                contracts,
                out_dir,
                extern_inputs,
                extern_policy,
                lock_path,
                emit_targets,
                fast,
                require_total_rules: check_total_rules,
                require_strong_contracts,
                json,
            },
        },
        _ => Command::Verify {
            files,
            contracts,
            out_dir,
            extern_inputs,
            extern_policy,
            lock_path,
            only_op,
            require_total_rules: check_total_rules,
            require_strong_contracts,
            json,
        },
    })
}

fn try_take_target_flag(
    args: &[String],
    i: &mut usize,
    targets: &mut TargetArtifactOverrides,
) -> Result<bool, CliError> {
    for (flag, slot) in [
        ("--rust", &mut targets.rust),
        ("--go", &mut targets.go),
        ("--ts", &mut targets.ts),
        ("--py", &mut targets.py),
        ("--header", &mut targets.header),
        ("--release-ll", &mut targets.release_ll),
    ] {
        if let Some(v) = take_or_eq(args, i, flag, "a file path")? {
            if slot.is_some() {
                return Err(CliError::usage(format!("duplicate {flag} flag")));
            }
            validate_safe_path(&v, flag).map_err(CliError::usage)?;
            *slot = Some(v);
            return Ok(true);
        }
    }
    Ok(false)
}

fn parse_proof_args(args: &[String], mut json: bool) -> Result<Command, CliError> {
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                json = true;
                i += 1;
            }
            "--help" | "-h" => return Ok(Command::Help { json }),
            _ => break,
        }
    }
    if args.get(i).is_some_and(|s| s == "diff") {
        let mut paths = Vec::new();
        for arg in &args[i + 1..] {
            match arg.as_str() {
                "--json" => json = true,
                "--help" | "-h" => return Ok(Command::Help { json }),
                flag if flag.starts_with('-') => return Err(unknown_flag_error(flag)),
                path => {
                    let p = PathBuf::from(path);
                    validate_safe_path(&p, "proof").map_err(CliError::usage)?;
                    paths.push(p);
                }
            }
        }
        let Ok([old, new]): Result<[PathBuf; 2], _> = paths.try_into() else {
            return Err(CliError::usage(format!(
                "proof diff requires two proof paths\n{}",
                usage()
            )));
        };
        return Ok(Command::ProofDiff { old, new, json });
    }
    let Some(subcmd @ ("verify" | "summary")) = args.get(i).map(String::as_str) else {
        return Err(CliError::usage(format!(
            "expected `proof verify`, `proof summary`, or `proof diff`\n{}",
            usage()
        )));
    };
    i += 1;
    let (mut proof_path, mut out_dir, mut source_root, mut manifest_path) =
        (None, None, None, None);
    let mut targets = TargetArtifactOverrides::default();
    let mut require_real_externs = false;
    let mut strict_targets = false;
    let mut proof_sha256 = None;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--json" {
            json = true;
        } else if matches!(arg, "--help" | "-h") {
            return Ok(Command::Help { json });
        } else if subcmd == "verify"
            && let Some(v) = take_or_eq(args, &mut i, "--proof-sha256", "a SHA-256 digest")?
        {
            let pin = v.to_string_lossy();
            if pin.len() != 64
                || !pin.bytes().all(|b| b.is_ascii_hexdigit())
                || proof_sha256.is_some()
            {
                return Err(CliError::usage(
                    "--proof-sha256 requires a single 64-digit hexadecimal digest",
                ));
            }
            proof_sha256 = Some(pin.to_ascii_lowercase());
        } else if arg == "--require-real-externs" {
            require_real_externs = true;
        } else if arg == "--strict-targets" {
            strict_targets = true;
        } else if let Some(v) = take_or_eq(args, &mut i, "--manifest", "a manifest file path")? {
            if manifest_path.is_some() {
                return Err(CliError::usage("duplicate --manifest flag"));
            }
            validate_safe_path(&v, "--manifest").map_err(CliError::usage)?;
            manifest_path = Some(v);
        } else if let Some(v) = take_or_eq(args, &mut i, "--out", "a directory path")? {
            validate_safe_path(&v, "--out").map_err(CliError::usage)?;
            out_dir = Some(v);
        } else if let Some(v) = take_or_eq(args, &mut i, "--source-root", "a directory path")? {
            validate_safe_path(&v, "--source-root").map_err(CliError::usage)?;
            source_root = Some(v);
        } else if try_take_target_flag(args, &mut i, &mut targets)? {
        } else if arg.starts_with('-') {
            return Err(unknown_flag_error(arg));
        } else if proof_path.is_none() {
            let p = PathBuf::from(arg);
            validate_safe_path(&p, "proof").map_err(CliError::usage)?;
            proof_path = Some(p);
        } else {
            return Err(CliError::usage(format!(
                "unexpected argument `{arg}`\n{}",
                usage()
            )));
        }
        i += 1;
    }
    if let Some(manifest_path) = manifest_path {
        if proof_path.is_some()
            || out_dir.is_some()
            || source_root.is_some()
            || !targets.is_empty()
            || proof_sha256.is_some()
        {
            return Err(CliError::usage(
                "--manifest cannot be combined with a positional proof path, --out, --source-root, --proof-sha256, or explicit target flags",
            ));
        }
        return Ok(Command::ProofManifest {
            mode: if subcmd == "summary" {
                ProofManifestMode::Summary {}
            } else {
                ProofManifestMode::Verify {}
            },
            manifest_path,
            require_real_externs,
            strict_targets,
            json,
        });
    }
    let proof_path = proof_path
        .ok_or_else(|| CliError::usage(format!("missing proof file path\n{}", usage())))?;
    let source_root = source_root.unwrap_or_else(|| PathBuf::from("."));
    let targets = (!targets.is_empty()).then_some(targets);
    if out_dir.is_some() && targets.is_some() {
        return Err(CliError::usage(
            "--out cannot be combined with explicit target flags (--rust/--go/--ts/--py/--header/--release-ll)",
        ));
    }
    if subcmd == "summary" {
        let target = match targets {
            Some(targets) => ProofTarget::InTree { targets },
            None => ProofTarget::OutDir {
                dir: out_dir.unwrap_or_else(|| {
                    proof_path
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."))
                        .to_path_buf()
                }),
            },
        };
        return Ok(Command::ProofSummary {
            proof_path,
            target,
            source_root,
            require_real_externs,
            strict_targets,
            json,
        });
    }
    let target = match (out_dir, targets) {
        (Some(dir), None) => ProofTarget::OutDir { dir },
        (None, Some(targets)) => ProofTarget::InTree { targets },
        _ => {
            return Err(CliError::usage(format!(
                "--out or at least one explicit target flag (--rust/--go/--ts/--py/--header/--release-ll) is required\n{}",
                usage()
            )));
        }
    };
    Ok(Command::ProofVerify {
        proof_path,
        target,
        source_root,
        proof_sha256,
        require_real_externs,
        strict_targets,
        json,
    })
}

pub fn classify_lock_status(status: &LockStatus, lock_path: &Path) -> Result<(), CliError> {
    match status {
        LockStatus::CacheHit {} => Ok(()),
        LockStatus::CacheMiss { .. } | LockStatus::Tampered { .. } => Err(CliError::new(
            CliErrorKind::Lock,
            lock_status_message(status, lock_path),
        )),
    }
}

pub fn classify_proof_status(status: ProofStatus) -> Result<(u64, String), CliError> {
    match status {
        ProofStatus::Valid {
            verified_cases,
            canonical_ir_sha256,
        } => Ok((verified_cases, canonical_ir_sha256)),
        ProofStatus::MissingArtifact { path } => Err(CliError::new(
            CliErrorKind::Proof,
            format!("proof missing artifact `{path}`"),
        )),
        ProofStatus::DigestMismatch {
            field,
            expected,
            actual,
        } => Err(CliError::new(
            CliErrorKind::Proof,
            format!("proof digest mismatch on {field}: expected {expected}, actual {actual}"),
        )),
        ProofStatus::Malformed { reason } => Err(CliError::new(
            CliErrorKind::Proof,
            format!("malformed proof: {reason}"),
        )),
    }
}

type CheckedProgram = (
    ResolvedProgram,
    Vec<(String, String)>,
    Vec<(String, String)>,
    String,
);

pub fn prog_has_extern_c(prog: &ResolvedProgram) -> bool {
    prog.units.iter().any(|u| {
        u.ops
            .iter()
            .any(|op| matches!(op.body, OpBody::ExternC { .. }))
    })
}

type ContractUnits = (Vec<Unit>, Vec<(String, String)>);
type ImplUnitsWithContracts = (Vec<Unit>, Vec<(String, String)>, Vec<(String, String)>);

fn load_contract_files(paths: &[PathBuf]) -> Result<ContractUnits, CliError> {
    let mut units = Vec::new();
    let mut digests = Vec::new();
    let mut seen = BTreeSet::new();
    for p in paths {
        let name = p
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| p.display().to_string());
        if !seen.insert(name.clone()) {
            return Err(CliError::new(
                CliErrorKind::Input,
                format!(
                    "duplicate contract filename `{name}` (`{}` collides with an earlier --contract input)",
                    p.display()
                ),
            ));
        }
        validate_safe_path(p, "contract").map_err(|e| CliError::new(CliErrorKind::Input, e))?;
        let bytes = read_regular_file_bounded(p, 16 * 1024 * 1024, "contract")
            .map_err(|e| CliError::new(CliErrorKind::Input, e))?;
        let content = String::from_utf8(bytes).map_err(|e| {
            CliError::new(
                CliErrorKind::Input,
                format!("failed to read `{}`: {e}", p.display()),
            )
        })?;
        let sha = sha256_hex(content.as_bytes());
        let unit = parse_contract_unit(&content)
            .map_err(|e| CliError::new(CliErrorKind::Input, format!("{}:{e}", p.display())))?;
        units.push(unit);
        digests.push((name, sha));
    }
    digests.sort_by(|a, b| a.0.cmp(&b.0));
    Ok((units, digests))
}

fn load_units_with_contracts(
    files: &[PathBuf],
    contracts: &[PathBuf],
) -> Result<ImplUnitsWithContracts, CliError> {
    let (mut units, source_digests) =
        load_units_from_paths(files).map_err(|e| CliError::new(CliErrorKind::Input, e))?;
    let contract_digests = if contracts.is_empty() {
        Vec::new()
    } else {
        let (contract_units, digests) = load_contract_files(contracts)?;
        apply_contracts(&mut units, &contract_units)
            .map_err(|e| CliError::new(CliErrorKind::Check, e))?;
        digests
    };
    Ok((units, source_digests, contract_digests))
}

fn load_and_check(files: &[PathBuf], contracts: &[PathBuf]) -> Result<CheckedProgram, CliError> {
    let (units, digests, contract_digests) = load_units_with_contracts(files, contracts)?;
    let prog = check_program(units).map_err(|e| CliError::new(CliErrorKind::Check, e))?;
    let (_, ir_sha256) = emit_canonical_ir(&prog);
    Ok((prog, digests, contract_digests, ir_sha256))
}

struct LintWarning {
    op: String,
    code: &'static str,
    message: String,
}

type LintSink<'a> = dyn FnMut(&'static str, &'static str) + 'a;

struct ProofDiffReport {
    ir_changed: bool,
    backend_changed: bool,
    cases_delta: i64,
    sources_changed: bool,
    artifacts_changed: bool,
    externs_changed: bool,
    protocols_changed: bool,
}

impl ProofDiffReport {
    const fn identical(&self) -> bool {
        !self.ir_changed
            && !self.backend_changed
            && self.cases_delta == 0
            && !self.sources_changed
            && !self.artifacts_changed
            && !self.externs_changed
            && !self.protocols_changed
    }
}

fn diff_proofs(old: &cairn::proof::ProofChain, new: &cairn::proof::ProofChain) -> ProofDiffReport {
    let delta = i128::from(new.verified_cases) - i128::from(old.verified_cases);
    let cases_delta = i64::try_from(delta).unwrap_or(if delta > 0 { i64::MAX } else { i64::MIN });
    let artifacts_changed = old.compiler != new.compiler
        || old.verify_llvm_ir_sha256 != new.verify_llvm_ir_sha256
        || old.release_llvm_ir_sha256 != new.release_llvm_ir_sha256
        || old.native_archive_sha256 != new.native_archive_sha256
        || old.header_sha256 != new.header_sha256
        || old.rust_sha256 != new.rust_sha256
        || old.go_package != new.go_package
        || old.go_sha256 != new.go_sha256
        || old.ts_sha256 != new.ts_sha256
        || old.py_sha256 != new.py_sha256;
    let externs_changed = old.extern_policy != new.extern_policy
        || old.extern_stubbed != new.extern_stubbed
        || old.has_stub_list() != new.has_stub_list()
        || old.extern_inputs != new.extern_inputs
        || old.extern_bindings != new.extern_bindings;
    ProofDiffReport {
        ir_changed: old.canonical_ir_sha256 != new.canonical_ir_sha256,
        backend_changed: old.backend != new.backend,
        cases_delta,
        sources_changed: old.sources != new.sources || old.contracts != new.contracts,
        artifacts_changed,
        externs_changed,
        protocols_changed: old.protocols != new.protocols,
    }
}

fn report_proof_diff(diff: &ProofDiffReport, json: bool) -> ExitStatus {
    let identical = diff.identical();
    if json {
        let report = Json::Object(vec![
            ("schema".into(), Json::String(CLI_SCHEMA.into())),
            ("command".into(), Json::String("proof diff".into())),
            ("ok".into(), Json::Bool(identical)),
            ("identical".into(), Json::Bool(identical)),
            ("ir_changed".into(), Json::Bool(diff.ir_changed)),
            ("backend_changed".into(), Json::Bool(diff.backend_changed)),
            ("cases_delta".into(), Json::Number(diff.cases_delta)),
            ("sources_changed".into(), Json::Bool(diff.sources_changed)),
            (
                "artifacts_changed".into(),
                Json::Bool(diff.artifacts_changed),
            ),
            ("externs_changed".into(), Json::Bool(diff.externs_changed)),
            (
                "protocols_changed".into(),
                Json::Bool(diff.protocols_changed),
            ),
        ]);
        println!("{}", report.to_json());
    } else if identical {
        println!("cairnc proof diff: identical");
    } else {
        eprintln!(
            "cairnc proof diff: drift (ir_changed={}, backend_changed={}, cases_delta={}, sources_changed={}, artifacts_changed={}, externs_changed={}, protocols_changed={})",
            diff.ir_changed,
            diff.backend_changed,
            diff.cases_delta,
            diff.sources_changed,
            diff.artifacts_changed,
            diff.externs_changed,
            diff.protocols_changed
        );
    }
    if identical {
        ExitStatus::Ok
    } else {
        ExitStatus::Drift
    }
}

fn load_proof_for_diff(path: &Path) -> Result<cairn::proof::ProofChain, CliError> {
    let bytes = read_regular_file_bounded(path, 16 * 1024 * 1024, "proof")
        .map_err(|e| CliError::new(CliErrorKind::Input, e))?;
    let text = String::from_utf8(bytes)
        .map_err(|e| CliError::new(CliErrorKind::Input, format!("{}: {e}", path.display())))?;
    let mut proof = parse_proof(&text)
        .map_err(|e| CliError::new(CliErrorKind::Input, format!("{}: {e}", path.display())))?;
    proof.sources.sort_unstable();
    proof.contracts.sort_unstable();
    proof.extern_stubbed.sort_unstable();
    proof.extern_inputs.sort_unstable();
    proof.extern_bindings.sort_by(|a, b| {
        (&a.op, &a.c_symbol, &a.command, a.boundary_rules).cmp(&(
            &b.op,
            &b.c_symbol,
            &b.command,
            b.boundary_rules,
        ))
    });
    proof
        .protocols
        .sort_by(|a, b| (&a.unit, &a.name).cmp(&(&b.unit, &b.name)));
    Ok(proof)
}

fn lint_manifest(
    manifest_path: &Path,
    check_total_rules: bool,
    check_contract_strength: bool,
) -> Result<Vec<LintWarning>, CliError> {
    let manifest =
        read_manifest(manifest_path).map_err(|e| CliError::new(CliErrorKind::Check, e))?;
    let entries = manifest.entries;
    let results: Vec<(String, Result<Vec<LintWarning>, String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = entries
            .iter()
            .map(|entry| {
                scope.spawn(move || {
                    let res = (|| -> Result<Vec<LintWarning>, String> {
                        let (sources, contracts) = resolve_manifest_entry_sources(entry)?;
                        lint(
                            &sources,
                            check_total_rules,
                            check_contract_strength,
                            &contracts,
                        )
                        .map_err(|e| e.message)
                    })();
                    (entry.name.clone(), res)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("manifest lint worker panicked"))
            .collect()
    });
    let mut warnings = Vec::new();
    let mut errors = Vec::new();
    for (name, res) in results {
        match res {
            Ok(ws) => warnings.extend(ws.into_iter().map(|w| LintWarning {
                op: format!("{name}:{}", w.op),
                code: w.code,
                message: w.message,
            })),
            Err(e) => errors.push((name, e)),
        }
    }
    warnings.sort_by(|a, b| (&a.op, a.code, &a.message).cmp(&(&b.op, b.code, &b.message)));
    errors.sort_by(|a, b| a.0.cmp(&b.0));
    if !errors.is_empty() {
        let msg = errors
            .into_iter()
            .map(|(name, e)| format!("manifest entry `{name}`: {e}"))
            .collect::<Vec<_>>()
            .join("\n");
        return Err(CliError::new(CliErrorKind::Check, msg));
    }
    Ok(warnings)
}

fn report_lint(warnings: Vec<LintWarning>, json: bool) -> ExitStatus {
    let ok = warnings.is_empty();
    if json {
        let items = warnings
            .into_iter()
            .map(|w| {
                Json::Object(vec![
                    ("op".into(), Json::String(w.op)),
                    ("code".into(), Json::String(w.code.into())),
                    ("message".into(), Json::String(w.message)),
                ])
            })
            .collect();
        let report = Json::Object(vec![
            ("schema".into(), Json::String(CLI_SCHEMA.into())),
            ("command".into(), Json::String("lint".into())),
            ("ok".into(), Json::Bool(ok)),
            ("warnings".into(), Json::Array(items)),
        ]);
        println!("{}", report.to_json());
    } else if ok {
        println!("cairnc lint: OK");
    } else {
        for w in warnings {
            eprintln!("{}: {}: {}", w.op, w.code, w.message);
        }
    }
    if ok {
        ExitStatus::Ok
    } else {
        ExitStatus::Check
    }
}

fn lint(
    files: &[PathBuf],
    check_total_rules: bool,
    check_contract_strength: bool,
    contracts: &[PathBuf],
) -> Result<Vec<LintWarning>, CliError> {
    let mut units = if files.is_empty() {
        load_contract_files(contracts)?.0
    } else {
        load_units_with_contracts(files, contracts)?.0
    };
    // Retain source literals: `check_program` desugars `..base` into field copies.
    let prog = check_program(units.clone()).map_err(|e| CliError::new(CliErrorKind::Check, e))?;
    units.sort_by(|a, b| a.name.cmp(&b.name));
    let mut warnings = Vec::new();
    for unit in &units {
        let checked_unit = prog
            .units
            .iter()
            .find(|u| u.name == unit.name)
            .unwrap_or(unit);
        for op in &unit.ops {
            if op.is_contract_stub {
                continue;
            }
            let OpBody::Native(body) = &op.body else {
                continue;
            };
            let name = format!("{}.{}", unit.name, op.name);
            let mut warn = |code: &'static str, message: &'static str| {
                warnings.push(LintWarning {
                    op: name.clone(),
                    code,
                    message: message.to_string(),
                })
            };
            if op.budget.steps > 64 {
                let checked_op = checked_unit
                    .ops
                    .iter()
                    .find(|o| o.name == op.name)
                    .unwrap_or(op);
                let cost = check_op_budget(&prog, checked_unit, checked_op)
                    .map_err(|e| CliError::new(CliErrorKind::Check, e.message()))?;
                if op.budget.steps > cost.steps.saturating_mul(4) {
                    warn("lazy_budget", "Tighten the declared step budget");
                }
            }
            let mut vars: Vec<(&str, Option<ResolvedType>)> = op
                .params
                .iter()
                .map(|p| (p.name.as_str(), resolve_struct(&prog, unit, &p.ty)))
                .collect();
            lint_block(&prog, unit, body, &mut vars, &mut warn);
        }
    }
    if check_total_rules || check_contract_strength {
        let required_by = match (check_total_rules, check_contract_strength) {
            (true, true) => "--check-total-rules and --check-contract-strength",
            (false, true) => "--check-contract-strength",
            _ => "--check-total-rules",
        };
        let solver = required_solver(CliErrorKind::Check, required_by)?;
        let mut push_smt = |op: String, code: &'static str, title: &str, w: String| {
            let message = format!("{title}:\n{}", w.trim_end());
            warnings.push(LintWarning { op, code, message });
        };
        let smt_err = |e| CliError::new(CliErrorKind::Check, e);
        if check_total_rules {
            let (code, title) = (
                "uncovered_rule",
                "rule clauses do not cover all inputs; uncovered witness",
            );
            for (op, w) in check_program_rule_totality(&prog, &solver).map_err(smt_err)? {
                push_smt(op, code, title, w);
            }
        }
        if check_contract_strength {
            let (code, title) = (
                "underconstrained_contract",
                "contract does not uniquely determine outputs; under-constrained witness",
            );
            for (op, w) in check_program_contract_strength(&prog, &solver).map_err(smt_err)? {
                push_smt(op, code, title, w);
            }
        }
    }
    Ok(warnings)
}

fn required_solver(kind: CliErrorKind, flag: &str) -> Result<SmtSolver, CliError> {
    let msg = format!(
        "SMT solver (`z3` or `bitwuzla`) is required for {flag} but none was found on PATH"
    );
    find_smt_solver().ok_or_else(|| CliError::new(kind, msg))
}

fn require_contract_check(
    prog: &ResolvedProgram,
    target: Option<(&Unit, &OpDecl)>,
    strong: bool,
) -> Result<(), CliError> {
    let flag = ["--require-total-rules", "--require-strong-contracts"][strong as usize];
    let solver = required_solver(CliErrorKind::Verify, flag)?;
    let err = |e| CliError::new(CliErrorKind::Verify, e);
    let findings = match (strong, target) {
        (true, Some((u, o))) => check_op_contract_strength(prog, u, o, &solver)
            .map_err(err)?
            .map(|w| vec![(format!("{}.{}", u.name, o.name), w)])
            .unwrap_or_default(),
        (true, None) => check_program_contract_strength(prog, &solver).map_err(err)?,
        (false, Some((u, o))) => check_op_rule_totality(prog, u, o, &solver)
            .map_err(err)?
            .map(|w| vec![(format!("{}.{}", u.name, o.name), w)])
            .unwrap_or_default(),
        (false, None) => check_program_rule_totality(prog, &solver).map_err(err)?,
    };
    if findings.is_empty() {
        return Ok(());
    }
    let mut msg = String::from(match strong {
        true => "UNDERCONSTRAINED CONTRACT: rule contract does not uniquely determine all outputs:",
        false => "UNCOVERED RULE: rule clauses do not cover all inputs:",
    });
    for (op, w) in findings {
        msg.push_str(&format!("\n  op: {op}"));
        if !w.trim().is_empty() {
            msg.push_str(&format!("\n{}", w.trim_end()));
        }
    }
    Err(CliError::new(CliErrorKind::Verify, msg))
}

fn resolve_struct(prog: &ResolvedProgram, unit: &Unit, ty: &TypeRef) -> Option<ResolvedType> {
    match prog.resolve_type(unit, ty) {
        Ok(ty @ ResolvedType::Struct { .. }) => Some(ty),
        _ => None,
    }
}

fn lint_block<'a>(
    prog: &ResolvedProgram,
    unit: &Unit,
    body: &'a [Stmt],
    vars: &mut Vec<(&'a str, Option<ResolvedType>)>,
    warn: &mut LintSink,
) -> bool {
    let scope = vars.len();
    let mut returns = false;
    for stmt in body {
        match stmt {
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                lint_expr(prog, unit, cond, vars, warn);
                let then_returns = lint_block(prog, unit, then_body, vars, warn);
                if then_returns && !else_body.is_empty() {
                    warn("redundant_else", "Drop the else after a returning branch");
                }
                let else_returns = lint_block(prog, unit, else_body, vars, warn);
                returns |= then_returns && else_returns;
            }
            Stmt::Repeat { count, body, .. } => {
                returns |= lint_block(prog, unit, body, vars, warn) && *count > 0;
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                lint_expr(prog, unit, scrutinee, vars, warn);
                let mut all = !arms.is_empty();
                for arm in arms {
                    all &= lint_block(prog, unit, &arm.body, vars, warn);
                }
                returns |= all;
            }
            Stmt::Let { expr, name, ty, .. } => {
                lint_expr(prog, unit, expr, vars, warn);
                vars.push((name.as_str(), resolve_struct(prog, unit, ty)));
            }
            Stmt::Assign { expr, .. } | Stmt::Return { expr, .. } => {
                lint_expr(prog, unit, expr, vars, warn);
                returns |= matches!(stmt, Stmt::Return { .. });
            }
        }
    }
    vars.truncate(scope);
    returns
}

fn lint_expr(
    prog: &ResolvedProgram,
    unit: &Unit,
    expr: &Expr,
    vars: &[(&str, Option<ResolvedType>)],
    warn: &mut LintSink,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Eq | BinOp::Ne)
                && matches!((&**lhs, &**rhs), (Expr::Bool(_), _) | (_, Expr::Bool(_)))
            {
                warn("bool_verbosity", "Avoid comparing a boolean to a literal");
            }
            lint_expr(prog, unit, lhs, vars, warn);
            lint_expr(prog, unit, rhs, vars, warn);
        }
        Expr::StructLit {
            name,
            fields,
            spread,
        } => {
            let target = resolve_struct(prog, unit, &TypeRef::Named(name.clone()));
            let mut copies = BTreeMap::new();
            for (field_name, value) in fields {
                if spread.is_none()
                    && let Some(target) = &target
                    && let Expr::Field { base, field } = value
                    && field_name == field
                    && let Expr::Ident(id) = &**base
                    && vars
                        .iter()
                        .rev()
                        .find(|(v, _)| *v == id.as_str())
                        .and_then(|(_, ty)| ty.as_ref())
                        == Some(target)
                {
                    *copies.entry(id).or_insert(0usize) += 1;
                }
                lint_expr(prog, unit, value, vars, warn);
            }
            if copies.values().any(|&n| n >= 3) {
                warn("struct_copy_bloat", "Use ..base for unchanged fields");
            }
            if let Some(base) = spread {
                lint_expr(prog, unit, base, vars, warn);
            }
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Field { base: expr, .. } => {
            lint_expr(prog, unit, expr, vars, warn)
        }
        Expr::Call { args, .. } => {
            for arg in args {
                lint_expr(prog, unit, arg, vars, warn);
            }
        }
        Expr::Bool(_) | Expr::Int(_) | Expr::Int64(_) | Expr::Ident(_) => {}
    }
}

fn resolve_only_op<'a>(
    prog: &'a ResolvedProgram,
    target: &str,
) -> Result<(&'a Unit, &'a cairn::ast::OpDecl, String), CliError> {
    let all: Vec<(&Unit, &cairn::ast::OpDecl)> = prog
        .units
        .iter()
        .flat_map(|u| u.ops.iter().map(move |op| (u, op)))
        .collect();
    let qualified: Vec<_> = all
        .iter()
        .copied()
        .filter(|(u, op)| format!("{}.{}", u.name, op.name) == target)
        .collect();
    let matches = if qualified.is_empty() {
        all.iter()
            .copied()
            .filter(|(_, op)| op.name == target)
            .collect::<Vec<_>>()
    } else {
        qualified
    };
    match matches.as_slice() {
        [] => Err(CliError::new(
            CliErrorKind::Check,
            format!("--only-op `{target}`: no matching op"),
        )),
        [(unit, op)] => Ok((unit, op, format!("{}.{}", unit.name, op.name))),
        _ => Err(CliError::new(
            CliErrorKind::Check,
            format!(
                "--only-op `{target}` is ambiguous across units: {}",
                matches
                    .iter()
                    .map(|(u, op)| format!("{}.{}", u.name, op.name))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
    }
}

fn format_verified_line(subcmd: &str, report: &BuildReport, lock: Option<&Path>) -> String {
    let mut extra = String::new();
    for (label, path) in [
        ("rust", &report.rust_path),
        ("go", &report.go_path),
        ("ts", &report.ts_path),
        ("py", &report.py_path),
    ] {
        if let Some(p) = path {
            extra.push_str(&format!(", {label}={}", p.display()));
        }
    }
    extra.push_str(&protocol_status(&report.protocols));
    let base = format!(
        "cairnc {subcmd}: VERIFIED ({} machine-code cases, backend={}, ir={}, archive={}, proof={}{extra})",
        report.verified_cases,
        report.backend.as_str(),
        &report.ir_sha256[..12],
        report.archive_path.display(),
        report.proof_path.display()
    );
    match lock {
        Some(p) => format!("{base} + lock {}", p.display()),
        None => base,
    }
}

fn format_manifest_build_human(report: &ManifestBuildReport) -> String {
    let status = if report.ok {
        "BUILT"
    } else {
        "FAILED (no files written)"
    };
    let mut out = format!(
        "cairnc build: {status} (schema={}, built={}/{}, failed={}, cases={}{})",
        report.schema,
        report.built,
        report.total,
        report.failed,
        report.verified_cases,
        if report.protocols_total > 0 {
            format!(
                ", protocols={} (inductive={}/{})",
                report.protocols_total, report.protocols_inductive, report.protocols_total
            )
        } else {
            String::new()
        }
    );
    for r in &report.results {
        let mark = if r.ok { "OK" } else { "FAIL" };
        out.push_str(&format!(
            "\n  [{mark}] {} ({}): {}",
            r.name, r.status, r.message
        ));
    }
    out
}

/// Per-entry scratch output directory, removed on drop (success or failure).
struct ScratchDir(PathBuf);

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

fn manifest_rel_path(entry: &ManifestEntry, path: &Path) -> String {
    let rel = path.strip_prefix(&entry.source_root).unwrap_or(path);
    rel.components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

fn build_manifest_entry(
    entry: &ManifestEntry,
    flags: &ManifestBuildFlags,
) -> Result<(BuildReport, ScratchDir), CliError> {
    let input = |e| CliError::new(CliErrorKind::Input, e);
    let (files, contracts) = resolve_manifest_entry_sources(entry).map_err(input)?;
    let go_package = resolve_manifest_entry_go_package(entry).map_err(input)?;
    let (units, mut source_digests, mut contract_digests) =
        load_units_with_contracts(&files, &contracts)?;
    // Bind proof `sources`/`contracts` relative to `source_root` (what
    // `proof verify --manifest` resolves), not bare basenames.
    for (digest, file) in source_digests.iter_mut().zip(&files) {
        digest.0 = manifest_rel_path(entry, file);
    }
    for digest in &mut contract_digests {
        if let Some(p) = contracts.iter().find(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy() == digest.0)
        }) {
            digest.0 = manifest_rel_path(entry, p);
        }
    }
    let prog = check_program(units).map_err(|e| CliError::new(CliErrorKind::Check, e))?;
    if flags.require_total_rules {
        require_contract_check(&prog, None, false)?;
    }
    if flags.require_strong_contracts {
        require_contract_check(&prog, None, true)?;
    }
    let t = &entry.targets;
    let emit_targets = EmitTargets {
        rust: t.rust.is_some(),
        go: t.go.is_some(),
        go_package,
        ts: t.ts.is_some(),
        py: t.py.is_some(),
        verify_emitted: flags.verify_emitted,
    };
    let policy = if entry.require_real_externs {
        ExternPolicy::RequireReal
    } else {
        flags.extern_policy
    };
    let parent = entry
        .proof
        .parent()
        .filter(|p| p.is_dir())
        .map_or_else(env::temp_dir, Path::to_path_buf);
    let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = parent.join(format!(".cairn-build-{}-{seq}", std::process::id()));
    fs::create_dir(&dir).map_err(|e| input(format!("create scratch `{}`: {e}", dir.display())))?;
    let scratch = ScratchDir(dir);
    let opts = BuildOptions {
        out_dir: scratch.0.clone(),
        extern_inputs: Vec::new(),
        source_digests,
    };
    let build = if flags.fast {
        verify_and_build_fast_with_targets_contracts
    } else {
        verify_and_build_with_targets_contracts
    };
    let report = build(&prog, &opts, policy, &emit_targets, &contract_digests)
        .map_err(|e| CliError::new(CliErrorKind::Verify, e))?;
    Ok((report, scratch))
}

/// Stage every `(destination, scratch source)` as a sibling temp file, then
/// rename into place; nothing is written unless every destination is safe.
fn commit_manifest_artifacts(plan: &[(PathBuf, PathBuf)]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for (dest, _) in plan {
        if !seen.insert(dest) {
            return Err(format!(
                "manifest maps multiple artifacts to `{}`",
                dest.display()
            ));
        }
        match fs::symlink_metadata(dest) {
            Ok(m) if m.file_type().is_symlink() || !m.is_file() => {
                return Err(format!(
                    "refusing to overwrite symlink or non-regular file `{}`",
                    dest.display()
                ));
            }
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("inspect `{}`: {e}", dest.display()));
            }
            _ => {}
        }
    }
    let mut staged = Vec::with_capacity(plan.len());
    let mut stage = || -> Result<(), String> {
        for (dest, src) in plan {
            let bytes = fs::read(src).map_err(|e| format!("read `{}`: {e}", src.display()))?;
            if let Some(parent) = dest.parent().filter(|p| !p.as_os_str().is_empty()) {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("create `{}`: {e}", parent.display()))?;
            }
            let name = dest.file_name().unwrap_or_default().to_string_lossy();
            let tmp = dest.with_file_name(format!(".{name}.cairn-tmp-{}", std::process::id()));
            let _ = fs::remove_file(&tmp);
            staged.push(tmp.clone());
            use std::io::Write as _;
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp)
                .and_then(|mut f| f.write_all(&bytes))
                .map_err(|e| format!("stage `{}`: {e}", tmp.display()))?;
        }
        Ok(())
    };
    if let Err(e) = stage() {
        for tmp in &staged {
            let _ = fs::remove_file(tmp);
        }
        return Err(e);
    }
    for ((dest, _), tmp) in plan.iter().zip(&staged) {
        fs::rename(tmp, dest).map_err(|e| format!("commit `{}`: {e}", dest.display()))?;
    }
    Ok(())
}

fn build_manifest(
    manifest_path: &Path,
    selected: &[String],
    flags: &ManifestBuildFlags,
) -> Result<ExecOutcome, CliError> {
    let manifest =
        read_manifest(manifest_path).map_err(|e| CliError::new(CliErrorKind::Input, e))?;
    if let Some(name) = selected
        .iter()
        .find(|n| !manifest.entries.iter().any(|e| &e.name == *n))
    {
        return Err(CliError::usage(format!(
            "unknown manifest entry `{name}` (--entry)"
        )));
    }
    let entries: Vec<&ManifestEntry> = manifest
        .entries
        .iter()
        .filter(|e| selected.is_empty() || selected.contains(&e.name))
        .collect();
    if flags.extern_policy == ExternPolicy::AllowStubs
        && let Some(e) = entries.iter().find(|e| e.require_real_externs)
    {
        return Err(CliError::usage(format!(
            "--allow-extern-stubs conflicts with manifest entry `{}` (require_real_externs)",
            e.name
        )));
    }
    let results: Vec<Result<(BuildReport, ScratchDir), CliError>> = std::thread::scope(|s| {
        let handles: Vec<_> = entries
            .iter()
            .map(|entry| s.spawn(move || build_manifest_entry(entry, flags)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("manifest build worker panicked"))
            .collect()
    });
    let mut exit = None;
    let mut rows = Vec::with_capacity(entries.len());
    let mut plan = Vec::new();
    for (entry, res) in entries.iter().zip(&results) {
        let row = match res {
            Ok((report, scratch)) => {
                let t = &entry.targets;
                for (dest, file) in [
                    (&t.rust, "cairn_verified.rs"),
                    (&t.go, "cairn_verified.go"),
                    (&t.ts, "cairn_verified.ts"),
                    (&t.py, "cairn_verified.py"),
                    (&t.header, "cairn.h"),
                    (&t.release_ll, "release.ll"),
                    (&Some(entry.proof.clone()), "cairn.proof.json"),
                ] {
                    if let Some(dest) = dest {
                        plan.push((dest.clone(), scratch.0.join(file)));
                    }
                }
                ManifestEntryResult {
                    name: entry.name.clone(),
                    ok: true,
                    status: "built".to_owned(),
                    verified_cases: Some(report.verified_cases),
                    ir_sha256: Some(report.ir_sha256.clone()),
                    protocols_total: report.protocols.len(),
                    protocols_inductive: report.protocols.iter().filter(|p| p.inductive).count(),
                    message: format!("built ({} cases)", report.verified_cases),
                }
            }
            Err(err) => {
                exit.get_or_insert(err.exit_status());
                ManifestEntryResult {
                    name: entry.name.clone(),
                    ok: false,
                    status: err.kind.as_str().to_owned(),
                    verified_cases: None,
                    ir_sha256: None,
                    protocols_total: 0,
                    protocols_inductive: 0,
                    message: err.message.clone(),
                }
            }
        };
        rows.push(row);
    }
    if exit.is_none() {
        commit_manifest_artifacts(&plan).map_err(|e| CliError::new(CliErrorKind::Input, e))?;
    }
    Ok(ExecOutcome::ManifestBuild(
        ManifestBuildReport::from_results(rows),
        exit.unwrap_or(ExitStatus::Ok),
    ))
}

fn execute(cmd: Command) -> Result<ExecOutcome, CliError> {
    match cmd {
        Command::Help { .. } => Ok(ExecOutcome::Standard(CliOutcome::ok(
            "help",
            usage(),
            None,
            None,
        ))),
        Command::Lint {
            source,
            check_total_rules,
            check_contract_strength,
            ..
        } => match source {
            LintSource::Manifest { path } => {
                lint_manifest(&path, check_total_rules, check_contract_strength)
                    .map(ExecOutcome::Lint)
            }
            LintSource::Units { files, contracts } => lint(
                &files,
                check_total_rules,
                check_contract_strength,
                &contracts,
            )
            .map(ExecOutcome::Lint),
        },
        Command::Check {
            files, contracts, ..
        } => {
            let (prog, _, _, ir_sha256) = load_and_check(&files, &contracts)?;
            let line = format!(
                "cairnc check: OK ({} unit(s), ir_sha256={ir_sha256})",
                prog.units.len()
            );
            Ok(ExecOutcome::Standard(CliOutcome::ok(
                "check",
                line,
                None,
                Some(ir_sha256),
            )))
        }
        Command::BuildManifest {
            manifest_path,
            entries,
            flags,
            ..
        } => build_manifest(&manifest_path, &entries, &flags),
        Command::Build {
            files,
            contracts,
            out_dir,
            extern_inputs,
            extern_policy,
            lock_path,
            emit_targets,
            fast,
            require_total_rules,
            require_strong_contracts,
            json,
        } => {
            if fast && lock_path.is_some() {
                return Err(CliError::new(
                    CliErrorKind::Usage,
                    "--fast/--no-native-lib does not emit libcairn.a and cannot be combined with --lock",
                ));
            }
            let (prog, source_digests, contract_digests, ir_sha256) =
                load_and_check(&files, &contracts)?;
            if require_total_rules {
                require_contract_check(&prog, None, false)?;
            }
            if require_strong_contracts {
                require_contract_check(&prog, None, true)?;
            }
            let archive_path = out_dir.join("libcairn.a");
            let header_path = out_dir.join("cairn.h");
            let has_extern_c = prog_has_extern_c(&prog);
            let extern_digests = if let Some(lock) = &lock_path {
                let digests = hash_extern_inputs(&extern_inputs)
                    .map_err(|e| CliError::new(CliErrorKind::Input, e))?;
                let spec = LockSpec {
                    sources: &source_digests,
                    ir_sha256: &ir_sha256,
                    archive_path: &archive_path,
                    header_path: &header_path,
                    extern_policy,
                    extern_inputs: &digests,
                    has_extern_c,
                };
                let status = evaluate_lock_spec_with_targets(lock, &spec, &emit_targets);
                if matches!(status, LockStatus::CacheHit {})
                    && !verify_emitted_requested(&emit_targets)
                {
                    let line = format!(
                        "cairnc build: CACHE HIT (lock={}, {} source(s), ir={}, archive={}) — no rebuild",
                        lock.display(),
                        source_digests.len(),
                        &ir_sha256[..12],
                        archive_path.display()
                    );
                    return Ok(ExecOutcome::Standard(
                        CliOutcome::ok("build", line, None, Some(ir_sha256)).with_telemetry(
                            None,
                            Some(extern_policy.as_str().to_owned()),
                            Some(true),
                        ),
                    ));
                }
                if !json {
                    if matches!(status, LockStatus::CacheHit {}) {
                        eprintln!(
                            "cairnc build: --verify-emitted/CAIRN_VERIFY_EMITTED requested — bypassing cache hit to run emitted parity verification"
                        );
                    } else {
                        eprintln!(
                            "cairnc build: lock miss — {}; verifying and rebuilding",
                            lock_status_message(&status, lock)
                        );
                    }
                }
                Some(digests)
            } else {
                None
            };
            let opts = BuildOptions {
                out_dir,
                extern_inputs,
                source_digests: source_digests.clone(),
            };
            let report = if fast {
                verify_and_build_fast_with_targets_contracts(
                    &prog,
                    &opts,
                    extern_policy,
                    &emit_targets,
                    &contract_digests,
                )
            } else {
                verify_and_build_with_targets_contracts(
                    &prog,
                    &opts,
                    extern_policy,
                    &emit_targets,
                    &contract_digests,
                )
            }
            .map_err(|e| CliError::new(CliErrorKind::Verify, e))?;
            if let (Some(lock), Some(digests)) = (&lock_path, &extern_digests) {
                let header_bytes =
                    read_regular_file_bounded(&report.header_path, 16 * 1024 * 1024, "header")
                        .map_err(|e| {
                            CliError::new(
                                CliErrorKind::Lock,
                                format!("read header `{}`: {e}", report.header_path.display()),
                            )
                        })?;
                let header_sha256 = sha256_hex(&header_bytes);
                let spec = LockSpec {
                    sources: &source_digests,
                    ir_sha256: &report.ir_sha256,
                    archive_path: &report.archive_path,
                    header_path: &report.header_path,
                    extern_policy,
                    extern_inputs: digests,
                    has_extern_c,
                };
                let emitted = EmittedSourceDigests {
                    rust_sha256: report.rust_sha256.as_deref(),
                    go_package: report.go_package.as_deref(),
                    go_sha256: report.go_sha256.as_deref(),
                    ts_sha256: report.ts_sha256.as_deref(),
                    py_sha256: report.py_sha256.as_deref(),
                };
                write_lock_spec_with_targets(
                    lock,
                    &spec,
                    &report.archive_sha256,
                    &header_sha256,
                    &emitted,
                )
                .map_err(|e| CliError::new(CliErrorKind::Lock, e))?;
            }
            let line = format_verified_line("build", &report, lock_path.as_deref());
            Ok(ExecOutcome::Standard(
                CliOutcome::ok(
                    "build",
                    line,
                    Some(report.verified_cases),
                    Some(report.ir_sha256),
                )
                .with_protocols(report.protocols)
                .with_emitted_digests(
                    report.rust_sha256,
                    report.go_sha256,
                    report.ts_sha256,
                    report.py_sha256,
                )
                .with_telemetry(
                    Some(report.backend.as_str().to_owned()),
                    Some(report.extern_coverage.policy.as_str().to_owned()),
                    Some(false),
                ),
            ))
        }
        Command::Verify {
            files,
            contracts,
            out_dir,
            extern_inputs,
            extern_policy,
            lock_path,
            only_op,
            require_total_rules,
            require_strong_contracts,
            ..
        } => {
            let (prog, source_digests, contract_digests, ir_sha256) =
                load_and_check(&files, &contracts)?;
            if require_total_rules && only_op.is_none() {
                require_contract_check(&prog, None, false)?;
            }
            if require_strong_contracts && only_op.is_none() {
                require_contract_check(&prog, None, true)?;
            }
            if let Some(target) = &only_op {
                let (unit, op, qname) = resolve_only_op(&prog, target)?;
                if require_total_rules {
                    require_contract_check(&prog, Some((unit, op)), false)?;
                }
                if require_strong_contracts {
                    require_contract_check(&prog, Some((unit, op)), true)?;
                }
                let eval_res = cairn::eval::verify_op_inproc(&prog, unit, op)
                    .map_err(|e| CliError::new(CliErrorKind::Verify, e));
                let smt_res = match find_smt_solver() {
                    Some(solver) => verify_op_smt(&prog, unit, op, &solver)
                        .map_err(|e| CliError::new(CliErrorKind::Verify, e)),
                    None => {
                        let require_smt = std::env::var("CAIRN_REQUIRE_SMT")
                            .ok()
                            .is_some_and(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"));
                        if require_smt {
                            Err(CliError::new(
                                CliErrorKind::Verify,
                                format!(
                                    "CAIRN_REQUIRE_SMT=1: no SMT solver (`z3`/`bitwuzla`) found while verifying `{qname}`"
                                ),
                            ))
                        } else {
                            Ok(())
                        }
                    }
                };
                smt_res?;
                let cases = eval_res?;
                let line = format!(
                    "cairnc verify: VERIFIED (only_op={qname}, {cases} representative cases, ir={})",
                    &ir_sha256[..12]
                );
                let outcome = CliOutcome::ok("verify", line, Some(cases), Some(ir_sha256))
                    .with_only_op(qname);
                return Ok(ExecOutcome::Standard(outcome));
            }
            if let Some(lock) = &lock_path {
                let extern_digests = hash_extern_inputs(&extern_inputs)
                    .map_err(|e| CliError::new(CliErrorKind::Input, e))?;
                let spec = LockSpec {
                    sources: &source_digests,
                    ir_sha256: &ir_sha256,
                    archive_path: &out_dir.join("libcairn.a"),
                    header_path: &out_dir.join("cairn.h"),
                    extern_policy,
                    extern_inputs: &extern_digests,
                    has_extern_c: prog_has_extern_c(&prog),
                };
                let status = evaluate_lock_spec(lock, &spec);
                classify_lock_status(&status, lock)?;
                let line = format!(
                    "cairnc verify: LOCK OK (lock={}, {} source(s), ir={})",
                    lock.display(),
                    source_digests.len(),
                    &ir_sha256[..12]
                );
                return Ok(ExecOutcome::Standard(
                    CliOutcome::ok("verify", line, None, Some(ir_sha256)).with_telemetry(
                        None,
                        Some(extern_policy.as_str().to_owned()),
                        Some(true),
                    ),
                ));
            }
            let opts = BuildOptions {
                out_dir,
                extern_inputs,
                source_digests,
            };
            let report = if contract_digests.is_empty() {
                verify_and_build_with_policy(&prog, &opts, extern_policy)
            } else {
                verify_and_build_with_targets_contracts(
                    &prog,
                    &opts,
                    extern_policy,
                    &EmitTargets::default(),
                    &contract_digests,
                )
            }
            .map_err(|e| CliError::new(CliErrorKind::Verify, e))?;
            let line = format_verified_line("verify", &report, None);
            Ok(ExecOutcome::Standard(
                CliOutcome::ok(
                    "verify",
                    line,
                    Some(report.verified_cases),
                    Some(report.ir_sha256),
                )
                .with_protocols(report.protocols)
                .with_telemetry(
                    Some(report.backend.as_str().to_owned()),
                    Some(report.extern_coverage.policy.as_str().to_owned()),
                    Some(false),
                ),
            ))
        }
        Command::ProofDiff { old, new, .. } => {
            let old = load_proof_for_diff(&old)?;
            let new = load_proof_for_diff(&new)?;
            Ok(ExecOutcome::ProofDiff(diff_proofs(&old, &new)))
        }
        Command::ProofVerify {
            proof_path,
            target,
            source_root,
            proof_sha256,
            require_real_externs,
            strict_targets,
            ..
        } => {
            let policy = if require_real_externs {
                ExternPolicy::RequireReal
            } else {
                ExternPolicy::AllowStubs
            };
            let (out_dir, targets) = target.as_parts();
            let (status, chain) = verify_proof_with_options(
                &proof_path,
                out_dir,
                &source_root,
                policy,
                proof_sha256.as_deref(),
                targets,
                strict_targets,
            )
            .map_err(|e| CliError::new(CliErrorKind::Proof, e))?;
            let (cases, ir) = classify_proof_status(status)?;
            let protocols = chain.expect("valid proof has a chain").protocols;
            let line = format!(
                "cairnc proof: VALID (schema={PROOF_SCHEMA}, cases={cases}, ir={ir}{})",
                protocol_status(&protocols)
            );
            Ok(ExecOutcome::Standard(
                CliOutcome::ok("proof verify", line, Some(cases), Some(ir))
                    .with_protocols(protocols),
            ))
        }
        Command::ProofSummary {
            proof_path,
            target,
            source_root,
            require_real_externs,
            strict_targets,
            ..
        } => {
            let policy = if require_real_externs {
                ExternPolicy::RequireReal
            } else {
                ExternPolicy::AllowStubs
            };
            let (out_dir, targets) = target.as_parts();
            Ok(ExecOutcome::ProofSummary(Box::new(
                summarize_proof_with_options(
                    &proof_path,
                    out_dir,
                    &source_root,
                    policy,
                    targets,
                    strict_targets,
                ),
            )))
        }
        Command::ProofManifest {
            mode,
            manifest_path,
            require_real_externs,
            strict_targets,
            ..
        } => {
            let report = verify_manifest(&manifest_path, require_real_externs, strict_targets)
                .map_err(|e| CliError::new(CliErrorKind::Proof, e))?;
            Ok(ExecOutcome::ProofManifest { report, mode })
        }
        Command::SelfVerify { .. } => {
            let report = verify_self_bootstrap(Path::new("spec/intent"))
                .map_err(|e| CliError::new(CliErrorKind::Proof, e))?;
            let line = format!(
                "cairnc self-verify: VERIFIED ({} kernel invariants, ir={}, rust={}, header={}, release_ll={})",
                report.verified_cases,
                &report.canonical_ir_sha256[..12],
                &report.rust_sha256[..12],
                &report.header_sha256[..12],
                &report.release_llvm_ir_sha256[..12],
            );
            Ok(ExecOutcome::Standard(
                CliOutcome::ok(
                    "self-verify",
                    line,
                    Some(report.verified_cases),
                    Some(report.canonical_ir_sha256),
                )
                .with_rust_sha256(Some(report.rust_sha256))
                .with_telemetry(
                    Some(report.backend),
                    Some(ExternPolicy::RequireReal.as_str().to_owned()),
                    None,
                ),
            ))
        }
    }
}

pub fn usage() -> String {
    "usage:\n  cairnc lint [<file.ca...> | --contract <file.ca>] [--contract <file.ca>] [--manifest <cairn.manifest.json>] [--check-total-rules|--require-total-rules|--smt] [--check-contract-strength] [--json]\n  cairnc check <file.ca...> [--contract <file.ca>] [--json]\n  cairnc build <file.ca...> --out <dir> [--contract <file.ca>] [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--emit-rust] [--emit-go] [--go-package <pkg>] [--emit-ts] [--emit-py] [--emit-all] [--fast|--no-native-lib] [--verify-emitted] [--require-total-rules] [--require-strong-contracts] [--json]\n  cairnc build --manifest <cairn.manifest.json> [--entry <name>...] [--fast|--no-native-lib] [--verify-emitted] [--allow-extern-stubs] [--require-total-rules] [--require-strong-contracts] [--json]\n  cairnc verify <file.ca...> [--out <dir>] [--contract <file.ca>] [--only-op <op|unit.op>] [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--require-total-rules] [--require-strong-contracts] [--json]\n  cairnc proof verify (<cairn.proof.json> (--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>] [--header <file>] [--release-ll <file>]) [--source-root <dir>] [--proof-sha256 <hex>] | --manifest <file>) [--require-real-externs] [--strict-targets] [--json]\n  cairnc proof summary (<cairn.proof.json> [--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>] [--header <file>] [--release-ll <file>]] [--source-root <dir>] | --manifest <file>) [--require-real-externs] [--strict-targets] [--json]\n  cairnc proof diff <old.proof.json> <new.proof.json> [--json]\n  cairnc self-verify [--json]\n  cairnc --help | -h | --version | -V".to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use cairn::json::parse as parse_json;
    use cairn::proof::ProofField;

    fn args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn parse_args_valid_commands_and_global_json() {
        assert_eq!(
            parse_args(&args(&["lint", "a.ca", "b.ca"])).unwrap(),
            Command::Lint {
                source: LintSource::Units {
                    files: vec!["a.ca".into(), "b.ca".into()],
                    contracts: vec![],
                },
                json: false,
                check_total_rules: false,
                check_contract_strength: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["--json", "lint", "a.ca"])).unwrap(),
            Command::Lint {
                source: LintSource::Units {
                    files: vec!["a.ca".into()],
                    contracts: vec![],
                },
                json: true,
                check_total_rules: false,
                check_contract_strength: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["check", "a.ca", "b.ca"])).unwrap(),
            Command::Check {
                files: vec!["a.ca".into(), "b.ca".into()],
                contracts: vec![],
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["--json", "check", "a.ca"])).unwrap(),
            Command::Check {
                files: vec!["a.ca".into()],
                contracts: vec![],
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "build",
                "a.ca",
                "--out=out_dir",
                "--extern=ext.c",
                "--lock=cairn.lock.json",
                "--allow-extern-stubs",
                "--emit-rust",
                "--json"
            ]))
            .unwrap(),
            Command::Build {
                files: vec!["a.ca".into()],
                contracts: vec![],
                out_dir: "out_dir".into(),
                extern_inputs: vec!["ext.c".into()],
                extern_policy: ExternPolicy::AllowStubs,
                lock_path: Some("cairn.lock.json".into()),
                emit_targets: EmitTargets {
                    rust: true,
                    ..EmitTargets::default()
                },
                fast: false,
                require_total_rules: false,
                require_strong_contracts: false,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "build",
                "a.ca",
                "--emit-all",
                "--go-package=policy"
            ]))
            .unwrap(),
            Command::Build {
                files: vec!["a.ca".into()],
                contracts: vec![],
                out_dir: "cairn-out".into(),
                extern_inputs: vec![],
                extern_policy: ExternPolicy::RequireReal,
                lock_path: None,
                emit_targets: EmitTargets {
                    rust: true,
                    go: true,
                    go_package: Some("policy".into()),
                    ts: true,
                    py: true,
                    verify_emitted: false,
                },
                fast: false,
                require_total_rules: false,
                require_strong_contracts: false,
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "build",
                "--manifest",
                "m.json",
                "--entry",
                "a",
                "--entry=b",
                "--fast",
                "--verify-emitted",
            ]))
            .unwrap(),
            Command::BuildManifest {
                manifest_path: "m.json".into(),
                entries: vec!["a".to_owned(), "b".to_owned()],
                flags: ManifestBuildFlags {
                    extern_policy: ExternPolicy::RequireReal,
                    verify_emitted: true,
                    fast: true,
                    require_total_rules: false,
                    require_strong_contracts: false,
                },
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["verify", "a.ca"])).unwrap(),
            Command::Verify {
                files: vec!["a.ca".into()],
                contracts: vec![],
                out_dir: "cairn-out".into(),
                extern_inputs: vec![],
                extern_policy: ExternPolicy::RequireReal,
                lock_path: None,
                only_op: None,
                require_total_rules: false,
                require_strong_contracts: false,
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "--json",
                "verify",
                "p.json",
                "--out",
                "out",
                "--source-root=src_root"
            ]))
            .unwrap(),
            Command::ProofVerify {
                proof_path: "p.json".into(),
                proof_sha256: None,
                target: ProofTarget::OutDir { dir: "out".into() },
                source_root: "src_root".into(),
                require_real_externs: false,
                strict_targets: false,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "verify",
                "p.json",
                "--out",
                "out",
                "--require-real-externs"
            ]))
            .unwrap(),
            Command::ProofVerify {
                proof_path: "p.json".into(),
                proof_sha256: None,
                target: ProofTarget::OutDir { dir: "out".into() },
                source_root: ".".into(),
                require_real_externs: true,
                strict_targets: false,
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "verify",
                "p.json",
                "--source-root",
                "spec",
                "--rust",
                "crates/a.rs",
                "--go=../go/a.go",
                "--ts",
                "web/a.ts",
                "--py=py/a.py",
                "--header",
                "inc/cairn.h",
                "--release-ll=ll/cairn.release.ll",
                "--strict-targets",
                "--json"
            ]))
            .unwrap(),
            Command::ProofVerify {
                proof_path: "p.json".into(),
                proof_sha256: None,
                target: ProofTarget::InTree {
                    targets: TargetArtifactOverrides {
                        rust: Some("crates/a.rs".into()),
                        go: Some("../go/a.go".into()),
                        ts: Some("web/a.ts".into()),
                        py: Some("py/a.py".into()),
                        header: Some("inc/cairn.h".into()),
                        release_ll: Some("ll/cairn.release.ll".into()),
                    },
                },
                source_root: "spec".into(),
                require_real_externs: false,
                strict_targets: true,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "verify",
                "--manifest",
                "cairn.manifest.json",
                "--require-real-externs",
                "--strict-targets",
                "--json"
            ]))
            .unwrap(),
            Command::ProofManifest {
                mode: ProofManifestMode::Verify {},
                manifest_path: "cairn.manifest.json".into(),
                require_real_externs: true,
                strict_targets: true,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "summary",
                "--manifest=cairn.manifest.json"
            ]))
            .unwrap(),
            Command::ProofManifest {
                mode: ProofManifestMode::Summary {},
                manifest_path: "cairn.manifest.json".into(),
                require_real_externs: false,
                strict_targets: false,
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["proof", "diff", "old.json", "new.json"])).unwrap(),
            Command::ProofDiff {
                old: "old.json".into(),
                new: "new.json".into(),
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&["proof", "--json", "diff", "old.json", "new.json"])).unwrap(),
            Command::ProofDiff {
                old: "old.json".into(),
                new: "new.json".into(),
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "summary",
                "out/cairn.proof.json",
                "--out",
                "alt",
                "--source-root=src_root",
                "--require-real-externs",
                "--json"
            ]))
            .unwrap(),
            Command::ProofSummary {
                proof_path: "out/cairn.proof.json".into(),
                target: ProofTarget::OutDir { dir: "alt".into() },
                source_root: "src_root".into(),
                require_real_externs: true,
                strict_targets: false,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "--json",
                "summary",
                "out/cairn.proof-manifest.json"
            ]))
            .unwrap(),
            Command::ProofSummary {
                proof_path: "out/cairn.proof-manifest.json".into(),
                target: ProofTarget::OutDir { dir: "out".into() },
                source_root: ".".into(),
                require_real_externs: false,
                strict_targets: false,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&["proof", "summary", "p.json"])).unwrap(),
            Command::ProofSummary {
                proof_path: "p.json".into(),
                target: ProofTarget::OutDir { dir: ".".into() },
                source_root: ".".into(),
                require_real_externs: false,
                strict_targets: false,
                json: false,
            }
        );
        assert_eq!(
            parse_args(&args(&[
                "proof",
                "summary",
                "spec/p.json",
                "--source-root",
                "spec",
                "--rust",
                "crates/a.rs",
                "--json"
            ]))
            .unwrap(),
            Command::ProofSummary {
                proof_path: "spec/p.json".into(),
                target: ProofTarget::InTree {
                    targets: TargetArtifactOverrides {
                        rust: Some("crates/a.rs".into()),
                        ..TargetArtifactOverrides::default()
                    },
                },
                source_root: "spec".into(),
                require_real_externs: false,
                strict_targets: false,
                json: true,
            }
        );
        assert_eq!(
            parse_args(&args(&["self-verify"])).unwrap(),
            Command::SelfVerify { json: false }
        );
        assert_eq!(
            parse_args(&args(&["self-verify", "--json"])).unwrap(),
            Command::SelfVerify { json: true }
        );
        assert_eq!(
            parse_args(&args(&["--json", "self-verify"])).unwrap(),
            Command::SelfVerify { json: true }
        );
        for (a, json) in [
            (&["--help"][..], false),
            (&["-h"][..], false),
            (&["--json", "--help"][..], true),
            (&["lint", "--help"][..], false),
            (&["check", "--help"][..], false),
            (&["proof", "-h"][..], false),
            (&["proof", "verify", "--help"][..], false),
            (&["proof", "summary", "--help"][..], false),
            (&["proof", "diff", "--help"][..], false),
            (&["self-verify", "--help"][..], false),
        ] {
            assert_eq!(parse_args(&args(a)).unwrap(), Command::Help { json });
        }
    }

    #[test]
    fn parse_args_rejects_usage_errors() {
        let cases: [&[&str]; 49] = [
            &["build", "--manifest", "m.json", "a.ca"],
            &["build", "--manifest", "m.json", "--out", "o"],
            &["build", "--manifest", "m.json", "--lock", "l.json"],
            &["build", "--manifest", "m.json", "--contract", "c.ca"],
            &["build", "--manifest", "m.json", "--emit-rust"],
            &["build", "--manifest", "m.json", "--go-package", "pkg"],
            &["build", "a.ca", "--entry", "x"],
            &[
                "build",
                "--manifest",
                "m.json",
                "--entry",
                "x",
                "--entry",
                "x",
            ],
            &[],
            &["--json"],
            &["bogus"],
            &["--unknown"],
            &["-x"],
            &["lint"],
            &["lint", "--out", "out", "a.ca"],
            &["lint", "--emit-rust", "a.ca"],
            &["check"],
            &["check", "--out", "out", "a.ca"],
            &["check", "--emit-rust", "a.ca"],
            &["verify", "--emit-rust", "a.ca"],
            &["build", "a.ca", "--out"],
            &["build", "a.ca", "--out="],
            &["build", "a.ca", "--lock"],
            &["build", "a.ca", "--extern"],
            &["verify", "--unknown", "a.ca"],
            &["verify", "--only-op", "f", "a.ca", "--lock", "l.json"],
            &[
                "build",
                "a.ca",
                "--out",
                "o",
                "--contract",
                "s.ca",
                "--lock",
                "l.json",
            ],
            &["proof", "nope"],
            &["proof", "diff"],
            &["proof", "diff", "a.json"],
            &["proof", "diff", "a.json", "b.json", "c.json"],
            &["proof", "diff", "--bogus", "a.json", "b.json"],
            &["proof", "diff", "@bad.json", "b.json"],
            &["proof", "verify", "p.json"],
            &["proof", "verify", "p.json", "extra.json", "--out", "out"],
            &[
                "proof", "verify", "p.json", "--out", "out", "--rust", "a.rs",
            ],
            &[
                "proof", "verify", "p.json", "--rust", "a.rs", "--rust", "b.rs",
            ],
            &["proof", "verify", "p.json", "--go", "a.go", "--go=b.go"],
            &["proof", "verify", "p.json", "--rust"],
            &["proof", "verify", "p.json", "--rust", "-bad.rs"],
            &["proof", "summary"],
            &["proof", "summary", "p.json", "extra.json"],
            &["proof", "summary", "p.json", "--out"],
            &["proof", "summary", "p.json", "--out", "out", "--ts", "a.ts"],
            &["proof", "summary", "p.json", "--py", "a.py", "--py", "b.py"],
            &["proof", "summary", "p.json", "--header="],
            &["proof", "summary", "p.json", "--bogus"],
            &["self-verify", "--bogus"],
            &["self-verify", "extra"],
        ];
        for case in cases {
            let err = parse_args(&args(case)).expect_err(&format!("expected error for {case:?}"));
            assert_eq!(
                (err.kind, err.exit_status()),
                (CliErrorKind::Usage, ExitStatus::Usage),
                "case={case:?}"
            );
        }
    }

    #[test]
    fn classifiers_map_lock_and_proof_statuses() {
        let lock = Path::new("cairn.lock.json");
        assert!(classify_lock_status(&LockStatus::CacheHit {}, lock).is_ok());
        assert_eq!(
            classify_lock_status(
                &LockStatus::CacheMiss {
                    reason: "missing".into()
                },
                lock
            )
            .unwrap_err()
            .kind,
            CliErrorKind::Lock
        );
        let tampered = classify_lock_status(
            &LockStatus::Tampered {
                path: "libcairn.a".into(),
            },
            lock,
        )
        .unwrap_err();
        assert_eq!(
            (tampered.kind, tampered.exit_status()),
            (CliErrorKind::Lock, ExitStatus::Drift)
        );
        assert!(tampered.message.contains("libcairn.a"));

        assert_eq!(
            classify_proof_status(ProofStatus::Valid {
                verified_cases: 12,
                canonical_ir_sha256: "abc".into()
            })
            .unwrap(),
            (12, "abc".into())
        );
        let missing = classify_proof_status(ProofStatus::MissingArtifact {
            path: "out/libcairn.a".into(),
        })
        .unwrap_err();
        assert!(missing.kind == CliErrorKind::Proof && missing.message.contains("out/libcairn.a"));
        let mismatch = classify_proof_status(ProofStatus::DigestMismatch {
            field: ProofField::ReleaseLlvmIr,
            expected: "aa".into(),
            actual: "bb".into(),
        })
        .unwrap_err();
        assert!(mismatch.kind == CliErrorKind::Proof && mismatch.message.contains("ReleaseLlvmIr"));
        let malformed = classify_proof_status(ProofStatus::Malformed {
            reason: "bad schema".into(),
        })
        .unwrap_err();
        assert!(malformed.kind == CliErrorKind::Proof && malformed.message.contains("bad schema"));
    }

    #[test]
    fn cli_report_json_omits_nulls_and_escapes_single_line() {
        let ok_line = CliReport::ok("check", None, None, Some("deadbeef".into())).to_json();
        assert!(!ok_line.contains('\n'));
        let parsed = parse_json(&ok_line).unwrap();
        assert_eq!(
            parsed.get("schema").and_then(Json::as_str),
            Some(CLI_SCHEMA)
        );
        assert_eq!(parsed.get("ok"), Some(&Json::Bool(true)));
        assert_eq!(parsed.get("command").and_then(Json::as_str), Some("check"));
        assert_eq!(
            parsed.get("ir_sha256").and_then(Json::as_str),
            Some("deadbeef")
        );
        assert!(
            parsed.get("kind").is_none()
                && parsed.get("message").is_none()
                && parsed.get("verified_cases").is_none()
        );
        assert!(
            parsed.get("backend").is_none()
                && parsed.get("extern_policy").is_none()
                && parsed.get("cache_hit").is_none()
        );

        let tel_line = CliReport::ok("build", Some("ok".into()), Some(4), Some("cafe".into()))
            .with_telemetry(
                Some("clang-llvm".into()),
                Some("require_real".into()),
                Some(false),
            )
            .to_json();
        assert!(!tel_line.contains('\n'));
        let pt = parse_json(&tel_line).unwrap();
        assert_eq!(pt.get("backend").and_then(Json::as_str), Some("clang-llvm"));
        assert_eq!(
            pt.get("extern_policy").and_then(Json::as_str),
            Some("require_real")
        );
        assert_eq!(pt.get("cache_hit"), Some(&Json::Bool(false)));
        assert!(
            pt.as_object()
                .unwrap()
                .iter()
                .all(|(_, v)| *v != Json::Null)
        );

        let err_line =
            CliReport::err("build", &CliError::usage("line1\nline2\t\"quoted\"")).to_json();
        assert!(!err_line.contains('\n'));
        let pe = parse_json(&err_line).unwrap();
        assert_eq!(pe.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(pe.get("kind").and_then(Json::as_str), Some("usage"));
        assert_eq!(
            pe.get("message").and_then(Json::as_str),
            Some("line1\nline2\t\"quoted\"")
        );
        assert!(
            pe.as_object()
                .unwrap()
                .iter()
                .all(|(_, v)| *v != Json::Null)
        );
    }
}
