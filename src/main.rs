//! `cairnc` CLI:
//!   cairnc check <files.ca...>
//!   cairnc build <files.ca...> --out <dir> [--extern <file.c|file.o>] [--lock <cairn.lock.json>]
//!   cairnc verify <files.ca...> --out <dir> [--lock <cairn.lock.json>]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use cairn::check::check_program;
use cairn::ir::emit_canonical_ir;
use cairn::verify::{
    BuildOptions, LockStatus, evaluate_lock, load_units_from_paths, lock_status_message,
    verify_and_build, write_lock_file,
};

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("cairnc error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        return Err(usage());
    }
    let cmd = args[0].as_str();
    let mut files = Vec::new();
    let mut out_dir: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut extern_inputs = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                let v = args.get(i).ok_or("--out requires a directory path")?;
                out_dir = Some(PathBuf::from(v));
            }
            "--lock" => {
                i += 1;
                let v = args.get(i).ok_or("--lock requires a lock file path")?;
                lock_path = Some(PathBuf::from(v));
            }
            other if other.starts_with("--lock=") => {
                lock_path = Some(PathBuf::from(other.trim_start_matches("--lock=")));
            }
            "--extern" => {
                i += 1;
                let v = args.get(i).ok_or("--extern requires a file path")?;
                extern_inputs.push(PathBuf::from(v));
            }
            other if other.starts_with("--") => {
                return Err(format!("unknown flag `{other}`\n{}", usage()));
            }
            path => files.push(PathBuf::from(path)),
        }
        i += 1;
    }

    if files.is_empty() {
        return Err(format!("no `.ca` input files provided\n{}", usage()));
    }

    let (units, source_digests) = load_units_from_paths(&files)?;
    let prog = check_program(units)?;
    let (_, ir_sha256) = emit_canonical_ir(&prog);

    match cmd {
        "check" => {
            println!(
                "cairnc check: OK ({} unit(s), ir_sha256={ir_sha256})",
                prog.units.len()
            );
            Ok(())
        }
        "build" => {
            let out_dir = out_dir.unwrap_or_else(|| PathBuf::from("cairn-out"));
            let archive_path = out_dir.join("libcairn.a");

            // Content-addressed fast path: an exact lock hit skips the whole
            // clang/Compile==Verify pipeline (and therefore never spawns clang).
            if let Some(lock) = &lock_path {
                let status = evaluate_lock(lock, &source_digests, &ir_sha256, &archive_path);
                if let LockStatus::CacheHit {} = status {
                    println!(
                        "cairnc build: CACHE HIT (lock={}, {} source(s), ir={}, archive={}) — no rebuild",
                        lock.display(),
                        source_digests.len(),
                        &ir_sha256[..12],
                        archive_path.display(),
                    );
                    return Ok(());
                }
                eprintln!(
                    "cairnc build: lock miss — {}; verifying and rebuilding",
                    lock_status_message(&status, lock)
                );
            }

            let report = verify_and_build(
                &prog,
                &BuildOptions {
                    out_dir: out_dir.clone(),
                    extern_inputs,
                    source_digests: source_digests.clone(),
                },
            )?;

            if let Some(lock) = &lock_path {
                write_lock_file(
                    lock,
                    &source_digests,
                    &report.ir_sha256,
                    &report.archive_sha256,
                )?;
                println!(
                    "cairnc build: VERIFIED ({} machine-code cases, backend={}, ir={}, archive={}, proof={}) + lock {}",
                    report.verified_cases,
                    report.backend.as_str(),
                    &report.ir_sha256[..12],
                    report.archive_path.display(),
                    report.proof_path.display(),
                    lock.display(),
                );
            } else {
                println!(
                    "cairnc build: VERIFIED ({} machine-code cases, backend={}, ir={}, archive={}, proof={})",
                    report.verified_cases,
                    report.backend.as_str(),
                    &report.ir_sha256[..12],
                    report.archive_path.display(),
                    report.proof_path.display()
                );
            }
            Ok(())
        }
        "verify" => {
            let out_dir = out_dir.unwrap_or_else(|| PathBuf::from("cairn-out"));
            if let Some(lock) = &lock_path {
                // Zero-drift gate: compare digests only; never spawn a compiler.
                let archive_path = out_dir.join("libcairn.a");
                let status = evaluate_lock(lock, &source_digests, &ir_sha256, &archive_path);
                if let LockStatus::CacheHit {} = status {
                    println!(
                        "cairnc verify: LOCK OK (lock={}, {} source(s), ir={})",
                        lock.display(),
                        source_digests.len(),
                        &ir_sha256[..12],
                    );
                    Ok(())
                } else {
                    Err(lock_status_message(&status, lock))
                }
            } else {
                let report = verify_and_build(
                    &prog,
                    &BuildOptions {
                        out_dir,
                        extern_inputs,
                        source_digests,
                    },
                )?;
                println!(
                    "cairnc verify: VERIFIED ({} machine-code cases, backend={}, ir={}, archive={}, proof={})",
                    report.verified_cases,
                    report.backend.as_str(),
                    &report.ir_sha256[..12],
                    report.archive_path.display(),
                    report.proof_path.display()
                );
                Ok(())
            }
        }
        _ => Err(format!("unknown subcommand `{cmd}`\n{}", usage())),
    }
}

fn usage() -> String {
    "usage:\n  cairnc check <file.ca...>\n  cairnc build <file.ca...> --out <dir> [--extern <file.c|file.o>] [--lock <cairn.lock.json>]\n  cairnc verify <file.ca...> --out <dir> [--lock <cairn.lock.json>]".to_string()
}
