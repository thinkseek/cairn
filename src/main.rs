//! `cairnc` CLI:
//!   cairnc check <files.ca...>
//!   cairnc build <files.ca...> --out <dir> [--extern <file.c|file.o>]...

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use cairn::check::check_program;
use cairn::ir::emit_canonical_ir;
use cairn::verify::{BuildOptions, load_units_from_paths, verify_and_build};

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
    let mut extern_inputs = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                let v = args.get(i).ok_or("--out requires a directory path")?;
                out_dir = Some(PathBuf::from(v));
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

    match cmd {
        "check" => {
            let (_, sha) = emit_canonical_ir(&prog);
            println!(
                "cairnc check: OK ({} unit(s), ir_sha256={sha})",
                prog.units.len()
            );
            Ok(())
        }
        "build" | "verify" => {
            let out_dir = out_dir.unwrap_or_else(|| PathBuf::from("cairn-out"));
            let report = verify_and_build(
                &prog,
                &BuildOptions {
                    out_dir,
                    extern_inputs,
                    source_digests,
                },
            )?;
            println!(
                "cairnc build: VERIFIED ({} machine-code cases, ir={}, archive={}, proof={})",
                report.verified_cases,
                &report.ir_sha256[..12],
                report.archive_path.display(),
                report.proof_path.display()
            );
            Ok(())
        }
        _ => Err(format!("unknown subcommand `{cmd}`\n{}", usage())),
    }
}

fn usage() -> String {
    "usage:\n  cairnc check <file.ca...>\n  cairnc build <file.ca...> --out <dir> [--extern <file.c|file.o>]".to_string()
}
