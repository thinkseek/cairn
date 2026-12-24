#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::Command;

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

#[test]
fn cairnx_five_unit_exchange_kernel_builds_and_verifies_proof() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let kernel_dir = manifest_dir.join("examples/cairnx-exchange/kernel");
    let out_dir =
        std::env::temp_dir().join(format!("cairn-test-cairnx-kernel-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp out dir");

    let build = Command::new(cairnc_bin())
        .args([
            "build",
            kernel_dir.join("types.ca").to_str().unwrap(),
            kernel_dir.join("fees.ca").to_str().unwrap(),
            kernel_dir.join("risk.ca").to_str().unwrap(),
            kernel_dir.join("matching.ca").to_str().unwrap(),
            kernel_dir.join("liquidation.ca").to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--emit-all",
            "--go-package",
            "cairnxkernel",
            "--json",
        ])
        .output()
        .expect("run cairnc build on cairnx 5-unit kernel");
    assert!(
        build.status.success(),
        "cairnx kernel build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let stdout = String::from_utf8_lossy(&build.stdout);
    assert!(
        stdout.contains("\"ok\":true"),
        "unexpected build json: {stdout}"
    );

    for artifact in [
        "libcairn.a",
        "cairn.h",
        "cairn.proof.json",
        "cairn_verified.rs",
        "cairn_verified.go",
        "cairn_verified.ts",
        "cairn_verified.py",
    ] {
        assert!(
            out_dir.join(artifact).is_file(),
            "missing emitted artifact {artifact}"
        );
    }

    let verify = Command::new(cairnc_bin())
        .args([
            "proof",
            "verify",
            out_dir.join("cairn.proof.json").to_str().unwrap(),
            "--out",
            out_dir.to_str().unwrap(),
            "--source-root",
            kernel_dir.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run cairnc proof verify");
    assert!(
        verify.status.success(),
        "cairnx proof verify failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&verify.stdout),
        String::from_utf8_lossy(&verify.stderr)
    );
    assert!(
        String::from_utf8_lossy(&verify.stdout).contains("\"ok\":true"),
        "proof verify not ok"
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}
