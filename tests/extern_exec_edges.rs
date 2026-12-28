//! Edge-case tests for the hardened POSIX `op extern "exec"` runtime (`cairn_rt_exec`)
//! and typed `ExecOutcome` exit-code contract (Objective 15).

use std::env;
use std::fs;
use std::io::Read;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use cairn::check::check_program;
use cairn::parser::parse_unit;
use cairn::verify::{
    BuildOptions, EXEC_INTERNAL_ERROR_EXIT, EXEC_SPAWN_ERROR_EXIT, EXEC_TIMEOUT_EXIT, ExecOutcome,
    classify_exec_exit, emit_exec_runtime_c, verify_and_build,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "cairn_extern_exec_edges_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cairnc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cairnc"))
}

fn find_on_path(name: &str) -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    for dir in env::split_paths(&path) {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn find_zig() -> Option<PathBuf> {
    if let Some(p) = find_on_path("zig") {
        return Some(p);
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

fn c_driver() -> (PathBuf, Vec<String>) {
    if let Some(clang) = find_on_path("clang") {
        return (clang, Vec::new());
    }
    if let Some(zig) = find_zig() {
        return (zig, vec!["cc".to_string()]);
    }
    if let Some(cc) = find_on_path("cc").or_else(|| find_on_path("gcc")) {
        return (cc, Vec::new());
    }
    panic!("no C compiler available to build test helpers");
}

fn compile_c_helper(dir: &Path, name: &str, c_src: &str) -> PathBuf {
    let src_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(name);
    fs::write(&src_path, c_src).expect("write helper C source");

    let (driver, prefix) = c_driver();
    let mut cmd = Command::new(&driver);
    cmd.args(&prefix)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path);
    let out = cmd.output().expect("spawn C compiler for helper");
    assert!(
        out.status.success(),
        "failed to compile helper `{name}`:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    bin_path
}

fn exec_rule_spec(unit_name: &str, cmd_path: &Path, expected_exit: i32) -> String {
    format!(
        r#"unit {unit_name} v1

op extern "exec" probe as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == {expected_exit}
"#,
        cmd_path.display()
    )
}

fn verify_spec_to(out_dir: &Path, src: &str) -> Result<(), String> {
    let prog = check_program(vec![parse_unit(src)?])?;
    verify_and_build(
        &prog,
        &BuildOptions {
            out_dir: out_dir.to_path_buf(),
            extern_inputs: Vec::new(),
            source_digests: Vec::new(),
        },
    )
    .map(|_| ())
}

#[test]
fn classify_exec_exit_decodes_exits_signals_timeout_spawn_and_internal_errors() {
    assert_eq!(EXEC_TIMEOUT_EXIT, -124);
    assert_eq!(EXEC_SPAWN_ERROR_EXIT, -127);
    assert_eq!(EXEC_INTERNAL_ERROR_EXIT, -1);

    assert_eq!(classify_exec_exit(0), ExecOutcome::Exited { code: 0 });
    assert_eq!(classify_exec_exit(1), ExecOutcome::Exited { code: 1 });
    assert_eq!(classify_exec_exit(127), ExecOutcome::Exited { code: 127 });
    assert_eq!(classify_exec_exit(128), ExecOutcome::Exited { code: 128 });
    assert_eq!(classify_exec_exit(129), ExecOutcome::Signaled { signal: 1 });
    assert_eq!(
        classify_exec_exit(143),
        ExecOutcome::Signaled { signal: 15 }
    );
    assert_eq!(
        classify_exec_exit(255),
        ExecOutcome::Signaled { signal: 127 }
    );
    assert_eq!(classify_exec_exit(-124), ExecOutcome::TimedOut);
    assert_eq!(classify_exec_exit(-127), ExecOutcome::SpawnError);
    assert_eq!(classify_exec_exit(-1), ExecOutcome::InternalError);
    assert_eq!(classify_exec_exit(-5), ExecOutcome::InternalError);
    assert_eq!(classify_exec_exit(256), ExecOutcome::InternalError);
    assert_eq!(classify_exec_exit(300), ExecOutcome::InternalError);
    assert_eq!(classify_exec_exit(i32::MIN), ExecOutcome::InternalError);
    assert_eq!(classify_exec_exit(i32::MAX), ExecOutcome::InternalError);
}

#[test]
fn emit_exec_runtime_c_is_shell_free_and_compiles_strictly_c99() {
    let rt_c = emit_exec_runtime_c();
    for required in [
        "_POSIX_C_SOURCE 200809L",
        "FD_CLOEXEC",
        "/dev/null",
        "CLOCK_MONOTONIC",
        "SIGKILL",
        "CAIRN_EXEC_TIMEOUT_MS",
        "fork(",
        "execv(",
        "waitpid(",
        "int32_t cairn_rt_exec(const char *path, char *const argv[])",
    ] {
        assert!(rt_c.contains(required), "missing `{required}` in:\n{rt_c}");
    }
    for forbidden in ["/bin/sh", "system(", "popen(", "execvp("] {
        assert!(
            !rt_c.contains(forbidden),
            "forbidden `{forbidden}` found in:\n{rt_c}"
        );
    }

    let dir = TempDir::new("rt_compile");
    let src_path = dir.path().join("cairn_exec_rt.c");
    fs::write(&src_path, rt_c).expect("write cairn_exec_rt.c");

    let mut compilers: Vec<(PathBuf, Vec<String>)> = Vec::new();
    if let Some(clang) = find_on_path("clang") {
        compilers.push((clang, Vec::new()));
    }
    if let Some(cc) = find_on_path("cc") {
        compilers.push((cc, Vec::new()));
    }
    if let Some(gcc) = find_on_path("gcc") {
        compilers.push((gcc, Vec::new()));
    }
    assert!(!compilers.is_empty(), "expected at least one C compiler");

    for (idx, (bin, prefix)) in compilers.iter().enumerate() {
        for opt in ["-O1", "-O2"] {
            let obj_path = dir.path().join(format!("rt_{idx}_{opt}.o"));
            let out = Command::new(bin)
                .args(prefix)
                .args(["-std=c99", opt, "-Wall", "-Wextra", "-Werror", "-c"])
                .arg(&src_path)
                .arg("-o")
                .arg(&obj_path)
                .output()
                .expect("spawn C compiler");
            assert!(
                out.status.success(),
                "`{}` ({opt}) rejected cairn_exec_rt.c:\nSTDOUT:{}\nSTDERR:{}",
                bin.display(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn exec_child_stdout_is_diagnostic_not_verifier_output() {
    let dir = TempDir::new("stdout");
    let helper = compile_c_helper(
        dir.path(),
        "message",
        "#include <stdio.h>\nint main(void) { puts(\"child diagnostic\"); return 0; }\n",
    );
    verify_spec_to(dir.path(), &exec_rule_spec("exec_output", &helper, 0)).unwrap();
    let run = Command::new(dir.path().join("verify_runner"))
        .output()
        .unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, b"CAIRN_VERIFY_OK cases=1\n");
    assert_eq!(run.stderr, b"child diagnostic\n");
}

#[test]
fn missing_executable_yields_spawn_error_minus_127_not_0_or_127() {
    let dir = TempDir::new("enoent");
    let missing = dir.path().join("does_not_exist");

    let ok_out = dir.path().join("out_ok");
    verify_spec_to(&ok_out, &exec_rule_spec("exec_enoent_ok", &missing, -127))
        .expect("missing executable must yield -127");
    assert!(ok_out.join("cairn.proof.json").is_file());
    assert!(ok_out.join("libcairn.a").is_file());

    for (tag, wrong_code) in [("zero", 0), ("one_two_seven", 127)] {
        let fail_out = dir.path().join(format!("out_fail_{tag}"));
        let err = verify_spec_to(
            &fail_out,
            &exec_rule_spec("exec_enoent_fail", &missing, wrong_code),
        )
        .expect_err("missing executable must fail when rule expects non-spawn-error exit");
        assert!(err.contains("violated rule #0"), "[{tag}] err: {err}");
        assert!(!fail_out.join("cairn.proof.json").exists());
        assert!(!fail_out.join("libcairn.a").exists());
    }
}

#[test]
fn non_executable_file_yields_minus_127_while_exit_127_binary_yields_127() {
    let dir = TempDir::new("eacces_vs_127");
    let non_exec = dir.path().join("not_executable");
    fs::write(&non_exec, "not an executable\n").expect("write non-executable file");
    fs::set_permissions(&non_exec, fs::Permissions::from_mode(0o644)).expect("chmod 0644");

    let exit_127_bin = compile_c_helper(
        dir.path(),
        "exit_127",
        r#"#include <unistd.h>
int main(void) {
  _exit(127);
}
"#,
    );

    let non_exec_ok = dir.path().join("non_exec_ok");
    verify_spec_to(
        &non_exec_ok,
        &exec_rule_spec("exec_eacces_ok", &non_exec, -127),
    )
    .expect("EACCES must yield -127");
    assert!(non_exec_ok.join("cairn.proof.json").is_file());

    let non_exec_fail = dir.path().join("non_exec_fail");
    let err = verify_spec_to(
        &non_exec_fail,
        &exec_rule_spec("exec_eacces_fail", &non_exec, 127),
    )
    .expect_err("EACCES must not masquerade as exit 127");
    assert!(err.contains("violated rule #0"), "err: {err}");
    assert!(!non_exec_fail.join("cairn.proof.json").exists());
    assert!(!non_exec_fail.join("libcairn.a").exists());

    let real_127_ok = dir.path().join("real_127_ok");
    verify_spec_to(
        &real_127_ok,
        &exec_rule_spec("exec_real_127_ok", &exit_127_bin, 127),
    )
    .expect("real binary calling _exit(127) must yield 127");
    assert!(real_127_ok.join("cairn.proof.json").is_file());

    let real_127_fail = dir.path().join("real_127_fail");
    let err = verify_spec_to(
        &real_127_fail,
        &exec_rule_spec("exec_real_127_fail", &exit_127_bin, -127),
    )
    .expect_err("real binary calling _exit(127) must not be reported as -127");
    assert!(err.contains("violated rule #0"), "err: {err}");
    assert!(!real_127_fail.join("cairn.proof.json").exists());
    assert!(!real_127_fail.join("libcairn.a").exists());
}

#[test]
fn signaled_child_yields_143_for_sigterm() {
    let dir = TempDir::new("sigterm");
    let sigterm_bin = compile_c_helper(
        dir.path(),
        "self_sigterm",
        r#"#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <stddef.h>
int main(void) {
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGTERM);
  sigprocmask(SIG_UNBLOCK, &set, NULL);
  signal(SIGTERM, SIG_DFL);
  raise(SIGTERM);
  return 0;
}
"#,
    );

    assert_eq!(
        classify_exec_exit(143),
        ExecOutcome::Signaled { signal: 15 }
    );

    let ok_out = dir.path().join("out_ok");
    verify_spec_to(
        &ok_out,
        &exec_rule_spec("exec_sigterm_ok", &sigterm_bin, 143),
    )
    .expect("SIGTERM child must yield 143 (128 + 15)");
    assert!(ok_out.join("cairn.proof.json").is_file());

    let fail_out = dir.path().join("out_fail");
    let err = verify_spec_to(
        &fail_out,
        &exec_rule_spec("exec_sigterm_fail", &sigterm_bin, 0),
    )
    .expect_err("SIGTERM child must fail rule out == 0");
    assert!(err.contains("violated rule #0"), "err: {err}");
    assert!(!fail_out.join("cairn.proof.json").exists());
    assert!(!fail_out.join("libcairn.a").exists());
}

#[test]
fn stdin_reading_helper_receives_immediate_eof_from_dev_null() {
    let dir = TempDir::new("stdin_eof");
    let stdin_bin = compile_c_helper(
        dir.path(),
        "read_stdin",
        r#"#include <unistd.h>
int main(void) {
  char buf[1];
  return read(0, buf, 1) == 0 ? 0 : 1;
}
"#,
    );

    let spec = exec_rule_spec("exec_stdin_eof", &stdin_bin, 0);
    let lib_out = dir.path().join("out_lib");
    verify_spec_to(&lib_out, &spec).expect("stdin reader must see immediate EOF from /dev/null");
    assert!(lib_out.join("cairn.proof.json").is_file());

    let ca_path = dir.path().join("stdin.ca");
    fs::write(&ca_path, &spec).expect("write stdin.ca");

    let start = Instant::now();
    let mut child = Command::new(cairnc_bin())
        .current_dir(dir.path())
        .args(["build", "stdin.ca", "--out", "out_cli"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn cairnc build");
    let stdin_keepalive = child.stdin.take().expect("piped stdin handle");
    let status = child.wait().expect("wait for cairnc build");
    let elapsed = start.elapsed();
    drop(stdin_keepalive);

    let mut stdout = String::new();
    let mut stderr = String::new();
    if let Some(mut s) = child.stdout.take() {
        let _ = s.read_to_string(&mut stdout);
    }
    if let Some(mut s) = child.stderr.take() {
        let _ = s.read_to_string(&mut stderr);
    }

    assert!(
        status.success(),
        "cairnc build with open stdin pipe failed:\nSTDOUT:{stdout}\nSTDERR:{stderr}"
    );
    let max_wait = if cfg!(target_os = "macos") {
        Duration::from_secs(8)
    } else {
        Duration::from_secs(2)
    };
    assert!(
        elapsed < max_wait,
        "stdin-reading helper took too long: {elapsed:?}"
    );
    assert!(dir.path().join("out_cli/cairn.proof.json").is_file());
}

#[test]
fn sleeping_helper_times_out_with_minus_124_and_invalid_env_falls_back_to_default() {
    let dir = TempDir::new("timeout");
    let sleep_bin = compile_c_helper(
        dir.path(),
        "sleep_5",
        r#"#include <unistd.h>
int main(void) {
  sleep(5);
  return 0;
}
"#,
    );
    let fast_bin = compile_c_helper(
        dir.path(),
        "exit_0",
        r#"int main(void) {
  return 0;
}
"#,
    );

    let sleep_expect_0 = dir.path().join("sleep_0.ca");
    fs::write(
        &sleep_expect_0,
        exec_rule_spec("exec_sleep_fail", &sleep_bin, 0),
    )
    .expect("write sleep_0.ca");

    let start = Instant::now();
    let fail = Command::new(cairnc_bin())
        .current_dir(dir.path())
        .env("CAIRN_EXEC_TIMEOUT_MS", "150")
        .args(["build", "sleep_0.ca", "--out", "out_fail"])
        .output()
        .expect("spawn cairnc sleep fail");
    let fail_elapsed = start.elapsed();
    assert!(
        !fail.status.success(),
        "timed-out helper must fail out == 0"
    );
    let max_wait = if cfg!(target_os = "macos") {
        Duration::from_secs(8)
    } else {
        Duration::from_secs(2)
    };
    assert!(
        fail_elapsed < max_wait,
        "timeout enforcement took too long: {fail_elapsed:?}"
    );
    let fail_err = String::from_utf8_lossy(&fail.stderr);
    assert!(fail_err.contains("violated rule #0"), "stderr: {fail_err}");
    assert!(!dir.path().join("out_fail/cairn.proof.json").exists());
    assert!(!dir.path().join("out_fail/libcairn.a").exists());

    let sleep_expect_timeout = dir.path().join("sleep_timeout.ca");
    fs::write(
        &sleep_expect_timeout,
        exec_rule_spec("exec_sleep_ok", &sleep_bin, -124),
    )
    .expect("write sleep_timeout.ca");

    let start = Instant::now();
    let ok = Command::new(cairnc_bin())
        .current_dir(dir.path())
        .env("CAIRN_EXEC_TIMEOUT_MS", "150")
        .args(["build", "sleep_timeout.ca", "--out", "out_ok"])
        .output()
        .expect("spawn cairnc sleep ok");
    let ok_elapsed = start.elapsed();
    assert!(
        ok.status.success(),
        "timed-out helper must pass out == -124:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    let max_wait = if cfg!(target_os = "macos") {
        Duration::from_secs(12)
    } else {
        Duration::from_secs(2)
    };
    assert!(
        ok_elapsed < max_wait,
        "timeout enforcement took too long: {ok_elapsed:?}"
    );
    assert!(dir.path().join("out_ok/cairn.proof.json").is_file());
    assert!(dir.path().join("out_ok/libcairn.a").is_file());

    let fast_ca = dir.path().join("fast.ca");
    fs::write(&fast_ca, exec_rule_spec("exec_fast_ok", &fast_bin, 0)).expect("write fast.ca");
    for (idx, invalid_val) in ["", "0", "-50", "abc"].iter().enumerate() {
        let out_name = format!("out_invalid_{idx}");
        let res = Command::new(cairnc_bin())
            .current_dir(dir.path())
            .env("CAIRN_EXEC_TIMEOUT_MS", invalid_val)
            .args(["build", "fast.ca", "--out", &out_name])
            .output()
            .expect("spawn cairnc with invalid timeout env");
        assert!(
            res.status.success(),
            "invalid CAIRN_EXEC_TIMEOUT_MS={invalid_val:?} must fall back to default:\nSTDOUT:{}\nSTDERR:{}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
        assert!(
            dir.path()
                .join(&out_name)
                .join("cairn.proof.json")
                .is_file()
        );
    }
}

#[test]
fn c99_fallback_builds_and_runs_hardened_extern_exec_edges() {
    let dir = TempDir::new("c99_fallback");
    let exit_127_bin = compile_c_helper(
        dir.path(),
        "exit_127",
        r#"#include <unistd.h>
int main(void) {
  _exit(127);
}
"#,
    );
    let sigterm_bin = compile_c_helper(
        dir.path(),
        "self_sigterm",
        r#"#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <stddef.h>
int main(void) {
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGTERM);
  sigprocmask(SIG_UNBLOCK, &set, NULL);
  signal(SIGTERM, SIG_DFL);
  raise(SIGTERM);
  return 0;
}
"#,
    );
    let stdin_bin = compile_c_helper(
        dir.path(),
        "read_stdin",
        r#"#include <unistd.h>
int main(void) {
  char buf[1];
  return read(0, buf, 1) == 0 ? 0 : 1;
}
"#,
    );
    let sleep_bin = compile_c_helper(
        dir.path(),
        "sleep_5",
        r#"#include <unistd.h>
int main(void) {
  sleep(5);
  return 0;
}
"#,
    );
    // macOS Apple Silicon AMFI/XProtect scans each freshly linked Mach-O on
    // first exec (0.8-3s under parallel test load); warm fast helpers once.
    if cfg!(target_os = "macos") {
        for bin in [&exit_127_bin, &sigterm_bin, &stdin_bin] {
            let _ = Command::new(bin)
                .stdin(std::process::Stdio::null())
                .output();
        }
    }
    let missing_bin = dir.path().join("missing_bin");

    let spec = format!(
        r#"unit exec_edges_c99 v1

op extern "exec" exit_127 as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 127

op extern "exec" missing_cmd as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == -127

op extern "exec" sigterm_cmd as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 143

op extern "exec" stdin_cmd as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == 0

op extern "exec" sleep_cmd as "{}"() -> i32
  budget mem <= 0B, steps <= 8
  rule when true => out == -124
"#,
        exit_127_bin.display(),
        missing_bin.display(),
        sigterm_bin.display(),
        stdin_bin.display(),
        sleep_bin.display(),
    );
    fs::write(dir.path().join("edges.ca"), spec).expect("write edges.ca");

    let timeout_ms = if cfg!(target_os = "macos") {
        "2500"
    } else {
        "150"
    };
    let max_wait = if cfg!(target_os = "macos") {
        Duration::from_secs(15)
    } else {
        Duration::from_secs(2)
    };
    let start = Instant::now();
    let build = Command::new(cairnc_bin())
        .current_dir(dir.path())
        .env("CAIRN_FORCE_C99_FALLBACK", "1")
        .env("CAIRN_EXEC_TIMEOUT_MS", timeout_ms)
        .args(["build", "edges.ca", "--out", "out"])
        .output()
        .expect("spawn cairnc c99 fallback");
    let build_elapsed = start.elapsed();
    assert!(
        build.status.success(),
        "c99-fallback build failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        build_elapsed < max_wait,
        "c99-fallback build took too long: {build_elapsed:?}"
    );

    let out_dir = dir.path().join("out");
    let proof = fs::read_to_string(out_dir.join("cairn.proof.json")).expect("read proof");
    assert!(
        proof.contains("\"backend\": \"c99-fallback\""),
        "expected c99-fallback backend in proof:\n{proof}"
    );
    let archive_path = out_dir.join("libcairn.a");
    assert!(archive_path.is_file());

    let consumer_c = dir.path().join("consumer.c");
    fs::write(
        &consumer_c,
        r#"#include <stdint.h>
#include <stdio.h>
#include "cairn.h"

int main(void) {
  int32_t r_127 = cairn_exec_edges_c99__exit_127();
  int32_t r_miss = cairn_exec_edges_c99__missing_cmd();
  int32_t r_sig = cairn_exec_edges_c99__sigterm_cmd();
  int32_t r_stdin = cairn_exec_edges_c99__stdin_cmd();
  int32_t r_sleep = cairn_exec_edges_c99__sleep_cmd();
  if (r_127 != 127 || r_miss != -127 || r_sig != 143 || r_stdin != 0 || r_sleep != -124) {
    printf("BAD %d %d %d %d %d\n", r_127, r_miss, r_sig, r_stdin, r_sleep);
    return 1;
  }
  return 0;
}
"#,
    )
    .expect("write consumer.c");
    let consumer_bin = dir.path().join("consumer");
    let (driver, prefix) = c_driver();
    let link = Command::new(&driver)
        .args(&prefix)
        .args(["-O2", "-I"])
        .arg(&out_dir)
        .arg(&consumer_c)
        .arg(&archive_path)
        .arg("-o")
        .arg(&consumer_bin)
        .output()
        .expect("link C consumer");
    assert!(
        link.status.success(),
        "failed to link C consumer:\n{}",
        String::from_utf8_lossy(&link.stderr)
    );

    let start = Instant::now();
    let run = Command::new(&consumer_bin)
        .env("CAIRN_EXEC_TIMEOUT_MS", "150")
        .output()
        .expect("run C consumer");
    let run_elapsed = start.elapsed();
    assert!(
        run.status.success(),
        "C consumer failed:\nSTDOUT:{}\nSTDERR:{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        run_elapsed < Duration::from_secs(2),
        "C consumer took too long: {run_elapsed:?}"
    );
}
