#!/usr/bin/env python3
"""Deterministic offline verifier for thinkseek/cairn."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SKIP_DIR_NAMES = {".git", ".spawn", ".claude", "target", "cairn-out", "__pycache__"}

SECRET_PATTERNS = [
    re.compile(r"sk-ant-[A-Za-z0-9_-]{16,}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
]


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def iter_repo_files():
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIR_NAMES)
        base = Path(dirpath)
        for name in sorted(filenames):
            if name == ".git":
                continue
            yield base / name


RM_INVOCATION_RE = re.compile(r"\brm\b[^\n;|&]*")
SECRET_SUFFIXES = {
    ".rs", ".ca", ".c", ".swift", ".json", ".md", ".toml",
    ".py", ".sh", ".yml", ".ts", ".go", ".mjs", ".js", ".kt", ".h",
}


def _rm_invocation_is_rf(segment: str) -> bool:
    tokens = [t.strip("'\"") for t in re.findall(r"[^\s'\",;|&()\[\]]+", segment)]
    recursive = force = False
    for tok in tokens[1:]:
        if tok == "--":
            break
        if tok == "--recursive":
            recursive = True
        elif tok == "--force":
            force = True
        elif tok.startswith("-") and not tok.startswith("--") and len(tok) > 1:
            flags = tok[1:]
            if "r" in flags or "R" in flags:
                recursive = True
            if "f" in flags:
                force = True
    return recursive and force


def contains_rm_rf(text: str) -> bool:
    return any(_rm_invocation_is_rf(m.group(0)) for m in RM_INVOCATION_RE.finditer(text))


def check_hygiene() -> None:
    for path in iter_repo_files():
        rel = path.relative_to(ROOT).as_posix()
        if path.suffix in {".sh", ".py"} and rel != "scripts/check-cairn.py":
            text = path.read_text(encoding="utf-8", errors="replace")
            if contains_rm_rf(text):
                fail(f"forbidden rm -rf in {rel}")
        if path.suffix in SECRET_SUFFIXES:
            text = path.read_text(encoding="utf-8", errors="replace")
            for pat in SECRET_PATTERNS:
                if pat.search(text):
                    fail(f"possible plaintext secret in {rel}")


def check_feature_registry() -> None:
    reg_path = ROOT / "docs/feature-map/registry.json"
    reg = json.loads(reg_path.read_text(encoding="utf-8"))
    covered: set[str] = set()
    for feat in reg.get("features", []):
        if feat.get("kind") == "domain" and feat.get("files"):
            fail(f"domain {feat['id']} must not own direct files")
        for f in feat.get("files", []):
            if not (ROOT / f).is_file():
                fail(f"stale file in registry.json ({feat['id']}): {f}")
            covered.add(f)

    wild: list[str] = []
    for path in iter_repo_files():
        rel = path.relative_to(ROOT).as_posix()
        if rel.endswith((".pyc", ".DS_Store", "Cargo.lock")):
            continue
        if rel not in covered:
            wild.append(rel)
    if wild:
        fail(f"unregistered wild files not in docs/feature-map/registry.json: {wild[:10]}")


def _is_sha256_hex(value: object) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def check_self_bootstrap(root: Path = ROOT) -> None:
    intent_dir = root / "spec/intent"
    proof_path = intent_dir / "cairn.proof.json"
    if not proof_path.is_file():
        fail(f"missing self-bootstrap proof: {proof_path}")
    try:
        proof = json.loads(proof_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        fail(f"malformed self-bootstrap proof {proof_path}: {exc}")
    if not isinstance(proof, dict):
        fail("self-bootstrap proof root must be a JSON object")
    if proof.get("schema") != "cairn.proof.v1":
        fail(f"unexpected self-bootstrap proof schema: {proof.get('schema')!r}")
    if proof.get("extern_policy") != "require_real":
        fail(f"self-bootstrap proof extern_policy must be 'require_real', got {proof.get('extern_policy')!r}")
    if proof.get("extern_stubbed") != []:
        fail(f"self-bootstrap proof extern_stubbed must be empty, got {proof.get('extern_stubbed')!r}")

    sources = proof.get("sources")
    if not isinstance(sources, list):
        fail("self-bootstrap proof missing 'sources' list")
    kernel_sha = None
    for entry in sources:
        if isinstance(entry, dict) and entry.get("path") == "kernel.ca":
            kernel_sha = entry.get("sha256")
            break
    checks = [
        ("kernel.ca", kernel_sha),
        ("cairn_verified.rs", proof.get("rust_sha256")),
        ("cairn.h", proof.get("header_sha256")),
        ("cairn.release.ll", proof.get("release_llvm_ir_sha256")),
    ]
    for filename, expected in checks:
        if not _is_sha256_hex(expected):
            fail(f"self-bootstrap proof missing valid sha256 for {filename}")
        artifact = intent_dir / filename
        if not artifact.is_file():
            fail(f"missing self-bootstrap artifact: {artifact}")
        actual = hashlib.sha256(artifact.read_bytes()).hexdigest()
        if actual != expected:
            fail(f"self-bootstrap SHA-256 mismatch for {filename}: expected {expected}, actual {actual}")


def run_rust_gates() -> None:
    env = os.environ.copy()
    env.setdefault("CARGO_TARGET_DIR", str(ROOT / "target"))
    for args in (
        ["cargo", "test", "--offline"],
        ["cargo", "clippy", "--offline", "--all-targets", "--", "-D", "warnings"],
        ["cargo", "build", "--offline", "--quiet", "--bin", "cairnc"],
    ):
        proc = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            sys.stderr.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            fail(f"command failed: {' '.join(args)}")

    target_dir = Path(env["CARGO_TARGET_DIR"])
    if not target_dir.is_absolute():
        target_dir = ROOT / target_dir
    build_target = env.get("CARGO_BUILD_TARGET", "").strip()
    bin_dir = target_dir / build_target / "debug" if build_target else target_dir / "debug"
    cairnc = bin_dir / f"cairnc{'.exe' if os.name == 'nt' else ''}"
    if not cairnc.is_file():
        fail(f"built cairnc binary not found at {cairnc}")

    sv_args = [str(cairnc), "self-verify", "--json"]
    proc = subprocess.run(sv_args, cwd=ROOT, env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        fail("cairnc self-verify --json failed")
    if proc.stderr:
        fail(f"cairnc self-verify --json wrote unexpected stderr: {proc.stderr}")
    lines = proc.stdout.splitlines()
    if len(lines) != 1:
        fail(f"cairnc self-verify --json expected 1 JSON line, got {len(lines)}")
    try:
        payload = json.loads(lines[0])
    except json.JSONDecodeError as exc:
        fail(f"cairnc self-verify --json emitted invalid JSON: {exc}")
    if (
        not isinstance(payload, dict)
        or payload.get("schema") != "cairn.cli.v1"
        or payload.get("ok") is not True
        or payload.get("command") != "self-verify"
    ):
        fail(f"cairnc self-verify --json unexpected payload: {payload!r}")
    run_repo_cairn_lint(env, cairnc)


LINT_UNIT_GROUPS = (
    ("spec/intent/kernel.ca",),
    ("examples/spawn-lease-protocol/lease_protocol.ca",),
    ("examples/fintech-ledger/ledger.ca",),
    ("examples/safety-bms/bms.ca",),
    (
        "examples/pa/approval.ca",
        "examples/pa/guard.ca",
        "examples/pa/policy_struct.ca",
        "examples/pa/tools.ca",
    ),
    (
        "examples/cairnx-exchange/kernel/types.ca",
        "examples/cairnx-exchange/kernel/fees.ca",
        "examples/cairnx-exchange/kernel/risk.ca",
        "examples/cairnx-exchange/kernel/matching.ca",
        "examples/cairnx-exchange/kernel/liquidation.ca",
    ),
)


def check_cairn_lint_groups() -> None:
    grouped = {rel for group in LINT_UNIT_GROUPS for rel in group}
    for rel in sorted(grouped):
        if not (ROOT / rel).is_file():
            fail(f"LINT_UNIT_GROUPS references missing .ca file: {rel}")
    all_ca = {
        path.relative_to(ROOT).as_posix()
        for path in iter_repo_files()
        if path.suffix == ".ca"
    }
    ungrouped = sorted(all_ca - grouped)
    if ungrouped:
        fail(f"tracked .ca files missing from LINT_UNIT_GROUPS: {ungrouped}")


def run_repo_cairn_lint(env: dict[str, str], cairnc: Path) -> None:
    check_cairn_lint_groups()
    for group in LINT_UNIT_GROUPS:
        args = [str(cairnc), "lint", *group, "--json"]
        proc = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
        if proc.returncode != 0 or proc.stderr:
            sys.stderr.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            fail(f"cairnc lint failed on {' '.join(group)}")
        try:
            payload = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            fail(f"cairnc lint invalid JSON on {' '.join(group)}: {exc}")
        if payload.get("ok") is not True or payload.get("warnings") != []:
            fail(f"cairnc lint unexpected output on {' '.join(group)}: {payload!r}")


def detect_backend_label() -> str:
    for name, flag in (("clang", "--version"), ("zig", "version"), ("cc", "--version"), ("gcc", "--version")):
        try:
            proc = subprocess.run([name, flag], capture_output=True, text=True)
        except FileNotFoundError:
            continue
        if proc.returncode == 0:
            line = next((l.strip() for l in proc.stdout.splitlines() if l.strip()), name)
            backend = "clang-llvm" if name == "clang" else ("zig-cc-llvm" if name == "zig" else "c99-fallback")
            return f"{backend} [{line[:60]}]"
    return "none"


def check_pr_bloat_gate() -> None:
    bloat = str(ROOT / "scripts/check-pr-bloat.py")
    proc = subprocess.run([sys.executable, bloat, "--self-test"], cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        fail("scripts/check-pr-bloat.py --self-test failed")

    pr_base = os.environ.get("CAIRN_PR_BASE", "").strip()
    pr_head: str | None = None
    if (
        not pr_base
        and os.environ.get("GITHUB_ACTIONS") == "true"
        and os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
        and os.environ.get("GITHUB_BASE_REF")
    ):
        base_ref = os.environ["GITHUB_BASE_REF"].strip()
        pr_base = f"origin/{base_ref}"
        pr_head = "HEAD"
        shallow = subprocess.run(
            ["git", "rev-parse", "--is-shallow-repository"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if shallow.returncode == 0 and shallow.stdout.strip() == "true":
            unshallow = subprocess.run(
                ["git", "fetch", "--no-tags", "--unshallow", "origin"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            if unshallow.returncode != 0:
                sys.stderr.write(unshallow.stderr)
                fail("git fetch --unshallow origin failed during PR bloat gate")
        fetch_base = subprocess.run(
            ["git", "fetch", "--no-tags", "origin", f"+refs/heads/{base_ref}:refs/remotes/origin/{base_ref}"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if fetch_base.returncode != 0:
            sys.stderr.write(fetch_base.stderr)
            fail(f"git fetch origin {base_ref} failed during PR bloat gate")

    if pr_base:
        cmd = [sys.executable, bloat, "--base", pr_base]
        if pr_head is not None:
            cmd.extend(["--head", pr_head])
        gate = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        if gate.stdout:
            sys.stdout.write(gate.stdout)
        if gate.returncode != 0:
            sys.stderr.write(gate.stderr)
            fail(f"scripts/check-pr-bloat.py failed against {pr_base}")


def main() -> None:
    check_hygiene()
    check_feature_registry()
    check_self_bootstrap()
    check_pr_bloat_gate()
    run_rust_gates()
    print(f"check-cairn: OK (backend={detect_backend_label()}, hygiene + feature-registry + self-bootstrap + bloat-gate + rust test/clippy)")


if __name__ == "__main__":
    main()
