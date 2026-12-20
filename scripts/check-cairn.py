#!/usr/bin/env python3
"""Deterministic offline verifier for thinkseek/cairn."""

from __future__ import annotations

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


def check_hygiene() -> None:
    for path in iter_repo_files():
        rel = path.relative_to(ROOT).as_posix()
        if path.suffix in {".sh", ".py"} and rel != "scripts/check-cairn.py":
            text = path.read_text(encoding="utf-8", errors="replace")
            if re.search(r"\brm\s+-[a-zA-Z]*r[a-zA-Z]*f\b|\brm\s+-[a-zA-Z]*f[a-zA-Z]*r\b", text):
                fail(f"forbidden rm -rf in {rel}")
        if path.suffix in {".rs", ".ca", ".c", ".swift", ".json", ".md", ".toml"}:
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


def run_rust_gates() -> None:
    env = os.environ.copy()
    env.setdefault("CARGO_TARGET_DIR", str(ROOT / "target"))
    for args in (
        ["cargo", "test", "--offline"],
        ["cargo", "clippy", "--offline", "--all-targets", "--", "-D", "warnings"],
    ):
        proc = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            sys.stderr.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            fail(f"command failed: {' '.join(args)}")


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


def main() -> None:
    check_hygiene()
    check_feature_registry()
    run_rust_gates()
    print(f"check-cairn: OK (backend={detect_backend_label()}, hygiene + feature-registry + rust test/clippy)")


if __name__ == "__main__":
    main()
