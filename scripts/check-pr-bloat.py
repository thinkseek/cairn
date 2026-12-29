#!/usr/bin/env python3
"""In-memory rustfmt delta LOC + file-count PR anti-bloat gate for thinkseek/cairn.

Formats ONLY git-changed `src/**/*.rs` files in memory via `rustfmt --edition=2024`
to defeat single-line format-packing while ignoring pre-existing formatting drift
in untouched files.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_EDITION = "2024"
DEFAULT_MAX_NET_LOC = 600
DEFAULT_MAX_SRC_FILES = 8
DEFAULT_MAX_NEW_SRC_FILES = 2

ALLOW_ATTR_RE = re.compile(r"^\s*#!?\[allow\(")
BANNER_WALL_RE = re.compile(r"^\s*//\s*([=\-*#])\1{5,}\s*$")


def load_gate_max_net_loc(root: Path = ROOT) -> int:
    gate_toml = root / "gate.toml"
    if not gate_toml.is_file():
        return DEFAULT_MAX_NET_LOC
    m = re.search(
        r"^\s*max_prod_net_loc\s*=\s*(\d+)\s*$",
        gate_toml.read_text(encoding="utf-8"),
        re.MULTILINE,
    )
    return int(m.group(1)) if m else DEFAULT_MAX_NET_LOC


def git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True, check=False)
    if check and proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {proc.stderr.strip()}")
    return proc


def is_prod_rust(rel: str) -> bool:
    return rel.startswith("src/") and rel.endswith(".rs")


def format_rust_in_memory(source: str, edition: str, label: str) -> str:
    if not source.strip():
        return ""
    try:
        proc = subprocess.run(
            ["rustfmt", f"--edition={edition}"], input=source, capture_output=True, text=True, check=False
        )
    except FileNotFoundError as exc:
        raise RuntimeError("rustfmt not found on PATH; install rustfmt to run PR anti-bloat gate") from exc
    if proc.returncode != 0:
        raise RuntimeError(f"rustfmt failed on {label}: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout


def count_code_loc(formatted_source: str) -> int:
    return sum(1 for ln in formatted_source.splitlines() if ln.strip() and not ln.strip().startswith("//"))


def git_show_optional(repo: Path, rev: str, rel: str) -> str | None:
    proc = git(repo, "show", f"{rev}:{rel}", check=False)
    return proc.stdout if proc.returncode == 0 else None


def read_target_source(repo: Path, head: str | None, rel: str) -> str | None:
    if head is None:
        p = repo / rel
        return p.read_text(encoding="utf-8") if p.is_file() else None
    return git_show_optional(repo, head, rel)


def added_lines_for_file(
    repo: Path, merge_base: str, head: str | None, rel: str, untracked: bool
) -> list[str]:
    if untracked:
        p = repo / rel
        return p.read_text(encoding="utf-8").splitlines() if p.is_file() else []
    diff_range = [merge_base] if head is None else [merge_base, head]
    proc = git(repo, "diff", "-U0", "--no-color", *diff_range, "--", rel)
    return [ln[1:] for ln in proc.stdout.splitlines() if ln.startswith("+") and not ln.startswith("+++")]


def evaluate_pr_bloat(
    repo: Path,
    base: str,
    head: str | None,
    max_net_loc: int,
    max_src_files: int,
    max_new_src_files: int,
    edition: str = DEFAULT_EDITION,
) -> dict[str, object]:
    merge_base = git(repo, "merge-base", base, head or "HEAD").stdout.strip()
    diff_range = [merge_base] if head is None else [merge_base, head]
    touched_src: set[str] = set()
    added_src: set[str] = set()
    untracked_src: set[str] = set()

    for raw in git(repo, "diff", "--name-status", "--no-renames", *diff_range).stdout.splitlines():
        if not raw.strip():
            continue
        status, rel = raw.split("\t", 1)
        if is_prod_rust(rel):
            touched_src.add(rel)
            if status == "A":
                added_src.add(rel)

    if head is None:
        for rel in git(repo, "ls-files", "--others", "--exclude-standard", "--", "src").stdout.splitlines():
            if is_prod_rust(rel):
                touched_src.add(rel)
                added_src.add(rel)
                untracked_src.add(rel)

    per_file: list[dict[str, object]] = []
    violations: list[str] = []
    net_loc = 0

    for rel in sorted(touched_src):
        base_src = git_show_optional(repo, merge_base, rel)
        new_src = read_target_source(repo, head, rel)
        base_loc = count_code_loc(format_rust_in_memory(base_src, edition, f"{merge_base[:8]}:{rel}")) if base_src is not None else 0
        new_loc = count_code_loc(format_rust_in_memory(new_src, edition, f"{head or 'worktree'}:{rel}")) if new_src is not None else 0
        delta = new_loc - base_loc
        net_loc += delta
        per_file.append({"file": rel, "base_loc": base_loc, "new_loc": new_loc, "delta": delta})
        for line in added_lines_for_file(repo, merge_base, head, rel, rel in untracked_src):
            if ALLOW_ATTR_RE.match(line):
                violations.append(f"{rel}: forbidden added #[allow(...)] attribute: {line.strip()}")
            elif BANNER_WALL_RE.match(line):
                violations.append(f"{rel}: forbidden comment banner wall: {line.strip()}")

    if net_loc > max_net_loc:
        violations.append(f"net formatted src/ code LOC delta {net_loc:+d} exceeds limit +{max_net_loc}")
    if len(touched_src) > max_src_files:
        violations.append(f"touched src/*.rs file count {len(touched_src)} exceeds limit {max_src_files}")
    if len(added_src) > max_new_src_files:
        violations.append(f"newly added src/*.rs file count {len(added_src)} exceeds limit {max_new_src_files}")

    return {
        "ok": len(violations) == 0,
        "merge_base": merge_base[:12],
        "net_prod_loc": net_loc,
        "max_net_loc": max_net_loc,
        "touched_src_files": len(touched_src),
        "max_src_files": max_src_files,
        "added_src_files": len(added_src),
        "max_new_src_files": max_new_src_files,
        "files": per_file,
        "violations": violations,
    }


def run_self_test() -> None:
    with tempfile.TemporaryDirectory(prefix="cairn-bloat-selftest-") as td:
        repo = Path(td)
        git(repo, "init", "-q")
        git(repo, "config", "user.email", "test@example.com")
        git(repo, "config", "user.name", "Test")
        (repo / "src").mkdir()
        (repo / "src/untouched.rs").write_text("pub fn ugly(a:i32,b:i32)->i32{let x=a+b;let y=x*2;y}\n", encoding="utf-8")
        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    let a = x + 1;\n    let b = a - 1;\n    b\n}\n", encoding="utf-8")
        git(repo, "add", ".")
        git(repo, "commit", "-q", "-m", "base")
        base_sha = git(repo, "rev-parse", "HEAD").stdout.strip()

        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        res_shrink = evaluate_pr_bloat(repo, base_sha, None, 10, 4, 2)
        assert res_shrink["ok"] is True and res_shrink["net_prod_loc"] == -2, res_shrink

        (repo / "src/core.rs").write_text("pub fn id(x:i32)->i32{let a=x+1;let b=a+2;let c=b+3;let d=c+4;let e=d+5;let f=e+6;f}\n", encoding="utf-8")
        res_pack = evaluate_pr_bloat(repo, base_sha, None, 3, 4, 2)
        assert res_pack["ok"] is False and res_pack["net_prod_loc"] == 4, res_pack

        (repo / "src/core.rs").write_text("// ========\n#[allow(dead_code)]\npub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        res_smell = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res_smell["ok"] is False and len(res_smell["violations"]) == 2, res_smell

        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        for idx in range(3):
            (repo / f"src/extra_{idx}.rs").write_text("pub fn f() {}\n", encoding="utf-8")
        res_untracked = evaluate_pr_bloat(repo, base_sha, None, 50, 8, 2)
        assert res_untracked["ok"] is False and res_untracked["added_src_files"] == 3, res_untracked
        git(repo, "add", ".")
        git(repo, "commit", "-q", "-m", "sprawl")
        res_sprawl = evaluate_pr_bloat(repo, base_sha, "HEAD", 50, 8, 2)
        assert res_sprawl["ok"] is False and res_sprawl["added_src_files"] == 3, res_sprawl


def main() -> None:
    parser = argparse.ArgumentParser(description="In-memory rustfmt delta LOC + file-count PR gate")
    parser.add_argument("--base", default="origin/main")
    parser.add_argument("--head", default=None)
    parser.add_argument("--max-net-loc", type=int, default=load_gate_max_net_loc())
    parser.add_argument("--max-src-files", type=int, default=DEFAULT_MAX_SRC_FILES)
    parser.add_argument("--max-new-src-files", type=int, default=DEFAULT_MAX_NEW_SRC_FILES)
    parser.add_argument("--edition", default=DEFAULT_EDITION)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        run_self_test()
        print("check-pr-bloat: self-test OK")
        return
    report = evaluate_pr_bloat(ROOT, args.base, args.head, args.max_net_loc, args.max_src_files, args.max_new_src_files, args.edition)
    if args.json:
        print(json.dumps(report, sort_keys=True))
    elif report["ok"]:
        print(f"check-pr-bloat: OK (net_prod_loc={report['net_prod_loc']:+d}/{report['max_net_loc']}, src_files={report['touched_src_files']}/{report['max_src_files']}, new_src_files={report['added_src_files']}/{report['max_new_src_files']})")
    else:
        for v in report["violations"]:
            print(f"FAIL: {v}", file=sys.stderr)
    if not report["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
