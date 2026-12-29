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
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_EDITION = "2024"
DEFAULT_MAX_NET_LOC = 600
DEFAULT_MAX_SRC_FILES = 8
DEFAULT_MAX_NEW_SRC_FILES = 2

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
    proc = subprocess.run(
        ["git", *args],
        cwd=repo,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="surrogateescape",
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {proc.stderr.strip()}")
    return proc


def is_prod_rust(rel: str) -> bool:
    return rel.startswith("src/") and rel.endswith(".rs")


def strip_bom(text: str) -> str:
    return text[1:] if text.startswith("\ufeff") else text


def format_rust_in_memory(source: str, edition: str, label: str) -> str:
    source = strip_bom(source)
    if not source.strip():
        return ""
    args = [
        "rustfmt",
        f"--edition={edition}",
        "--config-path",
        "/dev/null",
        "--config",
        f"edition={edition},disable_all_formatting=false",
    ]
    try:
        proc = subprocess.run(args, input=source, capture_output=True, text=True, check=False)
    except FileNotFoundError as exc:
        raise RuntimeError("rustfmt not found on PATH; install rustfmt to run PR anti-bloat gate") from exc
    if proc.returncode != 0:
        raise RuntimeError(f"rustfmt failed on {label}: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout


def count_code_loc(formatted_source: str) -> int:
    return sum(1 for ln in formatted_source.splitlines() if ln.strip() and not ln.strip().startswith("//"))


def _skip_string(src: str, i: int) -> int:
    i += 1
    while i < len(src):
        ch = src[i]
        if ch == "\\":
            i += 2
        elif ch == '"':
            return i + 1
        else:
            i += 1
    return i


def rust_tokens(source: str) -> list[str]:
    """Tokenize enough Rust to detect attributes regardless of whitespace/comments/BOM."""
    src = strip_bom(source)
    toks: list[str] = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
        elif src.startswith("//", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/*", i):
            depth = 0
            while i < n:
                if src.startswith("/*", i):
                    depth += 1
                    i += 2
                elif src.startswith("*/", i):
                    depth -= 1
                    i += 2
                    if depth == 0:
                        break
                else:
                    i += 1
        elif c == "r" and i + 1 < n and src[i + 1] in ('"', "#"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                end_marker = '"' + "#" * hashes
                k = src.find(end_marker, j + 1)
                i = n if k < 0 else k + len(end_marker)
            else:
                i += 1
        elif c == "b" and i + 1 < n and src[i + 1] == '"':
            i = _skip_string(src, i + 1)
        elif c == "b" and i + 2 < n and src[i + 1] == "r" and src[i + 2] in ('"', "#"):
            i += 1
        elif c == '"':
            i = _skip_string(src, i)
        elif c == "'":
            if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                i += 3
            elif i + 1 < n and src[i + 1] == "\\":
                j = src.find("'", i + 2)
                i = n if j < 0 else j + 1
            else:
                i += 1
        elif c.isalpha() or c == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(src[i:j])
            i = j
        elif c.isdigit():
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(src[i:j])
            i = j
        else:
            toks.append(c)
            i += 1
    return toks


def forbidden_attrs(source: str) -> list[str]:
    toks = rust_tokens(source)
    found: list[str] = []
    i = 0
    while i < len(toks):
        if toks[i] == "#":
            j = i + 1
            if j < len(toks) and toks[j] == "!":
                j += 1
            if j < len(toks) and toks[j] == "[":
                depth = 0
                k = j
                while k < len(toks):
                    if toks[k] == "[":
                        depth += 1
                    elif toks[k] == "]":
                        depth -= 1
                        if depth == 0:
                            k += 1
                            break
                    k += 1
                attr = toks[i:k]
                has_allow = any(t in ("allow", "expect") for t in attr)
                has_skip = any(
                    attr[x] == "rustfmt"
                    and x + 3 < len(attr)
                    and attr[x + 1] == ":"
                    and attr[x + 2] == ":"
                    and attr[x + 3] == "skip"
                    for x in range(len(attr))
                )
                if has_allow or has_skip:
                    found.append("".join(attr))
                i = k
                continue
        i += 1
    return found


def added_forbidden_attrs(base_src: str | None, new_src: str | None) -> list[str]:
    if new_src is None:
        return []
    new_counts = Counter(forbidden_attrs(new_src))
    base_counts = Counter(forbidden_attrs(base_src)) if base_src is not None else Counter()
    return sorted((new_counts - base_counts).elements())


def git_show_optional(repo: Path, rev: str, rel: str) -> str | None:
    proc = git(repo, "show", f"{rev}:{rel}", check=False)
    return strip_bom(proc.stdout) if proc.returncode == 0 else None


def read_target_source(repo: Path, head: str | None, rel: str) -> str | None:
    if head is None:
        p = repo / rel
        return strip_bom(p.read_text(encoding="utf-8")) if p.is_file() else None
    return git_show_optional(repo, head, rel)


def added_lines_for_file(
    repo: Path, merge_base: str, head: str | None, rel: str, untracked: bool
) -> list[str]:
    if untracked:
        p = repo / rel
        return strip_bom(p.read_text(encoding="utf-8")).splitlines() if p.is_file() else []
    diff_range = [merge_base] if head is None else [merge_base, head]
    proc = git(
        repo, "diff", "-U0", "--no-color", "--text", "--no-ext-diff", *diff_range, "--", rel
    )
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

    raw_status = git(
        repo, "diff", "--name-status", "--no-renames", "-z", *diff_range
    ).stdout
    parts = raw_status.split("\0")
    idx = 0
    while idx + 1 < len(parts):
        status, rel = parts[idx], parts[idx + 1]
        idx += 2
        if not rel:
            continue
        if is_prod_rust(rel):
            touched_src.add(rel)
            if status == "A":
                added_src.add(rel)

    if head is None:
        raw_untracked = git(
            repo, "ls-files", "-z", "--others", "--exclude-standard", "--", "src"
        ).stdout
        for rel in raw_untracked.split("\0"):
            if rel and is_prod_rust(rel):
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
        for attr in added_forbidden_attrs(base_src, new_src):
            violations.append(f"{rel}: forbidden added attribute (allow/expect/rustfmt::skip): {attr}")
        for line in added_lines_for_file(repo, merge_base, head, rel, rel in untracked_src):
            if BANNER_WALL_RE.match(line):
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


def _init_repo(repo: Path) -> None:
    git(repo, "init", "-q")
    git(repo, "config", "user.email", "test@example.com")
    git(repo, "config", "user.name", "Test")
    (repo / "src").mkdir()


def _self_test_core() -> None:
    with tempfile.TemporaryDirectory(prefix="cairn-bloat-selftest-") as td:
        repo = Path(td)
        _init_repo(repo)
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


def _self_test_bypasses() -> None:
    with tempfile.TemporaryDirectory(prefix="cairn-bloat-unicode-") as td:
        repo = Path(td)
        _init_repo(repo)
        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        git(repo, "add", ".")
        git(repo, "commit", "-q", "-m", "base")
        base_sha = git(repo, "rev-parse", "HEAD").stdout.strip()
        (repo / "src/é.rs").write_text("#[allow(dead_code)]\npub fn f() {}\n", encoding="utf-8")
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and res["touched_src_files"] == 1, res
        assert any("é.rs" in v for v in res["violations"]), res

    with tempfile.TemporaryDirectory(prefix="cairn-bloat-rustfmtcfg-") as td:
        repo = Path(td)
        _init_repo(repo)
        (repo / "rustfmt.toml").write_text("disable_all_formatting = true\nmax_width = 100000\n", encoding="utf-8")
        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        git(repo, "add", ".")
        git(repo, "commit", "-q", "-m", "base")
        base_sha = git(repo, "rev-parse", "HEAD").stdout.strip()
        (repo / "src/core.rs").write_text(
            "pub fn id(x:i32)->i32{let a=x+1;let b=a+2;let c=b+3;let d=c+4;let e=d+5;let f=e+6;f}\n",
            encoding="utf-8",
        )
        res = evaluate_pr_bloat(repo, base_sha, None, 3, 4, 2)
        assert res["ok"] is False and res["net_prod_loc"] == 6, res

    with tempfile.TemporaryDirectory(prefix="cairn-bloat-attrs-") as td:
        repo = Path(td)
        _init_repo(repo)
        (repo / ".gitattributes").write_text("src/core.rs -diff\nsrc/hidden.rs -diff\n", encoding="utf-8")
        (repo / "src/core.rs").write_text("pub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8")
        (repo / "src/hidden.rs").write_text("pub fn h() {}\n", encoding="utf-8")
        git(repo, "add", ".")
        git(repo, "commit", "-q", "-m", "base")
        base_sha = git(repo, "rev-parse", "HEAD").stdout.strip()

        (repo / "src/core.rs").write_text(
            "// ========\n#[rustfmt::skip]\npub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8"
        )
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and any("rustfmt::skip" in v for v in res["violations"]), res

        (repo / "src/hidden.rs").write_text(
            "#[allow(dead_code)]\n// ========\npub fn h() {}\n", encoding="utf-8"
        )
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and any("hidden.rs" in v and "allow" in v for v in res["violations"]), res
        assert any("comment banner wall" in v for v in res["violations"]), res

        (repo / "src/core.rs").write_text(
            "\ufeff#![allow(dead_code)]\npub fn id(x: i32) -> i32 {\n    x\n}\n", encoding="utf-8"
        )
        (repo / "src/hidden.rs").write_text("pub fn h() {}\n", encoding="utf-8")
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and any("allow" in v for v in res["violations"]), res

        (repo / "src/core.rs").write_text(
            "#[\n    cfg_attr(\n        unix,\n        allow(\n            dead_code,\n        ),\n    )\n]\n"
            "pub fn id(x: i32) -> i32 {\n    x\n}\n",
            encoding="utf-8",
        )
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and any("allow" in v for v in res["violations"]), res

        (repo / "src/core.rs").write_text(
            "pub fn id(x: i32) -> i32 {\n    #[allow(clippy::all, dead_code)]\n    let _ = x;\n    x\n}\n",
            encoding="utf-8",
        )
        res = evaluate_pr_bloat(repo, base_sha, None, 50, 4, 2)
        assert res["ok"] is False and any("allow" in v for v in res["violations"]), res


def run_self_test() -> None:
    _self_test_core()
    _self_test_bypasses()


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
