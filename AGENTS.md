# Cairn (`.ca`) — Coding Agent Guide

## 1. Single Source of Truth (SSOT)
Read [docs/CAIRN-MANUAL.tree.md](./docs/CAIRN-MANUAL.tree.md) before designing or editing anything in `thinkseek/cairn`.
- `cairnc` is a pure-Rust, zero-external-crate (`#![forbid(unsafe_code)]`) compiler and Compile==Verify engine compiling `.ca` units directly to textual LLVM IR (`.ll`) -> native static libraries (`libcairn.a` + `cairn.h`) and cryptographic chain proofs (`cairn.proof.json`).

## 2. Hard Guardrails
- **Five Orthogonal Primitives Only**: `type`, `op` (native or `extern`), `rule`, `trace`, `budget`. Never add redundant keywords when existing primitives compose.
- **Zero external crate bloat**: keep `Cargo.toml` stdlib-only so offline sandbox builds never require crates.io.
- **Lockstep registry**: update `docs/feature-map/registry.json` in the same change for every added or removed tracked file (zero wild files).
- **Hygiene & protected boundaries**: zero `Co-Authored-By` / AI trailers; never use `rm -rf` in scripts (use Python `shutil.rmtree`); never edit owner-protected files (`AGENTS.md`, `docs/feature-map/backlog/`).

## 3. Verification Before Reporting
```bash
python3 -I scripts/check-cairn.py
```
