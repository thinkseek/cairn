# Cairn (`.ca`)

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-indigo.svg)](LICENSE)

**Write critical state machines, ledgers, and safety interlocks once in 5 primitives — formally prove them over the full `2^32` / `2^64` integer domain in under a second, and emit zero-FFI production code for C99/LLVM, Rust, Go, TypeScript, and Python.**

> Zero external Rust crate dependencies (`#![forbid(unsafe_code)]`). Compile == Verify: if a single contract, effect trace, or resource budget fails, `cairnc` refuses to emit artifacts and prints an exact counterexample.

---

## Why Cairn

Most high-severity bugs live in a small, pure core that runs across multiple languages: margin calculations in Rust/Go/TS/Python, battery safety interlocks in C99 firmware + Python simulation, or approval state machines across backend + iOS + Android. Hand-maintaining that core across languages creates silent semantic drift and untested integer boundary bugs.

Cairn isolates that kernel into one minimal specification and seals every generated artifact under a tamper-evident SHA-256 chain proof (`cairn.proof.json`).

```mermaid
flowchart LR
    CA["Intent Source (.ca)<br/>type · op · rule · trace · budget"] --> CHK["Static Checker<br/>DAG · Types · Effects · Budget"]
    CHK --> IR["Canonical IR<br/>cairn.ir.v2 (SHA-256)"]
    IR --> SMT["Z3 / Bitwuzla SMT<br/>Full 2^32 Proof (QF_NIA / QF_BV)"]
    IR --> LLVM["LLVM IR -> Native<br/>Machine-Code Verification"]
    SMT --> GATE{"Compile == Verify<br/>100% Pass?"}
    LLVM --> GATE
    GATE -- "Fail" --> CE["Exact Counterexample<br/>Zero Artifacts Emitted"]
    GATE -- "Pass" --> OUT["Zero-Drift Outputs<br/>libcairn.a · .rs · .go · .ts · .py<br/>+ cairn.proof.json"]
```

---

## 30-Second Quick Start

```sh
# 1. Compile, Z3-prove across all 2^32 inputs, and emit all 5 targets
cargo run --offline -- build examples/fintech-ledger/ledger.ca \
  --out /tmp/cairn-fintech --emit-all --go-package fintechledger --json

# 2. Independently verify the cryptographic proof chain (zero compiler spawns)
cargo run --offline -- proof verify /tmp/cairn-fintech/cairn.proof.json \
  --out /tmp/cairn-fintech --source-root examples/fintech-ledger --json

# 3. Run the full offline gate (hygiene + registry + all tests + clippy + self-verify)
python3 -I scripts/check-cairn.py
```

Generated outputs in `--out`:
- `libcairn.a` + `cairn.h` + `release.ll` — byte-reproducible native static library (C99 ABI, zero heap)
- `cairn_verified.rs` — zero-unsafe Rust (`#![forbid(unsafe_code)]`, `rustc -D warnings` & `clippy::pedantic` clean)
- `cairn_verified.go` — pure Go (`CGO_ENABLED=0`, `gofmt`-canonical, `go vet` clean)
- `cairn_verified.ts` — zero-dependency strict erasable TypeScript (runs natively in Node)
- `cairn_verified.py` — zero-dependency Python 3.9+ (`@dataclass`, `IntEnum`)
- `cairn.proof.json` — cryptographic SHA-256 chain binding sources, canonical IR, LLVM IR, archive, and every emitted target

---

## Flagship Cross-Domain Examples

Every example below is compiled, Z3-proved, and executed across **all 5 backends** in CI (`cargo test --offline --test domain_examples`, `cairnx_kernel`, and `ffi_golden`) with bit-exact parity assertions.

| Example | Domain & Size | Verified Invariants | Verified Runtimes |
| :--- | :--- | :--- | :--- |
| **[`examples/cairnx-exchange/`](examples/cairnx-exchange/)** | **CairnX Derivatives Clearinghouse (`8,300+` LOC Full E2E System)** | 5-unit `uses` DAG (`types → fees → risk → matching + liquidation`) over `i32` + `i64`: 64-bit penny conservation, 5-bracket margin/leverage, 3-level circuit breaker, PostOnly/FOK/IOC/STP matching, 4-stage cascading liquidation & insurance solvency (`88,109` cases + Z3 `2^64` proof) | **Live 4-language runtime**: Go clearing engine + WAL/SSE (`CGO_ENABLED=0`), Browser Trading Terminal (live TS `BigInt` kernel), Python 250-order stress/WAL auditor, Rust `#![forbid(unsafe_code)]` WAL verifier |
| [`examples/fintech-ledger/`](examples/fintech-ledger/) | **FinTech Ledger & Margin Risk** | Exact penny conservation (`fee + net == gross`) up to `i32::MAX` ($21.47M) with zero overflow; ceiling margin rounding; circuit-breaker preemption; absorbing terminal order states | C99/LLVM, Rust, Go, TypeScript, Python |
| [`examples/safety-bms/`](examples/safety-bms/) | **Embedded EV BMS & Robotics E-Stop** | Hardware E-Stop always opens HV contactors (`0 mA`); fault latch cannot self-clear without authorized stop reset; voltage/thermal/current bounds; `< 0°C` lithium-plating charge lockout; `mem <= 64B, steps <= 64` | C99/LLVM firmware lib, Rust, Go, TypeScript dashboard, Python simulator |
| [`examples/pa/`](examples/pa/) | **Agent Approval & Policy Guard** | Two-step explicit approval state machine, tool dispatch authorization, and fail-closed `extern "c"` black-box FFI across all 3 SysV struct ABI tiers (`<=8B`, `9–16B`, `>16B sret`) | C, Rust, Python/ctypes, Swift 6 (iOS), Kotlin/JNI (Android) |

### Run the Full CairnX Exchange Live (`1 Command`)

```sh
# Launch live Go clearing engine + interactive Browser Trading Terminal (http://127.0.0.1:18080)
./examples/cairnx-exchange/start.sh

# Or run the full 6-layer automated E2E suite (Z3 proof + 250-order stress + SIGKILL WAL recovery
# + Python & Rust independent 831-check WAL consensus + Headless Chrome UI audit)
python3 examples/cairnx-exchange/run_e2e.py --orders 250
```

### Example: Penny-Conserving Settlement (`examples/fintech-ledger/ledger.ca`)

```ca
unit fintech.ledger v1

type LedgerCode = Ok | InvalidInput | CircuitBreaker | InsufficientMargin | InvalidTransition
type SettlementInput = { gross_cents: i32, fee_bps: i32 }
type SettlementOut = { code: LedgerCode, fee_cents: i32, net_cents: i32 }

op settle_split(req: SettlementInput) -> SettlementOut
  budget mem <= 64B, steps <= 48
  trace  forbid io
  rule   when req.gross_cents <= 0 || req.fee_bps < 0 || req.fee_bps > 10000
           => out.code == LedgerCode.InvalidInput && out.fee_cents == 0 && out.net_cents == 0
  rule   when req.gross_cents > 0 && req.fee_bps >= 0 && req.fee_bps <= 10000
           => out.code == LedgerCode.Ok && out.fee_cents >= 0 && out.net_cents >= 0
              && out.fee_cents + out.net_cents == req.gross_cents
{
  if req.gross_cents <= 0 || req.fee_bps < 0 || req.fee_bps > 10000 {
    return SettlementOut { code: LedgerCode.InvalidInput, fee_cents: 0, net_cents: 0 };
  }
  let q: i32 = req.gross_cents / 10000;
  let r: i32 = req.gross_cents % 10000;
  let fee: i32 = q * req.fee_bps + (r * req.fee_bps) / 10000;
  return SettlementOut { code: LedgerCode.Ok, fee_cents: fee, net_cents: req.gross_cents - fee };
}
```

If someone naively wrote `(req.gross_cents * req.fee_bps) / 10000`, `cairnc` rejects the build immediately with an SMT counterexample (`gross_cents = 214749`, `fee_bps = 10000`).

---

## Cold-Start Multi-Language A/B Benchmark

To test real-world ergonomics rather than cherry-picked demos, two models (`gemini-helium` and `deepseek-v4.1-flash`) implemented the exact same FinTech `settle_split` + `evaluate_margin` specification across **4 production languages (Rust, Go, TypeScript, Python)** from scratch with zero solution hints. Arm B received only a 1-page Cairn syntax reference. An independent hidden adversarial harness scored all 16 outputs on 21 edge vectors (including `i32::MAX`, `i32::MIN`, `214_749` naive-multiply overflow, and ceiling margin rounding).

| Model | Arm | Files Authored | Non-Empty LOC | Wall-Clock | Cold-Start Attempts | Adversarial Judge (4 Langs) | Proof & Native Staticlib |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `gemini-helium` | **Arm A** (Hand-written 4 langs) | 4 | 185 | 58.5s | 1 | 4/4 PASS | None (ad-hoc tests only) |
| `gemini-helium` | **Arm B** (Cairn `--emit-all`) | **1 (-75%)** | **49 (-73.5%)** | **39.0s (-33%)** | **1** | **4/4 PASS** | **Full `2^32` Z3 + 13,186 native cases + `libcairn.a`** |
| `deepseek-v4.1-flash` | **Arm A** (Hand-written 4 langs) | 4 | 211 | 57.0s | 1 | 4/4 PASS | None (ad-hoc tests only) |
| `deepseek-v4.1-flash` | **Arm B** (Cairn `--emit-all`) | **1 (-75%)** | **89 (-57.8%)** | **38.0s (-33%)** | **1** | **4/4 PASS** | **Full `2^32` Z3 + 13,186 native cases + `libcairn.a`** |

Key takeaway: even when strong models pass hand-written boundary tests in Arm A, Cairn cuts authored code by **58%–74%**, cuts wall-clock delivery by **33%**, achieves a **100% first-try cold-start pass rate**, eliminates future 4-language drift by construction, and attaches a `2^32` formal proof plus C99/LLVM binary artifact.

---

## Recent Verification & Build Progress

- **PR #43** — `budget auto` tight DAG bound inference (topological exact `mem`/`steps` materialization) plus actionable budget and SMT diagnostics (`TAUTOLOGICAL RULE` repair hint, minimal tight budget hint).
- **PR #44** — `--fast` / `--no-native-lib` zero-`clang` in-process verified builds (representative-domain AST interpreter + SMT, `backend: "inproc-eval-smt"`, no `libcairn.a`) and a content-addressed per-op/protocol SMT proof cache (`61.4×` on `cairnx-exchange`, `16.6×` on `spec/intent/kernel.ca`).
- **PR #45** — Sound Interval Pruning + Body-NoWrap SMT Decomposition for 64-bit nonlinear `QF_NIA`, parallel `QF_BV` fallback across ops and protocols, adaptive probe timeouts, and timeout hints: previously 46s-timeout nonlinear `mul_div` / settlement kernels now verify cold in `< 1s`.
- **PR #46** — Fixes the Body-NoWrap soundness bug (require `when ∧ ¬(ob₁ ∧ … ∧ obₙ)`, not `when ∧ ¬ob₁ ∧ … ∧ ¬obₙ`), sends exact `QF_NIA` fallback with the full `smt_timeout_ms()` and propagates its real error instead of `RAW_BODY_INCONCLUSIVE`, keeps `grobner=false, horner=false` only on raw-body probes, and restores exact `QF_NIA` wrapping helpers (modulo-2^64 `_mul64`, `_sdiv64_nz` for nonzero constant divisors) fixing all 4 previously-regressed `signed_bps_round` artifacts. 112-artifact cold replay: **0** `verified -> fail` regressions among the 72 previously verified; **15/31** previously-timed-out artifacts now verify (**10** in `< 1s`).
- **Formal `rule` Contract Checklist closure** — Healthy verified cells improved from **96.6%** (420/435 hidden tests) to **99.1%** (431/435).
- **Protocol BMC & totality lint** — stateful `protocol` bounded model checking + 1-step unbounded induction (`examples/spawn-lease-protocol/lease_protocol.ca`) and `cairnc lint --check-total-rules` (now also catches 1-rule partial ops with an exact uncovered witness while passing 1-rule total ops).

### PR #45/#46 Cold SMT Benchmark (`--fast --emit-rust`, fresh cache, release, 100% sound nowrap)

| Nonlinear 64-bit Kernel | Before (`cairn` SMT timeout) | After (sound cold release) |
| :--- | :---: | :---: |
| `gemini-4-hydrogen-medium/vault_exploit_defense/dsl_only/unit_round2.ca` | 46,834 ms TIMEOUT | **382 ms** |
| `kimi-k3.1-pro/vault_exploit_defense/dsl_chain_mvu/link1_round2.ca` | 46,022 ms TIMEOUT | FAIL (exact `QF_NIA`/`QF_BV` timeout) |
| `gemini-4-hydrogen-medium/settlement_8stage_chain/dsl_only/unit_round0.ca` | 46,779 ms TIMEOUT | FAIL (exact `QF_NIA`/`QF_BV` timeout) |
| `gemini-4-hydrogen-medium/settlement_8stage_chain/dsl_only/unit_round1.ca` | 46,068 ms TIMEOUT | FAIL (exact `QF_NIA`/`QF_BV` timeout) |
| `gemini-4-hydrogen-medium/settlement_8stage_chain/dsl_only/unit_round2.ca` | 46,107 ms TIMEOUT | **705 ms** |
| `gemini-4-neon-medium/vault_exploit_defense/dsl_chain_mvu/link2_round3.ca` | 15,199 ms TIMEOUT | **495 ms** |

PR #46 soundness replay (112 artifacts from the 17 slow cells, cold `--fast --emit-rust`): **0** `verified -> fail` regressions among the 72 previously verified; 87/112 verified overall; **15/31** previously-timed-out artifacts now verify, **10** of them in `< 1s`. The 4 previously-regressed `signed_bps_round` artifacts all verify in ~6.0 s. Three PR #45 kernels (`kimi-k3.1-pro/vault_exploit_defense/dsl_chain_mvu/link1_round2.ca` and hydrogen `settlement_8stage_chain` `unit_round0`/`unit_round1`) were only certified by the unsound nowrap formula and/or the unsound one-step `_wrap64 (* a b)` `_mul64` shortcut; under the sound check with exact modulo-2^64 `_mul64` they fall through to exact `QF_NIA`/`QF_BV`, which times out and is reported as a failure rather than a false pass.

### V2 Frontier Multi-Model Benchmark (Summary)

| Dimension | Verified Result |
| :--- | :--- |
| Coverage | **6 frontier models × 4 hard domains × 292 hidden adversarial tests** |
| Budget violations | **67 → 0** with `budget auto` tight inference |
| `Chain-MVU` correctness (healthy models) | **96.9%–98.6%** hidden-test pass rate |
| Z3 formal verification (healthy models) | **100%** verified |
| `gpt-6.2-sol` (Chain-MVU) end-to-end vs `cairnc` | **29.4s** end-to-end (**-23%** vs monolithic DSL **38.1s**), of which **0.84s** is cairnc/SMT verification |

---

## Where Cairn Shines vs. Non-Goals

| Sweet Spot (Use Cairn) | Non-Goals (Keep in Host Language) |
| :--- | :--- |
| Multi-language pure decision kernels (FinTech billing, margin, IAM/RBAC, quotas) | String parsing, regex, JSON/HTTP wire codecs |
| Safety-critical & embedded state machines (BMS, robotics E-Stop, PLC interlocks) | Dynamic collections (`Vec`/`Map`), graph algorithms |
| Game economy / deterministic lockstep combat & pity rules | Async network I/O, database orchestration, UI rendering |
| Zero-drift policy enforcement across Rust + Go + TS + Python + Swift + Kotlin | General-purpose application scripting |

---

## The Five Orthogonal Primitives

1. **`type`** — Closed sum types (`A | B | C`) and flat product structs (`{ f1: T1, f2: T2 }`) over `bool`, `i32`, `i64` (explicit `i64` literals like `1700000000000i64`, zero implicit mixing with `i32`), and closed enums. Invalid states and boolean Cartesian products are unrepresentable.
2. **`op`** — Bounded local computation unit:
   - **Native**: lowered to LLVM IR, C99 fallback, and zero-FFI Rust/Go/TS (`bigint` for `i64`)/Python. Supports `let`, reassignment, `if`/`else`, compile-time **exhaustive `match`** on closed enums (single variants, `A | B` OR-patterns, optional `_` wildcard, native LLVM `switch`), `return`, statically bounded `repeat N { ... }`, explicit total integer casts (`i64(expr)` sign-extending widen / `i32(expr)` deterministic two's-complement wrap), and deterministic 32-bit/64-bit UB-free arithmetic (`/ 0` and `% 0` return `0`; `MIN / -1 == MIN`; `MIN % -1 == 0`).
   - **`extern "c"`**: fail-closed by default (`ExternPolicy::RequireReal` — refuses build without `--extern <file.c|file.o>`; explicit `--allow-extern-stubs` recorded in `cairn.proof.json`).
   - **`extern "exec"`**: shell-free POSIX `fork`/`execv`/`waitpid` process boundary (effectful by definition, never stubbed).
3. **`rule`** — Logical contract `when <cond> => <assert>` referencing `out` and parameters (including struct field projection and struct equality).
4. **`trace`** — Effect & ordering constraint (`forbid`, `require`, `a -> b`, conditional `when <cond> => (...)`).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`) checked statically with overflow-safe `u64` algebra across `uses` DAG composition.

---

## Verification Bounds & Architecture

| Verification Layer | Scope | Mechanism |
| :--- | :--- | :--- |
| **SMT Formal Proof** (`src/smt.rs`) | **Full `2^32` `i32` & `2^64` `i64` domains** + exhaustive `bool`/enum | Auto-detects `z3` or `bitwuzla`; linear/constant ops use fast incremental `QF_LIA`; nonlinear `QF_NIA` uses always-on path-sensitive `i128` interval pruning + exact simplification, sound Body-NoWrap Decomposition (flat path-guarded overflow/div-zero obligations + adaptive probe timeout), and parallel `QF_BV` fallback for ops/protocols |
| **Native Machine-Code Verification** (`src/verify.rs`) | Exhaustive `bool`/enum + boundary-complete `i32` representatives (anchors + `L-1, L, L+1` for every literal) | Compiles `verify.ll` via `clang-llvm`, `zig-cc-llvm`, or `c99-fallback` and executes the compiled binary |
| **Self-Bootstrap Proof** (`cairnc self-verify`) | `spec/intent/kernel.ca` (`697` compiler kernel invariants) | Verifies Cairn's own core policy/budget/trace kernel on every gate run |
| **Independent Proof Check** (`cairnc proof verify`) | Zero compiler/archiver subprocess spawns | Re-hashes sources, recomputes `cairn.ir.v2`, `verify.ll`, `release.ll`, and emitted targets against `cairn.proof.json`; re-runs SMT rule/protocol verification when a solver is available and verifies `extern_inputs` digests under `--require-real-externs` |

---

**What `VALID` means.** `proof verify` checks artifact consistency and re-checks rule/protocol obligations via SMT when a solver is available. It never spawns a compiler/archiver and does not recompile the archive or rerun native machine-code tests, nor does it authenticate the producer. For bundles from an untrusted location, pass `--proof-sha256 <hex>` with the SHA-256 of the **exact proof file** obtained from a trusted build or release channel, not from the bundle itself. This binds the archive and recorded verification results to that build; it does not replace trust in the build. Without a trusted pin and solver re-verification, coordinated changes to a manifest and its inputs can pass.

Proofs must list `emitted_targets` (an empty list means no optional sources); each selected target requires its digest and file, and any emitted source file present in `--out` without its digest fails closed. Rebuild older proofs without this list. For units declaring externs, both `extern_policy` and `extern_stubbed` are required; `--require-real-externs` proofs for `extern "c"` ops must bind non-empty sorted `extern_inputs` digests whose files resolve and define every declared extern symbol.

## CLI Contract & Environment Controls

```text
cairnc lint <file.ca...> [--check-total-rules|--smt] [--json]
cairnc check <file.ca...> [--json]
cairnc build <file.ca...> --out <dir> [--extern <file.c|file.o>] [--allow-extern-stubs]
             [--lock <cairn.lock.json>] [--emit-rust] [--emit-go] [--go-package <pkg>]
             [--emit-ts] [--emit-py] [--emit-all] [--fast|--no-native-lib] [--verify-emitted] [--json]
cairnc verify <file.ca...> --out <dir> [--extern <file.c|file.o>] [--allow-extern-stubs]
              [--lock <cairn.lock.json>] [--json]
cairnc proof verify <cairn.proof.json> --out <dir> [--source-root <dir>] [--require-real-externs] [--proof-sha256 <hex>] [--json]
cairnc proof summary <cairn.proof.json> [--out <dir>] [--source-root <dir>] [--require-real-externs] [--json]
cairnc proof diff <old.proof.json> <new.proof.json> [--json]
cairnc self-verify [--json]
```

| Exit Code | Status | Meaning |
| ---: | :--- | :--- |
| `0` | `Ok` | Command succeeded (including clean `lint`, `--lock` cache hit, valid proof, and identical `proof diff`) |
| `2` | `Usage` | Unknown subcommand/flag or invalid CLI argument |
| `3` | `Check` | File read, parse, type, DAG, effect, budget, or `lint` anti-bloat violation |
| `4` | `Verify` | SMT or native counterexample, fail-closed missing extern, or toolchain failure |
| `5` | `Drift` | Lockfile mismatch/tamper, invalid/mismatched `cairn.proof.json`, or `proof diff` drift |

Key environment flags (`1` / `true` / `yes`): `CAIRN_REQUIRE_SMT=1`, `CAIRN_DISABLE_SMT=1`, `CAIRN_SMT_BIN=<path>`, `CAIRN_REQUIRE_LLVM=1`, `CAIRN_FORCE_C99_FALLBACK=1`, `CAIRN_PR_BASE=<git-ref>` (for local PR bloat checks via `scripts/check-cairn.py`).

See [`docs/CAIRN-MANUAL.tree.md`](docs/CAIRN-MANUAL.tree.md) for the concise SSOT compiler specification.

---

## License

Licensed under the **[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE)** (`LicenseRef-MITNC-1.0`) — MIT-style permissive terms for everyone except Anthropic, PBC and its affiliates/systems. See [`LICENSE`](LICENSE) for full terms.
