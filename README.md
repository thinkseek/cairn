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

- **PR #43 (`budget auto`)** — Topological tight DAG bound inference (`mem` / `steps`) plus actionable minimal-budget and `TAUTOLOGICAL RULE` diagnostics (eliminated `67 → 0` manual budget failures).
- **PR #44 (`--fast` & SMT cache)** — Zero-`clang` in-process verified builds (`backend: "inproc-eval-smt"`) and content-addressed per-op/protocol SMT proof caching.
- **PR #45 / #46 (Sound nonlinear SMT)** — Path-sensitive `i128` interval pruning + 100% sound Body-NoWrap decomposition (`when ∧ ¬(ob₁ ∧ … ∧ obₙ)`) + parallel `QF_BV` fallback + 1-rule `cairnc lint --check-total-rules` (112-artifact cold replay: **72/72** previously verified with **0 regressions**).
- **PR #48 (Dual-solver & `< 10 ms` hot path)** — Automatic **Z3 + Bitwuzla** dual-solver routing (`QF_LIA/QF_NIA → Z3`, `QF_BV` fallback → `bitwuzla --lang smt2`), parallel content-addressed per-op `eval.rs` caching, and incremental single-op `cairnc verify --only-op <op|unit.op>`.
- **PR #47 / #49 (128-bit safe `i64_mul_div_{floor,ceil}`)** — Deterministic, overflow-safe, saturating 128-bit `i64_mul_div_floor(a, b, c)` / `i64_mul_div_ceil(a, b, c)` across all 7 backends (LLVM `i128`, C99 `__int128` + portable `uint64_t` fallback, Rust `i128`, Go `math/bits`, TypeScript `BigInt`, Python `int`, `--fast` interpreter) and exact unbounded SMT `(div (* a b) c)` (`720` boundary vectors bit-identical; 1-line vault kernel proves cold in **`45.5 ms`**).
- **PR #51 (Parallel totality, solver race & intra-op parallel `eval.rs`)** — Body-free `QF_LIA` parallel cached rule totality (`settlement` lint **`2,648 ms → 58 ms`**, `45.5×`) + 1-command `--require-total-rules` on `build`/`verify`, Z3 exact `QF_NIA` vs Bitwuzla `QF_BV` parallel cancellation race, top-level non-`push/pop` `QF_NIA` (`cairnx-exchange` cold **`7.0s → 2.5s`**), and intra-op parallel `eval.rs` (`rbac` `541,436` cases **`1,782 ms → 110.5 ms`**, `16.1×`).
- **PR #52 (Anti-cheating `--contract <spec.ca>`)** — First-class external contract verification: lock immutable `type`s, `op` signatures, `rule`s, `trace`s, `budget` ceilings, and `protocol` invariants in a bodyless `spec.ca` while implementations author only op bodies, with SHA-256 `contracts` binding in `cairn.proof.json` verified independently by `cairnc proof verify`.
- **PR #54 (SMT `--check-contract-strength` & Rust-like ergonomics)** — Body-free SMT dual-output uniqueness audit (`∃x, out_a ≠ out_b`) via `cairnc lint --check-contract-strength` (including standalone `cairnc lint --contract <spec.ca>`) and `--require-strong-contracts` on `build`/`verify` to catch under-constrained contracts before code generation (`0.09s–0.13s`); plus pure short-circuit `if cond { e1 } else { e2 }` expressions, optional `let mut`, and `let` type inference desugared in `check.rs` with zero backend changes.
- **Protocol BMC & totality lint** — Stateful `protocol` bounded model checking + 1-step unbounded induction (`examples/spawn-lease-protocol/lease_protocol.ca`).

### Compiler Hot-Path & 1-Line `i64_mul_div` Microbenchmark (`2a519c0`, release, median of 5)

| Target | Cold `--fast` | Warm `--fast` | Warm `--only-op` |
| :--- | ---: | ---: | ---: |
| 1-line `i64_mul_div` vault kernel (`preview_deposit` / `withdraw` / `signed`) | **45.5 ms** | **6.9 ms** | **4.1 ms** |
| `spec/intent/kernel.ca` (`697` self-bootstrap invariants) | **77.8 ms** | **9.6 ms** | **7.4 ms** |
| `examples/cairnx-exchange/kernel/*.ca` (5-unit DAG, `86,317` cases) | **2,496.9 ms** (`2.8×` vs `478fee8`) | **45.6 ms** (`119×` vs cold `clang`) | **9.0 ms** |

112-artifact cold replay on historical slow `.ca` rounds (`f61a098` → `478fee8` Z3+Bitwuzla): **72/72** previously verified = **0 regressions**, **16/31** old timeouts now verify (**12** in `< 1s`), `< 1s` verified artifacts rose **49 → 65**, total cold time dropped **1,423.2s → 813.2s** (`1.75×`).

### Controlled Multi-Model A → B → C → D Benchmark (MD5-Locked 292 V2 Hidden Adversarial Tests)

Across 4 hard non-closed-form domains (`vault_exploit_defense`, `settlement_8stage_chain`, `consensus_lease_protocol`, `rbac_evolution_regression`; gold `292/292`, naive `53/292`) and 4 frontier models (`gpt-6.2-sol`, `deepseek-v4.1-flash`, `kimi-k3.1-pro`, `gemini-4-hydrogen`):

| Suite & Arm | Version | Hidden Pass Rate | Z3/BV Verify | Zero-Defect | Avg `cairnc` | Avg Wall | Avg Tokens | Avg Calls |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | ---: | ---: |
| **Nonlinear 2 Domains (`vault`+`settle`, `dsl_only`, 604 tests)** | **A** (`7203ad5f`) | 49.3% (298/604) | 4/8 | 3/8 | 1.14s | 214.0s | 35.4k | 2.25 |
| | **B** (`f61a098`) | 72.7% (439/604) | 6/8 | 2/8 | 41.43s | 297.1s | 70.5k | 2.38 |
| | **C1** (`478fee8` + `i64_mul_div`, zero checklist) | **97.8% (591/604)** | **8/8** | **5/8** | **0.42s (`98×`)** | **133.0s (`-55%`)** | **34.0k (`-52%`)** | **1.12** |
| **All 4 Domains (`dsl_only`, 1,168 tests)** | **A** (`7203ad5f`) | 67.5% (788/1,168) | 11/16 | 8/16 | 0.75s | 167.2s | 35.6k | 2.25 |
| | **B** (`f61a098`) | 84.8% (990/1,168) | 14/16 | 6/16 | 20.83s | 188.4s | 46.9k | 1.69 |
| | **C2** (`478fee8` + prose checklist) | 99.3% (1,160/1,168) | 16/16 | 15/16 | 1.96s | 109.1s | 29.7k | 1.12 |
| | **D** (`2a519c0` `--contract` + `--require-total-rules`) | **100.0% (1,168/1,168)** | **16/16 (`proof` 16/16)** | **16/16** | **0.32s (`64×` vs B)** | **61.8s (`-67%` vs B)** | **21.0k (`-55%` vs B)** | **1.00 (0 repairs)** |
| **All 4 Domains (`dsl_chain_mvu`, 2 flagship models, 584 tests)** | **A** (`7203ad5f`) | 71.1% (415/584) | 6/8 | 3/8 | 16.39s | 107.4s | 108.7k | 5.75 |
| | **B** (`f61a098`) | 98.3% (574/584) | 8/8 | 5/8 | 21.56s | 106.0s | 78.0k | 4.00 |
| | **C2** (`478fee8` Full Stack) | **100.0% (584/584)** | **8/8** | **8/8** | **5.89s (`3.7×`)** | **72.0s (`-32%`)** | **56.7k (`-27%`)** | **3.25** |

Highlights: with **Arm D (`--contract <spec.ca> --fast --require-total-rules`)**, all **4 frontier models across all 4 hard domains** achieved **`1,168/1,168 (100.0% Zero-Defect)`**, **`16/16` first-try 1-shot (`0.00` repairs)**, **`16/16` `cairnc proof verify`**, **`0.13s–0.91s` `cairnc`** (avg `0.32s`), and **`-28.4%`** authored LOC vs C2 (`gpt-6.2-sol` averaged **`24.1s`** wall / **`0.25s`** `cairnc` / **`9.4k`** tokens across all 4 domains).

### With Cairn vs. Without Cairn on 5 Cheap Models (Single-Language & 4-Language Zero-Drift)

To test Cairn against **not using Cairn at all** on **cheap/lite/turbo/flash models** (`doubao-seed-2.1-lite`, `doubao-seed-2.2-turbo`, `coze-2.2-turbo`, `glm-5.4`, `deepseek-v4.1-flash-1214`) — including an equal-information control where hand-written native code receives the **exact same tightened `.contract.ca` formal rules**:

| Benchmark & Arm (`5` Cheap Models) | Zero-Defect / Zero-Drift | Vector / Test Pass | Silent False-Green | Authored Files / LOC | Avg Tokens | Avg Wall (Seq / Par) | Proof |
| :--- | :---: | ---: | :---: | :---: | ---: | ---: | :---: |
| **Single-Lang Rust (4 domains, 1,460 hidden tests)** | | | | | | | |
| Arm 0: Without Cairn (plain spec Rust) | 7/20 (35%) | 96.3% (1,406/1,460) | **13/20 (65.0%)** | 1 / 296.5 | 26.1k | 345.8s | None |
| Arm 1v2: Without Cairn (Rust + exact strong contract text) | 20/20 (100%) | 100.0% (1,460/1,460) | 0/20 (0.0%) | 1 / 292.0 | **18.8k** | **126.6s** | None |
| Arm 2v2: **With Cairn** (`40190f0` `--require-strong-contracts`) | **20/20 (100%)** | **100.0% (1,460/1,460)** | **0/20 (0.0%)** | 1 / **228.9** | 27.0k | 198.2s | **20/20** |
| **4-Lang Rust+Go+TS+Py (`vault`+`settlement`, 14,420 checks)** | | | | | | | |
| M0: Without Cairn (4 langs + exact strong contract text) | 7/10 (70%) | 99.01% (14,277/14,420) | **3/40 (7.5%)** (`143` drift) | 4 / 1,397.1 | 103.1k | 715.7s / 224.1s | None |
| M1: **With Cairn** (`--emit-all --require-strong-contracts`) | **10/10 (100%)** | **100.0% (14,420/14,420)** | **0/40 (0.0%)** (`0` drift) | **1 (-75%) / 239.8 (-83%)** | **35.6k (-66%)** | **220.8s** (`3.2×` seq) | **10/10** |
| **Cairn-Bench-20: 20 Multi-Industry Problems (300 cheap cells, 6,307 vectors)** | | | | | | | |
| Single-Lang Arm 0: Without Cairn (plain spec Rust, 60 cells) | 57/60 (95.0%) | 99.97% (18,915/18,921) | 3/60 (5.0%) | 1 / 137.7 | 4.7k | 34.4s | None |
| Single-Lang Arm 1: Without Cairn (Rust + strong contract, 60 cells) | 59/60 (98.3%) | 99.99% (18,919/18,921) | 1/60 (1.7%) | 1 / 135.0 | 6.8k | 36.4s | None |
| Single-Lang Arm 2: **With Cairn** (`--emit-all`, 60 cells) | **60/60 (100%)** | **100.0% (18,921/18,921)** | **0/60 (0.0%)** | 1 / **104.8** | 8.8k | 39.0s | **60/60** |
| 4-Lang M0: Without Cairn (4 langs + strong contract, 40 units) | 39/40 (97.5%) | 99.996% (50,454/50,456) | 1/160 (0.6%) | 4 / 511.0 | 29.3k | 215.0s / 88.1s | None |
| 4-Lang M1: **With Cairn** (`--emit-all`, 40 units / 160 artifacts) | **40/40 (100%)** | **100.0% (50,456/50,456)** | **0/160 (0.0%)** | **1 (-75%) / 100.0 (-80%)** | **8.7k (-70%)** | **43.8s** (`4.9×` seq / `2.0×` par) | **40/40** |
| **Cairn-Property-Bench: 12 Non-Leaking Property Problems (`v0.2.0`, 288 cheap cells, 2,523 independent-oracle vectors, `contract.ca` included in size)** | | | | | | | |
| Single-Lang Rust P0 / P1 / P2 (48 cells/arm, 10,092 checks) | 48/48 all arms | 100.0% all arms | 0/48 all arms | P2 `98.6` LOC (incl. contract) | P2 `6.2k` | P2 `49.4s` (`0.47s` cold gate) | **P2 48/48** |
| 4-Lang P0: Without Cairn (4 langs plain, 48 units / 192 artifacts) | 44/48 (91.7%) | 99.25% (40,064/40,368) | **4/192 (2.1%)** (`303` drift) | 4 / `471.3` (`12.8 KB`) | `16.9k` | `245.0s` / `83.9s` par | None |
| 4-Lang P2: **With Cairn** (`--contract --emit-all`, 48 units, **incl. `contract.ca`**) | **48/48 (100%)** | **100.0% (40,368/40,368)** | **0/192 (0.0%)** (`0` drift) | **1 / `98.6` (`4.78×`) · `4.8 KB` (`2.68×`)** | **`6.2k` (`2.72×`)** | **`49.4s` (`4.96×` seq / `1.70×` par)** | **48/48** |

Honest boundary & red-team caveats (verified by full forensic audit):
- **Non-leaking property contracts (`Cairn-Property-Bench`) vs exhaustive functional contracts**: with short non-leaking property contracts (`<= 6.2%` rule lines, zero `i64_mul_div` in rules, independent `oracle.py`, `repeat` loops + `match` enums + negative floor/ceil), Cairn **still saves `4.78×` LOC and `2.68×` raw UTF-8 bytes even when counting `contract.ca + impl.ca`**, cuts LLM tokens by **`-63.3%`**, beats **4-way parallel hand-written builds by `1.70×`**, runs its cold SMT+proof gate **`1.56×` faster than 4 native compilers (`0.47s` vs `0.74s`)**, and eliminates real Go `big.Int.Div` double-floor (`114` vectors) and TS runtime drift (`189` vectors).
- **Pre-authored exhaustive contracts carry hidden authoring cost**: to pass `--check-contract-strength` (unique functional output), the exhaustive `.contract.ca` files in the V2 / Bench-20 tables above spell out per-branch formulas (`1.65×–2.03×` the byte size of `gold.ca`). Counting `contract.ca + impl.ca` together on exhaustive contracts, Cairn is **not** less code than direct Rust on single-language tasks (`144.7` vs `135.0` LOC on Bench-20; `365.4` vs `292.0` LOC on V2), and true 4-language LOC reduction including `contract.ca` is **`3.65×–3.99×`** (`1.39×–1.53×` in bytes).
- **Single-language & SMT repair attribution**: when unambiguous specs are paired with modern cheap models on single-language Rust alone, hand-written Rust already reaches `48/48` on `Cairn-Property-Bench` (`P2` needed only `1` syntax repair across `48` units, `0` SMT counterexamples). Across the earlier `90` exhaustive-contract Cairn cells, `21/25` repairs were `.ca` syntax/parse/truncation errors, `3/25` were dead-branch/timeout, and `1/25` was a genuine SMT `COUNTEREXAMPLE`.
- **Where Cairn genuinely dominates**: multi-language zero-drift delivery across Rust/Go/TS/Python/C99 with `-63%` to `-70%` lower LLM token bill, faster delivery than 4-way parallel native authoring, and machine-checkable `2^64` proof chains over pure bounded integer/enum/struct kernels (excluding strings, dynamic collections, floats, and async I/O). Prebuilt `v0.2.0` binaries (`linux-x86_64`, `linux-aarch64`, `darwin-arm64`) are published on [GitHub Releases](https://github.com/thinkseek/cairn/releases/tag/v0.2.0).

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
   - **Native**: lowered to LLVM IR, C99 fallback, and zero-FFI Rust/Go/TS (`bigint` for `i64`)/Python. Supports `let` (optional `mut`, optional inferred type), reassignment, `if`/`else` statements and pure short-circuit `if cond { e1 } else { e2 }` expressions, compile-time **exhaustive `match`** on closed enums (single variants, `A | B` OR-patterns, optional `_` wildcard, native LLVM `switch`), `return`, statically bounded `repeat N { ... }`, explicit total integer casts (`i64(expr)` sign-extending widen / `i32(expr)` deterministic two's-complement wrap), deterministic 32-bit/64-bit UB-free arithmetic (`/ 0` and `% 0` return `0`; `MIN / -1 == MIN`; `MIN % -1 == 0`), and built-in 128-bit safe saturating `i64_mul_div_floor(a, b, c)` / `i64_mul_div_ceil(a, b, c)`.
   - **`extern "c"`**: fail-closed by default (`ExternPolicy::RequireReal` — refuses build without `--extern <file.c|file.o>`; explicit `--allow-extern-stubs` recorded in `cairn.proof.json`).
   - **`extern "exec"`**: shell-free POSIX `fork`/`execv`/`waitpid` process boundary (effectful by definition, never stubbed).
3. **`rule`** — Logical contract `when <cond> => <assert>` referencing `out` and parameters (including struct field projection and struct equality).
4. **`trace`** — Effect & ordering constraint (`forbid`, `require`, `a -> b`, conditional `when <cond> => (...)`).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`) checked statically with overflow-safe `u64` algebra across `uses` DAG composition.

---

## Verification Bounds & Architecture

| Verification Layer | Scope | Mechanism |
| :--- | :--- | :--- |
| **SMT Formal Proof** (`src/smt.rs`) | **Full `2^32` `i32` & `2^64` `i64` domains** + exhaustive `bool`/enum | Auto-detects `z3` + `bitwuzla` dual-solver routing (`QF_LIA`/`QF_NIA` on Z3 with `i128` interval pruning + sound Body-NoWrap decomposition + unbounded `i64_mul_div`; parallel `QF_BV` fallback automatically routed to `bitwuzla --lang smt2` when available), backed by a content-addressed per-op SMT proof cache |
| **Native Machine-Code Verification** (`src/verify.rs`) | Exhaustive `bool`/enum + boundary-complete `i32` representatives (anchors + `L-1, L, L+1` for every literal) | Compiles `verify.ll` via `clang-llvm`, `zig-cc-llvm`, or `c99-fallback` and executes the compiled binary |
| **Self-Bootstrap Proof** (`cairnc self-verify`) | `spec/intent/kernel.ca` (`697` compiler kernel invariants) | Verifies Cairn's own core policy/budget/trace kernel on every gate run |
| **Independent Proof Check** (`cairnc proof verify`) | Zero compiler/archiver subprocess spawns | Re-hashes sources, recomputes `cairn.ir.v2`, `verify.ll`, `release.ll`, and emitted targets against `cairn.proof.json`; re-runs SMT rule/protocol verification when a solver is available and verifies `extern_inputs` digests under `--require-real-externs` |

---

**What `VALID` means.** `proof verify` checks artifact consistency and re-checks rule/protocol obligations via SMT when a solver is available. It never spawns a compiler/archiver and does not recompile the archive or rerun native machine-code tests, nor does it authenticate the producer. For bundles from an untrusted location, pass `--proof-sha256 <hex>` with the SHA-256 of the **exact proof file** obtained from a trusted build or release channel, not from the bundle itself. This binds the archive and recorded verification results to that build; it does not replace trust in the build. Without a trusted pin and solver re-verification, coordinated changes to a manifest and its inputs can pass.

Proofs must list `emitted_targets` (an empty list means no optional sources); each selected target requires its digest and file, and any emitted source file present in `--out` without its digest fails closed. Rebuild older proofs without this list. For units declaring externs, both `extern_policy` and `extern_stubbed` are required; `--require-real-externs` proofs for `extern "c"` ops must bind non-empty sorted `extern_inputs` digests whose files resolve and define every declared extern symbol.

## CLI Contract & Environment Controls

```text
cairnc lint [file.ca...] [--contract <spec.ca>] [--check-total-rules|--smt] [--check-contract-strength] [--json]
cairnc check <file.ca...> [--contract <spec.ca>] [--json]
cairnc build <file.ca...> --out <dir> [--contract <spec.ca>] [--extern <file.c|file.o>] [--allow-extern-stubs]
             [--lock <cairn.lock.json>] [--emit-rust] [--emit-go] [--go-package <pkg>]
             [--emit-ts] [--emit-py] [--emit-all] [--fast|--no-native-lib]
             [--require-total-rules] [--require-strong-contracts] [--verify-emitted] [--json]
cairnc verify <file.ca...> [--out <dir>] [--contract <spec.ca>] [--only-op <op|unit.op>]
              [--require-total-rules] [--require-strong-contracts] [--extern <file.c|file.o>]
              [--allow-extern-stubs] [--lock <cairn.lock.json>] [--json]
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

Key environment flags (`1` / `true` / `yes`): `CAIRN_REQUIRE_SMT=1`, `CAIRN_DISABLE_SMT=1`, `CAIRN_SMT_BIN=<path>`, `CAIRN_BV_SMT_BIN=<path>`, `CAIRN_DISABLE_BITWUZLA=1`, `CAIRN_SMT_CACHE=0`, `CAIRN_EVAL_CACHE=0`, `CAIRN_REQUIRE_LLVM=1`, `CAIRN_FORCE_C99_FALLBACK=1`, `CAIRN_PR_BASE=<git-ref>` (for local PR bloat checks via `scripts/check-cairn.py`).

See [`docs/CAIRN-MANUAL.tree.md`](docs/CAIRN-MANUAL.tree.md) for the concise SSOT compiler specification.

---

## License

Licensed under the **[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE)** (`LicenseRef-MITNC-1.0`) — MIT-style permissive terms for everyone except Anthropic, PBC and its affiliates/systems. See [`LICENSE`](LICENSE) for full terms.
