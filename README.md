# Cairn (`.ca`)

[![Release: v0.4.0](https://img.shields.io/badge/Release-v0.4.0-blue.svg)](https://github.com/thinkseek/cairn/releases/tag/v0.4.0)
[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-indigo.svg)](LICENSE)

**Write critical state machines, ledgers, and safety interlocks once in 5 primitives — formally prove them over the full `2^32` / `2^64` integer domain in under a second, and emit zero-FFI production code for C99/LLVM, Rust, Go, TypeScript, and Python.**

> Zero external Rust crate dependencies (`#![forbid(unsafe_code)]`). Compile == Verify: if a single contract, effect trace, or resource budget fails, `cairnc` refuses to emit artifacts and prints an exact counterexample.

---

## Why Cairn

Most high-severity bugs live in a small, pure decision kernel shared across multiple languages: margin calculations in Rust/Go/TS/Python, battery safety interlocks in C99 firmware + Python simulation, or approval state machines across backend + iOS + Android. Hand-maintaining that core across languages creates silent semantic drift (e.g., Go `big.Int.Div` vs truncating division, Python `//` floor division, JS/TS `Number` 53-bit overflow) and untested integer boundary bugs.

Cairn isolates that kernel into one minimal specification, optionally binds it against an immutable external contract (`--contract <spec.ca>`, including `protocol` invariants), proves it across all `2^32` / `2^64` inputs, and seals every generated artifact under a tamper-evident SHA-256 chain proof (`cairn.proof.json`).

```mermaid
flowchart LR
    CA["Intent Source (.ca)<br/>+ optional --contract spec.ca"] --> CHK["Static Checker<br/>DAG · Types · Effects · Budget"]
    CHK --> IR["Canonical IR<br/>cairn.ir.v2 (SHA-256)"]
    IR --> SMT["Z3 + Bitwuzla SMT<br/>Full 2^32 / 2^64 Proof<br/>(QF_LIA / QF_NIA / QF_BV)"]
    IR --> EXEC["In-Process Eval (--fast)<br/>or LLVM / C99 Native Verify"]
    SMT --> GATE{"Compile == Verify<br/>100% Pass?"}
    EXEC --> GATE
    GATE -- "Fail" --> CE["Exact Counterexample<br/>Zero Artifacts Emitted"]
    GATE -- "Pass" --> OUT["Zero-Drift Outputs<br/>libcairn.a · .rs · .go · .ts · .py<br/>+ cairn.proof.json"]
```

---

## 30-Second Quick Start

### Install Prebuilt `v0.4.0` Binary (or Build from Source)

Prebuilt `v0.4.0` binaries (`cairnc-linux-x86_64`, `cairnc-linux-aarch64`, `cairnc-darwin-arm64`, and `cairnc-windows-x86_64.exe` — `x86_64-pc-windows-gnu`, verified on Windows 11) plus static `bitwuzla-0.11.1-linux-x86_64` and `SHA256SUMS.txt` are published on [GitHub Releases](https://github.com/thinkseek/cairn/releases/tag/v0.4.0):

```sh
# Option A: Download prebuilt v0.4.0 binary (Linux x86_64 example; verify against SHA256SUMS.txt)
gh release download v0.4.0 --repo thinkseek/cairn -p cairnc-linux-x86_64 -p SHA256SUMS.txt
sha256sum -c --ignore-missing SHA256SUMS.txt
install -m 0755 cairnc-linux-x86_64 ~/.local/bin/cairnc
# Windows x86_64: gh release download v0.4.0 --repo thinkseek/cairn -p cairnc-windows-x86_64.exe

# Option B: Build from source (zero external crates, works offline)
cargo build --release --offline --bin cairnc
```

### What's New in `v0.4.0`

- **Exhaustive `match` expressions & saturating arithmetic**: pure `match` expressions with `|` alternatives, `_` wildcard, unreachable/duplicate arm diagnostics, and closed-enum exhaustiveness; `i64_/i32_ add_sat`/`sub_sat`/`neg_sat` and decimal `_` separators across all backends and SMT.
- **Hex literals, unsigned comparisons & saturating ops**: `0x`/`0X` literals with `i64` suffix; `i64_/i32_ ult|ule|ugt|uge` in op bodies, rules, traces, and protocol invariants; `i64_uadd_sat`/`i64_usub_sat` in op bodies with zero backend drift.
- **Typed module-level `const` declarations**: `const NAME: T = <const_expr>;` for `bool`/`i32`/`i64`/enum and product structs (struct literals, `..spread`, field projection), `if`/`match`, scalar built-in folding, and `repeat <CONST>` / `protocol bound: <CONST>` constant bounds, with cross-unit `uses` resolution (`unit.CONST`), pure frontend/checker folding across op bodies, rules, traces, and protocol invariants (`ConstDecl.expr` canonicalized), contract `const` injection/compatibility checks, and crisp line:col cycle/ambiguity/type diagnostics.
- **Declarative manifest workflow**: `cairnc build --manifest <cairn.manifest.json> [--entry <name>...] [--fast] [--verify-emitted]` builds entries in parallel and atomically syncs in-tree targets + `cairn.proof.json` (supporting optional manifest `sources`/`contracts`/`go_package` fields); `cairnc lint --manifest <cairn.manifest.json>` runs full lint (including `--check-total-rules`/`--check-contract-strength`) in parallel with deterministic name-sorted diagnostics; `proof verify/summary --manifest` exposes `protocols_total`/`protocols_inductive` in JSON and human output; in-tree target verification (`--rust`/`--go`/`--ts`/`--py`/`--header`/`--release-ll`) with `--strict-targets`.
- **Stronger automatic induction & SMT races**: sound automatic `k`-induction extended to `k <= min(bound, 6)` with sound protocol `inductive=true` promotion when every invariant proves `unsat`; non-probe `QF_NIA` ops (including `verify --only-op`) race Z3 `QF_NIA` against Bitwuzla `QF_BV` directly; protocol cache `kind-v3`; `QF_LIA` constant-multiply soundness fix (P0) and differential `QF_LIA`/`QF_BV` arithmetic agreement suite.
- **Zero-clang differential oracle & clean multi-language emission**: `--fast --verify-emitted` re-verifies every emitted backend through the in-process differential oracle with zero `clang`; Go emission is `gofmt`-exact and Rust emission is free of Rust 1.98 `clippy::needless_late_init` warnings with zero bootstrap drift.
- **Version flag**: `cairnc --version` / `-V` prints `cairnc 0.4.0`.

### Compile, Prove, and Emit All 5 Targets

```sh
# 1. Full build: Z3/Bitwuzla 2^32/2^64 proof + native libcairn.a + Rust/Go/TS/Python
cairnc build examples/fintech-ledger/ledger.ca \
  --out /tmp/cairn-fintech --emit-all --go-package fintechledger --json

# 2. Fast zero-clang verified build with external contract + totality enforcement
cairnc build impl.ca --contract spec.contract.ca \
  --out /tmp/cairn-out --emit-all --fast --require-total-rules --json

# 3. Audit a standalone bodyless contract for coverage & under-constraint holes before coding
cairnc lint --contract spec.contract.ca --check-total-rules --check-contract-strength --json

# 4. Independently verify the cryptographic proof chain (zero compiler spawns)
cairnc proof verify /tmp/cairn-fintech/cairn.proof.json \
  --out /tmp/cairn-fintech --source-root examples/fintech-ledger --json

# 5. Run the full offline repository gate (hygiene + registry + all tests + clippy + self-verify)
python3 -I scripts/check-cairn.py
```

Generated outputs in `--out`:
- `libcairn.a` + `cairn.h` + `release.ll` — byte-reproducible native static library (C99 ABI, zero heap; `libcairn.a` omitted under `--fast`)
- `cairn_verified.rs` — zero-unsafe Rust (`#![forbid(unsafe_code)]`, `rustc -D warnings` & `clippy::pedantic` clean)
- `cairn_verified.go` — pure Go (`CGO_ENABLED=0`, `gofmt`-canonical, `go vet` clean)
- `cairn_verified.ts` — zero-dependency strict erasable TypeScript (`bigint` for `i64`, runs natively in Node 22+)
- `cairn_verified.py` — zero-dependency Python 3.9+ (`@dataclass`, `IntEnum`)
- `cairn.proof.json` — cryptographic SHA-256 chain binding sources, external contracts, canonical IR, LLVM IR, archive, and every emitted target

---

## Flagship Cross-Domain Examples

Every example below is compiled, SMT-proved, and executed across **all 5 backends** in CI (`cargo test --offline --test domain_examples`, `cairnx_kernel`, and `ffi_golden`) with bit-exact parity assertions.

| Example | Domain & Size | Verified Invariants | Verified Runtimes |
| :--- | :--- | :--- | :--- |
| **[`examples/cairnx-exchange/`](examples/cairnx-exchange/)** | **CairnX Derivatives Clearinghouse (`8,300+` LOC Full E2E System)** | 5-unit `uses` DAG (`types → fees → risk → matching + liquidation`) over `i32` + `i64`: 64-bit penny conservation, 5-bracket margin/leverage, 3-level circuit breaker, PostOnly/FOK/IOC/STP matching, 4-stage cascading liquidation & insurance solvency (`88,109` cases + `2^64` SMT proof) | **Live 4-language runtime**: Go clearing engine + WAL/SSE (`CGO_ENABLED=0`), Browser Trading Terminal (live TS `BigInt` kernel), Python 250-order stress/WAL auditor, Rust `#![forbid(unsafe_code)]` WAL verifier |
| [`examples/fintech-ledger/`](examples/fintech-ledger/) | **FinTech Ledger & Margin Risk** | Exact penny conservation (`fee + net == gross`) up to `i32::MAX` ($21.47M) with zero overflow; ceiling margin rounding; circuit-breaker preemption; absorbing terminal order states | C99/LLVM, Rust, Go, TypeScript, Python |
| [`examples/safety-bms/`](examples/safety-bms/) | **Embedded EV BMS & Robotics E-Stop** | Hardware E-Stop always opens HV contactors (`0 mA`); fault latch cannot self-clear without authorized stop reset; voltage/thermal/current bounds; `< 0°C` lithium-plating charge lockout; `mem <= 64B, steps <= 64` | C99/LLVM firmware lib, Rust, Go, TypeScript dashboard, Python simulator |
| [`examples/pa/`](examples/pa/) | **Agent Approval & Policy Guard** | Two-step explicit approval state machine, tool dispatch authorization, and fail-closed `extern "c"` black-box FFI across all 3 SysV struct ABI tiers (`<=8B`, `9–16B`, `>16B sret`) | C, Rust, Python/ctypes, Swift 6 (iOS), Kotlin/JNI (Android) |
| [`examples/spawn-lease-protocol/`](examples/spawn-lease-protocol/) | **Distributed Leader Lease Protocol** | Stateful `protocol` BMC + automatic `k`-induction (`k <= min(bound, 6)`) over epoch fencing, grant/renew/expire transitions, and mutual-exclusion invariants | C99/LLVM, Rust, Go, TypeScript, Python |

### Run the Full CairnX Exchange Live (`1 Command`)

```sh
# Launch live Go clearing engine + interactive Browser Trading Terminal (http://127.0.0.1:18080)
./examples/cairnx-exchange/start.sh

# Or run the full 6-layer automated E2E suite (SMT proof + 250-order stress + SIGKILL WAL recovery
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
  budget auto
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
  let q = req.gross_cents / 10000;
  let r = req.gross_cents % 10000;
  let fee = q * req.fee_bps + (r * req.fee_bps) / 10000;
  return SettlementOut { code: LedgerCode.Ok, fee_cents: fee, net_cents: req.gross_cents - fee };
}
```

If someone naively writes `(req.gross_cents * req.fee_bps) / 10000`, `cairnc` rejects the build immediately with an SMT counterexample (`gross_cents = 214749`, `fee_bps = 10000`). For 64-bit nonlinear scaling, `i64_mul_div_floor(a, b, c)` and `i64_mul_div_ceil(a, b, c)` provide deterministic 128-bit saturating arithmetic across all 7 backends and exact unbounded SMT proofs.

---

## Benchmarks & Honest Boundaries (`v0.3.0`)

### 1. Compiler Hot-Path Latency (Release, Median of 5, Z3 + Bitwuzla)

| Target | Cold `--fast` | Warm `--fast` | Warm `--only-op` |
| :--- | ---: | ---: | ---: |
| 1-line `i64_mul_div` 64-bit vault kernel (`preview_deposit` / `withdraw` / `signed`) | **45.5 ms** | **6.9 ms** | **4.1 ms** |
| `spec/intent/kernel.ca` (`697` self-bootstrap invariants) | **77.8 ms** | **9.6 ms** | **7.4 ms** |
| `examples/cairnx-exchange/kernel/*.ca` (5-unit DAG, `86,317` cases) | **2,496.9 ms** | **45.6 ms** (`119×` vs cold `clang`) | **9.0 ms** |

Key engine optimizations in `v0.2.0–v0.3.0`: `budget auto` tight DAG bound inference, zero-`clang` `--fast` builds with intra-op parallel `eval.rs` (`rbac` `541,436` cases `1,782 → 110.5 ms`, `16.1×`), content-addressed per-op eval/SMT caches, path-sensitive `i128` interval pruning + sound Body-NoWrap decomposition, automatic **Z3 (`QF_LIA`/`QF_NIA`) + Bitwuzla (`QF_BV`)** parallel cancellation race, body-free parallel cached rule totality (`settlement` lint `2,648 → 58 ms`, `45.5×`), SMT dual-output `--check-contract-strength` (`0.09s–0.13s`), uninitialized typed `let` zero-init, `i64_/i32_` `min/max/clamp` op-body desugaring, external `--contract` `protocol` BMC+induction, and `--version` / `-V`.

### 2. Primary Controlled A/B: Non-Leaking Property Contracts on 4 Cheap Models (`Cairn-Property-Bench`)

To avoid both "Cairn vs. Cairn" self-comparison and "contract leaks the implementation formula" bias, we evaluated **4 cheap/lite/turbo/flash models** (`doubao-seed-2.1-lite`, `doubao-seed-2.2-turbo`, `coze-2.2-turbo`, `deepseek-v4.1-flash-1214`) across **12 hard multi-industry problems** (including `repeat` loops, closed-enum `match` state machines, negative `floor`/`ceil`, and `> 2^53` / `i64::MAX` boundaries), scored against **2,523 vectors from independent Python reference oracles** with **caches disabled** (`CAIRN_SMT_CACHE=0`, `CAIRN_EVAL_CACHE=0`, `temperature=0`). Every `contract.ca` contains **only short algebraic/safety/conservation properties** (`<= 6.2%` rule lines vs gold LOC, **0** `i64_mul_div_*` calls in rules), and **all Cairn size figures include `contract.ca + impl.ca`**:

| Track & Arm (`4` Cheap Models × `12` Problems = `48` Units / Arm) | Zero-Defect / Zero-Drift | Oracle Vector Pass | Silent False-Green | Total Authored Size (incl. `contract.ca`) | Avg Tokens / Unit | Avg Wall (Seq / 4-Way Par) | Cold Gate / Proof |
| :--- | :---: | ---: | :---: | :---: | ---: | ---: | :---: |
| **Single-Lang Rust (`48` cells, `10,092` checks)** | | | | | | | |
| P0 / P1: Without Cairn (Rust plain / Rust + property text) | 48/48 | 100.0% | 0/48 | ~1 file | — | — | None |
| P2: **With Cairn** (`--contract --emit-all`, Rust output) | **48/48** | **100.0%** | **0/48** | `98.6` LOC / `4.8 KB` | `6.2k` | `49.4s` | `0.47s` · **48/48** |
| **4-Lang Rust + Go + TS + Python (`48` units / `192` artifacts, `40,368` checks)** | | | | | | | |
| P0: Without Cairn (4 hand-written langs, unambiguous spec) | 44/48 (91.7%) | 99.25% (40,064/40,368) | **4/192 (2.1%)** (`303` drift) | `4` files · `471.3` LOC (`12.8 KB`) | `16.9k` | `245.0s` / `83.9s` | `0.74s` / None |
| P2: **With Cairn** (`--contract --emit-all`, **incl. `contract.ca`**) | **48/48 (100%)** | **100.0% (40,368/40,368)** | **0/192 (0.0%)** (`0` drift) | **`1` file · `98.6` LOC (`4.78×`) · `4.8 KB` (`2.68×`)** | **`6.2k` (`2.72×`)** | **`49.4s` (`4.96×` seq / `1.70×` par)** | **`0.47s` (`1.56×`) · 48/48** |

Real drift bugs caught in P0 (hand-written 4 languages): Go `big.Int.Div` double-floor on negative values (`114` vectors across `p02`/`p03`), Go truncated-zero negative floor miss (`1` vector), and TypeScript runtime `ReferenceError` calling undefined `min(...)` (`189/190` vectors on `p10`).

### 3. Controlled Protocol-Evolution A/B: Stateful V1→V2 `protocol` Contracts (`Cairn-Protocol-Evol-Bench`, `v0.3.0`)

8 stateful multi-step `protocol` domains (`vault`, `clearing`, `BMS interlock`, `Raft lease`, `escrow DAO`, `K8s quota`, `JWT key lifecycle`, `rate limit`), each evolving V1→V2 across 4 production languages (Rust, Go, TypeScript, Python), scored against **`503` traces / `3,605` transitions / `4,108` state assertions** from independent Python oracles. Same **4 cheap models** (`doubao-seed-2.1-lite`, `doubao-seed-2.2-turbo`, `coze-2.2-turbo`, `deepseek-v4.1-flash-1214`), `temperature=0`, max 3 repair turns, zero oracle-trace feedback, and **100% cold** (`CAIRN_SMT_CACHE=0`, `CAIRN_EVAL_CACHE=0` on every `cairnc` call). Non-leaking `contract_v2.ca` contains only short property `rule`s + one `protocol` block (`bound: 5`, combined invariant), **`0.547–0.643` bytes ratio** vs `gold_v2.ca` and **`0` `i64_mul_div_*`** calls; all Cairn sizes include **`contract_v2.ca + impl_v2.ca`** combined:

| Arm (`4` Cheap Models × `8` Domains = `32` Units / Arm) | Units Pass (Raw / Non-Filtered) | Silent False-Green | Total Authored Size (incl. `contract_v2.ca`) | V1→V2 Churn Lines | Total Tokens | Wall (Seq / 4-Way Par) | Cold Gate |
| :--- | :---: | :---: | :---: | ---: | ---: | ---: | :---: |
| E0: Without Cairn (4 hand-written languages, compile-only gate) | 31/32 / **125/125 lang cells** | **0/32** | `15,861` LOC · `490.5 KB` | `15,328` | `919.4k` | `6,979.8s` / `2,379.9s` | `0.18s` |
| E1: Without Cairn (Rust only + property text) | 31/32 / **31/31** | **0/32** | `5,115` LOC (`4,011`+`1,104`) · `193.4 KB` | `3,888` | `254.5k` | `2,149.8s` | `0.18s` |
| E2: **With Cairn** (`--contract`, cold build + `proof verify`) | **31/32** / **31/31** | **0/32** | **`4,281` LOC (`3,177`+`1,104`) · `166.2 KB`** | **`2,828`** | **`356.7k`** | **`2,597.4s`** | **`3.28s`** · **`31/32` proof** |

**Undeniable wins (E2 counting `contract_v2.ca + impl_v2.ca` combined vs E0 hand-written 4 languages):**
- **`4,281` vs `15,861` LOC (`3.70×` fewer)**, **`166.2 KB` vs `490.5 KB` (`2.95×` smaller)**, **`2,828` vs `15,328` V1→V2 churn lines (`5.42×` less churn)**, **`356.7k` vs `919.4k` tokens (`2.58×` cheaper)**, and **`2,597.4s` vs `6,979.8s` sequential wall (`2.69×` faster)**.
- **`0%` real `.ca` syntax/type errors post-PR #61**: `27/32` units passed cold on the first try; all 9 failed E2 gate attempts were empty/truncated responses (`expected keyword unit, found Eof` or a stray markdown fence), with 4 of the 5 affected units repaired in 8 turns and the 5th the content-filtered unit.
- **`31/32` `proof verify`** — **100% of non-filtered units** — with `cairnc proof verify` passing on every unit that built.
- **`8/8` planted multi-step bugs** pass all op-level contract rules yet are caught at **step 2** with `PROTOCOL COUNTEREXAMPLE` (exit `4`), proving the protocol gate is live; all 8 valid `contract_v2` protocols are 1-step inductive (`inductive=true`).

**Honest boundaries:** with explicit V1→V2 delta specs and clean V1 baselines, all **`187` non-filtered units across E0/E1/E2 achieved `0` False Green and `0` cross-language drift**; the only 5 failed units were `deepseek-v4.1-flash-1214` API `content_filter` on `e06` (empty responses, not code defects). If E0 runs all 4 languages in parallel (`2,379.9s`), parallel wall is **~9% faster** than E2 (`2,597.4s`), at the cost of **4× concurrent slots** and **`2.58×` tokens**; the cold `cairnc` gate costs **`3.28s`** per unit (SMT + BMC + induction + proof verify) vs `0.18s` compile-only. No model-generated E2 implementation triggered a semantic counterexample; detector liveness is evidenced by the 8 planted controls above.

### 4. Additional Benchmarks: Broad 20-Problem Coverage & Coupled 64-Bit Exhaustive-Contract Domains

All authored LOC columns below include `contract.ca + impl.ca` for Cairn arms (transparent full-cost accounting):

| Suite & Model Cohort | Arm | Zero-Defect / Zero-Drift | Silent False-Green | True Authored LOC (incl. contract) | Avg Tokens | Avg Wall (Seq / Par) | Proof |
| :--- | :--- | :---: | :---: | :---: | ---: | ---: | :---: |
| **Cairn-Bench-20** (20 multi-industry problems, `6,307` vectors) | | | | | | | |
| Single-Lang Rust (`3` cheap models, `60` cells) | Arm 0 Plain / Arm 1 +Contract | 57/60 / 59/60 | 3/60 / 1/60 | `137.7` / `135.0` | `4.7k` / `6.8k` | `34.4s` / `36.4s` | None |
| | Arm 2 **With Cairn** (`--emit-all`) | **60/60 (100%)** | **0/60** | `144.7` (`39.9`+`104.8`) | `8.8k` | `39.0s` (`0.27s` gate) | **60/60** |
| 4-Lang Rust+Go+TS+Py (`2` cheap models, `40` units) | M0 Hand-written +Contract | 39/40 (97.5%) | 1/160 (`2` drift) | `511.0` (`4` files) | `29.3k` | `215.0s` / `88.1s` | None |
| | M1 **With Cairn** (`--emit-all`) | **40/40 (100%)** | **0/160 (`0` drift)** | **`139.9` (`3.65×`)** | **`8.7k` (`3.37×`)** | **`43.8s` (`4.9×` / `2.0×`)** | **40/40** |
| **V2 Coupled 4-Domain** (`vault`, `settlement`, `consensus`, `rbac`, `292` hidden tests) | | | | | | | |
| Single-Lang Rust (`5` cheap models, `20` cells) | Arm 0 Plain / Arm 1v2 +Strong Contract | 7/20 (35%) / 20/20 | **13/20 (65%)** / 0/20 | `296.5` / `292.0` | `26.1k` / `18.8k` | `345.8s` / `126.6s` | None |
| | Arm 2v2 **With Cairn** (`--require-strong-contracts`) | **20/20 (100%)** | **0/20** | `365.4` (`136.5`+`228.9`) | `27.0k` | `198.2s` | **20/20** |
| 4-Lang `vault`+`settlement` (`5` cheap models, `10` units) | M0 Hand-written +Strong Contract | 7/10 (70%) | **3/40 (`143` drift)** | `1,397.1` (`4` files) | `103.1k` | `715.7s` / `224.1s` | None |
| | M1 **With Cairn** (`--emit-all`) | **10/10 (100%)** | **0/40 (`0` drift)** | **`350.3` (`3.99×`; `1.4–1.5×` B)** | **`35.6k` (`2.90×`)** | **`220.8s` (`3.2×` / `1.0×`)** | **10/10** |
| Single-Lang (`4` frontier models, `16` cells) | Arm D **With Cairn** (`--contract`) | **16/16 (100%)** | **0/16** | `194.4` impl (+contract) | `21.0k` | `61.8s` (`0.32s` `cairnc`) | **16/16** |

### Honest Takeaways & Red-Team Findings
- **Where Cairn genuinely dominates**: multi-language zero-drift kernels (Rust + Go + TS + Python + C99) — across all **44 benchmark problems** (`129` non-filtered 4-language delivery units, `516` emitted artifacts), Cairn achieved **100% zero-drift (`129/129`, `0` drift)**, cut LLM token spend by **`-61%` to `-70%`**, delivered **faster than sequential hand-written code** (`1.0×–2.69×`) and matched 4-way parallel hand-written code on property/bench suites (`1.0×–2.0×`; `0.92×` on protocol evolution where 4 parallel agents write 4 languages), and saved **`3.65×–4.78×` total LOC (`1.4×–2.95×` bytes) even when counting `contract.ca`**, with a `2^64` proof chain attached (`cairnc proof verify` passing on 100% of non-filtered protocol-evolution units).
- **Protocol-evolution honesty**: on `Cairn-Protocol-Evol-Bench` all 187 non-filtered units had `0` False Green and `0` drift (the 5 failures were one model's API `content_filter` on `e06`), and `8/8` planted multi-step bugs were caught at step 2 with `PROTOCOL COUNTEREXAMPLE`; E2's cold gate (`3.28s`) costs more than compile-only (`0.18s`) and E0's 4-way parallel wall is ~9% faster than E2 single-call wall.
- **Single-language & contract-cost honesty**: when you only target **one** language (e.g., Rust) and already have an unambiguous spec, cheap models often write correct single-language Rust faster than Cairn (`48/48` on `Cairn-Property-Bench`, `20/20` on V2 Arm 1v2), and exhaustive `--require-strong-contracts` files are `1.65×–2.03×` the byte size of `gold.ca` (prefer short non-leaking property contracts unless you specifically require functional uniqueness).
- **SMT repair attribution**: on exhaustive-contract suites where formulas were given upfront, `21/25` repairs were `.ca` syntax/truncation friction and only `1/25` was a semantic `COUNTEREXAMPLE`; on `Cairn-Property-Bench`, built-in `i64_mul_div_*` + Rust-like `if`/`let` syntax yielded `47/48` first-try passes (`1` syntax repair).
- **Strict scope**: all benchmarks operate inside Cairn's pure bounded integer/enum/struct kernel subset (excluding strings, dynamic collections, floats, and async I/O).

---

## Where Cairn Shines vs. Non-Goals

| Sweet Spot (Use Cairn) | Non-Goals (Keep in Host Language) |
| :--- | :--- |
| Multi-language pure decision kernels (FinTech billing, margin, IAM/RBAC, quotas) | String parsing, regex, JSON/HTTP wire codecs |
| Safety-critical & embedded state machines (BMS, robotics E-Stop, PLC interlocks) | Dynamic collections (`Vec`/`Map`), graph algorithms |
| Game economy / deterministic lockstep combat & pity rules | Async network I/O, database orchestration, UI rendering |
| Zero-drift policy enforcement across Rust + Go + TS + Python + Swift + Kotlin | General-purpose application scripting |

---

## The Five Orthogonal Primitives (+ Protocols & External Contracts)

1. **`type`** — Closed sum types (`A | B | C`) and flat product structs (`{ f1: T1, f2: T2 }`) over `bool`, `i32`, `i64` (explicit `i64` literals like `1700000000000i64`, zero implicit mixing with `i32`), and closed enums. Invalid states and boolean Cartesian products are unrepresentable.
2. **`op`** — Bounded local computation unit:
   - **Native**: lowered to LLVM IR, C99 fallback, and zero-FFI Rust/Go/TS (`bigint` for `i64`)/Python. Supports `let` (optional `mut`, optional inferred type, and uninitialized typed `let [mut] x: T;` with deterministic zero init), reassignment, `if`/`else` statements and pure short-circuit `if cond { e1 } else { e2 }` expressions, compile-time **exhaustive `match`** on closed enums (single variants, `A | B` OR-patterns, optional `_` wildcard, native LLVM `switch`), `return`, statically bounded `repeat N { ... }`, explicit total integer casts (`i64(expr)` sign-extending widen / `i32(expr)` deterministic two's-complement wrap), deterministic 32-bit/64-bit UB-free arithmetic (`/ 0` and `% 0` return `0`; `MIN / -1 == MIN`; `MIN % -1 == 0`), built-in `i64_/i32_` `min`/`max`/`clamp` (op-body desugaring with exact-once argument evaluation), and built-in 128-bit safe saturating `i64_mul_div_floor(a, b, c)` / `i64_mul_div_ceil(a, b, c)`.
   - **`extern "c"`**: fail-closed by default (`ExternPolicy::RequireReal` — refuses build without `--extern <file.c|file.o>`; explicit `--allow-extern-stubs` recorded in `cairn.proof.json`).
   - **`extern "exec"`**: shell-free POSIX `fork`/`execv`/`waitpid` process boundary (effectful by definition, never stubbed).
3. **`rule`** — Logical contract `when <cond> => <assert>` referencing `out` and parameters (including struct field projection and struct equality). External immutable contracts (`--contract <spec.ca>`) declare bodyless `op ...;` stubs whose types, signatures, budget ceilings, rules, traces, and protocols are enforced and SHA-256 bound into `cairn.proof.json`.
4. **`trace`** — Effect & ordering constraint (`forbid`, `require`, `a -> b`, conditional `when <cond> => (...)`).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`, or `budget auto` tight topological DAG inference) checked statically with overflow-safe `u64` algebra across `uses` DAG composition.
6. **`protocol`** (composed over `type` + `op`) — Stateful multi-step transition verification via SMT bounded model checking (`t = 0..=K`) + automatic `k`-induction (`k <= min(bound, 6)`, `t = 0..∞`); external `--contract` files may declare `protocol` blocks whose invariants are injected and verified against the implementation.

---

## Verification Bounds & Architecture

| Verification Layer | Scope | Mechanism |
| :--- | :--- | :--- |
| **SMT Formal Proof** (`src/smt.rs`) | **Full `2^32` `i32` & `2^64` `i64` domains** + exhaustive `bool`/enum | Auto-detects `z3` + `bitwuzla` dual-solver routing (`QF_LIA`/`QF_NIA` on Z3 with `i128` interval pruning + sound Body-NoWrap decomposition + unbounded `i64_mul_div`; parallel Z3 `QF_NIA` vs Bitwuzla `QF_BV` cancellation race), backed by a content-addressed per-op SMT cache; supports body-free `--check-total-rules` and dual-output `--check-contract-strength` |
| **In-Process / Native Execution Verification** (`src/eval.rs`, `src/verify.rs`) | Exhaustive `bool`/enum + boundary-complete `i32`/`i64` representatives (anchors + `L-1, L, L+1` for every literal) | `--fast` runs parallel content-addressed in-process AST evaluation (`backend: "inproc-eval-smt"`); full native builds compile `verify.ll` via `clang-llvm`, `zig-cc-llvm`, or `c99-fallback` and execute the compiled binary |
| **Self-Bootstrap Proof** (`cairnc self-verify`) | `spec/intent/kernel.ca` (`697` compiler kernel invariants) | Verifies Cairn's own core policy/budget/trace kernel on every gate run |
| **Independent Proof Check** (`cairnc proof verify`) | Zero compiler/archiver subprocess spawns | Re-hashes sources and bound external `--contract` files, replays `apply_contracts`, recomputes `cairn.ir.v2`, `verify.ll`, `release.ll`, and emitted targets against `cairn.proof.json`; re-runs SMT rule/protocol verification when a solver is available and verifies `extern_inputs` digests under `--require-real-externs` |

---

**What `VALID` means.** `proof verify` checks artifact consistency (including external `contracts` digests) and re-checks rule/protocol obligations via SMT when a solver is available. It never spawns a compiler/archiver and does not recompile the archive or rerun native machine-code tests, nor does it authenticate the producer. For bundles from an untrusted location, pass `--proof-sha256 <hex>` with the SHA-256 of the **exact proof file** obtained from a trusted build or release channel, not from the bundle itself. This binds the archive and recorded verification results to that build; it does not replace trust in the build. Without a trusted pin and solver re-verification, coordinated changes to a manifest and its inputs can pass.

Proofs must list `emitted_targets` (an empty list means no optional sources); each selected target requires its digest and file, and any emitted source file present in `--out` without its digest fails closed. Rebuild older proofs without this list. For units declaring externs, both `extern_policy` and `extern_stubbed` are required; `--require-real-externs` proofs for `extern "c"` ops must bind non-empty sorted `extern_inputs` digests whose files resolve and define every declared extern symbol.

## CLI Contract & Environment Controls

```text
cairnc lint [<file.ca...> | --contract <spec.ca>] [--contract <spec.ca>] [--manifest <cairn.manifest.json>]
            [--check-total-rules|--require-total-rules|--smt] [--check-contract-strength] [--json]
cairnc check <file.ca...> [--contract <spec.ca>] [--json]
cairnc build <file.ca...> --out <dir> [--contract <spec.ca>] [--extern <file.c|file.o>] [--allow-extern-stubs]
             [--lock <cairn.lock.json>] [--emit-rust] [--emit-go] [--go-package <pkg>]
             [--emit-ts] [--emit-py] [--emit-all] [--fast|--no-native-lib] [--verify-emitted]
             [--require-total-rules] [--require-strong-contracts] [--json]
cairnc build --manifest <cairn.manifest.json> [--entry <name>...] [--fast|--no-native-lib] [--verify-emitted]
             [--allow-extern-stubs] [--require-total-rules] [--require-strong-contracts] [--json]
cairnc verify <file.ca...> [--out <dir>] [--contract <spec.ca>] [--only-op <op|unit.op>]
              [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>]
              [--require-total-rules] [--require-strong-contracts] [--json]
cairnc proof verify (<cairn.proof.json> (--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>]
                     [--header <file>] [--release-ll <file>]) [--source-root <dir>] [--proof-sha256 <hex>]
                     | --manifest <cairn.manifest.json>) [--require-real-externs] [--strict-targets] [--json]
cairnc proof summary (<cairn.proof.json> [--out <dir> | [--rust <file>] [--go <file>] [--ts <file>] [--py <file>]
                      [--header <file>] [--release-ll <file>]] [--source-root <dir>]
                      | --manifest <cairn.manifest.json>) [--require-real-externs] [--strict-targets] [--json]
cairnc proof diff <old.proof.json> <new.proof.json> [--json]
cairnc self-verify [--json]
cairnc --help | -h
cairnc --version | -V
```

`cairnc --version` (or `-V`) prints `cairnc <version>` and exits `0`.

| Exit Code | Status | Meaning |
| ---: | :--- | :--- |
| `0` | `Ok` | Command succeeded (including clean `lint`, `--lock` cache hit, valid proof, and identical `proof diff`) |
| `2` | `Usage` | Unknown subcommand/flag or invalid CLI argument |
| `3` | `Check` | File read, parse, type, DAG, effect, budget, or `lint` violation (including uncovered/under-constrained rules) |
| `4` | `Verify` | SMT or execution counterexample, fail-closed missing extern, `--require-*` failure, or toolchain failure |
| `5` | `Drift` | Lockfile mismatch/tamper, invalid/mismatched `cairn.proof.json` or contract digest, or `proof diff` drift |

Key environment flags (`1` / `true` / `yes`): `CAIRN_REQUIRE_SMT=1`, `CAIRN_DISABLE_SMT=1`, `CAIRN_SMT_BIN=<path>`, `CAIRN_BV_SMT_BIN=<path>`, `CAIRN_DISABLE_BITWUZLA=1`, `CAIRN_SMT_CACHE=0`, `CAIRN_EVAL_CACHE=0`, `CAIRN_REQUIRE_LLVM=1`, `CAIRN_FORCE_C99_FALLBACK=1`, `CAIRN_PR_BASE=<git-ref>` (for local PR bloat checks via `scripts/check-cairn.py`).

See [`docs/CAIRN-MANUAL.tree.md`](docs/CAIRN-MANUAL.tree.md) for the concise SSOT compiler specification.

---

## License

Licensed under the **[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE)** (`LicenseRef-MITNC-1.0`) — MIT-style permissive terms for everyone except Anthropic, PBC and its affiliates/systems. See [`LICENSE`](LICENSE) for full terms.
