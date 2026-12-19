# Cairn (`.ca`)

> Minimal 5-primitive intent & verification language compiling via LLVM (`cairnc`), built on **Compile == Verify** chain alignment and convergent cross-language black-box FFI.

## Five Orthogonal Atomic Primitives

1. **`type`** — Closed sum types (ADTs); eliminates invalid states and boolean Cartesian products.
2. **`op`** — Bounded local computation unit: native (lowered to LLVM IR) or `extern "c"` (convergent black-box binding to Rust / C / Swift / Kotlin / CLI).
3. **`rule`** — Logical contract `when <cond> => <assert>` (unifies preconditions, postconditions, and invariants).
4. **`trace`** — Execution path & effect constraint (`forbid`, `require`, `a -> b`, conditional branch traces; unifies effect isolation and ordering).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`), checked statically across `uses` DAG composition and enforced at verification.

## Quick Start

```sh
cargo test --offline
cargo run --offline -- build examples/pa/approval.ca examples/pa/tools.ca examples/pa/guard.ca \
  --extern examples/pa/extern_impl.c --out /tmp/cairn-pa-out
```

Outputs (emitted **only** when 100% of static, compositional, trace, budget, rule, and extern FFI checks pass):
- `cairn.ir.json` — Deterministic Canonical IR
- `release.ll` — Zero-runtime-dependency `-O2` LLVM IR
- `libcairn.a` + `cairn.h` — Cross-platform native static library + C ABI header (callable directly from Rust, Swift, Kotlin/JNI, and C)
- `cairn.proof.json` — Cryptographic SHA-256 chain proof (`source -> IR -> LLVM IR -> native archive -> verified_cases`)
