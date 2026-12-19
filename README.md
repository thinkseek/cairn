# Cairn (`.ca`)

> Minimal 5-primitive intent & verification language compiling via LLVM (`cairnc`), built on **Compile == Verify** chain alignment and convergent cross-language black-box FFI.

## Five Orthogonal Atomic Primitives

1. **`type`** — Closed ADTs: sum types (`A | B | C`) eliminate invalid states and boolean Cartesian products, and product types (`{ field: Type, ... }`) group fixed fields.
2. **`op`** — Bounded local computation unit: native (lowered to LLVM IR) or `extern "c"` (convergent black-box binding to Rust / C / Swift / Kotlin / CLI).
3. **`rule`** — Logical contract `when <cond> => <assert>` (unifies preconditions, postconditions, and invariants).
4. **`trace`** — Execution path & effect constraint (`forbid`, `require`, `a -> b`, conditional branch traces; unifies effect isolation and ordering).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`), checked statically across `uses` DAG composition and enforced at verification.

## Product types (structs)

A `type` may be a closed product with ordered, uniquely named fields. Field types are restricted to `bool`, `i32`, and a closed enum (the integer-only subset with a deterministic C99/LLVM layout):

```ca
type RiskLevel = Low | Medium | High
type PolicyInput = { risk: RiskLevel, denied: bool, allowed: bool }
type PolicyDecision = { allow: bool, code: i32 }

op decide(in: PolicyInput) -> PolicyDecision
  budget mem <= 64B, steps <= 256
  trace  forbid io
  rule   when in.denied == true => out.allow == false
{
  if in.denied {
    return PolicyDecision { allow: false, code: 0 };
  }
  return PolicyDecision { allow: true, code: 1 };
}
```

Struct literals use `Name { field: expr, ... }` (fields may be written in any order; every field is required exactly once), and `base.field` projection works in `op` bodies and in `rule`/`trace` predicates (including `out.field`). The static checker rejects unknown/duplicate fields, field-type mismatches, missing fields, struct-typed fields, and projection on scalars. Struct fields are emitted in declaration order into the deterministic canonical IR (`"kind": "struct", "fields": [...]`).

Structs are lowered all the way to native code and are exhaustively verified:

- **C99 header** (`cairn.h`): each struct becomes `typedef struct cairn_<unit>_<Name> { <ctype> <field>; ... } cairn_<unit>_<Name>;` with fields in declaration order and C types `bool`/`int32_t` (closed enums are `int32_t` plus `CAIRN_<UNIT>_<TYPE>_<VARIANT>` macros). Op signatures use those same tag types.
- **LLVM IR** (`release.ll`/`verify.ll`): named aggregates `%struct.cairn_<unit>_<Name> = type { ... }` are built with `insertvalue`/`extractvalue` for literals and projection.
- **C ABI compatibility**: the public symbol signatures mirror clang's System V integer-only struct coercion. Structs ≤ 8 bytes pass/return in one exact-width integer (`i8`/`i24`/`i40`/`i64`); 9–16 bytes use an `{ i64, i<tail> }` chunk tuple; larger structs use `sret` return and `byval` parameter pointers. The emitter packs/unpacks at byte offsets so the named aggregate stays clean internally while every boundary matches a clang/`zig cc`-compiled C consumer.
- **Exhaustive verification**: the generated C driver enumerates every field combination — closed enums over all variants, `bool` over `0/1`, `i32` over the fixed probe set — and checks every rule at each leaf. A struct-taking/returning op is compiled, machine-code verified, and only then emitted into `libcairn.a`.

`cairnc build` therefore accepts struct-taking and struct-returning ops and links them against ordinary C/Rust/Swift consumers.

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
