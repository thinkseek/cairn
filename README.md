# Cairn (`.ca`)

> Minimal 5-primitive intent & verification language compiling via LLVM (`cairnc`), built on **Compile == Verify** chain alignment and convergent cross-language black-box FFI.

## Five Orthogonal Atomic Primitives

1. **`type`** — Closed ADTs: sum types (`A | B | C`) eliminate invalid states and boolean Cartesian products, and product types (`{ field: Type, ... }`) group fixed fields.
2. **`op`** — Bounded local computation unit: native (lowered to LLVM IR or portable C99 fallback, with `let`, local/parameter reassignment, `if`/`else`, `return`, and statically bounded `repeat N { ... }`), fail-closed `extern "c"` (convergent black-box binding to Rust / C / Swift / Kotlin / CLI), or shell-free POSIX `extern "exec"`.
3. **`rule`** — Logical contract `when <cond> => <assert>` (unifies preconditions, postconditions via `out`, and invariants).
4. **`trace`** — Execution path & effect constraint (`forbid`, `require`, `a -> b`, conditional `when <cond> => (...)` branch traces; unifies effect isolation and ordering).
5. **`budget`** — Monotonic additive resource envelope (`mem <= ..., steps <= ...`), enforced by overflow-safe checked `u64` additive budget algebra (`BudgetCost`/`BudgetError`) across `uses` DAG composition and at verification.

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

Structs are lowered all the way to native code and verified field-by-field:

- **C99 header** (`cairn.h`): each struct becomes `typedef struct cairn_<unit>_<Name> { <ctype> <field>; ... } cairn_<unit>_<Name>;` with fields in declaration order and C types `bool`/`int32_t` (closed enums are `int32_t` plus `CAIRN_<UNIT>_<TYPE>_<VARIANT>` macros). Op signatures use those same tag types.
- **LLVM IR** (`release.ll`/`verify.ll`): named aggregates `%struct.cairn_<unit>_<Name> = type { ... }` are built with `insertvalue`/`extractvalue` for literals and projection.
- **C ABI compatibility**: the public symbol signatures mirror clang's System V integer-only struct coercion. Structs ≤ 8 bytes pass/return in one exact-width integer (`i8`/`i24`/`i40`/`i64`); 9–16 bytes use an `{ i64, i<tail> }` chunk tuple; larger structs use `sret` return and `byval` parameter pointers. The emitter packs/unpacks at byte offsets so the named aggregate stays clean internally while every boundary matches a clang/`zig cc`-compiled C consumer.
- **Field-domain verification**: the generated C driver recursively enumerates each field's domain — exhaustive over all variants for closed enums and `0/1` for `bool`, and boundary-complete representative values for `i32` fields (see [Verification Coverage & Budget Algebra](#verification-coverage--budget-algebra)). A struct-taking/returning op is compiled, machine-code verified, and only then emitted into `libcairn.a`.

`cairnc build` therefore accepts struct-taking and struct-returning ops and links them against ordinary C/Rust/Swift consumers.

## Bounded Loops (`repeat N`) & Reassignment

Native `op` bodies support local/parameter reassignment (`name = expr;`) and statically bounded iteration (`repeat N { ... }`):

```ca
op sum5(start: i32) -> i32
  budget mem <= 0B, steps <= 8
  trace  forbid io
  rule   when start == 0 => out == 5
{
  let acc: i32 = start;
  repeat 5 {
    acc = acc + 1;
  }
  return acc;
}
```

- `N` must be a constant non-negative `u32` literal (non-constant expressions and out-of-range bounds are rejected at parse time).
- Loop bodies run in a cloned lexical scope: inner `let` bindings do not leak outside the loop, while reassignments to already-declared outer locals or parameters remain visible and type-checked against their original binding type.
- Definite-return checking treats `repeat N` with `N > 0` and an all-path-returning body as always returning; `repeat 0` never executes its body and does not guarantee a return.
- Static budget cost for `repeat N` is `N * worst_case(body) + 1` (the `+ 1` accounts for the loop header step), computed with checked `u64` arithmetic.

## Black-Box FFI (`extern "c"` and `extern "exec"`)

Cairn separates pure native ops from opaque foreign boundaries while enforcing contracts at every call boundary:

```ca
op extern "c" run_handler as "pa_ext_run_handler"(tool_id: i32) -> i32
  budget mem <= 4KiB, steps <= 64

op extern "exec" probe as "/usr/bin/true"() -> i32
  budget mem <= 0B, steps <= 8
  rule   when true => out == 0
```

- **`extern "c"` (fail-closed by default)**: defaults to `ExternPolicy::RequireReal`. If any `extern "c"` op lacks a real implementation passed via `--extern <file.c|file.o>`, `cairnc build` and `cairnc verify` refuse to verify or emit artifacts (exit code `4`). Pass `--allow-extern-stubs` only to opt into `ExternPolicy::AllowStubs`, which synthesizes default-returning stubs (`false`, `0`, or zero-initialized struct) and explicitly records `"extern_policy": "allow_stubs"` and the sorted `"extern_stubbed"` symbol list in `cairn.proof.json`.
- **`extern "exec"` (shell-free POSIX process boundary)**: lowers to `cairn_rt_exec` using direct `fork`/`execv`/`waitpid` (no `/bin/sh`). The command string is split on whitespace into `[program, arg1, ...]` with no NUL bytes and must be non-empty. An `extern "exec"` op takes zero parameters and returns `i32` (`WEXITSTATUS` on normal exit, `128 + signal` on signal termination, `127` if `execv` fails, or `-1` on `fork`/`waitpid` error). It is effectful by definition: declaring `trace forbid io` on it or calling it from a pure (`forbid io`) op is rejected statically. Process-backed ops are executed directly rather than stubbed, so they are not blocked by missing `--extern` inputs.

## Verification Coverage & Budget Algebra

### Honest Verification Bounds

| Type | Verification domain | Coverage claim |
| :--- | :--- | :--- |
| `bool` | `Domain::Exhaustive` (`false`, `true`) | Exhaustive over all 2 inhabitants |
| Closed sum `type` (enum) | `Domain::Exhaustive` (`0..N`) | Exhaustive over all declared variants |
| Product `type` (struct) | `Domain::Product` (recursive field domains) | Cartesian product of its field domains |
| `i32` (parameter or struct field) | `Domain::Representatives` | **Boundary-complete over observed literals, not all `2^32` values** |

For each `i32` leaf, `i32_domain_representatives` builds the sorted, deduplicated, uncapped union of:
- Always-included anchors: `i32::MIN`, `-1`, `0`, `1`, `i32::MAX`.
- Checked neighbours `L - 1`, `L`, `L + 1` (skipping overflow) for every integer literal `L` appearing in the op's `rule` predicates, `trace` predicates, and native body.

When verification fails, the generated C driver prints a reproducible counterexample including `domain: exhaustive` or `domain: representatives[<n>]`, every parameter (or `param <name>.<field>` for structs), `out`, budget usage (`mem` and `steps`), and the recorded execution trace.

### Overflow-Safe Additive Budget Algebra

Static budget checking (`src/check.rs`) uses checked `u64` arithmetic via `BudgetCost`, `BudgetDimension` (`mem` / `steps`), and `BudgetError::{Overflow, UnderDeclared}`:
- Sequential statements and callee budgets combine with `checked_add`; `repeat N` multiplies body worst-case cost with `checked_mul` plus `1` header step; `if`/`else` branches take the per-dimension `max`.
- Arithmetic overflow fails loudly with `budget overflow in <unit>.<op>: <mem|steps>` (never silently wraps or saturates).
- Under-declared envelopes fail with `budget violation in <unit>.<op>: declared <mem|steps> <= <declared> < required <required> (worst-case path <mem|steps> <required>)`.

## `cairnc` CLI Contract

```text
usage:
  cairnc check <file.ca...> [--json]
  cairnc build <file.ca...> --out <dir> [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--json]
  cairnc verify <file.ca...> --out <dir> [--extern <file.c|file.o>] [--allow-extern-stubs] [--lock <cairn.lock.json>] [--json]
  cairnc proof verify <cairn.proof.json> --out <dir> [--source-root <dir>] [--json]
  cairnc --help | -h
```

Flags:
- `--out <dir>` — output directory (defaults to `cairn-out` for `build`/`verify`; required for `proof verify`).
- `--extern <file.c|file.o>` — repeatable C source or object input supplying real `extern "c"` implementations.
- `--allow-extern-stubs` — opt out of fail-closed `extern "c"` refusal by permitting synthesized default-returning stubs (recorded in `cairn.proof.json`).
- `--lock <cairn.lock.json>` — content-addressed lockfile (`cairn.lock.v1`): `build` skips rebuilding on `CacheHit` and writes/refreshes the lockfile on rebuild; `verify --lock` performs a zero-compiler drift check against the locked sources, canonical IR digest, and `libcairn.a`.
- `--source-root <dir>` — directory joined with each recorded source path during `proof verify` (defaults to `.`; `load_units_from_paths` records file basenames such as `approval.ca`).
- `--json` — accepted anywhere on the command line; emits a single-line `cairn.cli.v1` JSON object on stdout for both success and error.
- Value flags accept both `--flag <value>` and `--flag=<value>`.

Exit codes:

| Code | Status | Error `kind` values | Meaning |
| ---: | :--- | :--- | :--- |
| `0` | `Ok` | *(omitted)* | Command succeeded (including `build` cache hit and `proof verify` valid) |
| `2` | `Usage` | `usage` | Unknown subcommand/flag or missing/invalid CLI argument |
| `3` | `Check` | `input`, `check` | File read, parse, or static check failure (type/DAG/effect/budget) |
| `4` | `Verify` | `verify` | Verification counterexample, fail-closed `extern "c"` refusal, or compile/toolchain failure |
| `5` | `Drift` | `lock`, `proof` | `--lock` cache miss/tamper/write error or `proof verify` missing/malformed/mismatched artifact |

With `--json`, stdout carries a single-line `cairn.cli.v1` payload omitting absent fields: `schema` (`"cairn.cli.v1"`), `ok` (`bool`), `command` (`"check"` | `"build"` | `"verify"` | `"proof verify"` | `"help"` | `"cairnc"`), and optional `kind`, `message`, `verified_cases`, `ir_sha256`.

### Independent Proof Verification

`cairnc proof verify <cairn.proof.json> --out <dir> [--source-root <dir>] [--json]` runs with **zero compiler or archiver subprocess spawns**. Implemented in `src/proof.rs` using the std-only JSON parser in `src/json.rs`, it checks:
- `cairn.proof.v1` schema, recognized `backend` (`clang-llvm`, `zig-cc-llvm`, `c99-fallback`), non-empty `compiler`, non-empty `sources`, and positive `verified_cases`.
- Every recorded source file's SHA-256 under `--source-root`.
- Re-parsed, re-checked, and regenerated `cairn.ir.v2` canonical IR SHA-256 matching `canonical_ir_sha256`.
- On-disk `verify.ll` and `release.ll` digests plus freshly regenerated `verify.ll`/`release.ll` digests matching `verify_llvm_ir_sha256` and `release_llvm_ir_sha256`.
- On-disk `libcairn.a` SHA-256 matching `native_archive_sha256`.

## Artifacts, Byte Reproducibility & Dual Backends

Stale `libcairn.a` and `cairn.proof.json` files are deleted upfront before verification (fail-closed). Artifacts written by `cairnc build` / `cairnc verify`:

- `cairn.ir.json` — Deterministic full-semantic Canonical IR (`cairn.ir.v2`), covering all five primitives including native op bodies, `extern_c`/`extern_exec` kinds, rules, traces, and budgets.
- `verify.ll` — Verify-instrumented LLVM IR (always emitted and sealed into the proof, even on C99 fallback hosts).
- `release.ll` — Zero-runtime-dependency `-O2` LLVM IR (emitted after 100% verification pass).
- `cairn.h` — Deterministic C99 ABI header (callable directly from Rust, Swift, Kotlin/JNI, Python/ctypes, and C).
- `libcairn.a` — Deterministic native static library (emitted after 100% verification pass).
- `cairn.proof.json` — Cryptographic SHA-256 chain proof (`cairn.proof.v1`) sealing `backend`, `compiler`, canonically sorted `sources`, `canonical_ir_sha256`, `verify_llvm_ir_sha256`, `release_llvm_ir_sha256`, `native_archive_sha256`, `verified_cases`, `extern_policy`, `extern_stubbed`, and `extern_bindings`.
- `cairn.lock.json` — Optional content-addressed lockfile (`cairn.lock.v1`) with sorted `sources`, `canonical_ir_sha256`, and `archive_sha256` (written by `build --lock`).

Reproducibility measures: compiler invocations prepend `-ffile-prefix-map` (stripping `cwd`, canonicalized `out_dir`, and `out_dir`) and `-frandom-seed=cairn`; static archives are created with `ar rcsD` (falling back to `ZERO_AR_DATE=1 ar rcs` when `D` is unsupported, e.g. BSD/macOS); `sources` entries are sorted canonically in both `cairn.proof.json` and `cairn.lock.json`.

Backend selection runs in order:
1. `clang-llvm` — when `clang` is found on `PATH` (a present `clang` that fails reports a hard error rather than silently falling back).
2. `zig-cc-llvm` — when `clang` is absent and `zig` is found (runs `zig cc`).
3. `c99-fallback` — portable natural-ABI C99 lowering via `cc` or `gcc` when neither LLVM driver is present (or forced).

Environment variables:
- `CAIRN_REQUIRE_LLVM=1` — fail closed instead of falling back to `c99-fallback` when no LLVM-capable driver (`clang` or `zig cc`) is selected.
- `CAIRN_FORCE_C99_FALLBACK=1` — bypass `clang`/`zig cc` and force the `c99-fallback` backend for dual-path testing.
- `CAIRN_REQUIRE_SMT=1` — fail closed if neither `z3` nor `bitwuzla` is available for full `2^32` `QF_BV` SMT proof of pure native ops.
- `CAIRN_DISABLE_SMT=1` / `CAIRN_SMT_BIN=<path>` — disable SMT probing or point to an explicit `z3`/`bitwuzla` binary.

*(All boolean flags recognize `1`, `true`, `TRUE`, and `yes`.)*

## Cross-Language FFI Golden Suite (`cairn.golden.v1`)

[`examples/pa/golden_vectors.json`](examples/pa/golden_vectors.json) defines a single shared corpus (`schema: "cairn.golden.v1"`, 32 vectors covering `pa.approval.evaluate`, `pa.approval.decide`, `pa.guard.step`, and `pa.tools.dispatch`). [`tests/ffi_golden.rs`](tests/ffi_golden.rs) builds the PA units once with [`examples/pa/extern_impl.c`](examples/pa/extern_impl.c) and asserts the corpus across five consumer layers against the same verified `libcairn.a` / `release.o`:

- **C** — generated C driver in [`tests/ffi_golden.rs`](tests/ffi_golden.rs)
- **Rust** — standalone consumer [`examples/pa/rust_consumer.rs`](examples/pa/rust_consumer.rs)
- **Python / ctypes CLI** — [`examples/pa/golden_cli.py`](examples/pa/golden_cli.py)
- **Swift** — [`examples/pa/swift_consumer.swift`](examples/pa/swift_consumer.swift) (runs when `swiftc` is available)
- **Kotlin / JNI** — [`examples/pa/kotlin/CairnFfi.kt`](examples/pa/kotlin/CairnFfi.kt) + [`examples/pa/kotlin/cairn_jni.c`](examples/pa/kotlin/cairn_jni.c) (runs when `kotlinc` and JDK headers are available)

Run the golden suite directly with:

```sh
cargo test --offline --test ffi_golden
```

## Quick Start

```sh
# Full offline verification gate (hygiene + registry.json + cargo test + clippy)
python3 -I scripts/check-cairn.py

# Build, verify, lock, and independently verify the PA example
cargo run --offline -- build examples/pa/approval.ca examples/pa/tools.ca examples/pa/guard.ca \
  --extern examples/pa/extern_impl.c --out /tmp/cairn-pa-out --lock /tmp/cairn-pa-out/cairn.lock.json

cargo run --offline -- verify examples/pa/approval.ca examples/pa/tools.ca examples/pa/guard.ca \
  --out /tmp/cairn-pa-out --lock /tmp/cairn-pa-out/cairn.lock.json

cargo run --offline -- proof verify /tmp/cairn-pa-out/cairn.proof.json \
  --out /tmp/cairn-pa-out --source-root examples/pa
```

See [`docs/CAIRN-MANUAL.tree.md`](docs/CAIRN-MANUAL.tree.md) for the concise SSOT design tree.
