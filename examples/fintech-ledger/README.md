# FinTech Ledger & Margin Risk Kernel (`fintech.ledger`)

One verified Cairn specification compiling to **five zero-drift production targets** (C99/LLVM, Rust, Go, TypeScript, Python) with full `2^32` Z3 SMT proof.

## What Is Mathematically Proved

| Operation | Safety & Conservation Invariants Proved Over All `2^32` `i32` Inputs |
| :--- | :--- |
| `settle_split` | Exact penny conservation (`fee_cents + net_cents == gross_cents`) up to `i32::MAX` cents ($21.47M) with zero multiplication overflow |
| `evaluate_margin` | Circuit breaker always preempts; required margin rounds up (`<= notional_cents`); admitted orders always satisfy `equity_cents >= required_margin_cents` and `headroom_cents == equity_cents - required_margin_cents` |
| `step_order` | Terminal states (`Filled`, `Cancelled`, `Liquidated`) are strictly absorbing; `ForceLiquidate` and `Cancel` zero remaining quantity; partial fills conserve `out.remaining_qty + fill_qty == in.remaining_qty` |

## Build & Verify All 5 Targets

```sh
cargo run --offline -- build examples/fintech-ledger/ledger.ca \
  --out /tmp/cairn-fintech --emit-all --go-package fintechledger --json

cargo run --offline -- proof verify /tmp/cairn-fintech/cairn.proof.json \
  --out /tmp/cairn-fintech --source-root examples/fintech-ledger --json
```
