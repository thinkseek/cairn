# CairnX — Verified Polyglot Derivatives Clearinghouse & Exchange

A complete, end-to-end runnable multi-language financial clearinghouse (`BTC-PERP`) driven by **one Z3-proved 5-unit Cairn kernel** compiled into **4 live runtimes (Go, TypeScript/Browser, Python, Rust)** with **zero FFI, zero third-party packages, and zero behavioral drift**.

## Architecture

```text
           kernel/{types,fees,risk,matching,liquidation}.ca  (5-unit DAG, i32 + i64)
                                     │
                 CAIRN_REQUIRE_SMT=1 cairnc build --emit-all
         (Z3 2^64/2^32 SMT Proof + 88,109 machine-code cases + cairn.proof.json)
                 ┌─────────────┬─────┴──────┬─────────────┐
                 ▼             ▼            ▼             ▼
         cairn_verified.go  cairn_verified.ts  cairn_verified.py  cairn_verified.rs
                 │             │            │             │
                 ▼             ▼            ▼             ▼
      services/engine-go    web/          services/      services/
      Real-Time Clearing   Browser       auditor-py/    gateway-rs/
      & Orderbook Engine   Trading UI    Adversarial    Zero-Unsafe
      + JSONL WAL + SSE    (live BigInt  Load & WAL     Independent
      (CGO_ENABLED=0)      pre-trade)    Replayer       WAL Verifier
```

### What the 5-Unit Cairn Kernel Formally Proves (Over Full `2^64` & `2^32` Domains)

1. **`cairnx.types` (`kernel/types.ca`)**: 8 closed algebraic enums (`OrderSide`, `OrderType`, `TimeInForce`, `OrderStatus`, `VipTier`, `CircuitState`, `LiquidationStage`, `RejectCode`) and 10 flat product structs with `i64` monetary cents and millisecond timestamps.
2. **`cairnx.fees` (`kernel/fees.ca`)**: 6 VIP tiers (`VIP0`–`VIP5`), overflow-free 64-bit fee splitting up to `i64::MAX`, exact penny conservation (`protocol_fee + referrer_fee == total_fee` and `total_fee + net == gross`), and clamped 8-hour funding payments (`[-75, +75]` bps).
3. **`cairnx.risk` (`kernel/risk.ca`)**: 3-level market circuit breaker (`Normal` / `SoftThrottle` at ±5% / `HardHalt` at ±10%), 5-bracket notional leverage & maintenance margin ladder, quote TTL expiry enforcement, and conservative ceiling margin admission.
4. **`cairnx.matching` (`kernel/matching.ca`)**: Deterministic price-time fill step enforcing PostOnly maker guarantee, FOK all-or-nothing atomicity, IOC cancel-remainder, self-trade prevention (`STP`), and absorbing terminal order lifecycle states.
5. **`cairnx.liquidation` (`kernel/liquidation.ca`)**: 4-stage cascading liquidation (`Healthy` -> `MarginCall` -> `PartialDeleverage 50%` -> `FullLiquidation 100%` -> `InsuranceTakeover`), proving `insurance_after_cents >= 0` and exact `insurance_draw + insurance_after == insurance_fund` with automatic ADL trigger on insolvency.

## One-Command Live Launch

```bash
./examples/cairnx-exchange/start.sh
```

Then open **`http://127.0.0.1:18080/`** in your browser:
- Edit order inputs to see **live in-browser Cairn TypeScript (`BigInt`) pre-trade margin/fee evaluation** with zero network latency.
- Submit orders to verify live **`TS == Go`** bit-exact kernel parity on every trade.
- Trigger **`-12% Flash Crash`** -> **`Sweep Liquidations`** -> **`Reconcile WAL`** to watch `Bob Leveraged` cascade through `evaluate_liquidation` while double-entry penny drift stays `$0.00`.
- Click the **`Z3 2^64 VERIFIED`** badge to inspect `cairn.proof.json` and the 5-unit DAG digests.

## Full End-to-End Automated Verification

```bash
python3 examples/cairnx-exchange/run_e2e.py --orders 250
```

Runs all 6 verification layers automatically:
1. Compiles & Z3-proves all 5 `.ca` units (`CAIRN_REQUIRE_SMT=1`) + verifies `cairn.proof.json`.
2. Builds & tests the `CGO_ENABLED=0` Go engine and `-D warnings` Rust verifier.
3. Fires 250+ adversarial orders + flash crash + liquidation cascade + funding against the live Go server.
4. Sends `SIGKILL` to the Go engine, restarts from the JSONL WAL, and asserts 100% bit-exact state/ledger recovery.
5. Runs BOTH Python (`cairn_verified.py`) and Rust (`cairn_verified.rs`) independently over the entire WAL asserting **0 mismatches** (+ negative tamper test verifying a 1-cent WAL mutation is rejected by both).
6. Launches Headless Chrome CDP against the live Web terminal, clicks real UI flows, checks 0 console errors & 0 overflow, and captures desktop PNG screenshots.
