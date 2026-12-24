# Embedded EV BMS & Robotics Safety Interlock (`safety.bms`)

Zero-heap, statically bounded (`mem <= 64B`, `steps <= 64`), effect-pure (`trace forbid io`) high-voltage contactor interlock proved over all `2^32` sensor inputs.

## What Is Mathematically Proved

| Operation | Safety Invariants Proved Over All `2^32` Sensor Inputs |
| :--- | :--- |
| `evaluate_interlock` | Hardware E-Stop always opens contactors (`allow_current_ma == 0`) and enters `FaultLockout`; latched faults never self-clear without explicit authorized stop reset; voltage/thermal/current envelope breaches always open contactors; lithium-plating guard forbids charging below `0.0°C`; mutual exclusion between `ClosedCharge` and `ClosedDrive` |
| `derate_current` | Bounded piecewise thermal + SOC derating always satisfies `0 <= out <= max_ma` and returns `0` outside the safe envelope |

## Build C99/LLVM Firmware Lib + Python Simulator + TypeScript Dashboard

```sh
cargo run --offline -- build examples/safety-bms/bms.ca \
  --out /tmp/cairn-bms --emit-all --go-package safetybms --json

cargo run --offline -- proof verify /tmp/cairn-bms/cairn.proof.json \
  --out /tmp/cairn-bms --source-root examples/safety-bms --json
```
