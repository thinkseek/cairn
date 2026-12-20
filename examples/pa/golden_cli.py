#!/usr/bin/env python3
"""Cross-language golden-vector CLI consumer for Cairn's PA C ABI.

Pure standard library: loads the verified shared library (built from the
release object + ``extern_impl.c``) through ``ctypes`` and asserts every vector
in the single shared ``golden_vectors.json`` corpus.

Usage:
    python3 -I examples/pa/golden_cli.py <golden_vectors.json> <libcairn.so>

The expected discriminants come exclusively from the JSON file; this module only
knows the C symbol signatures and the explicit ``golden:<id>`` marker anchors.
"""

from __future__ import annotations

import ctypes
import json
import sys
from pathlib import Path

# Explicit per-vector marker anchors. tests/ffi_golden.rs verifies that every id
# in golden_vectors.json appears here as ``golden:<id>``; a new vector without an
# anchor fails the marker-coverage gate.
GOLDEN_MARKERS = [
    "golden:eval_low_auto_allow",
    "golden:eval_low_denied_match",
    "golden:eval_low_no_allowed_match",
    "golden:eval_medium_allowed",
    "golden:eval_medium_denied",
    "golden:eval_high_allowed",
    "golden:eval_high_denied",
    "golden:eval_high_no_matches",
    "golden:decide_pending_approve",
    "golden:decide_pending_deny",
    "golden:decide_pending_expired",
    "golden:decide_approved_sticky",
    "golden:decide_denied_sticky",
    "golden:decide_expired_sticky",
    "golden:guard_idle_begin",
    "golden:guard_confirm_match",
    "golden:guard_confirm_wrong_id",
    "golden:guard_reset_from_confirming",
    "golden:guard_cancel_confirming",
    "golden:guard_cancel_idle",
    "golden:guard_begin_blank_id",
    "golden:guard_begin_wrong_req_state",
    "golden:guard_submitted_begin_same",
    "golden:guard_submitted_begin_diff_id",
    "golden:dispatch_low_executed",
    "golden:dispatch_denied",
    "golden:dispatch_high_pending",
    "golden:dispatch_medium_pending",
    "golden:dispatch_low_not_allowed",
    "golden:dispatch_denied_high",
    "golden:dispatch_medium_no_match",
    "golden:dispatch_low_executed_negative_tool",
]

MARKER_SET = set(GOLDEN_MARKERS)


def load_library(lib_path: str) -> ctypes.CDLL:
    lib = ctypes.CDLL(lib_path)
    i32 = ctypes.c_int32
    boolean = ctypes.c_bool
    lib.cairn_pa_approval__evaluate.restype = i32
    lib.cairn_pa_approval__evaluate.argtypes = [i32, boolean, boolean]
    lib.cairn_pa_approval__decide.restype = i32
    lib.cairn_pa_approval__decide.argtypes = [i32, i32, boolean]
    lib.cairn_pa_guard__step.restype = i32
    lib.cairn_pa_guard__step.argtypes = [i32, i32, i32, boolean, boolean]
    lib.cairn_pa_tools__dispatch.restype = i32
    lib.cairn_pa_tools__dispatch.argtypes = [i32, boolean, boolean, i32]
    return lib


def as_int(arg: dict, index: int) -> int:
    value = arg["value"]
    if arg["ty"] == "bool":
        raise ValueError(f"arg #{index} is bool but the ABI slot is integer")
    return int(value)


def as_bool(arg: dict, index: int) -> bool:
    if arg["ty"] != "bool":
        raise ValueError(f"arg #{index} must be bool, got {arg['ty']}")
    return bool(arg["value"])


def call_symbol(lib: ctypes.CDLL, symbol: str, args: list[dict]) -> int:
    if symbol == "cairn_pa_approval__evaluate":
        return lib.cairn_pa_approval__evaluate(
            as_int(args[0], 0), as_bool(args[1], 1), as_bool(args[2], 2)
        )
    if symbol == "cairn_pa_approval__decide":
        return lib.cairn_pa_approval__decide(
            as_int(args[0], 0), as_int(args[1], 1), as_bool(args[2], 2)
        )
    if symbol == "cairn_pa_guard__step":
        return lib.cairn_pa_guard__step(
            as_int(args[0], 0),
            as_int(args[1], 1),
            as_int(args[2], 2),
            as_bool(args[3], 3),
            as_bool(args[4], 4),
        )
    if symbol == "cairn_pa_tools__dispatch":
        return lib.cairn_pa_tools__dispatch(
            as_int(args[0], 0),
            as_bool(args[1], 1),
            as_bool(args[2], 2),
            as_int(args[3], 3),
        )
    raise ValueError(f"unknown cairn symbol {symbol}")


def main(argv: list[str]) -> int:
    script_dir = Path(__file__).resolve().parent
    vectors_path = Path(argv[1]) if len(argv) > 1 else script_dir / "golden_vectors.json"
    lib_path = Path(argv[2]) if len(argv) > 2 else Path("libcairn_golden.so")

    try:
        payload = json.loads(vectors_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"failed to read golden vectors {vectors_path}: {exc}", file=sys.stderr)
        return 2
    if payload.get("schema") != "cairn.golden.v1":
        print(f"unexpected schema {payload.get('schema')!r}", file=sys.stderr)
        return 2

    try:
        lib = load_library(str(lib_path))
    except OSError as exc:
        print(f"failed to load shared library {lib_path}: {exc}", file=sys.stderr)
        return 2

    vectors = payload.get("vectors", [])
    for vector in vectors:
        vid = vector["id"]
        marker = f"golden:{vid}"
        if marker not in MARKER_SET:
            print(f"{marker} ERROR no CLI marker anchor registered", file=sys.stderr)
            return 1
        try:
            actual = call_symbol(lib, vector["symbol"], vector["args"])
        except (KeyError, IndexError, ValueError) as exc:
            print(f"{marker} ERROR {exc}", file=sys.stderr)
            return 1
        expected = int(vector["expected"])
        if actual != expected:
            print(
                f"{marker} FAIL expected={expected} actual={actual} "
                f"symbol={vector['symbol']}",
                file=sys.stderr,
            )
            return 1
        print(f"{marker} PASS actual={actual}")

    print(f"CLI_CAIRN_FFI_OK {len(vectors)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
