#!/usr/bin/env python3
"""Pure-stdlib ctypes consumer for Cairn product-struct FFI golden vectors.

Loads the verified shared library (built from the release object plus
``struct_extern_impl.c``) and asserts every vector in the single shared
``struct_golden_vectors.json`` corpus (schema ``cairn.struct_golden.v1``).

The ``ctypes.Structure`` mirrors below match the generated ``cairn.h`` layouts,
including the 3-byte internal padding in ``DecisionBadge``. Structs are passed and
returned by value, exercising all three SysV ABI tiers (the 20-byte
``GuardEnvelope`` goes through the hidden sret/byval path inside libffi).

Usage:
    python3 -I examples/pa/struct_golden_cli.py <struct_golden_vectors.json> <libcairn.so>
"""

from __future__ import annotations

import ctypes
import json
import sys
from pathlib import Path


# Explicit per-vector marker anchors. tests/ffi_struct_golden.rs verifies that
# every id in struct_golden_vectors.json appears here as ``golden_struct:<id>``;
# a new vector without an anchor fails the marker-coverage gate.
GOLDEN_MARKERS = [
    "golden_struct:eval_req_low_allowed",
    "golden_struct:eval_req_low_denied",
    "golden_struct:eval_req_medium_allowed",
    "golden_struct:eval_req_high_allowed",
    "golden_struct:eval_req_low_not_allowed",
    "golden_struct:eval_req_high_denied",
    "golden_struct:norm_env_steady",
    "golden_struct:norm_env_negative_attempts",
    "golden_struct:norm_env_zero",
    "golden_struct:norm_env_high_values",
    "golden_struct:check_env_steady",
    "golden_struct:check_env_clamp",
    "golden_struct:check_env_zero",
    "golden_struct:dispatch_low_allowed",
    "golden_struct:dispatch_denied",
    "golden_struct:dispatch_medium_pending",
]

MARKER_SET = set(GOLDEN_MARKERS)


class DecisionBadge(ctypes.Structure):
    # bool at offset 0, 3 bytes padding, int32 at offset 4 -> 8 bytes.
    _fields_ = [
        ("allow", ctypes.c_bool),
        ("code", ctypes.c_int32),
    ]


class AuditRequest(ctypes.Structure):
    # int32 risk, int32 tool_id, bool allowed, bool denied -> 12 bytes.
    _fields_ = [
        ("risk", ctypes.c_int32),
        ("tool_id", ctypes.c_int32),
        ("allowed", ctypes.c_bool),
        ("denied", ctypes.c_bool),
    ]


class GuardEnvelope(ctypes.Structure):
    # Five int32 fields -> 20 bytes (>16B sret/byval tier).
    _fields_ = [
        ("risk", ctypes.c_int32),
        ("tool_id", ctypes.c_int32),
        ("attempts", ctypes.c_int32),
        ("budget_tag", ctypes.c_int32),
        ("policy_code", ctypes.c_int32),
    ]


def load_library(lib_path: str) -> ctypes.CDLL:
    lib = ctypes.CDLL(lib_path)
    lib.cairn_pa_policy_struct__evaluate_request.argtypes = [AuditRequest]
    lib.cairn_pa_policy_struct__evaluate_request.restype = DecisionBadge
    lib.cairn_pa_policy_struct__dispatch_badge.argtypes = [AuditRequest]
    lib.cairn_pa_policy_struct__dispatch_badge.restype = DecisionBadge
    lib.cairn_pa_policy_struct__normalize_envelope.argtypes = [GuardEnvelope]
    lib.cairn_pa_policy_struct__normalize_envelope.restype = GuardEnvelope
    lib.cairn_pa_policy_struct__check_envelope.argtypes = [GuardEnvelope]
    lib.cairn_pa_policy_struct__check_envelope.restype = GuardEnvelope
    return lib


def build_audit(fields: dict) -> AuditRequest:
    return AuditRequest(
        risk=int(fields["risk"]),
        tool_id=int(fields["tool_id"]),
        allowed=bool(fields["allowed"]),
        denied=bool(fields["denied"]),
    )


def build_envelope(fields: dict) -> GuardEnvelope:
    return GuardEnvelope(
        risk=int(fields["risk"]),
        tool_id=int(fields["tool_id"]),
        attempts=int(fields["attempts"]),
        budget_tag=int(fields["budget_tag"]),
        policy_code=int(fields["policy_code"]),
    )


def badge_mismatch(got: DecisionBadge, expected: dict) -> str | None:
    if "allow" in expected and bool(got.allow) != bool(expected["allow"]):
        return f"allow expected={expected['allow']} actual={bool(got.allow)}"
    if "code" in expected and int(got.code) != int(expected["code"]):
        return f"code expected={expected['code']} actual={int(got.code)}"
    return None


def envelope_mismatch(got: GuardEnvelope, expected: dict) -> str | None:
    values = {
        "risk": int(got.risk),
        "tool_id": int(got.tool_id),
        "attempts": int(got.attempts),
        "budget_tag": int(got.budget_tag),
        "policy_code": int(got.policy_code),
    }
    for name, want in expected.items():
        if name not in values:
            return f"unknown GuardEnvelope field `{name}`"
        if values[name] != int(want):
            return f"{name} expected={want} actual={values[name]}"
    return None


def main(argv: list[str]) -> int:
    script_dir = Path(__file__).resolve().parent
    vectors_path = Path(argv[1]) if len(argv) > 1 else script_dir / "struct_golden_vectors.json"
    lib_path = Path(argv[2]) if len(argv) > 2 else Path("libcairn_struct_golden.so")

    try:
        payload = json.loads(vectors_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"failed to read struct golden vectors {vectors_path}: {exc}", file=sys.stderr)
        return 2
    if payload.get("schema") != "cairn.struct_golden.v1":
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
        marker = f"golden_struct:{vid}"
        if marker not in MARKER_SET:
            print(f"{marker} ERROR no CLI marker anchor registered", file=sys.stderr)
            return 1
        symbol = vector["symbol"]
        try:
            if symbol in (
                "cairn_pa_policy_struct__evaluate_request",
                "cairn_pa_policy_struct__dispatch_badge",
            ):
                req = build_audit(vector["input"])
                got = getattr(lib, symbol)(req)
                mismatch = badge_mismatch(got, vector["expected"])
            elif symbol in (
                "cairn_pa_policy_struct__normalize_envelope",
                "cairn_pa_policy_struct__check_envelope",
            ):
                env = build_envelope(vector["input"])
                got = getattr(lib, symbol)(env)
                mismatch = envelope_mismatch(got, vector["expected"])
            else:
                print(f"{marker} ERROR unknown symbol {symbol}", file=sys.stderr)
                return 1
        except (KeyError, TypeError, ValueError) as exc:
            print(f"{marker} ERROR {exc}", file=sys.stderr)
            return 1

        if mismatch is not None:
            print(f"{marker} FAIL {mismatch} symbol={symbol}", file=sys.stderr)
            return 1
        print(f"{marker} PASS")

    print(f"CLI_CAIRN_STRUCT_FFI_OK {len(vectors)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
