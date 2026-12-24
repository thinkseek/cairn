#!/usr/bin/env python3
"""CairnX Exchange — Independent Python WAL Auditor & Load Simulator (stdlib only).

audit mode: re-executes every kernel decision recorded in the Go engine's JSONL
WAL through cairn_verified.py and asserts bit-for-bit equality.
stress mode: drives an adversarial start-to-finish scenario against a live
Go clearing engine over HTTP.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OP_KEYS = ("risk_assess", "match_step", "taker_fee", "maker_fee", "order_transition", "circuit", "funding", "liquidation")
RISK_FIELDS = ("code", "init_margin_cents", "maint_margin_cents", "est_fee_cents", "free_margin_after_cents")
STEP_FIELDS = ("code", "status", "filled_qty", "remaining_qty", "exec_price_cents", "gross_notional_cents", "fee_cents")
FEE_FIELDS = ("code", "total_fee_cents", "protocol_fee_cents", "referrer_fee_cents", "net_cents")
TRANS_FIELDS = ("code", "next_status", "remaining_qty")
LIQ_FIELDS = ("stage", "maint_margin_cents", "close_pct", "insurance_draw_cents", "insurance_after_cents")
REQUIRED_STRESS_CODES = {1, 2, 3, 4, 5, 6, 7, 9}


class FieldError(Exception):
    pass


def load_kernel(kernel_dir):
    path = str(Path(kernel_dir).resolve())
    if path not in sys.path:
        sys.path.insert(0, path)
    import cairn_verified  # noqa: E402
    return cairn_verified


def _need(obj, key, ctx):
    if not isinstance(obj, dict) or key not in obj:
        raise FieldError(f"{ctx}.{key} is missing")
    return obj[key]


def _int(obj, key, ctx):
    v = _need(obj, key, ctx)
    if isinstance(v, bool) or not isinstance(v, int):
        raise FieldError(f"{ctx}.{key} must be an integer, got {v!r}")
    return v


def _bool(obj, key, ctx):
    v = _need(obj, key, ctx)
    if not isinstance(v, bool):
        raise FieldError(f"{ctx}.{key} must be a boolean, got {v!r}")
    return v


def _obj(obj, key, ctx):
    v = _need(obj, key, ctx)
    if not isinstance(v, dict):
        raise FieldError(f"{ctx}.{key} must be an object")
    return v


# ---------------------------------------------------------------------------
# WAL re-execution through cairn_verified.py
# ---------------------------------------------------------------------------


class WalAudit:
    def __init__(self, kernel):
        self.k = kernel
        self.wal_records = self.kernel_checks = self.mismatch_count = 0
        self.checks_by_op = {key: 0 for key in OP_KEYS}
        self.details = []

    def bump(self, op):
        self.checks_by_op[op] = self.checks_by_op.get(op, 0) + 1
        self.kernel_checks += 1

    def fail(self, seq, kind, path, expected, actual):
        self.mismatch_count += 1
        if len(self.details) < 25:
            self.details.append(f"seq={seq} kind={kind} path={path} expected={expected!r} actual={actual!r}")

    def eq(self, seq, kind, path, expected, actual):
        if expected != actual:
            self.fail(seq, kind, path, expected, actual)

    def enum(self, cls, value, ctx):
        try:
            return cls(int(value))
        except (ValueError, TypeError):
            raise FieldError(f"{ctx} has invalid {cls.__name__} value {value!r}")

    def compare_out(self, seq, kind, base, out, recorded, fields):
        for name in fields:
            self.eq(seq, kind, f"{base}.{name}", int(getattr(out, name)), _int(recorded, name, base))

    def check_risk(self, seq, rin, rout):
        k = self.k
        self.bump("risk_assess")
        c = "risk_in"
        req = k.CairnxTypesRiskCheckInput(
            now_ms=_int(rin, "now_ms", c), expires_at_ms=_int(rin, "expires_at_ms", c),
            equity_cents=_int(rin, "equity_cents", c), used_margin_cents=_int(rin, "used_margin_cents", c),
            order_notional_cents=_int(rin, "order_notional_cents", c), requested_leverage=_int(rin, "requested_leverage", c),
            vip=self.enum(k.CairnxTypesVipTier, _int(rin, "vip", c), c + ".vip"), is_maker=_bool(rin, "is_maker", c),
            circuit=self.enum(k.CairnxTypesCircuitState, _int(rin, "circuit", c), c + ".circuit"),
            is_reduce_only=_bool(rin, "is_reduce_only", c))
        self.compare_out(seq, "order_submit", "risk_out", k.cairnx_risk_assess_order_risk(req), rout, RISK_FIELDS)

    def check_fee(self, seq, op, fin, fout, base):
        k = self.k
        self.bump(op)
        c = base + ".in"
        req = k.CairnxTypesFeeInput(
            gross_cents=_int(fin, "gross_cents", c), vip=self.enum(k.CairnxTypesVipTier, _int(fin, "vip", c), c + ".vip"),
            is_maker=_bool(fin, "is_maker", c), has_referrer=_bool(fin, "has_referrer", c))
        self.compare_out(seq, "order_submit", base + ".out", k.cairnx_fees_calc_fee_split(req), fout, FEE_FIELDS)
        rec = {name: _int(fout, name, base + ".out") for name in FEE_FIELDS}
        gross = req.gross_cents
        if gross > 0:
            if rec["protocol_fee_cents"] + rec["referrer_fee_cents"] != rec["total_fee_cents"] or rec["total_fee_cents"] + rec["net_cents"] != gross:
                self.fail(seq, "order_submit", base + ".out.conservation",
                          f"proto+ref==total({rec['total_fee_cents']}) && total+net==gross({gross})", str(rec))
        elif any(rec.values()):
            self.fail(seq, "order_submit", base + ".out.conservation", "all zeros for non-positive gross", str(rec))

    def check_match_step(self, seq, i, step):
        k = self.k
        base = f"match_steps[{i}]"
        if not isinstance(step, dict):
            raise FieldError(base + " must be an object")
        sin, sout = _obj(step, "in", base), _obj(step, "out", base)
        self.bump("match_step")
        c = base + ".in"
        req = k.CairnxTypesMatchStepInput(
            side=self.enum(k.CairnxTypesOrderSide, _int(sin, "side", c), c + ".side"),
            order_type=self.enum(k.CairnxTypesOrderType, _int(sin, "order_type", c), c + ".order_type"),
            tif=self.enum(k.CairnxTypesTimeInForce, _int(sin, "tif", c), c + ".tif"),
            order_qty=_int(sin, "order_qty", c), available_qty=_int(sin, "available_qty", c),
            limit_price_cents=_int(sin, "limit_price_cents", c), best_opposite_cents=_int(sin, "best_opposite_cents", c),
            same_owner=_bool(sin, "same_owner", c), vip=self.enum(k.CairnxTypesVipTier, _int(sin, "vip", c), c + ".vip"),
            has_referrer=_bool(sin, "has_referrer", c),
            circuit=self.enum(k.CairnxTypesCircuitState, _int(sin, "circuit", c), c + ".circuit"))
        self.compare_out(seq, "order_submit", base + ".out", k.cairnx_matching_execute_fill_step(req), sout, STEP_FIELDS)
        for side in ("taker", "maker"):
            fin, fout = step.get(side + "_fee_in"), step.get(side + "_fee_out")
            if fin is None and fout is None:
                continue
            if not isinstance(fin, dict) or not isinstance(fout, dict):
                self.fail(seq, "order_submit", f"{base}.{side}_fee", "both objects or both null",
                          f"in={type(fin).__name__} out={type(fout).__name__}")
                continue
            self.check_fee(seq, side + "_fee", fin, fout, f"{base}.{side}_fee")

    def check_order_submit(self, seq, kernel):
        self.check_risk(seq, _obj(kernel, "risk_in", "kernel"), _obj(kernel, "risk_out", "kernel"))
        steps = _need(kernel, "match_steps", "kernel")
        if not isinstance(steps, list):
            raise FieldError("kernel.match_steps must be a list")
        for i, step in enumerate(steps):
            self.check_match_step(seq, i, step)

    def check_order_cancel(self, seq, kernel):
        k = self.k
        tin, tout = _obj(kernel, "trans_in", "kernel"), _obj(kernel, "trans_out", "kernel")
        self.bump("order_transition")
        c = "trans_in"
        req = k.CairnxTypesOrderTransitionInput(
            current=self.enum(k.CairnxTypesOrderStatus, _int(tin, "current", c), c + ".current"),
            cancel_requested=_bool(tin, "cancel_requested", c), liquidate_requested=_bool(tin, "liquidate_requested", c),
            remaining_qty=_int(tin, "remaining_qty", c))
        self.compare_out(seq, "order_cancel", "trans_out", k.cairnx_matching_step_order_lifecycle(req), tout, TRANS_FIELDS)

    def check_market_tick(self, seq, kernel):
        self.bump("circuit")
        out = self.k.cairnx_risk_evaluate_circuit_breaker(_int(kernel, "price_shock_bps", "kernel"), _bool(kernel, "manual_halt", "kernel"))
        self.eq(seq, "market_tick", "kernel.circuit_state", int(out), _int(kernel, "circuit_state", "kernel"))

    def check_funding_settle(self, seq, kernel):
        k = self.k
        entries = _need(kernel, "entries", "kernel")
        if not isinstance(entries, list):
            raise FieldError("kernel.entries must be a list")
        for i, entry in enumerate(entries):
            base = f"kernel.entries[{i}]"
            if not isinstance(entry, dict):
                raise FieldError(base + " must be an object")
            fin = _obj(entry, "in", base)
            self.bump("funding")
            c = base + ".in"
            out = k.cairnx_fees_calc_funding_payment(k.CairnxTypesFundingInput(
                position_notional_cents=_int(fin, "position_notional_cents", c),
                funding_rate_bps=_int(fin, "funding_rate_bps", c), is_long=_bool(fin, "is_long", c)))
            self.eq(seq, "funding_settle", base + ".payment_cents", int(out), _int(entry, "payment_cents", base))

    def check_liquidation_sweep(self, seq, kernel):
        k = self.k
        plans = _need(kernel, "plans", "kernel")
        if not isinstance(plans, list):
            raise FieldError("kernel.plans must be a list")
        for i, plan in enumerate(plans):
            base = f"kernel.plans[{i}]"
            if not isinstance(plan, dict):
                raise FieldError(base + " must be an object")
            fin, fout = _obj(plan, "in", base), _obj(plan, "out", base)
            self.bump("liquidation")
            c = base + ".in"
            out = k.cairnx_liquidation_evaluate_liquidation(k.CairnxTypesLiquidationInput(
                equity_cents=_int(fin, "equity_cents", c), position_notional_cents=_int(fin, "position_notional_cents", c),
                insurance_fund_cents=_int(fin, "insurance_fund_cents", c), mark_price_cents=_int(fin, "mark_price_cents", c)))
            oc = base + ".out"
            self.compare_out(seq, "liquidation_sweep", oc, out, fout, LIQ_FIELDS)
            self.eq(seq, "liquidation_sweep", oc + ".adl_required", bool(out.adl_required), _bool(fout, "adl_required", oc))
            after = _int(fout, "insurance_after_cents", oc)
            if after < 0:
                self.fail(seq, "liquidation_sweep", oc + ".insurance_after_cents", ">= 0", after)

    def audit_text(self, text):
        handlers = {"order_submit": self.check_order_submit, "order_cancel": self.check_order_cancel,
                    "market_tick": self.check_market_tick, "funding_settle": self.check_funding_settle,
                    "liquidation_sweep": self.check_liquidation_sweep}
        for lineno, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            self.wal_records += 1
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                self.fail(None, "parse", f"line[{lineno}]", "valid JSON", str(exc))
                continue
            if not isinstance(rec, dict):
                self.fail(None, "parse", f"line[{lineno}]", "JSON object", type(rec).__name__)
                continue
            raw_seq = rec.get("seq")
            seq = raw_seq if isinstance(raw_seq, int) and not isinstance(raw_seq, bool) else lineno
            kind, kernel = rec.get("kind"), rec.get("kernel")
            if not isinstance(kind, str):
                self.fail(seq, "record", f"line[{lineno}].kind", "string", kind)
                continue
            if not isinstance(kernel, dict):
                self.fail(seq, kind, f"line[{lineno}].kernel", "object", type(kernel).__name__)
                continue
            handler = handlers.get(kind)
            if handler is None:
                self.fail(seq, kind, f"line[{lineno}].kind", "known kind", kind)
                continue
            try:
                handler(seq, kernel)
            except (FieldError, ValueError, TypeError, KeyError) as exc:
                self.fail(seq, kind, f"line[{lineno}].kernel", "valid kernel fields", str(exc))
        if self.wal_records == 0:
            self.fail(None, "wal", "wal_records", "> 0", 0)

    def summary(self):
        payload = {"ok": self.mismatch_count == 0, "mode": "audit", "language": "python",
                   "wal_records": self.wal_records, "kernel_checks": self.kernel_checks,
                   "mismatches": self.mismatch_count, "checks_by_op": dict(self.checks_by_op)}
        if self.details:
            payload["mismatch_details"] = list(self.details)
        return payload


# ---------------------------------------------------------------------------
# Live stress simulator (HTTP client)
# ---------------------------------------------------------------------------


class StressClient:
    def __init__(self, kernel, base_url):
        self.k = kernel
        self.base = base_url.rstrip("/")
        self.orders_sent = self.fills = self.checks_run = 0
        self.codes_seen = set()
        self.errors = []

    def _request(self, method, path, body=None):
        data = None if body is None else json.dumps(body).encode("utf-8")
        req = urllib.request.Request(self.base + path, data=data, method=method, headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                raw = resp.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as exc:
            raw = exc.read().decode("utf-8", errors="replace")
        except urllib.error.URLError as exc:
            raise RuntimeError(f"{method} {path} failed: {exc}") from exc
        if not raw.strip():
            return {}
        try:
            return json.loads(raw)
        except json.JSONDecodeError:
            return {"_raw": raw}

    def get(self, path):
        return self._request("GET", path)

    def post(self, path, body=None):
        return self._request("POST", path, body if body is not None else {})

    def expect(self, cond, msg):
        self.checks_run += 1
        if not cond:
            self.errors.append(msg)
        return bool(cond)

    def _walk_codes(self, value, out, depth=0):
        if depth > 8:
            return
        if isinstance(value, dict):
            for key in ("code", "reject_code"):
                code = value.get(key)
                if isinstance(code, int) and not isinstance(code, bool):
                    out.add(code)
            for val in value.values():
                self._walk_codes(val, out, depth + 1)
        elif isinstance(value, list):
            for val in value:
                self._walk_codes(val, out, depth + 1)

    def codes_of(self, resp):
        codes = set()
        self._walk_codes(resp, codes)
        return codes

    def record(self, resp):
        self.orders_sent += 1
        if not isinstance(resp, dict) or "_transport_error" in resp:
            detail = resp.get("_transport_error") if isinstance(resp, dict) else repr(resp)
            self.errors.append(f"order transport/response error: {detail}")
            return resp
        self.codes_seen.update(c for c in self.codes_of(resp) if c != 0)
        fills = resp.get("fills_count")
        if fills is None:
            steps = resp.get("match_steps") or []
            fills = sum(1 for s in steps if isinstance(s, dict) and isinstance(s.get("out"), dict) and int(s["out"].get("filled_qty") or 0) > 0)
        try:
            self.fills += int(fills or 0)
        except (TypeError, ValueError):
            pass
        return resp

    def post_order_raw(self, body):
        try:
            return self.post("/api/orders", body)
        except Exception as exc:  # noqa: BLE001 - reported as stress error
            return {"_transport_error": str(exc)}

    def submit(self, account_id, side, order_type, tif, qty, limit_price_cents, leverage=5,
               is_reduce_only=False, ttl_ms=60000, now_ms=None, expires_at_ms=None):
        body = {"account_id": account_id, "side": side, "order_type": order_type, "tif": tif, "qty": qty,
                "limit_price_cents": limit_price_cents, "leverage": leverage, "is_reduce_only": is_reduce_only, "ttl_ms": ttl_ms}
        if now_ms is not None:
            body["now_ms"] = now_ms
        if expires_at_ms is not None:
            body["expires_at_ms"] = expires_at_ms
        return self.record(self.post("/api/orders", body))


def _find_account(state, account_id):
    for acct in state.get("accounts") or []:
        if isinstance(acct, dict) and acct.get("id", acct.get("account_id")) == account_id:
            return acct
    return {}


def _circuit_state(payload):
    if not isinstance(payload, dict):
        return None
    market = payload.get("market")
    if isinstance(market, dict) and "circuit_state" in market:
        return market.get("circuit_state")
    return payload.get("circuit_state")


def _insurance_cents(state):
    if not isinstance(state, dict):
        return None
    if "insurance_fund_cents" in state:
        return state.get("insurance_fund_cents")
    for key in ("pools", "reconcile"):
        nested = state.get(key)
        if isinstance(nested, dict) and "insurance_fund_cents" in nested:
            return nested.get("insurance_fund_cents")
    return None


def _code_name(kernel, code):
    try:
        return kernel.CairnxTypesRejectCode(code).name
    except ValueError:
        return f"Code{code}"


def _filled_qty(resp):
    return sum(int((s.get("out") or {}).get("filled_qty") or 0) for s in (resp.get("match_steps") or []) if isinstance(s, dict))


def run_stress(kernel, url, orders):
    c = StressClient(kernel, url)

    # 1. Health + initial state.
    health, state = c.get("/api/health"), c.get("/api/state")
    c.expect(isinstance(health, dict), f"/api/health did not return an object: {health}")
    c.expect(isinstance(state, dict) and isinstance(state.get("accounts"), list), "/api/state missing accounts array")

    # 2a. Normal Limit GTC resting + crossing fills across accounts.
    r = c.submit("retail_alice", 0, 0, 0, 10, 68050, leverage=5)
    c.expect(int(r.get("fills_count") or 0) >= 1, f"alice crossing GTC limit did not fill: {r}")
    r = c.submit("hedger_carol", 1, 0, 0, 10, 67950, leverage=5)
    c.expect(int(r.get("fills_count") or 0) >= 1, f"carol crossing GTC limit did not fill: {r}")
    resting = c.submit("alpha_fund", 0, 0, 0, 5, 67800, leverage=2)
    resting_id = resting.get("order_id")
    c.expect(bool(resting_id), f"alpha resting GTC limit missing order_id: {resting}")
    c.expect(int(resting.get("fills_count") or 0) == 0 and resting.get("status", 1) == 1, f"resting GTC limit expected Open with no fill: {resting}")

    # 2b. Market order, IOC partial fill, FOK unfilled + filled.
    r = c.submit("alpha_fund", 0, 1, 0, 5, 0, leverage=5)
    c.expect(int(r.get("fills_count") or 0) >= 1, f"market buy did not fill: {r}")
    r = c.submit("hedger_carol", 1, 0, 1, 50, 67950, leverage=5)
    c.expect(0 < _filled_qty(r) < 50, f"IOC partial expected 0<filled<50: {r}")
    r = c.submit("retail_alice", 0, 0, 2, 30, 69000, leverage=1)
    c.expect(5 in c.codes_of(r) and int(r.get("fills_count") or 0) == 0, f"FOK unfilled expected FokUnfilled=5: {r}")
    r = c.submit("alpha_fund", 0, 0, 2, 5, 68100, leverage=5)
    c.expect(int(r.get("fills_count") or 0) >= 1, f"FOK filled expected a fill: {r}")

    # 2c. PostOnly crossing rejection + PostOnly resting acceptance.
    r = c.submit("retail_alice", 0, 0, 3, 5, 69000, leverage=5)
    c.expect(4 in c.codes_of(r) and int(r.get("fills_count") or 0) == 0, f"PostOnly cross expected PostOnlyCross=4: {r}")
    r = c.submit("hedger_carol", 1, 0, 3, 5, 69000, leverage=5)
    c.expect(int(r.get("fills_count") or 0) == 0 and r.get("status", 1) == 1, f"PostOnly resting expected Open: {r}")

    # 2d. Self-trade prevention: maker_desk crosses its own resting ask.
    r = c.submit("maker_desk", 0, 0, 0, 5, 68050, leverage=5)
    c.expect(3 in c.codes_of(r) and int(r.get("fills_count") or 0) == 0, f"self-trade expected SelfTrade=3: {r}")

    # 2e. Quote TTL expiry (expires_at_ms <= now_ms).
    now_ms = int(time.time() * 1000)
    r = c.submit("retail_alice", 0, 0, 0, 5, 67900, leverage=5, now_ms=now_ms, expires_at_ms=now_ms - 1)
    c.expect(2 in c.codes_of(r), f"expired quote expected QuoteExpired=2: {r}")

    # 2f. Leverage exceeded: 20x on a $68k notional bracket capped at 10x.
    r = c.submit("alpha_fund", 0, 0, 0, 100, 68050, leverage=20)
    c.expect(7 in c.codes_of(r), f"leverage exceeded expected LeverageExceeded=7: {r}")

    # 2g. Insufficient margin: Alice attempts a $500,000 notional order.
    r = c.submit("retail_alice", 0, 0, 0, 100, 500000, leverage=1)
    c.expect(6 in c.codes_of(r), f"insufficient margin expected InsufficientMargin=6: {r}")

    # 2h. Cancel + double-cancel absorbing terminal state (InvalidTransition=9).
    cancel_path = f"/api/orders/{resting_id}/cancel"
    r1 = c.post(cancel_path, {"account_id": "alpha_fund"})
    r2 = c.post(cancel_path, {"account_id": "alpha_fund"})
    c.codes_seen.update(code for code in (c.codes_of(r1) | c.codes_of(r2)) if code != 0)
    c.expect(r1.get("ok") is not False and 9 not in c.codes_of(r1), f"first cancel failed: {r1}")
    c.expect(9 in c.codes_of(r2) or r2.get("ok") is False, f"double cancel expected InvalidTransition=9: {r2}")

    # 2i. Whale small PostOnly quote (rests, does not disturb long position).
    r = c.submit("whale_bob", 0, 0, 3, 1, 67500, leverage=1)
    c.expect(int(r.get("fills_count") or 0) == 0, f"whale PostOnly expected no fill: {r}")

    # 2j. Bulk deterministic randomized burst (mixed sequential + concurrent).
    rng = random.Random(42)
    accounts = ["maker_desk", "alpha_fund", "retail_alice", "hedger_carol"]
    burst = []
    for _ in range(max(0, orders)):
        order_type = 1 if rng.random() < 0.12 else 0
        burst.append({"account_id": rng.choice(accounts), "side": rng.randint(0, 1), "order_type": order_type,
                      "tif": rng.choice([0, 0, 0, 1, 2, 3]), "qty": rng.randint(1, 25),
                      "limit_price_cents": 0 if order_type == 1 else 68000 + rng.randint(-300, 300),
                      "leverage": rng.randint(1, 10), "is_reduce_only": rng.random() < 0.05, "ttl_ms": 60000})
    for i in range(max(1, orders // 50)):
        burst.append({"account_id": "whale_bob", "side": 1, "order_type": 0, "tif": 0, "qty": 1,
                      "limit_price_cents": 70000 + i, "leverage": 1, "is_reduce_only": True, "ttl_ms": 60000})
    split = int(len(burst) * 0.7)
    for body in burst[:split]:
        c.record(c.post_order_raw(body))
    if burst[split:]:
        with ThreadPoolExecutor(max_workers=8) as pool:
            for resp in pool.map(c.post_order_raw, burst[split:]):
                c.record(resp)

    # 3. -6% SoftThrottle: reject non-reduce-only, allow reduce-only.
    tick = c.post("/api/market/tick", {"shock_bps": -600})
    st = c.get("/api/state")
    circuit = _circuit_state(st) if _circuit_state(st) is not None else _circuit_state(tick)
    c.expect(circuit == 1, f"-6% tick expected SoftThrottle circuit_state=1, got {circuit}")
    r = c.submit("retail_alice", 0, 0, 0, 2, 67500, leverage=5)
    c.expect(1 in c.codes_of(r) and int(r.get("fills_count") or 0) == 0, f"SoftThrottle must reject non-reduce-only with CircuitHalted=1: {r}")
    r = c.submit("whale_bob", 1, 0, 0, 1, 70000, leverage=1, is_reduce_only=True)
    c.expect(int(r.get("fills_count") or 0) == 0 and r.get("ok") is not False and all(code == 0 for code in c.codes_of(r)),
             f"SoftThrottle must allow reduce-only order: {r}")

    # 4. -12% Flash Crash -> HardHalt rejects all orders.
    tick = c.post("/api/market/tick", {"shock_bps": -1200})
    st = c.get("/api/state")
    circuit = _circuit_state(st) if _circuit_state(st) is not None else _circuit_state(tick)
    c.expect(circuit == 2, f"-12% tick expected HardHalt circuit_state=2, got {circuit}")
    r = c.submit("alpha_fund", 0, 0, 0, 1, 60000, leverage=1)
    c.expect(1 in c.codes_of(r) and int(r.get("fills_count") or 0) == 0, f"HardHalt must reject with CircuitHalted=1: {r}")

    # 5. Liquidation sweep: whale_bob must be liquidated; insurance fund stays solvent.
    before = c.get("/api/state")
    whale_before = _find_account(before, "whale_bob").get("position_qty")
    sweep = c.post("/api/liquidations/sweep", {})
    after = c.get("/api/state")
    whale_after = _find_account(after, "whale_bob").get("position_qty")
    c.expect(isinstance(whale_before, int) and isinstance(whale_after, int) and abs(whale_after) < abs(whale_before),
             f"whale_bob was not liquidated: before={whale_before} after={whale_after} sweep={sweep}")
    insurance = _insurance_cents(after)
    c.expect(isinstance(insurance, int) and not isinstance(insurance, bool) and insurance >= 0,
             f"insurance_fund_cents must be >= 0 after sweep, got {insurance}")

    # 6. Funding settlement, circuit reset, and reconciliation.
    c.post("/api/funding/settle", {"funding_rate_bps": 25})
    c.post("/api/market/circuit", {"manual_halt": False, "reset_shock": True})
    st = c.get("/api/state")
    circuit = _circuit_state(st)
    if circuit is not None:
        c.expect(circuit == 0, f"circuit reset expected circuit_state=0, got {circuit}")
    rec = c.get("/api/audit/reconcile")
    penny = rec.get("penny_conserved")
    if penny is None:
        penny = (rec.get("drift_cents") == 0 and rec.get("current_system_cents") is not None
                 and rec.get("current_system_cents") == rec.get("initial_system_cents"))
    c.expect(penny is True, f"penny_conserved must be true: {rec}")
    c.expect(rec.get("drift_cents") == 0, f"drift_cents must be 0: {rec}")
    c.expect(rec.get("net_open_interest") == 0, f"net_open_interest must be 0: {rec}")

    missing = sorted(REQUIRED_STRESS_CODES - c.codes_seen)
    c.expect(not missing, f"stress did not exercise reject codes {missing}; seen={sorted(c.codes_seen)}")
    c.expect(c.fills > 0, "stress produced zero fills")

    return {"ok": not c.errors, "mode": "stress", "language": "python", "orders_sent": c.orders_sent,
            "fills": c.fills, "reject_codes_seen": sorted(_code_name(kernel, code) for code in c.codes_seen),
            "penny_conserved": bool(penny), "drift_cents": rec.get("drift_cents"),
            "net_open_interest": rec.get("net_open_interest"), "wal_seq": rec.get("wal_seq"),
            "checks_run": c.checks_run, "errors": c.errors}


def main(argv=None):
    parser = argparse.ArgumentParser(description="CairnX Exchange independent Python WAL auditor & load simulator")
    parser.add_argument("--mode", choices=["stress", "audit"], default="audit")
    parser.add_argument("--kernel-dir", default="../../cairn-out")
    parser.add_argument("--wal", default="/tmp/cairnx.wal.jsonl")
    parser.add_argument("--url", default="http://127.0.0.1:18080")
    parser.add_argument("--orders", type=int, default=250)
    args = parser.parse_args(argv)

    kernel = load_kernel(args.kernel_dir)
    if args.mode == "audit":
        try:
            raw = Path(args.wal).read_bytes().decode("utf-8", errors="replace")
        except OSError as exc:
            print(json.dumps({"ok": False, "mode": "audit", "language": "python", "wal_records": 0, "kernel_checks": 0,
                              "mismatches": 1, "checks_by_op": {key: 0 for key in OP_KEYS},
                              "mismatch_details": [f"cannot read WAL {args.wal}: {exc}"]}, indent=2))
            return 1
        audit = WalAudit(kernel)
        audit.audit_text(raw)
        payload = audit.summary()
        print(json.dumps(payload, indent=2))
        return 0 if payload["ok"] else 1

    try:
        payload = run_stress(kernel, args.url, args.orders)
    except Exception as exc:  # noqa: BLE001 - surfaced in structured summary
        payload = {"ok": False, "mode": "stress", "language": "python", "error": f"{type(exc).__name__}: {exc}"}
    print(json.dumps(payload, indent=2))
    return 0 if payload.get("ok") else 1


if __name__ == "__main__":
    sys.exit(main())
