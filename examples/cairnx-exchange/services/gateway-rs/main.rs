#![forbid(unsafe_code)]
// CairnX Exchange — Independent Rust WAL & Proof Verifier CLI.
// Pure std only, zero external crates. Re-executes every kernel decision in the
// Go engine's JSONL WAL through the Cairn-generated Rust kernel and checks
// bit-for-bit equality.

extern crate cairn_verified;

use cairn_verified::{
    cairnx_fees_calc_fee_split, cairnx_fees_calc_funding_payment, cairnx_liquidation_evaluate_liquidation,
    cairnx_matching_execute_fill_step, cairnx_matching_step_order_lifecycle, cairnx_risk_assess_order_risk,
    cairnx_risk_evaluate_circuit_breaker, CairnxTypesCircuitState, CairnxTypesFeeInput, CairnxTypesFundingInput,
    CairnxTypesLiquidationInput, CairnxTypesMatchStepInput, CairnxTypesOrderSide, CairnxTypesOrderStatus,
    CairnxTypesOrderTransitionInput, CairnxTypesOrderType, CairnxTypesRiskCheckInput, CairnxTypesTimeInForce,
    CairnxTypesVipTier,
};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process;

const OP_KEYS: [&str; 8] = [
    "risk_assess", "match_step", "taker_fee", "maker_fee", "order_transition", "circuit", "funding", "liquidation",
];
const MAX_DETAILS: usize = 25;

// ---------------------------------------------------------------------------
// Minimal zero-dependency JSON parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn obj(&self) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self { JsonVal::Obj(map) => Ok(map), _ => Err("expected JSON object".to_string()) }
    }
    fn arr(&self) -> Result<&Vec<JsonVal>, String> {
        match self { JsonVal::Arr(items) => Ok(items), _ => Err("expected JSON array".to_string()) }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self { Self { bytes: src.as_bytes(), pos: 0 } }

    fn parse(mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let value = self.value()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing characters at byte {}", self.pos));
        }
        Ok(value)
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\n' | b'\r' | b'\t')) { self.pos += 1; }
    }

    fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }

    fn value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => { self.literal("null")?; Ok(JsonVal::Null) }
            Some(b't') => { self.literal("true")?; Ok(JsonVal::Bool(true)) }
            Some(b'f') => { self.literal("false")?; Ok(JsonVal::Bool(false)) }
            Some(b'"') => Ok(JsonVal::Str(self.string()?)),
            Some(b'[') => self.array(),
            Some(b'{') => self.object(),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(c) => Err(format!("unexpected byte {:?} at {}", c as char, self.pos)),
            None => Err("unexpected end of JSON".to_string()),
        }
    }

    fn literal(&mut self, lit: &str) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit.as_bytes()) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid literal at byte {}", self.pos))
        }
    }

    fn string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening quote
        let mut out = String::new();
        while let Some(b) = self.peek() {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.bytes.get(self.pos).ok_or("unterminated escape")?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let cp = self.hex4()?;
                            if (0xD800..=0xDBFF).contains(&cp) {
                                if self.peek() != Some(b'\\') || self.bytes.get(self.pos + 1) != Some(&b'u') {
                                    return Err("unpaired high surrogate".to_string());
                                }
                                self.pos += 2;
                                let low = self.hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err("invalid low surrogate".to_string());
                                }
                                let ch = char::from_u32(0x10000 + ((cp - 0xD800) << 10) + (low - 0xDC00))
                                    .ok_or("invalid unicode scalar")?;
                                out.push(ch);
                            } else {
                                out.push(char::from_u32(cp).ok_or("invalid unicode escape")?);
                            }
                        }
                        _ => return Err(format!("invalid escape at byte {}", self.pos)),
                    }
                }
                c if c < 0x20 => return Err(format!("control char in string at byte {}", self.pos)),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let start = self.pos - 1;
                    let rest = std::str::from_utf8(&self.bytes[start..]).map_err(|_| "invalid utf-8 in string")?;
                    let ch = rest.chars().next().ok_or("invalid utf-8 in string")?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
        }
        Err("unterminated string".to_string())
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let end = self.pos + 4;
        if end > self.bytes.len() {
            return Err("truncated unicode escape".to_string());
        }
        let text = std::str::from_utf8(&self.bytes[self.pos..end]).map_err(|_| "invalid unicode escape")?;
        let value = u32::from_str_radix(text, 16).map_err(|_| "invalid unicode escape")?;
        self.pos = end;
        Ok(value)
    }

    fn number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') { self.pos += 1; }
        let int_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) { self.pos += 1; }
        if self.pos == int_start {
            return Err(format!("invalid number at byte {}", start));
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) { self.pos += 1; }
            if self.pos == frac_start {
                return Err(format!("invalid number fraction at byte {}", start));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) { self.pos += 1; }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) { self.pos += 1; }
            if self.pos == exp_start {
                return Err(format!("invalid number exponent at byte {}", start));
            }
        }
        let text = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "invalid number")?;
        if is_float {
            let value: f64 = text.parse().map_err(|_| format!("invalid number {} at byte {}", text, start))?;
            if !value.is_finite() || value.fract() != 0.0 || value < (i64::MIN as f64) || value > (i64::MAX as f64) {
                return Err(format!("non-integer number {} at byte {}", text, start));
            }
            Ok(JsonVal::Int(value as i64))
        } else {
            let value: i64 = text.parse().map_err(|_| format!("integer out of range {} at byte {}", text, start))?;
            Ok(JsonVal::Int(value))
        }
    }

    fn array(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') { self.pos += 1; return Ok(JsonVal::Arr(items)); }
        loop {
            items.push(self.value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => { self.pos += 1; self.skip_ws(); }
                Some(b']') => { self.pos += 1; return Ok(JsonVal::Arr(items)); }
                _ => return Err(format!("expected ',' or ']' at byte {}", self.pos)),
            }
        }
    }

    fn object(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') { self.pos += 1; return Ok(JsonVal::Obj(map)); }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object key at byte {}", self.pos));
            }
            let key = self.string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at byte {}", self.pos));
            }
            self.pos += 1;
            let value = self.value()?;
            map.insert(key, value);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => { self.pos += 1; return Ok(JsonVal::Obj(map)); }
                _ => return Err(format!("expected ',' or '}}' at byte {}", self.pos)),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// JSON accessors + enum converters
// ---------------------------------------------------------------------------

fn field<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a JsonVal, String> {
    obj.get(key).ok_or_else(|| format!("missing field '{}'", key))
}

fn as_i64(val: &JsonVal) -> Result<i64, String> {
    match val { JsonVal::Int(n) => Ok(*n), _ => Err("expected integer".to_string()) }
}
fn as_bool(val: &JsonVal) -> Result<bool, String> {
    match val { JsonVal::Bool(b) => Ok(*b), _ => Err("expected boolean".to_string()) }
}
fn as_str(val: &JsonVal) -> Result<&str, String> {
    match val { JsonVal::Str(s) => Ok(s.as_str()), _ => Err("expected string".to_string()) }
}
fn get_i64(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<i64, String> { as_i64(field(obj, key)?) }
fn get_i32(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<i32, String> {
    let n = get_i64(obj, key)?;
    i32::try_from(n).map_err(|_| format!("integer {} out of i32 range", n))
}
fn get_bool(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<bool, String> { as_bool(field(obj, key)?) }
fn get_obj<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a BTreeMap<String, JsonVal>, String> {
    field(obj, key)?.obj()
}
fn get_arr<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a Vec<JsonVal>, String> {
    field(obj, key)?.arr()
}
fn enum_i32(v: i64, what: &str) -> Result<i32, String> {
    i32::try_from(v).map_err(|_| format!("{} out of range: {}", what, v))
}
macro_rules! enum_getter {
    ($name:ident, $ty:ident, $label:expr) => {
        fn $name(v: i64) -> Result<$ty, String> {
            $ty::from_i32(enum_i32(v, $label)?).ok_or_else(|| format!("invalid {}: {}", $label, v))
        }
    };
}
enum_getter!(vip_tier, CairnxTypesVipTier, "vip");
enum_getter!(circuit_state, CairnxTypesCircuitState, "circuit");
enum_getter!(order_side, CairnxTypesOrderSide, "side");
enum_getter!(order_type, CairnxTypesOrderType, "order_type");
enum_getter!(time_in_force, CairnxTypesTimeInForce, "tif");
enum_getter!(order_status, CairnxTypesOrderStatus, "status");

// ---------------------------------------------------------------------------
// WAL audit state + comparisons
// ---------------------------------------------------------------------------

struct Audit {
    wal_records: u64,
    kernel_checks: u64,
    checks_by_op: BTreeMap<String, u64>,
    mismatch_count: u64,
    details: Vec<String>,
}

impl Audit {
    fn new() -> Self {
        let checks_by_op = OP_KEYS.iter().map(|k| (k.to_string(), 0)).collect();
        Self { wal_records: 0, kernel_checks: 0, checks_by_op, mismatch_count: 0, details: Vec::new() }
    }
    fn bump(&mut self, op: &str) {
        *self.checks_by_op.entry(op.to_string()).or_insert(0) += 1;
        self.kernel_checks += 1;
    }
    fn fail(&mut self, seq: Option<i64>, kind: &str, path: &str, expected: String, actual: String) {
        self.mismatch_count += 1;
        if self.details.len() < MAX_DETAILS {
            let seq_text = seq.map(|s| s.to_string()).unwrap_or_else(|| "?".to_string());
            self.details.push(format!(
                "seq={} kind={} path={} expected={} actual={}", seq_text, kind, path, expected, actual
            ));
        }
    }
}

fn expect_i64(audit: &mut Audit, seq: Option<i64>, kind: &str, path: &str, expected: i64, actual: i64) {
    if expected != actual { audit.fail(seq, kind, path, expected.to_string(), actual.to_string()); }
}
fn expect_bool(audit: &mut Audit, seq: Option<i64>, kind: &str, path: &str, expected: bool, actual: bool) {
    if expected != actual { audit.fail(seq, kind, path, expected.to_string(), actual.to_string()); }
}
fn expect_many(audit: &mut Audit, seq: Option<i64>, kind: &str, base: &str, pairs: &[(&str, i64, i64)]) {
    for (name, expected, actual) in pairs {
        expect_i64(audit, seq, kind, &format!("{}.{}", base, name), *expected, *actual);
    }
}

// ---------------------------------------------------------------------------
// Per-operation kernel re-execution
// ---------------------------------------------------------------------------

fn audit_risk(audit: &mut Audit, seq: Option<i64>,
    input: &BTreeMap<String, JsonVal>, output: &BTreeMap<String, JsonVal>) -> Result<(), String> {
    audit.bump("risk_assess");
    let req = CairnxTypesRiskCheckInput {
        now_ms: get_i64(input, "now_ms")?, expires_at_ms: get_i64(input, "expires_at_ms")?,
        equity_cents: get_i64(input, "equity_cents")?, used_margin_cents: get_i64(input, "used_margin_cents")?,
        order_notional_cents: get_i64(input, "order_notional_cents")?,
        requested_leverage: get_i32(input, "requested_leverage")?,
        vip: vip_tier(get_i64(input, "vip")?)?, is_maker: get_bool(input, "is_maker")?,
        circuit: circuit_state(get_i64(input, "circuit")?)?, is_reduce_only: get_bool(input, "is_reduce_only")?,
    };
    let out = cairnx_risk_assess_order_risk(req);
    expect_many(audit, seq, "order_submit", "risk_out", &[
        ("code", i64::from(out.code.as_i32()), get_i64(output, "code")?),
        ("init_margin_cents", out.init_margin_cents, get_i64(output, "init_margin_cents")?),
        ("maint_margin_cents", out.maint_margin_cents, get_i64(output, "maint_margin_cents")?),
        ("est_fee_cents", out.est_fee_cents, get_i64(output, "est_fee_cents")?),
        ("free_margin_after_cents", out.free_margin_after_cents, get_i64(output, "free_margin_after_cents")?),
    ]);
    Ok(())
}

fn audit_fee_split(audit: &mut Audit, seq: Option<i64>, op: &str, ctx: &str,
    input: &BTreeMap<String, JsonVal>, output: &BTreeMap<String, JsonVal>) -> Result<(), String> {
    audit.bump(op);
    let req = CairnxTypesFeeInput {
        gross_cents: get_i64(input, "gross_cents")?, vip: vip_tier(get_i64(input, "vip")?)?,
        is_maker: get_bool(input, "is_maker")?, has_referrer: get_bool(input, "has_referrer")?,
    };
    let out = cairnx_fees_calc_fee_split(req);
    let total = get_i64(output, "total_fee_cents")?;
    let proto = get_i64(output, "protocol_fee_cents")?;
    let referrer = get_i64(output, "referrer_fee_cents")?;
    let net = get_i64(output, "net_cents")?;
    let base = format!("{}.out", ctx);
    expect_many(audit, seq, "order_submit", &base, &[
        ("code", i64::from(out.code.as_i32()), get_i64(output, "code")?),
        ("total_fee_cents", out.total_fee_cents, total),
        ("protocol_fee_cents", out.protocol_fee_cents, proto),
        ("referrer_fee_cents", out.referrer_fee_cents, referrer),
        ("net_cents", out.net_cents, net),
    ]);
    let gross = req.gross_cents;
    if gross > 0 {
        if proto.checked_add(referrer) != Some(total) || total.checked_add(net) != Some(gross) {
            audit.fail(
                seq, "order_submit", &format!("{}.conservation", base),
                format!("proto+ref==total({}) && total+net==gross({})", total, gross),
                format!("total={} proto={} ref={} net={}", total, proto, referrer, net),
            );
        }
    } else if total != 0 || proto != 0 || referrer != 0 || net != 0 {
        audit.fail(
            seq, "order_submit", &format!("{}.conservation", base),
            "all zeros for non-positive gross".to_string(),
            format!("total={} proto={} ref={} net={}", total, proto, referrer, net),
        );
    }
    Ok(())
}

fn audit_match_step(audit: &mut Audit, seq: Option<i64>, base: &str,
    input: &BTreeMap<String, JsonVal>, output: &BTreeMap<String, JsonVal>) -> Result<(), String> {
    audit.bump("match_step");
    let req = CairnxTypesMatchStepInput {
        side: order_side(get_i64(input, "side")?)?, order_type: order_type(get_i64(input, "order_type")?)?,
        tif: time_in_force(get_i64(input, "tif")?)?, order_qty: get_i32(input, "order_qty")?,
        available_qty: get_i32(input, "available_qty")?, limit_price_cents: get_i64(input, "limit_price_cents")?,
        best_opposite_cents: get_i64(input, "best_opposite_cents")?, same_owner: get_bool(input, "same_owner")?,
        vip: vip_tier(get_i64(input, "vip")?)?, has_referrer: get_bool(input, "has_referrer")?,
        circuit: circuit_state(get_i64(input, "circuit")?)?,
    };
    let out = cairnx_matching_execute_fill_step(req);
    expect_many(audit, seq, "order_submit", &format!("{}.out", base), &[
        ("code", i64::from(out.code.as_i32()), get_i64(output, "code")?),
        ("status", i64::from(out.status.as_i32()), get_i64(output, "status")?),
        ("filled_qty", i64::from(out.filled_qty), get_i64(output, "filled_qty")?),
        ("remaining_qty", i64::from(out.remaining_qty), get_i64(output, "remaining_qty")?),
        ("exec_price_cents", out.exec_price_cents, get_i64(output, "exec_price_cents")?),
        ("gross_notional_cents", out.gross_notional_cents, get_i64(output, "gross_notional_cents")?),
        ("fee_cents", out.fee_cents, get_i64(output, "fee_cents")?),
    ]);
    Ok(())
}

fn audit_order_submit(audit: &mut Audit, seq: Option<i64>, kernel: &JsonVal) -> Result<(), String> {
    let k = kernel.obj()?;
    audit_risk(audit, seq, get_obj(k, "risk_in")?, get_obj(k, "risk_out")?)?;
    for (i, step_val) in get_arr(k, "match_steps")?.iter().enumerate() {
        let res = (|| -> Result<(), String> {
            let step = step_val.obj()?;
            let base = format!("match_steps[{}]", i);
            audit_match_step(audit, seq, &base, get_obj(step, "in")?, get_obj(step, "out")?)?;
            for (side, op) in [("taker", "taker_fee"), ("maker", "maker_fee")] {
                let in_key = format!("{}_fee_in", side);
                let out_key = format!("{}_fee_out", side);
                let present = |key: &str| step.get(key).map(|v| !matches!(v, JsonVal::Null)).unwrap_or(false);
                match (present(&in_key), present(&out_key)) {
                    (true, true) => {
                        let fin = step.get(&in_key).ok_or_else(|| format!("missing {}", in_key))?.obj()?;
                        let fout = step.get(&out_key).ok_or_else(|| format!("missing {}", out_key))?.obj()?;
                        audit_fee_split(audit, seq, op, &format!("{}.{}_fee", base, side), fin, fout)?;
                    }
                    (false, false) => {}
                    _ => audit.fail(
                        seq, "order_submit", &format!("{}.{}_fee", base, side),
                        "both objects or both null".to_string(),
                        format!("in_present={} out_present={}", present(&in_key), present(&out_key)),
                    ),
                }
            }
            Ok(())
        })();
        if let Err(e) = res {
            return Err(format!("match_steps[{}]: {}", i, e));
        }
    }
    Ok(())
}

fn audit_order_cancel(audit: &mut Audit, seq: Option<i64>, kernel: &JsonVal) -> Result<(), String> {
    let k = kernel.obj()?;
    let tin = get_obj(k, "trans_in")?;
    let tout = get_obj(k, "trans_out")?;
    audit.bump("order_transition");
    let out = cairnx_matching_step_order_lifecycle(CairnxTypesOrderTransitionInput {
        current: order_status(get_i64(tin, "current")?)?, cancel_requested: get_bool(tin, "cancel_requested")?,
        liquidate_requested: get_bool(tin, "liquidate_requested")?, remaining_qty: get_i32(tin, "remaining_qty")?,
    });
    expect_many(audit, seq, "order_cancel", "trans_out", &[
        ("code", i64::from(out.code.as_i32()), get_i64(tout, "code")?),
        ("next_status", i64::from(out.next_status.as_i32()), get_i64(tout, "next_status")?),
        ("remaining_qty", i64::from(out.remaining_qty), get_i64(tout, "remaining_qty")?),
    ]);
    Ok(())
}

fn audit_market_tick(audit: &mut Audit, seq: Option<i64>, kernel: &JsonVal) -> Result<(), String> {
    let k = kernel.obj()?;
    audit.bump("circuit");
    let out = cairnx_risk_evaluate_circuit_breaker(get_i32(k, "price_shock_bps")?, get_bool(k, "manual_halt")?);
    expect_i64(audit, seq, "market_tick", "kernel.circuit_state", i64::from(out.as_i32()), get_i64(k, "circuit_state")?);
    Ok(())
}

fn audit_funding_settle(audit: &mut Audit, seq: Option<i64>, kernel: &JsonVal) -> Result<(), String> {
    let k = kernel.obj()?;
    for (i, entry_val) in get_arr(k, "entries")?.iter().enumerate() {
        let res = (|| -> Result<(), String> {
            let entry = entry_val.obj()?;
            let input = get_obj(entry, "in")?;
            audit.bump("funding");
            let out = cairnx_fees_calc_funding_payment(CairnxTypesFundingInput {
                position_notional_cents: get_i64(input, "position_notional_cents")?,
                funding_rate_bps: get_i32(input, "funding_rate_bps")?, is_long: get_bool(input, "is_long")?,
            });
            expect_i64(
                audit, seq, "funding_settle", &format!("kernel.entries[{}].payment_cents", i),
                out, get_i64(entry, "payment_cents")?,
            );
            Ok(())
        })();
        if let Err(e) = res {
            return Err(format!("entries[{}]: {}", i, e));
        }
    }
    Ok(())
}

fn audit_liquidation_sweep(audit: &mut Audit, seq: Option<i64>, kernel: &JsonVal) -> Result<(), String> {
    let k = kernel.obj()?;
    for (i, plan_val) in get_arr(k, "plans")?.iter().enumerate() {
        let res = (|| -> Result<(), String> {
            let plan = plan_val.obj()?;
            let input = get_obj(plan, "in")?;
            let output = get_obj(plan, "out")?;
            audit.bump("liquidation");
            let out = cairnx_liquidation_evaluate_liquidation(CairnxTypesLiquidationInput {
                equity_cents: get_i64(input, "equity_cents")?,
                position_notional_cents: get_i64(input, "position_notional_cents")?,
                insurance_fund_cents: get_i64(input, "insurance_fund_cents")?,
                mark_price_cents: get_i64(input, "mark_price_cents")?,
            });
            let ctx = format!("kernel.plans[{}].out", i);
            let after = get_i64(output, "insurance_after_cents")?;
            expect_many(audit, seq, "liquidation_sweep", &ctx, &[
                ("stage", i64::from(out.stage.as_i32()), get_i64(output, "stage")?),
                ("maint_margin_cents", out.maint_margin_cents, get_i64(output, "maint_margin_cents")?),
                ("close_pct", i64::from(out.close_pct), get_i64(output, "close_pct")?),
                ("insurance_draw_cents", out.insurance_draw_cents, get_i64(output, "insurance_draw_cents")?),
                ("insurance_after_cents", out.insurance_after_cents, after),
            ]);
            expect_bool(
                audit, seq, "liquidation_sweep", &format!("{}.adl_required", ctx),
                out.adl_required, get_bool(output, "adl_required")?,
            );
            if after < 0 {
                audit.fail(
                    seq, "liquidation_sweep", &format!("{}.insurance_after_cents", ctx),
                    ">= 0".to_string(), after.to_string(),
                );
            }
            Ok(())
        })();
        if let Err(e) = res {
            return Err(format!("plans[{}]: {}", i, e));
        }
    }
    Ok(())
}

fn audit_record(audit: &mut Audit, rec: &JsonVal) {
    let obj = match rec.obj() {
        Ok(o) => o,
        Err(e) => { audit.fail(None, "record", "record", "JSON object".to_string(), e); return; }
    };
    let seq = match obj.get("seq") { Some(JsonVal::Int(n)) => Some(*n), _ => None };
    let kind = match obj.get("kind") {
        Some(JsonVal::Str(s)) => s.as_str(),
        _ => {
            audit.fail(seq, "record", "kind", "string".to_string(), "missing or non-string".to_string());
            return;
        }
    };
    let kernel = match obj.get("kernel") {
        Some(v) => v,
        None => { audit.fail(seq, kind, "kernel", "object".to_string(), "missing".to_string()); return; }
    };
    let result = match kind {
        "order_submit" => audit_order_submit(audit, seq, kernel),
        "order_cancel" => audit_order_cancel(audit, seq, kernel),
        "market_tick" => audit_market_tick(audit, seq, kernel),
        "funding_settle" => audit_funding_settle(audit, seq, kernel),
        "liquidation_sweep" => audit_liquidation_sweep(audit, seq, kernel),
        other => Err(format!("unknown kind '{}'", other)),
    };
    if let Err(e) = result {
        audit.fail(seq, kind, "kernel", "valid kernel fields".to_string(), e);
    }
}

// ---------------------------------------------------------------------------
// Proof verification + output
// ---------------------------------------------------------------------------

fn load_proof_ir(path: &str) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("cannot read {}: {}", path, e))?;
    let text = String::from_utf8_lossy(&bytes);
    let value = Parser::new(&text).parse().map_err(|e| format!("JSON parse error: {}", e))?;
    let obj = value.obj().map_err(|e| format!("root: {}", e))?;
    let schema = as_str(field(obj, "schema").map_err(|e| format!("schema: {}", e))?)
        .map_err(|e| format!("schema: {}", e))?;
    if schema != "cairn.proof.v1" {
        return Err(format!("unexpected schema '{}'", schema));
    }
    let cases = get_i64(obj, "verified_cases").map_err(|e| format!("verified_cases: {}", e))?;
    if cases <= 0 {
        return Err(format!("verified_cases must be > 0, got {}", cases));
    }
    let extract = |key: &str| match obj.get(key) {
        Some(JsonVal::Str(s)) => Some(s.clone()),
        _ => None,
    };
    let ir = extract("ir_sha256")
        .or_else(|| extract("canonical_ir_sha256"))
        .ok_or_else(|| "missing ir_sha256/canonical_ir_sha256".to_string())?;
    if ir.is_empty() {
        return Err("ir_sha256 is empty".to_string());
    }
    Ok(ir)
}

fn verify_proof(audit: &mut Audit, path: &str) -> Option<String> {
    match load_proof_ir(path) {
        Ok(ir) => Some(ir),
        Err(e) => {
            audit.fail(None, "proof", "proof", "valid cairn.proof.v1".to_string(), e);
            None
        }
    }
}

fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn render_summary(audit: &Audit, proof_ir: Option<&str>) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"ok\": {},\n", audit.mismatch_count == 0));
    out.push_str("  \"language\": \"rust\",\n");
    out.push_str(&format!("  \"wal_records\": {},\n", audit.wal_records));
    out.push_str(&format!("  \"kernel_checks\": {},\n", audit.kernel_checks));
    out.push_str(&format!("  \"mismatches\": {},\n", audit.mismatch_count));
    match proof_ir {
        Some(ir) => out.push_str(&format!("  \"proof_ir_sha256\": {},\n", json_string(ir))),
        None => out.push_str("  \"proof_ir_sha256\": null,\n"),
    }
    out.push_str("  \"checks_by_op\": {");
    let pairs: Vec<String> = audit.checks_by_op.iter()
        .map(|(k, v)| format!("{}: {}", json_string(k), v)).collect();
    out.push_str(&pairs.join(", "));
    out.push('}');
    if !audit.details.is_empty() {
        let details: Vec<String> = audit.details.iter().map(|d| json_string(d)).collect();
        out.push_str(&format!(",\n  \"mismatch_details\": [{}]", details.join(", ")));
    }
    out.push_str("\n}");
    out
}

fn usage() -> ! {
    eprintln!("usage: cairnx-verifier --wal <path> [--proof <cairn.proof.json>]");
    process::exit(2);
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut wal_path: Option<String> = None;
    let mut proof_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--wal" | "--proof" => {
                let flag = args[i].clone();
                if i + 1 >= args.len() {
                    eprintln!("error: {} requires a path", flag);
                    usage();
                }
                i += 1;
                if flag == "--wal" { wal_path = Some(args[i].clone()); } else { proof_path = Some(args[i].clone()); }
            }
            "-h" | "--help" => usage(),
            other => { eprintln!("error: unknown argument '{}'", other); usage(); }
        }
        i += 1;
    }
    let wal_path = match wal_path { Some(path) => path, None => usage() };

    let mut audit = Audit::new();
    let proof_ir = match &proof_path {
        Some(path) => verify_proof(&mut audit, path),
        None => None,
    };

    let wal_bytes = match fs::read(&wal_path) {
        Ok(bytes) => bytes,
        Err(e) => { eprintln!("error: cannot read WAL {}: {}", wal_path, e); process::exit(2); }
    };
    let wal_text = String::from_utf8_lossy(&wal_bytes);
    for (idx, line) in wal_text.split('\n').enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        audit.wal_records += 1;
        match Parser::new(trimmed).parse() {
            Ok(value) => audit_record(&mut audit, &value),
            Err(e) => audit.fail(None, "parse", &format!("line[{}]", idx + 1), "valid JSON".to_string(), e),
        }
    }
    if audit.wal_records == 0 {
        audit.fail(None, "wal", "wal_records", "> 0".to_string(), "0".to_string());
    }

    println!("{}", render_summary(&audit, proof_ir.as_deref()));
    process::exit(if audit.mismatch_count == 0 { 0 } else { 1 });
}
