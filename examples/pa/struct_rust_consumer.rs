//! Cross-language product-struct golden-vector consumer for Cairn's PA C ABI.
//!
//! Driven entirely by `struct_golden_vectors.json` (schema
//! `cairn.struct_golden.v1`, the single source of truth for expected struct
//! fields). The `#[repr(C)]` mirrors below match the generated `cairn.h`
//! layout field-for-field, including the bool padding of `DecisionBadge`.
//!
//! This standalone binary is compiled by `tests/ffi_struct_golden.rs` against the
//! verified `libcairn.a` plus `struct_extern_impl.o`. It uses the same safe-fn
//! boundary pattern as `rust_consumer.rs`: the `unsafe extern "C"` block is the
//! only FFI boundary qualifier and every imported call is a safe call, so this
//! file contains no `unsafe` block.

use std::env;
use std::fs;
use std::process;

// ---- Minimal std-only JSON parser (sufficient for cairn.struct_golden.v1) ----

#[derive(Debug, Clone)]
enum Json {
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        if let Json::Obj(pairs) = self {
            pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v)
        } else {
            None
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(n) => Some(*n),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&Vec<Json>> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn new(text: &str) -> Self {
        Parser { chars: text.chars().collect(), pos: 0 }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.chars.get(self.pos).copied();
        if c.is_some() {
            self.pos += 1;
        }
        c
    }

    fn skip_ws(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse(&mut self) -> Result<Json, String> {
        self.skip_ws();
        let v = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.chars.len() {
            return Err(format!("trailing characters at {}", self.pos));
        }
        Ok(v)
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek() {
            Some('{') => self.parse_object(),
            Some('[') => self.parse_array(),
            Some('"') => Ok(Json::Str(self.parse_string()?)),
            Some('t') | Some('f') => self.parse_bool(),
            Some('n') => self.parse_null(),
            Some(c) if c == '-' || c.is_ascii_digit() => self.parse_number(),
            other => Err(format!("unexpected token at {}: {:?}", self.pos, other)),
        }
    }

    fn parse_object(&mut self) -> Result<Json, String> {
        self.bump(); // {
        let mut pairs = Vec::new();
        self.skip_ws();
        if self.peek() == Some('}') {
            self.bump();
            return Ok(Json::Obj(pairs));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some('"') {
                return Err(format!("expected string key at {}", self.pos));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.bump() != Some(':') {
                return Err(format!("expected ':' after key {key}"));
            }
            let val = self.parse_value()?;
            pairs.push((key, val));
            self.skip_ws();
            match self.bump() {
                Some(',') => continue,
                Some('}') => break,
                other => return Err(format!("expected ',' or '}}', got {:?}", other)),
            }
        }
        Ok(Json::Obj(pairs))
    }

    fn parse_array(&mut self) -> Result<Json, String> {
        self.bump(); // [
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(']') {
            self.bump();
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.bump() {
                Some(',') => continue,
                Some(']') => break,
                other => return Err(format!("expected ',' or ']', got {:?}", other)),
            }
        }
        Ok(Json::Arr(items))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.bump(); // opening quote
        let mut out = String::new();
        loop {
            match self.bump() {
                None => return Err("unterminated string".into()),
                Some('"') => break,
                Some('\\') => {
                    match self.bump() {
                        Some('"') => out.push('"'),
                        Some('\\') => out.push('\\'),
                        Some('/') => out.push('/'),
                        Some('b') => out.push('\u{0008}'),
                        Some('f') => out.push('\u{000C}'),
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            let mut code: u32 = 0;
                            for _ in 0..4 {
                                let c = self.bump().ok_or("bad \\u escape")?;
                                let d = c.to_digit(16).ok_or("bad hex digit in \\u")?;
                                code = code * 16 + d;
                            }
                            if let Some(ch) = char::from_u32(code) {
                                out.push(ch);
                            }
                        }
                        Some(other) => return Err(format!("bad escape \\{other}")),
                        None => return Err("unterminated string escape".into()),
                    }
                }
                Some(c) => out.push(c),
            }
        }
        Ok(out)
    }

    fn parse_bool(&mut self) -> Result<Json, String> {
        if self.chars[self.pos..].iter().collect::<String>().starts_with("true") {
            self.pos += 4;
            Ok(Json::Bool(true))
        } else if self.chars[self.pos..].iter().collect::<String>().starts_with("false") {
            self.pos += 5;
            Ok(Json::Bool(false))
        } else {
            Err(format!("invalid literal at {}", self.pos))
        }
    }

    fn parse_null(&mut self) -> Result<Json, String> {
        if self.chars[self.pos..].iter().collect::<String>().starts_with("null") {
            // This corpus has no null fields; reject it explicitly instead of
            // silently coercing it to a bool.
            Err("null values are not supported by the struct golden corpus".into())
        } else {
            Err(format!("invalid literal at {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some('-') {
            self.pos += 1;
        }
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        text.parse::<i64>().map(Json::Num).map_err(|e| format!("bad number {text}: {e}"))
    }
}

// ---- Golden corpus model ---------------------------------------------------

struct Vector {
    id: String,
    symbol: String,
    input: Vec<(String, Json)>,
    expected: Vec<(String, Json)>,
}

fn object_pairs<'a>(v: &'a Json, what: &str) -> Result<&'a Vec<(String, Json)>, String> {
    match v {
        Json::Obj(pairs) => Ok(pairs),
        _ => Err(format!("{what} must be a JSON object")),
    }
}

fn load_vectors(root: &Json) -> Result<Vec<Vector>, String> {
    let schema = root.get("schema").and_then(Json::as_str).unwrap_or("");
    if schema != "cairn.struct_golden.v1" {
        return Err(format!("unexpected schema {schema:?}; want cairn.struct_golden.v1"));
    }
    let arr = root
        .get("vectors")
        .and_then(Json::as_array)
        .ok_or("missing vectors array")?;
    let mut out = Vec::new();
    for item in arr {
        let id = item
            .get("id")
            .and_then(Json::as_str)
            .ok_or("vector missing id")?
            .to_string();
        let symbol = item
            .get("symbol")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("{id} missing symbol"))?
            .to_string();
        let input = object_pairs(
            item.get("input").ok_or_else(|| format!("{id} missing input"))?,
            &format!("{id} input"),
        )?
        .clone();
        let expected = object_pairs(
            item.get("expected").ok_or_else(|| format!("{id} missing expected"))?,
            &format!("{id} expected"),
        )?
        .clone();
        out.push(Vector { id, symbol, input, expected });
    }
    Ok(out)
}

// ---- #[repr(C)] mirrors of the generated cairn.h structs ------------------

#[repr(C)]
#[derive(Clone, Copy)]
struct DecisionBadge {
    allow: bool,
    code: i32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AuditRequest {
    risk: i32,
    tool_id: i32,
    allowed: bool,
    denied: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct GuardEnvelope {
    risk: i32,
    tool_id: i32,
    attempts: i32,
    budget_tag: i32,
    policy_code: i32,
}

// ---- C ABI declarations (signatures mirror cairn.h exactly) ----------------

unsafe extern "C" {
    safe fn cairn_pa_policy_struct__evaluate_request(req: AuditRequest) -> DecisionBadge;
    safe fn cairn_pa_policy_struct__normalize_envelope(env: GuardEnvelope) -> GuardEnvelope;
    safe fn cairn_pa_policy_struct__check_envelope(env: GuardEnvelope) -> GuardEnvelope;
    safe fn cairn_pa_policy_struct__dispatch_badge(req: AuditRequest) -> DecisionBadge;
}

fn field_json<'a>(fields: &'a [(String, Json)], name: &str) -> Result<&'a Json, String> {
    fields
        .iter()
        .find(|(k, _)| k == name)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing field {name}"))
}

fn i32_field(fields: &[(String, Json)], name: &str) -> Result<i32, String> {
    field_json(fields, name)?
        .as_i64()
        .map(|n| n as i32)
        .ok_or_else(|| format!("field {name} must be an integer"))
}

fn bool_field(fields: &[(String, Json)], name: &str) -> Result<bool, String> {
    field_json(fields, name)?
        .as_bool()
        .ok_or_else(|| format!("field {name} must be a bool"))
}

fn build_audit(fields: &[(String, Json)]) -> Result<AuditRequest, String> {
    Ok(AuditRequest {
        risk: i32_field(fields, "risk")?,
        tool_id: i32_field(fields, "tool_id")?,
        allowed: bool_field(fields, "allowed")?,
        denied: bool_field(fields, "denied")?,
    })
}

fn build_envelope(fields: &[(String, Json)]) -> Result<GuardEnvelope, String> {
    Ok(GuardEnvelope {
        risk: i32_field(fields, "risk")?,
        tool_id: i32_field(fields, "tool_id")?,
        attempts: i32_field(fields, "attempts")?,
        budget_tag: i32_field(fields, "budget_tag")?,
        policy_code: i32_field(fields, "policy_code")?,
    })
}

fn check_badge(got: DecisionBadge, expected: &[(String, Json)]) -> Result<(), String> {
    for (name, value) in expected {
        match name.as_str() {
            "allow" => {
                let want = value
                    .as_bool()
                    .ok_or_else(|| "expected allow must be bool".to_string())?;
                if got.allow != want {
                    return Err(format!("allow expected={want} actual={}", got.allow));
                }
            }
            "code" => {
                let want = value
                    .as_i64()
                    .ok_or_else(|| "expected code must be integer".to_string())?
                    as i32;
                if got.code != want {
                    return Err(format!("code expected={want} actual={}", got.code));
                }
            }
            other => return Err(format!("unknown DecisionBadge field `{other}`")),
        }
    }
    Ok(())
}

fn check_envelope(got: GuardEnvelope, expected: &[(String, Json)]) -> Result<(), String> {
    for (name, value) in expected {
        let want = value
            .as_i64()
            .ok_or_else(|| format!("expected {name} must be integer"))?
            as i32;
        let actual = match name.as_str() {
            "risk" => got.risk,
            "tool_id" => got.tool_id,
            "attempts" => got.attempts,
            "budget_tag" => got.budget_tag,
            "policy_code" => got.policy_code,
            other => return Err(format!("unknown GuardEnvelope field `{other}`")),
        };
        if actual != want {
            return Err(format!("{name} expected={want} actual={actual}"));
        }
    }
    Ok(())
}

/// Explicit per-vector marker anchors. tests/ffi_struct_golden.rs verifies every
/// JSON id appears here as `golden_struct:<id>`; adding a vector without an arm
/// fails the marker-coverage gate.
fn golden_marker(id: &str) -> &'static str {
    match id {
        "eval_req_low_allowed" => "golden_struct:eval_req_low_allowed",
        "eval_req_low_denied" => "golden_struct:eval_req_low_denied",
        "eval_req_medium_allowed" => "golden_struct:eval_req_medium_allowed",
        "eval_req_high_allowed" => "golden_struct:eval_req_high_allowed",
        "eval_req_low_not_allowed" => "golden_struct:eval_req_low_not_allowed",
        "eval_req_high_denied" => "golden_struct:eval_req_high_denied",
        "norm_env_steady" => "golden_struct:norm_env_steady",
        "norm_env_negative_attempts" => "golden_struct:norm_env_negative_attempts",
        "norm_env_zero" => "golden_struct:norm_env_zero",
        "norm_env_high_values" => "golden_struct:norm_env_high_values",
        "check_env_steady" => "golden_struct:check_env_steady",
        "check_env_clamp" => "golden_struct:check_env_clamp",
        "check_env_zero" => "golden_struct:check_env_zero",
        "dispatch_low_allowed" => "golden_struct:dispatch_low_allowed",
        "dispatch_denied" => "golden_struct:dispatch_denied",
        "dispatch_medium_pending" => "golden_struct:dispatch_medium_pending",
        other => panic!("struct_rust_consumer has no golden_struct marker for `{other}`"),
    }
}

fn run() -> Result<usize, String> {
    let path = env::args().nth(1).ok_or_else(|| {
        "usage: struct_rust_consumer <struct_golden_vectors.json>".to_string()
    })?;
    let text = fs::read_to_string(&path).map_err(|e| format!("failed to read {path}: {e}"))?;
    let root = Parser::new(&text).parse().map_err(|e| format!("parse JSON: {e}"))?;
    let vectors = load_vectors(&root)?;

    for v in &vectors {
        let marker = golden_marker(&v.id);
        match v.symbol.as_str() {
            "cairn_pa_policy_struct__evaluate_request" => {
                let req = build_audit(&v.input)?;
                let got = cairn_pa_policy_struct__evaluate_request(req);
                check_badge(got, &v.expected).map_err(|e| format!("{marker} FAIL {e}"))?;
            }
            "cairn_pa_policy_struct__dispatch_badge" => {
                let req = build_audit(&v.input)?;
                let got = cairn_pa_policy_struct__dispatch_badge(req);
                check_badge(got, &v.expected).map_err(|e| format!("{marker} FAIL {e}"))?;
            }
            "cairn_pa_policy_struct__normalize_envelope" => {
                let env = build_envelope(&v.input)?;
                let got = cairn_pa_policy_struct__normalize_envelope(env);
                check_envelope(got, &v.expected).map_err(|e| format!("{marker} FAIL {e}"))?;
            }
            "cairn_pa_policy_struct__check_envelope" => {
                let env = build_envelope(&v.input)?;
                let got = cairn_pa_policy_struct__check_envelope(env);
                check_envelope(got, &v.expected).map_err(|e| format!("{marker} FAIL {e}"))?;
            }
            other => return Err(format!("{marker} unknown cairn symbol {other}")),
        }
        println!("{marker} PASS");
    }
    Ok(vectors.len())
}

fn main() {
    match run() {
        Ok(count) => println!("RUST_CAIRN_STRUCT_FFI_OK {count}"),
        Err(e) => {
            eprintln!("{e}");
            process::exit(1);
        }
    }
}
