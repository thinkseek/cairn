//! Cross-language golden-vector consumer for Cairn's PA C ABI.
//!
//! This standalone binary is driven entirely by `golden_vectors.json` (the single
//! source of truth for expected discriminants). It links the verified
//! `libcairn.a` plus `examples/pa/extern_impl.c` and asserts every vector.
//!
//! FFI safety note: Rust 1.95 supports the `safe fn` qualifier inside an
//! `unsafe extern "C"` block. The `unsafe` qualifier marks the foreign boundary
//! declaration only; every imported call is a *safe* call, so the assertion
//! logic below contains no `unsafe` block and no `unsafe fn`. This file is a
//! standalone `rustc` target (not a Cargo target), so the crate-level
//! `unsafe_code = "forbid"` lint does not apply to it; the only `unsafe` token
//! is the required extern-block boundary qualifier.

use std::env;
use std::fs;
use std::process;

// ---- Minimal std-only JSON parser (sufficient for cairn.golden.v1) ---------

#[derive(Debug, Clone)]
enum Json {
    Null,
    Bool(#[allow(dead_code)] bool),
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
            self.pos += 4;
            Ok(Json::Null)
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

// ---- Golden vector model ---------------------------------------------------

struct Arg {
    ty: String,
    value: i64,
}

struct Vector {
    id: String,
    symbol: String,
    args: Vec<Arg>,
    expected: i64,
}

fn load_vectors(root: &Json) -> Result<Vec<Vector>, String> {
    let schema = root.get("schema").and_then(Json::as_str).unwrap_or("");
    if schema != "cairn.golden.v1" {
        return Err(format!("unexpected schema {schema:?}; want cairn.golden.v1"));
    }
    let arr = root.get("vectors").and_then(Json::as_array).ok_or("missing vectors array")?;
    let mut out = Vec::new();
    for item in arr {
        let id = item.get("id").and_then(Json::as_str).ok_or("vector missing id")?.to_string();
        let symbol = item
            .get("symbol")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("{id} missing symbol"))?
            .to_string();
        let expected = item
            .get("expected")
            .and_then(Json::as_i64)
            .ok_or_else(|| format!("{id} missing expected"))?;
        let mut args = Vec::new();
        if let Some(arg_arr) = item.get("args").and_then(Json::as_array) {
            for a in arg_arr {
                let ty = a.get("ty").and_then(Json::as_str).unwrap_or("i32").to_string();
                let value = a.get("value").and_then(Json::as_i64).ok_or_else(|| {
                    format!("{id} arg missing value")
                })?;
                args.push(Arg { ty, value });
            }
        }
        out.push(Vector { id, symbol, args, expected });
    }
    Ok(out)
}

// ---- C ABI declarations (verified cairn.h discriminants) ---------------------
//
// `safe fn` makes each call safe at the call site; the `unsafe extern` block is
// the single trusted-FFI boundary. The signatures mirror cairn.h exactly.

unsafe extern "C" {
    safe fn cairn_pa_approval__evaluate(
        risk: i32,
        denied_match: bool,
        allowed_match: bool,
    ) -> i32;
    safe fn cairn_pa_approval__decide(
        state: i32,
        decision: i32,
        expired: bool,
    ) -> i32;
    safe fn cairn_pa_guard__step(
        guard: i32,
        action: i32,
        req_state: i32,
        same_id: bool,
        blank_id: bool,
    ) -> i32;
    safe fn cairn_pa_tools__dispatch(
        risk: i32,
        denied_match: bool,
        allowed_match: bool,
        tool_id: i32,
    ) -> i32;
}

fn i32_arg(args: &[Arg], idx: usize) -> Result<i32, String> {
    let arg = args.get(idx).ok_or_else(|| format!("missing arg #{idx}"))?;
    if arg.ty == "bool" {
        return Err(format!("arg #{idx} is bool but the ABI slot is integer"));
    }
    Ok(arg.value as i32)
}

fn bool_arg(args: &[Arg], idx: usize) -> Result<bool, String> {
    let arg = args.get(idx).ok_or_else(|| format!("missing arg #{idx}"))?;
    if arg.ty != "bool" {
        return Err(format!("arg #{idx} must be `bool`, got `{}`", arg.ty));
    }
    Ok(arg.value != 0)
}

/// Dispatch one JSON vector to its public `cairn_*` symbol. All expected values
/// remain in the JSON file; this only maps the symbol name to its ABI signature.
fn call_symbol(symbol: &str, args: &[Arg]) -> Result<i32, String> {
    match symbol {
        "cairn_pa_approval__evaluate" => Ok(cairn_pa_approval__evaluate(
            i32_arg(args, 0)?,
            bool_arg(args, 1)?,
            bool_arg(args, 2)?,
        )),
        "cairn_pa_approval__decide" => Ok(cairn_pa_approval__decide(
            i32_arg(args, 0)?,
            i32_arg(args, 1)?,
            bool_arg(args, 2)?,
        )),
        "cairn_pa_guard__step" => Ok(cairn_pa_guard__step(
            i32_arg(args, 0)?,
            i32_arg(args, 1)?,
            i32_arg(args, 2)?,
            bool_arg(args, 3)?,
            bool_arg(args, 4)?,
        )),
        "cairn_pa_tools__dispatch" => Ok(cairn_pa_tools__dispatch(
            i32_arg(args, 0)?,
            bool_arg(args, 1)?,
            bool_arg(args, 2)?,
            i32_arg(args, 3)?,
        )),
        other => Err(format!("unknown cairn symbol {other}")),
    }
}

/// Explicit per-vector marker anchors. The marker-coverage test in
/// `tests/ffi_golden.rs` verifies every JSON id appears here as `golden:<id>`;
/// adding a vector to the JSON without an arm fails that gate.
fn golden_marker(id: &str) -> &'static str {
    match id {
        "eval_low_auto_allow" => "golden:eval_low_auto_allow",
        "eval_low_denied_match" => "golden:eval_low_denied_match",
        "eval_low_no_allowed_match" => "golden:eval_low_no_allowed_match",
        "eval_medium_allowed" => "golden:eval_medium_allowed",
        "eval_medium_denied" => "golden:eval_medium_denied",
        "eval_high_allowed" => "golden:eval_high_allowed",
        "eval_high_denied" => "golden:eval_high_denied",
        "eval_high_no_matches" => "golden:eval_high_no_matches",
        "decide_pending_approve" => "golden:decide_pending_approve",
        "decide_pending_deny" => "golden:decide_pending_deny",
        "decide_pending_expired" => "golden:decide_pending_expired",
        "decide_approved_sticky" => "golden:decide_approved_sticky",
        "decide_denied_sticky" => "golden:decide_denied_sticky",
        "decide_expired_sticky" => "golden:decide_expired_sticky",
        "guard_idle_begin" => "golden:guard_idle_begin",
        "guard_confirm_match" => "golden:guard_confirm_match",
        "guard_confirm_wrong_id" => "golden:guard_confirm_wrong_id",
        "guard_reset_from_confirming" => "golden:guard_reset_from_confirming",
        "guard_cancel_confirming" => "golden:guard_cancel_confirming",
        "guard_cancel_idle" => "golden:guard_cancel_idle",
        "guard_begin_blank_id" => "golden:guard_begin_blank_id",
        "guard_begin_wrong_req_state" => "golden:guard_begin_wrong_req_state",
        "guard_submitted_begin_same" => "golden:guard_submitted_begin_same",
        "guard_submitted_begin_diff_id" => "golden:guard_submitted_begin_diff_id",
        "dispatch_low_executed" => "golden:dispatch_low_executed",
        "dispatch_denied" => "golden:dispatch_denied",
        "dispatch_high_pending" => "golden:dispatch_high_pending",
        "dispatch_medium_pending" => "golden:dispatch_medium_pending",
        "dispatch_low_not_allowed" => "golden:dispatch_low_not_allowed",
        "dispatch_denied_high" => "golden:dispatch_denied_high",
        "dispatch_medium_no_match" => "golden:dispatch_medium_no_match",
        "dispatch_low_executed_negative_tool" => {
            "golden:dispatch_low_executed_negative_tool"
        }
        other => panic!("rust_consumer has no golden marker for vector `{other}`"),
    }
}

fn main() {
    let path = env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: rust_consumer <golden_vectors.json>");
        process::exit(2);
    });
    let text = fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("failed to read {path}: {e}");
        process::exit(2);
    });
    let root = Parser::new(&text).parse().unwrap_or_else(|e| {
        eprintln!("failed to parse golden JSON: {e}");
        process::exit(2);
    });
    let vectors = load_vectors(&root).unwrap_or_else(|e| {
        eprintln!("invalid golden vectors: {e}");
        process::exit(2);
    });

    for v in &vectors {
        let marker = golden_marker(&v.id);
        let actual = call_symbol(&v.symbol, &v.args).unwrap_or_else(|e| {
            eprintln!("{marker} ERROR {e}");
            process::exit(1);
        });
        if i64::from(actual) != v.expected {
            eprintln!(
                "{marker} FAIL expected={} actual={actual} symbol={}",
                v.expected, v.symbol
            );
            process::exit(1);
        }
        println!("{marker} PASS actual={actual}");
    }

    println!("RUST_CAIRN_FFI_OK {}", vectors.len());
}
