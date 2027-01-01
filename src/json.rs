//! Strict std-only JSON parser (integer-number subset) and deterministic serializer.

use std::collections::HashSet;
use std::fmt::Write;

const MAX_DEPTH: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(i64),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

pub fn parse(text: &str) -> Result<Json, String> {
    let mut p = Parser {
        text,
        bytes: text.as_bytes(),
        pos: 0,
    };
    p.skip_ws();
    let value = p.parse_value(0)?;
    p.skip_ws();
    if p.pos < p.bytes.len() {
        return Err(format!("trailing garbage at byte {}", p.pos));
    }
    Ok(value)
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        self.as_object()?
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    pub fn as_str(&self) -> Option<&str> {
        if let Self::String(s) = self {
            Some(s.as_str())
        } else {
            None
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        if let Self::Number(n) = self {
            u64::try_from(*n).ok()
        } else {
            None
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        if let Self::Array(items) = self {
            Some(items.as_slice())
        } else {
            None
        }
    }

    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        if let Self::Object(entries) = self {
            Some(entries.as_slice())
        } else {
            None
        }
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Number(n) => {
                let _ = write!(out, "{n}");
            }
            Self::String(s) => write_escaped_str(out, s),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Self::Object(entries) => {
                let mut sorted: Vec<&(String, Json)> = entries.iter().collect();
                sorted.sort_by(|a, b| a.0.cmp(&b.0));
                out.push('{');
                for (i, (k, v)) in sorted.into_iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped_str(out, k);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_escaped_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Parser<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn expect_literal(&mut self, lit: &str) -> Result<(), String> {
        if self.text[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("expected `{lit}` at byte {}", self.pos))
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > MAX_DEPTH {
            return Err(format!("nesting depth exceeds limit ({MAX_DEPTH})"));
        }
        match self.peek() {
            Some(b'n') => self.expect_literal("null").map(|()| Json::Null),
            Some(b't') => self.expect_literal("true").map(|()| Json::Bool(true)),
            Some(b'f') => self.expect_literal("false").map(|()| Json::Bool(false)),
            Some(b'"') => self.parse_string().map(Json::String),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'-' | b'0'..=b'9') => self.parse_number().map(Json::Number),
            Some(b) => Err(format!(
                "unexpected byte `{}` at byte {}",
                b as char, self.pos
            )),
            None => Err("unexpected end of JSON input".to_string()),
        }
    }

    fn parse_number(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(format!("leading zero in number at byte {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid number at byte {start}")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(format!("non-integer number at byte {start}"));
        }
        self.text[start..self.pos]
            .parse::<i64>()
            .map_err(|e| format!("invalid i64 at byte {start}: {e}"))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err("incomplete \\uXXXX escape".to_string());
        };
        if !slice.iter().all(|b| b.is_ascii_hexdigit()) {
            let shown = String::from_utf8_lossy(slice);
            return Err(format!(
                "invalid \\uXXXX escape `{shown}` at byte {}",
                self.pos
            ));
        }
        let hex = std::str::from_utf8(slice).expect("ASCII hex bytes are valid UTF-8");
        self.pos += 4;
        u16::from_str_radix(hex, 16).map_err(|e| format!("invalid \\uXXXX escape `{hex}`: {e}"))
    }

    fn parse_unicode_escape(&mut self) -> Result<char, String> {
        let first = self.parse_hex4()?;
        let cp = if (0xD800..=0xDBFF).contains(&first) {
            if !self.text[self.pos..].starts_with("\\u") {
                return Err(format!("unpaired high surrogate 0x{first:04x}"));
            }
            self.pos += 2;
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(format!(
                    "invalid low surrogate 0x{low:04x} after 0x{first:04x}"
                ));
            }
            0x10000 + (((first - 0xD800) as u32) << 10) + ((low - 0xDC00) as u32)
        } else if (0xDC00..=0xDFFF).contains(&first) {
            return Err(format!("unpaired low surrogate 0x{first:04x}"));
        } else {
            first as u32
        };
        char::from_u32(cp).ok_or_else(|| format!("invalid unicode scalar 0x{cp:x}"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!(
                    "unescaped control byte 0x{b:02x} at byte {}",
                    self.pos
                ));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated escape sequence".to_string())?;
                self.pos += 1;
                let ch = match esc {
                    b'"' => '"',
                    b'\\' => '\\',
                    b'/' => '/',
                    b'b' => '\u{0008}',
                    b'f' => '\u{000c}',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => self.parse_unicode_escape()?,
                    other => {
                        return Err(format!(
                            "invalid escape `\\{}` at byte {}",
                            other as char,
                            self.pos - 1
                        ));
                    }
                };
                out.push(ch);
            } else {
                let ch = self.text[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| "unexpected end of JSON string".to_string())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self, depth: usize) -> Result<Json, String> {
        if depth > MAX_DEPTH {
            return Err(format!("nesting depth exceeds limit ({MAX_DEPTH})"));
        }
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            self.skip_ws();
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<Json, String> {
        if depth > MAX_DEPTH {
            return Err(format!("nesting depth exceeds limit ({MAX_DEPTH})"));
        }
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        let mut seen = HashSet::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(entries));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object key string at byte {}", self.pos));
            }
            let key = self.parse_string()?;
            if !seen.insert(key.clone()) {
                return Err(format!("duplicate object key `{key}`"));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!(
                    "expected `:` after key `{key}` at byte {}",
                    self.pos
                ));
            }
            self.pos += 1;
            self.skip_ws();
            let val = self.parse_value(depth)?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(entries));
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.pos)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_unicode_escape_on_utf8_boundary_returns_clean_error() {
        for input in [r#""\u€€€""#, r#""\u€A""#, r#""\u-12""#, r#""\u{""#] {
            let err = parse(input).expect_err("malformed \\u escape must be rejected");
            assert!(
                err.contains("\\uXXXX escape"),
                "expected clean escape error for {input:?}, got: {err}"
            );
        }
        // Sanity check that valid escapes still decode.
        assert_eq!(
            parse(r#""\u0041\u2603""#).unwrap(),
            Json::String("A☃".to_string())
        );
    }

    #[test]
    fn depth_bound_allows_max_depth_and_rejects_max_depth_plus_one() {
        let max_empty_arr = format!("{}{}", "[".repeat(MAX_DEPTH), "]".repeat(MAX_DEPTH));
        assert!(parse(&max_empty_arr).is_ok());

        let max_scalar_arr = format!("{}0{}", "[".repeat(MAX_DEPTH), "]".repeat(MAX_DEPTH));
        assert!(parse(&max_scalar_arr).is_ok());

        let max_empty_obj = format!(
            "{}{{}}{}",
            "{\"a\":".repeat(MAX_DEPTH - 1),
            "}".repeat(MAX_DEPTH - 1)
        );
        assert!(parse(&max_empty_obj).is_ok());

        let max_scalar_obj = format!("{}1{}", "{\"a\":".repeat(MAX_DEPTH), "}".repeat(MAX_DEPTH));
        assert!(parse(&max_scalar_obj).is_ok());

        let over_empty_arr = format!("{}{}", "[".repeat(MAX_DEPTH + 1), "]".repeat(MAX_DEPTH + 1));
        let over_scalar_arr = format!(
            "{}0{}",
            "[".repeat(MAX_DEPTH + 1),
            "]".repeat(MAX_DEPTH + 1)
        );
        let over_empty_obj = format!(
            "{}{{}}{}",
            "{\"a\":".repeat(MAX_DEPTH),
            "}".repeat(MAX_DEPTH)
        );
        let over_scalar_obj = format!(
            "{}1{}",
            "{\"a\":".repeat(MAX_DEPTH + 1),
            "}".repeat(MAX_DEPTH + 1)
        );
        let unclosed_deep = "[".repeat(MAX_DEPTH * 4);

        for input in [
            over_empty_arr,
            over_scalar_arr,
            over_empty_obj,
            over_scalar_obj,
            unclosed_deep,
        ] {
            let err = parse(&input).expect_err("depth > MAX_DEPTH must fail cleanly");
            assert!(
                err.contains("nesting depth exceeds limit"),
                "expected nesting depth error, got: {err}"
            );
        }
    }

    #[test]
    fn surrogate_pairs_decode_and_reject_unpaired() {
        assert_eq!(
            parse(r#""\uD83D\uDE00""#).unwrap(),
            Json::String("😀".to_string())
        );
        assert_eq!(
            parse(r#""\ud800\udc00\udbff\udfff""#).unwrap(),
            Json::String("\u{10000}\u{10FFFF}".to_string())
        );

        for bad in [
            r#""\uD83D""#,
            r#""\uD83Da""#,
            r#""\uD83D\n""#,
            r#""\uD83D\u0041""#,
            r#""\uD83D\uD83D""#,
            r#""\uD83D\u12""#,
            r#""\uD83D\uZZZZ""#,
            r#"{"\uD83D\u0041":1}"#,
        ] {
            let err = parse(bad).expect_err("unpaired/invalid high surrogate must fail");
            assert!(
                err.contains("surrogate") || err.contains("\\uXXXX escape"),
                "unexpected error for {bad}: {err}"
            );
        }

        for bad in [r#""\uDE00""#, r#""\uDE00\uD83D""#, r#"{"\uDE00":1}"#] {
            let err = parse(bad).expect_err("unpaired low surrogate must fail");
            assert!(
                err.contains("unpaired low surrogate"),
                "unexpected error for {bad}: {err}"
            );
        }
    }

    #[test]
    fn strict_numbers_reject_leading_zeros_floats_exponents_and_overflow() {
        assert_eq!(parse("0").unwrap(), Json::Number(0));
        assert_eq!(parse("-0").unwrap(), Json::Number(0));

        for edge in [i64::MIN, i64::MAX] {
            let json = Json::Number(edge);
            let encoded = json.to_json();
            assert_eq!(encoded, edge.to_string());
            assert_eq!(parse(&encoded).unwrap(), json);
        }

        for bad_zero in ["00", "01", "-00", "-01"] {
            let err = parse(bad_zero).expect_err("leading zero must fail");
            assert!(err.contains("leading zero"), "got: {err}");
        }

        for bad_non_int in [
            "1.5", "0.5", "-1.0", "1.", "1e3", "1E3", "1e+3", "1e-3", "0e0",
        ] {
            let err = parse(bad_non_int).expect_err("non-integer must fail");
            assert!(err.contains("non-integer"), "got: {err}");
        }

        for bad_overflow in [
            "9223372036854775808",
            "-9223372036854775809",
            "99999999999999999999999999999",
        ] {
            let err = parse(bad_overflow).expect_err("i64 overflow must fail");
            assert!(err.contains("invalid i64"), "got: {err}");
        }

        for bad_syntax in ["-", "+1", "-a"] {
            assert!(parse(bad_syntax).is_err(), "{bad_syntax} must fail");
        }
    }

    #[test]
    fn strict_objects_reject_duplicates_and_canonicalize_sorted_keys() {
        for dup in [
            r#"{"a":1,"a":2}"#,
            r#"{"a":1,"\u0061":2}"#,
            r#"{"outer":{"k":1,"k":2}}"#,
        ] {
            let err = parse(dup).expect_err("duplicate object key must fail");
            assert!(err.contains("duplicate object key"), "got: {err}");
        }

        let input = r#"{"z":true,"a":null,"m":{"d":4,"b":[-1,0,1],"c":"hi"}}"#;
        let parsed = parse(input).unwrap();
        let canonical = parsed.to_json();
        assert_eq!(
            canonical,
            r#"{"a":null,"m":{"b":[-1,0,1],"c":"hi","d":4},"z":true}"#
        );

        let reparsed = parse(&canonical).unwrap();
        assert_eq!(reparsed.to_json(), canonical);
        assert_eq!(reparsed.get("z"), Some(&Json::Bool(true)));
        assert_eq!(
            reparsed
                .get("m")
                .and_then(|m| m.get("c"))
                .and_then(Json::as_str),
            Some("hi")
        );
    }

    #[test]
    fn control_bytes_escaped_in_to_json_and_unescaped_rejected_in_parse() {
        let mut all_ctrl = String::new();
        for b in 0x00u8..0x20 {
            all_ctrl.push(b as char);
        }
        all_ctrl.push_str("\\\"/\u{007f}😀");

        let obj = Json::Object(vec![(all_ctrl.clone(), Json::String(all_ctrl.clone()))]);
        let serialized = obj.to_json();
        assert!(
            serialized.bytes().all(|b| b >= 0x20),
            "serialized JSON must contain no raw control bytes: {serialized}"
        );
        for expected_esc in [
            r#"\b"#,
            r#"\t"#,
            r#"\n"#,
            r#"\f"#,
            r#"\r"#,
            r#"\u0000"#,
            r#"\u001f"#,
        ] {
            assert!(
                serialized.contains(expected_esc),
                "missing escape {expected_esc} in {serialized}"
            );
        }

        let round_tripped = parse(&serialized).unwrap();
        assert_eq!(round_tripped, obj);
        assert_eq!(round_tripped.to_json(), serialized);

        for b in 0x00u8..0x20 {
            let raw = format!("\"a{}b\"", b as char);
            let err = parse(&raw).expect_err("unescaped control byte must fail");
            assert!(err.contains("unescaped control byte"), "got: {err}");
        }
    }

    #[test]
    fn trailing_garbage_and_malformed_syntax_fail_cleanly() {
        for trailing in [
            "true false",
            "123 456",
            "{} []",
            "[]!",
            "\"ok\"x",
            "nullify",
        ] {
            let err = parse(trailing).expect_err("trailing garbage must fail");
            assert!(
                err.contains("trailing garbage"),
                "for {trailing:?}, got: {err}"
            );
        }

        for malformed in [
            "",
            "   \t\r\n ",
            "nul",
            "tru",
            "fals",
            "[1,]",
            "[1 2]",
            "[1",
            r#"{"a":1,}"#,
            r#"{"a" 1}"#,
            r#"{1:2}"#,
            r#"{"a":1 "b":2}"#,
            r#"{"a":1"#,
            r#""unterminated"#,
            r#""bad\x00""#,
            r#""trailing\"#,
        ] {
            assert!(parse(malformed).is_err(), "{malformed:?} must fail");
        }

        assert_eq!(Json::Number(-1).as_u64(), None);
        assert_eq!(Json::Number(42).as_u64(), Some(42));
        assert_eq!(Json::Array(vec![]).as_array().map(<[Json]>::len), Some(0));
    }
}
