//! Lexer for Cairn (`.ca`) source files.

use crate::ast::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Int(u64),
    Int64(u64),
    Str(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Colon,
    Comma,
    Semi,
    DotDot,
    Pipe,
    Eq,
    EqEq,
    Bang,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Arrow,
    FatArrow,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn lex(src: &str) -> Result<Vec<Token>, String> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut out = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let span = Span { line, col };
        let two = if i + 1 < bytes.len() {
            Some((b, bytes[i + 1]))
        } else {
            None
        };
        if let Some(kind) = match two {
            Some((b'=', b'=')) => Some(TokenKind::EqEq),
            Some((b'!', b'=')) => Some(TokenKind::BangEq),
            Some((b'<', b'=')) => Some(TokenKind::Le),
            Some((b'>', b'=')) => Some(TokenKind::Ge),
            Some((b'&', b'&')) => Some(TokenKind::AndAnd),
            Some((b'|', b'|')) => Some(TokenKind::OrOr),
            Some((b'-', b'>')) => Some(TokenKind::Arrow),
            Some((b'=', b'>')) => Some(TokenKind::FatArrow),
            Some((b'.', b'.')) => Some(TokenKind::DotDot),
            _ => None,
        } {
            out.push(Token { kind, span });
            i += 2;
            col += 2;
            continue;
        }
        if let Some(kind) = match b {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b':' => Some(TokenKind::Colon),
            b',' => Some(TokenKind::Comma),
            b';' => Some(TokenKind::Semi),
            b'|' => Some(TokenKind::Pipe),
            b'=' => Some(TokenKind::Eq),
            b'!' => Some(TokenKind::Bang),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            _ => None,
        } {
            out.push(Token { kind, span });
            i += 1;
            col += 1;
            continue;
        }
        if b == b'"' {
            i += 1;
            col += 1;
            let start = i;
            while i < bytes.len() && bytes[i] != b'"' {
                let ch = src[i..].chars().next().expect("valid UTF-8 char boundary");
                if ch == '\n' {
                    return Err(format!("{line}:{col}: unterminated string literal"));
                }
                if (ch as u32) < 0x20 || ch as u32 == 0x7f {
                    return Err(format!(
                        "{line}:{col}: raw ASCII control character (0x{:02x}) in string literal",
                        ch as u32
                    ));
                }
                i += ch.len_utf8();
                col += 1;
            }
            if i >= bytes.len() {
                return Err(format!("{line}:{col}: unterminated string literal"));
            }
            let s = src[start..i].to_string();
            i += 1;
            col += 1;
            out.push(Token {
                kind: TokenKind::Str(s),
                span,
            });
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            let is_hex = b == b'0'
                && i + 1 < bytes.len()
                && matches!(bytes[i + 1], b'x' | b'X');
            let mut digits = String::new();
            if is_hex {
                i += 2;
                col += 2;
                if i >= bytes.len() || !bytes[i].is_ascii_hexdigit() {
                    let msg = if bytes.get(i) == Some(&b'_') {
                        format!(
                            "{line}:{col}: invalid numeric literal underscore placement: `_` must separate two hex digits"
                        )
                    } else {
                        format!(
                            "{}:{}: invalid hex literal: expected hex digit after `0x`",
                            span.line, span.col
                        )
                    };
                    return Err(msg);
                }
                while i < bytes.len() {
                    let c = bytes[i];
                    if c.is_ascii_hexdigit() {
                        digits.push(c as char);
                        i += 1;
                        col += 1;
                    } else if c == b'_' {
                        if i + 1 >= bytes.len() || !bytes[i + 1].is_ascii_hexdigit() {
                            return Err(format!(
                                "{line}:{col}: invalid numeric literal underscore placement: `_` must separate two hex digits"
                            ));
                        }
                        i += 1;
                        col += 1;
                    } else {
                        break;
                    }
                }
            } else {
                while i < bytes.len() {
                    let c = bytes[i];
                    if c.is_ascii_digit() {
                        digits.push(c as char);
                        i += 1;
                        col += 1;
                    } else if c == b'_' {
                        if i + 1 >= bytes.len() || !bytes[i + 1].is_ascii_digit() {
                            return Err(format!(
                                "{line}:{col}: invalid numeric literal underscore placement: `_` must separate two digits"
                            ));
                        }
                        i += 1;
                        col += 1;
                    } else {
                        break;
                    }
                }
            }
            let raw = &src[start..i];
            let val: u64 = u64::from_str_radix(&digits, if is_hex { 16 } else { 10 })
                .map_err(|_| format!("{}:{}: invalid integer `{raw}`", span.line, span.col))?;
            let is_i64_suffix = i + 3 <= bytes.len()
                && &bytes[i..i + 3] == b"i64"
                && !(i + 3 < bytes.len()
                    && (bytes[i + 3].is_ascii_alphanumeric() || bytes[i + 3] == b'_'));
            if is_i64_suffix {
                i += 3;
                col += 3;
                if is_hex && val > i64::MAX as u64 {
                    out.push(Token {
                        kind: TokenKind::Minus,
                        span,
                    });
                    out.push(Token {
                        kind: TokenKind::Int64(val.wrapping_neg()),
                        span,
                    });
                } else {
                    out.push(Token {
                        kind: TokenKind::Int64(val),
                        span,
                    });
                }
            } else if is_hex && val > u64::from(u32::MAX) {
                return Err(format!(
                    "{}:{}: hex i32 literal `{raw}` exceeds 32-bit range (add `i64` suffix)",
                    span.line, span.col
                ));
            } else if is_hex && val > i32::MAX as u64 {
                out.push(Token {
                    kind: TokenKind::Minus,
                    span,
                });
                out.push(Token {
                    kind: TokenKind::Int(u64::from((val as u32).wrapping_neg())),
                    span,
                });
            } else {
                out.push(Token {
                    kind: TokenKind::Int(val),
                    span,
                });
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
                col += 1;
            }
            let ident = src[start..i].to_string();
            if ident.ends_with('.') || ident.contains("..") {
                return Err(format!(
                    "{}:{}: malformed path `{ident}`",
                    span.line, span.col
                ));
            }
            out.push(Token {
                kind: TokenKind::Ident(ident),
                span,
            });
            continue;
        }
        return Err(format!(
            "{}:{}: unexpected character `{}`",
            span.line, span.col, b as char
        ));
    }

    out.push(Token {
        kind: TokenKind::Eof,
        span: Span { line, col },
    });
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i64_suffix_boundaries() {
        let ok = lex("42i64").expect("valid i64 literal");
        assert_eq!(
            ok,
            vec![
                Token {
                    kind: TokenKind::Int64(42),
                    span: Span { line: 1, col: 1 },
                },
                Token {
                    kind: TokenKind::Eof,
                    span: Span { line: 1, col: 6 },
                },
            ]
        );

        for (src, tail) in [("42i64x", "i64x"), ("42i64_", "i64_")] {
            let tokens = lex(src).expect("int followed by ident");
            assert_eq!(tokens[0].kind, TokenKind::Int(42));
            assert_eq!(tokens[1].kind, TokenKind::Ident(tail.to_string()));
            assert_eq!(tokens[1].span, Span { line: 1, col: 3 });
        }
    }

    #[test]
    fn numeric_literal_underscore_separators() {
        let ok = lex("1_000_000 300_000i64 700_000_000_000_000_000i64 -2_147_483_648 x")
            .expect("valid underscored decimal literals");
        assert_eq!(ok[0].kind, TokenKind::Int(1_000_000));
        assert_eq!(ok[1].kind, TokenKind::Int64(300_000));
        assert_eq!(ok[2].kind, TokenKind::Int64(700_000_000_000_000_000));
        assert_eq!(ok[3].kind, TokenKind::Minus);
        assert_eq!(ok[4].kind, TokenKind::Int(2_147_483_648));
        assert_eq!(ok[5].kind, TokenKind::Ident("x".to_string()));
        assert_eq!(ok[5].span, Span { line: 1, col: 64 });

        let min = lex("-9_223_372_036_854_775_808i64").expect("MIN literal with underscores");
        assert_eq!(min[0].kind, TokenKind::Minus);
        assert_eq!(min[1].kind, TokenKind::Int64(9_223_372_036_854_775_808));
        assert_eq!(min[2].kind, TokenKind::Eof);

        for bad in ["1__0", "1_", "1_i64", "0_x"] {
            let err = lex(bad).expect_err("malformed numeric underscore must fail");
            assert!(
                err.contains("1:") && err.contains("invalid numeric literal underscore placement"),
                "unexpected error for {bad:?}: {err}"
            );
        }
    }

    #[test]
    fn string_rejects_raw_control_chars_and_unterminated() {
        for ctrl in ['\0', '\t', '\r', '\x1f', '\x7f'] {
            let src = format!("\"a{ctrl}b\"");
            let err = lex(&src).expect_err("control char must fail");
            assert!(
                err.contains("1:3:") && err.contains("raw ASCII control character"),
                "unexpected error for 0x{:02x}: {err}",
                ctrl as u32
            );
        }

        for src in ["\"unterminated\n", "\"unterminated"] {
            let err = lex(src).expect_err("unterminated string must fail");
            assert!(
                err.contains("1:14:") && err.contains("unterminated string literal"),
                "unexpected error for {src:?}: {err}"
            );
        }
    }

    #[test]
    fn dotted_paths_valid_and_malformed() {
        let ok = lex("a.b.c").expect("valid dotted path");
        assert_eq!(ok[0].kind, TokenKind::Ident("a.b.c".to_string()));

        for bad in ["a.", "a..b"] {
            let err = lex(bad).expect_err("malformed path must fail");
            assert!(
                err.contains("1:1:") && err.contains("malformed path"),
                "unexpected error for {bad:?}: {err}"
            );
        }
    }

    #[test]
    fn utf8_spans_count_scalar_values_in_comments_and_strings() {
        let tokens = lex("// café 🚀\n  \"a🦀b\" x").expect("valid UTF-8 comment and string");
        assert_eq!(
            tokens[0],
            Token {
                kind: TokenKind::Str("a🦀b".to_string()),
                span: Span { line: 2, col: 3 },
            }
        );
        assert_eq!(
            tokens[1],
            Token {
                kind: TokenKind::Ident("x".to_string()),
                span: Span { line: 2, col: 9 },
            }
        );

        let eof_comment = lex("// café 🚀").expect("comment at EOF without newline");
        assert_eq!(eof_comment.last().unwrap().kind, TokenKind::Eof);
    }

    #[test]
    fn integer_overflow_returns_clean_error() {
        let err = lex("99999999999999999999999").expect_err("u64 overflow must fail");
        assert!(
            err.contains("1:1:") && err.contains("invalid integer"),
            "{err}"
        );
    }
}
