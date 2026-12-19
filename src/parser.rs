//! Recursive descent parser for Cairn (`.ca`).

use crate::ast::*;
use crate::lexer::{Token, TokenKind, lex};

pub fn parse_unit(src: &str) -> Result<Unit, String> {
    let tokens = lex(src)?;
    let mut p = Parser { tokens, pos: 0 };
    p.parse_unit()
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.tokens[self.pos].kind
    }

    fn next(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn err(&self, msg: &str) -> String {
        let s = self.peek().span;
        format!("{}:{}: {msg}", s.line, s.col)
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Span, String> {
        if self.peek_kind() == expected {
            Ok(self.next().span)
        } else {
            Err(self.err(&format!(
                "expected `{expected:?}`, found `{:?}`",
                self.peek_kind()
            )))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), String> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) => {
                let span = self.next().span;
                Ok((s, span))
            }
            other => Err(self.err(&format!("expected identifier, found `{other:?}`"))),
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == kw) {
            self.next();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<Span, String> {
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == kw) {
            Ok(self.next().span)
        } else {
            Err(self.err(&format!(
                "expected keyword `{kw}`, found `{:?}`",
                self.peek_kind()
            )))
        }
    }

    fn parse_unit(&mut self) -> Result<Unit, String> {
        self.expect_kw("unit")?;
        let (name, _) = self.expect_ident()?;
        let (ver_tok, vspan) = self.expect_ident()?;
        let version = ver_tok
            .strip_prefix('v')
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or_else(|| {
                format!(
                    "{}:{}: expected version like `v1`, found `{ver_tok}`",
                    vspan.line, vspan.col
                )
            })?;

        let mut uses = Vec::new();
        while self.eat_kw("uses") {
            loop {
                let (u, _) = self.expect_ident()?;
                uses.push(u);
                if self.peek_kind() == &TokenKind::Comma {
                    self.next();
                } else {
                    break;
                }
            }
        }

        let mut types = Vec::new();
        let mut ops = Vec::new();
        while self.peek_kind() != &TokenKind::Eof {
            if self.eat_kw("type") {
                types.push(self.parse_type_decl()?);
            } else if self.eat_kw("op") {
                ops.push(self.parse_op_decl()?);
            } else {
                return Err(self.err(&format!(
                    "expected `type` or `op`, found `{:?}`",
                    self.peek_kind()
                )));
            }
        }

        Ok(Unit {
            name,
            version,
            uses,
            types,
            ops,
        })
    }

    fn parse_type_decl(&mut self) -> Result<TypeDecl, String> {
        let (name, span) = self.expect_ident()?;
        self.expect(&TokenKind::Eq)?;
        let mut variants = Vec::new();
        if self.peek_kind() == &TokenKind::Pipe {
            self.next();
        }
        loop {
            let (v, _) = self.expect_ident()?;
            variants.push(v);
            if self.peek_kind() == &TokenKind::Pipe {
                self.next();
            } else {
                break;
            }
        }
        Ok(TypeDecl {
            name,
            variants,
            span,
        })
    }

    fn parse_type_ref(&mut self) -> Result<TypeRef, String> {
        let (name, _) = self.expect_ident()?;
        Ok(match name.as_str() {
            "bool" => TypeRef::Bool,
            "i32" => TypeRef::I32,
            _ => TypeRef::Named(name),
        })
    }

    fn parse_op_decl(&mut self) -> Result<OpDecl, String> {
        let is_extern = self.eat_kw("extern");
        let extern_abi = if is_extern {
            match self.next().kind {
                TokenKind::Str(s) if s == "c" => Some(s),
                other => {
                    return Err(self.err(&format!(
                        "only `extern \"c\"` ABI is supported in v0.1, found `{other:?}`"
                    )));
                }
            }
        } else {
            None
        };

        let (name, span) = self.expect_ident()?;
        let extern_symbol = if extern_abi.is_some() && self.eat_kw("as") {
            match self.next().kind {
                TokenKind::Str(s) => Some(s),
                other => return Err(self.err(&format!("expected C symbol string, found `{other:?}`"))),
            }
        } else {
            None
        };

        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        if self.peek_kind() != &TokenKind::RParen {
            loop {
                let (pname, _) = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let ty = self.parse_type_ref()?;
                params.push(Param { name: pname, ty });
                if self.peek_kind() == &TokenKind::Comma {
                    self.next();
                    if self.peek_kind() == &TokenKind::RParen {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        self.expect(&TokenKind::Arrow)?;
        let ret = self.parse_type_ref()?;

        let mut budget: Option<Budget> = None;
        let mut traces = Vec::new();
        let mut rules = Vec::new();

        loop {
            if self.eat_kw("budget") {
                if budget.is_some() {
                    return Err(self.err("duplicate `budget` clause on op"));
                }
                budget = Some(self.parse_budget()?);
            } else if self.eat_kw("trace") {
                traces.extend(self.parse_trace_list()?);
            } else if self.eat_kw("rule") {
                rules.push(self.parse_rule()?);
            } else {
                break;
            }
        }

        let budget = budget.ok_or_else(|| {
            format!(
                "{}:{}: op `{name}` must declare `budget mem <= ..., steps <= ...`",
                span.line, span.col
            )
        })?;

        let body = if extern_abi.is_some() {
            if self.peek_kind() == &TokenKind::Semi {
                self.next();
            }
            OpBody::ExternC {
                symbol: extern_symbol.unwrap_or_else(|| name.clone()),
            }
        } else {
            let stmts = self.parse_block()?;
            OpBody::Native(stmts)
        };

        Ok(OpDecl {
            name,
            params,
            ret,
            budget,
            traces,
            rules,
            body,
            span,
        })
    }

    fn parse_budget(&mut self) -> Result<Budget, String> {
        self.expect_kw("mem")?;
        self.expect(&TokenKind::Le)?;
        let mem_bytes = self.parse_byte_qty()?;
        self.expect(&TokenKind::Comma)?;
        self.expect_kw("steps")?;
        self.expect(&TokenKind::Le)?;
        let steps = self.expect_u64()?;
        Ok(Budget { mem_bytes, steps })
    }

    fn parse_byte_qty(&mut self) -> Result<u64, String> {
        let base = self.expect_u64()?;
        if let TokenKind::Ident(u) = self.peek_kind().clone() {
            let mult = match u.as_str() {
                "B" => Some(1u64),
                "KiB" => Some(1024u64),
                "MiB" => Some(1024u64 * 1024u64),
                _ => None,
            };
            if let Some(m) = mult {
                self.next();
                return base
                    .checked_mul(m)
                    .ok_or_else(|| self.err("byte quantity overflow"));
            }
        }
        Ok(base)
    }

    fn expect_u64(&mut self) -> Result<u64, String> {
        match self.next().kind {
            TokenKind::Int(v) if v >= 0 => Ok(v as u64),
            other => Err(self.err(&format!(
                "expected non-negative integer, found `{other:?}`"
            ))),
        }
    }

    fn parse_trace_list(&mut self) -> Result<Vec<TraceClause>, String> {
        let mut out = Vec::new();
        loop {
            out.push(self.parse_trace_clause()?);
            if self.peek_kind() == &TokenKind::Comma {
                self.next();
            } else {
                break;
            }
        }
        Ok(out)
    }

    fn parse_trace_clause(&mut self) -> Result<TraceClause, String> {
        let span = self.peek().span;
        if self.eat_kw("forbid") {
            let (target, _) = self.expect_ident()?;
            return Ok(TraceClause::Forbid { target, span });
        }
        if self.eat_kw("require") {
            let (target, _) = self.expect_ident()?;
            return Ok(TraceClause::Require { target, span });
        }
        if self.eat_kw("when") {
            let cond = self.parse_expr()?;
            self.expect(&TokenKind::FatArrow)?;
            let clauses = if self.peek_kind() == &TokenKind::LParen {
                self.next();
                let list = self.parse_trace_list()?;
                self.expect(&TokenKind::RParen)?;
                list
            } else {
                vec![self.parse_trace_clause()?]
            };
            return Ok(TraceClause::When {
                cond,
                clauses,
                span,
            });
        }
        let (first, _) = self.expect_ident()?;
        self.expect(&TokenKind::Arrow)?;
        let (second, _) = self.expect_ident()?;
        Ok(TraceClause::Order {
            first,
            second,
            span,
        })
    }

    fn parse_rule(&mut self) -> Result<Rule, String> {
        let span = self.peek().span;
        self.expect_kw("when")?;
        let when = self.parse_expr()?;
        self.expect(&TokenKind::FatArrow)?;
        let assert = self.parse_expr()?;
        Ok(Rule { when, assert, span })
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek_kind() != &TokenKind::RBrace {
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, String> {
        let span = self.peek().span;
        if self.eat_kw("let") {
            let (name, _) = self.expect_ident()?;
            self.expect(&TokenKind::Colon)?;
            let ty = self.parse_type_ref()?;
            self.expect(&TokenKind::Eq)?;
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Let {
                name,
                ty,
                expr,
                span,
            });
        }
        if self.eat_kw("if") {
            let cond = self.parse_expr()?;
            let then_body = self.parse_block()?;
            let else_body = if self.eat_kw("else") {
                if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "if") {
                    vec![self.parse_stmt()?]
                } else {
                    self.parse_block()?
                }
            } else {
                Vec::new()
            };
            return Ok(Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            });
        }
        if self.eat_kw("return") {
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Return { expr, span });
        }
        Err(self.err(&format!(
            "expected statement (`let`, `if`, `return`), found `{:?}`",
            self.peek_kind()
        )))
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        while self.peek_kind() == &TokenKind::OrOr {
            self.next();
            let rhs = self.parse_and()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_cmp()?;
        while self.peek_kind() == &TokenKind::AndAnd {
            self.next();
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::BangEq => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            self.next();
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.next();
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if self.peek_kind() == &TokenKind::Bang {
            self.next();
            return Ok(Expr::Unary {
                op: UnOp::Not,
                expr: Box::new(self.parse_unary()?),
            });
        }
        if self.peek_kind() == &TokenKind::Minus {
            self.next();
            return Ok(Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(self.parse_unary()?),
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        let tok = self.next();
        match tok.kind {
            TokenKind::Int(v) => {
                let n = i32::try_from(v).map_err(|_| {
                    format!(
                        "{}:{}: i32 literal out of range: {v}",
                        tok.span.line, tok.span.col
                    )
                })?;
                Ok(Expr::Int(n))
            }
            TokenKind::Ident(s) => match s.as_str() {
                "true" => Ok(Expr::Bool(true)),
                "false" => Ok(Expr::Bool(false)),
                _ => {
                    if self.peek_kind() == &TokenKind::LParen {
                        self.next();
                        let mut args = Vec::new();
                        if self.peek_kind() != &TokenKind::RParen {
                            loop {
                                args.push(self.parse_expr()?);
                                if self.peek_kind() == &TokenKind::Comma {
                                    self.next();
                                    if self.peek_kind() == &TokenKind::RParen {
                                        break;
                                    }
                                } else {
                                    break;
                                }
                            }
                        }
                        self.expect(&TokenKind::RParen)?;
                        Ok(Expr::Call { callee: s, args })
                    } else {
                        Ok(Expr::Ident(s))
                    }
                }
            },
            TokenKind::LParen => {
                let e = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                Ok(e)
            }
            other => Err(format!(
                "{}:{}: unexpected token `{other:?}` in expression",
                tok.span.line, tok.span.col
            )),
        }
    }
}
