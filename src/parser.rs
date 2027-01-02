//! Recursive descent parser for Cairn (`.ca`).

use crate::ast::*;
use crate::lexer::{Token, TokenKind, lex};

pub fn parse_unit(src: &str) -> Result<Unit, String> {
    let tokens = lex(src)?;
    let mut p = Parser {
        tokens,
        pos: 0,
        depth: 0,
        contract: false,
        repeat_const_bounds: Vec::new(),
        local_scopes: Vec::new(),
    };
    p.parse_unit()
}

/// Parse an external contract `.ca` file: identical to [`parse_unit`] except a
/// native `op` declaration may terminate with `;` instead of `{ ... }`.
pub fn parse_contract_unit(src: &str) -> Result<Unit, String> {
    let tokens = lex(src)?;
    let mut p = Parser {
        tokens,
        pos: 0,
        depth: 0,
        contract: true,
        repeat_const_bounds: Vec::new(),
        local_scopes: Vec::new(),
    };
    p.parse_unit()
}

/// Maximum parser recursion depth across expressions, statements, and blocks.
/// Guards recursive descent so pathological nesting returns a clean error
/// instead of overflowing the stack.
const MAX_PARSE_DEPTH: usize = 256;

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    contract: bool,
    repeat_const_bounds: Vec<(Span, Vec<String>)>,
    local_scopes: Vec<Vec<String>>,
}

impl Parser {
    /// Enter one recursive parse frame, returning a clean error when the
    /// nesting limit is exceeded. Balances the depth counter on every normal
    /// exit path, including `Err`.
    fn with_depth<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err(&format!(
                "maximum nesting depth exceeded (limit {MAX_PARSE_DEPTH})"
            )));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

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

    fn eat_semi(&mut self) -> bool {
        if self.peek_kind() == &TokenKind::Semi {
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

        let mut consts = Vec::new();
        let mut types = Vec::new();
        let mut ops = Vec::new();
        let mut protocols = Vec::new();
        while self.peek_kind() != &TokenKind::Eof {
            if self.eat_kw("const") {
                consts.push(self.parse_const_decl()?);
            } else if self.eat_kw("type") {
                types.push(self.parse_type_decl()?);
            } else if self.eat_kw("op") {
                ops.push(self.parse_op_decl()?);
            } else if self.eat_kw("protocol") {
                protocols.push(self.parse_protocol_decl()?);
            } else {
                return Err(self.err(&format!(
                    "expected `const`, `type`, `op`, or `protocol`, found `{:?}`",
                    self.peek_kind()
                )));
            }
        }

        Ok(Unit {
            name,
            version,
            uses,
            consts,
            types,
            ops,
            protocols,
            repeat_const_bounds: std::mem::take(&mut self.repeat_const_bounds),
        })
    }

    fn parse_const_decl(&mut self) -> Result<ConstDecl, String> {
        let (name, span) = self.expect_ident()?;
        self.expect(&TokenKind::Colon)?;
        let ty = self.parse_type_ref()?;
        self.expect(&TokenKind::Eq)?;
        let expr = self.parse_expr()?;
        self.eat_semi();
        Ok(ConstDecl {
            name,
            ty,
            expr,
            span,
        })
    }

    fn parse_protocol_decl(&mut self) -> Result<ProtocolDecl, String> {
        let (name, span) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let mut state_ty: Option<TypeRef> = None;
        let mut init_op: Option<String> = None;
        let mut step_ops: Vec<String> = Vec::new();
        let mut bound: u32 = 6;
        let mut bound_const: Option<(Vec<String>, Span)> = None;
        let mut invariants: Vec<ProtocolInvariant> = Vec::new();
        while self.peek_kind() != &TokenKind::RBrace {
            if self.eat_kw("state") {
                self.expect(&TokenKind::Colon)?;
                if state_ty.is_some() {
                    return Err(self.err("duplicate `state` in protocol"));
                }
                state_ty = Some(self.parse_type_ref()?);
            } else if self.eat_kw("init") {
                self.expect(&TokenKind::Colon)?;
                if init_op.is_some() {
                    return Err(self.err("duplicate `init` in protocol"));
                }
                let (op_name, _) = self.expect_ident()?;
                init_op = Some(op_name);
            } else if self.eat_kw("step") {
                self.expect(&TokenKind::Colon)?;
                let (op_name, _) = self.expect_ident()?;
                step_ops.push(op_name);
            } else if self.eat_kw("bound") {
                self.expect(&TokenKind::Colon)?;
                match self.next() {
                    Token {
                        kind: TokenKind::Int(n),
                        span: bspan,
                    } => {
                        if n == 0 || n > 32 {
                            return Err(format!(
                                "{}:{}: protocol `bound` must be in 1..=32, got {n}",
                                bspan.line, bspan.col
                            ));
                        }
                        bound = n as u32;
                        bound_const = None;
                    }
                    Token {
                        kind: TokenKind::Ident(s),
                        span: bspan,
                    } if s != "true" && s != "false" => {
                        bound = 0;
                        bound_const = Some((s.split('.').map(str::to_string).collect(), bspan));
                    }
                    other => {
                        return Err(format!(
                            "{}:{}: expected integer or const identifier for protocol `bound`, found `{:?}`",
                            other.span.line, other.span.col, other.kind
                        ));
                    }
                }
            } else if self.eat_kw("invariant") {
                let (inv_name, inv_span) = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let expr = self.parse_expr()?;
                invariants.push(ProtocolInvariant {
                    name: inv_name,
                    expr,
                    span: inv_span,
                });
            } else {
                return Err(self.err(&format!(
                    "expected `state`, `init`, `step`, `bound`, or `invariant` in protocol `{name}`, found `{:?}`",
                    self.peek_kind()
                )));
            }
            if matches!(self.peek_kind(), TokenKind::Semi | TokenKind::Comma) {
                self.next();
            }
        }
        self.expect(&TokenKind::RBrace)?;
        let state_ty = state_ty.ok_or_else(|| {
            format!(
                "{}:{}: protocol `{name}` missing required `state:` declaration",
                span.line, span.col
            )
        })?;
        let init_op = init_op.ok_or_else(|| {
            format!(
                "{}:{}: protocol `{name}` missing required `init:` declaration",
                span.line, span.col
            )
        })?;
        if step_ops.is_empty() {
            return Err(format!(
                "{}:{}: protocol `{name}` must declare at least one `step:` op",
                span.line, span.col
            ));
        }
        if invariants.is_empty() {
            return Err(format!(
                "{}:{}: protocol `{name}` must declare at least one `invariant`",
                span.line, span.col
            ));
        }
        Ok(ProtocolDecl {
            name,
            state_ty,
            init_op,
            step_ops,
            bound,
            bound_const,
            invariants,
            span,
        })
    }

    fn parse_type_decl(&mut self) -> Result<TypeDecl, String> {
        let (name, span) = self.expect_ident()?;
        self.expect(&TokenKind::Eq)?;
        if self.peek_kind() == &TokenKind::LBrace {
            // Product type: `Name { field: Type, ... }`.
            self.next(); // consume `{`
            let mut fields = Vec::new();
            if self.peek_kind() != &TokenKind::RBrace {
                loop {
                    let (fname, _) = self.expect_ident()?;
                    self.expect(&TokenKind::Colon)?;
                    let fty = self.parse_type_ref()?;
                    fields.push(FieldDecl {
                        name: fname,
                        ty: fty,
                    });
                    if self.peek_kind() == &TokenKind::Comma {
                        self.next();
                        if self.peek_kind() == &TokenKind::RBrace {
                            break;
                        }
                    } else {
                        break;
                    }
                }
            }
            self.expect(&TokenKind::RBrace)?;
            return Ok(TypeDecl {
                name,
                kind: TypeKind::Struct {
                    fields: fields.clone(),
                },
                // Compatibility mirror for the frozen backend.
                variants: Vec::new(),
                span,
            });
        }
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
            kind: TypeKind::Enum {
                variants: variants.clone(),
            },
            variants,
            span,
        })
    }

    fn parse_type_ref(&mut self) -> Result<TypeRef, String> {
        let (name, _) = self.expect_ident()?;
        Ok(match name.as_str() {
            "bool" => TypeRef::Bool,
            "i32" => TypeRef::I32,
            "i64" => TypeRef::I64,
            _ => TypeRef::Named(name),
        })
    }

    fn parse_op_decl(&mut self) -> Result<OpDecl, String> {
        let is_extern = self.eat_kw("extern");
        let extern_abi = if is_extern {
            match self.next().kind {
                TokenKind::Str(s) if s == "c" || s == "exec" => Some(s),
                other => {
                    return Err(self.err(&format!(
                        "only `extern \"c\"` and `extern \"exec\"` ABIs are supported, found `{other:?}`"
                    )));
                }
            }
        } else {
            None
        };

        let (name, span) = self.expect_ident()?;
        let extern_target = if extern_abi.is_some() && self.eat_kw("as") {
            match self.next().kind {
                TokenKind::Str(s) => Some(s),
                other => {
                    let expected = if extern_abi.as_deref() == Some("exec") {
                        "expected executable command string"
                    } else {
                        "expected C symbol string"
                    };
                    return Err(self.err(&format!("{expected}, found `{other:?}`")));
                }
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
        let mut budget_auto = false;
        let mut traces = Vec::new();
        let mut rules = Vec::new();
        let mut clause_semi = false;

        loop {
            if self.eat_kw("budget") {
                if budget.is_some() {
                    return Err(self.err("duplicate `budget` clause on op"));
                }
                if self.eat_kw("auto") {
                    budget_auto = true;
                    budget = Some(Budget {
                        mem_bytes: 0,
                        steps: 0,
                    });
                } else {
                    budget = Some(self.parse_budget()?);
                }
                clause_semi = self.eat_semi();
            } else if self.eat_kw("trace") {
                traces.extend(self.parse_trace_list()?);
                clause_semi = self.eat_semi();
            } else if self.eat_kw("rule") {
                rules.push(self.parse_rule()?);
                clause_semi = self.eat_semi();
            } else {
                break;
            }
        }

        let budget = budget.ok_or_else(|| {
            if self.peek_kind() == &TokenKind::LBrace {
                format!(
                    "{}:{}: op `{name}` must declare `budget mem <= ..., steps <= ...` or `budget auto` before `{{` (place `budget`, `trace`, and `rule` clauses in the header before the opening `{{`, not inside the body)",
                    span.line, span.col
                )
            } else {
                format!(
                    "{}:{}: op `{name}` must declare `budget mem <= ..., steps <= ...` or `budget auto`",
                    span.line, span.col
                )
            }
        })?;

        let mut is_contract_stub = false;
        let body = match extern_abi.as_deref() {
            Some("c") => {
                self.eat_semi();
                OpBody::ExternC {
                    symbol: extern_target.unwrap_or_else(|| name.clone()),
                }
            }
            Some("exec") => {
                self.eat_semi();
                let command = extern_target.ok_or_else(|| {
                    format!(
                        "{}:{}: `op extern \"exec\" {name}` requires `as \"<command>\"`",
                        span.line, span.col
                    )
                })?;
                OpBody::ExternExec { command }
            }
            _ if self.contract && self.peek_kind() != &TokenKind::LBrace => {
                if !(self.eat_semi() || clause_semi) {
                    return Err(self.err(&format!("expected `{{` or `;` after op `{name}` header")));
                }
                is_contract_stub = true;
                OpBody::Native(Vec::new())
            }
            _ => {
                self.local_scopes
                    .push(params.iter().map(|p| p.name.clone()).collect());
                let body = self.parse_block();
                self.local_scopes.pop();
                OpBody::Native(body?)
            }
        };

        Ok(OpDecl {
            name,
            params,
            ret,
            budget,
            budget_auto,
            budget_ceiling: None,
            traces,
            rules,
            body,
            is_contract_stub,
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
            TokenKind::Int(v) => Ok(v),
            other => Err(self.err(&format!("expected non-negative integer, found `{other:?}`"))),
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
        self.with_depth(Self::parse_trace_clause_inner)
    }

    fn parse_trace_clause_inner(&mut self) -> Result<TraceClause, String> {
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
        self.with_depth(Self::parse_block_inner)
    }

    fn parse_block_inner(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&TokenKind::LBrace)?;
        self.local_scopes.push(Vec::new());
        let res = (|| {
            let mut stmts = Vec::new();
            while self.peek_kind() != &TokenKind::RBrace {
                stmts.push(self.parse_stmt()?);
            }
            self.expect(&TokenKind::RBrace)?;
            Ok(stmts)
        })();
        self.local_scopes.pop();
        res
    }

    fn parse_stmt(&mut self) -> Result<Stmt, String> {
        self.with_depth(Self::parse_stmt_inner)
    }

    fn parse_stmt_inner(&mut self) -> Result<Stmt, String> {
        let span = self.peek().span;
        if self.eat_kw("let") {
            self.eat_kw("mut");
            let (name, _) = self.expect_ident()?;
            let has_ty = self.peek_kind() == &TokenKind::Colon;
            let ty = if has_ty {
                self.next();
                self.parse_type_ref()?
            } else {
                TypeRef::Named(String::new())
            };
            if self.peek_kind() == &TokenKind::Semi {
                if !has_ty {
                    return Err(format!(
                        "{}:{}: uninitialized `let {name}` requires a type annotation: expected ':' or '='",
                        span.line, span.col
                    ));
                }
                self.next();
                if let Some(frame) = self.local_scopes.last_mut() {
                    frame.push(name.clone());
                }
                return Ok(Stmt::Let {
                    name,
                    ty,
                    expr: Expr::Call {
                        callee: "__cairn_zero".to_string(),
                        args: Vec::new(),
                    },
                    span,
                });
            }
            self.expect(&TokenKind::Eq)?;
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            if let Some(frame) = self.local_scopes.last_mut() {
                frame.push(name.clone());
            }
            return Ok(Stmt::Let {
                name,
                ty,
                expr,
                span,
            });
        }
        if self.eat_kw("repeat") {
            let count = self.parse_repeat_count(span)?;
            let body = self.parse_block()?;
            return Ok(Stmt::Repeat { count, body, span });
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
        if self.eat_kw("match") {
            let scrutinee = self.parse_expr()?;
            self.expect(&TokenKind::LBrace)?;
            let mut arms = Vec::new();
            while self.peek_kind() != &TokenKind::RBrace {
                let arm_span = self.peek().span;
                let mut patterns = Vec::new();
                loop {
                    let pat_span = self.peek().span;
                    let (raw, _) = self.expect_ident()?;
                    let pat = if raw == "_" {
                        MatchPat::Wildcard { span: pat_span }
                    } else if let Some((ty, var)) = raw.split_once('.') {
                        if var.contains('.') {
                            return Err(format!(
                                "{}:{}: invalid match pattern `{raw}` (expected `Variant` or `Enum.Variant`)",
                                pat_span.line, pat_span.col
                            ));
                        }
                        MatchPat::Variant {
                            type_name: Some(ty.to_string()),
                            variant: var.to_string(),
                            span: pat_span,
                        }
                    } else {
                        MatchPat::Variant {
                            type_name: None,
                            variant: raw,
                            span: pat_span,
                        }
                    };
                    patterns.push(pat);
                    if self.peek_kind() == &TokenKind::Pipe {
                        self.next();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::FatArrow)?;
                let body = self.parse_block()?;
                if self.peek_kind() == &TokenKind::Comma {
                    self.next();
                }
                arms.push(MatchArm {
                    patterns,
                    body,
                    span: arm_span,
                });
            }
            self.expect(&TokenKind::RBrace)?;
            return Ok(Stmt::Match {
                scrutinee,
                arms,
                span,
            });
        }
        if self.eat_kw("return") {
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Return { expr, span });
        }
        // Reassignment: `name = expr;`. Distinguished from a comparison by the
        // single `=` token immediately after the leading identifier.
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::Eq)
            )
        {
            let (name, _) = self.expect_ident()?;
            self.expect(&TokenKind::Eq)?;
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Assign { name, expr, span });
        }
        Err(self.err(&format!(
            "expected statement (`let`, `repeat`, `if`, `return`, assignment), found `{:?}`",
            self.peek_kind()
        )))
    }

    /// Parse the static upper bound of a `repeat` loop: a non-negative `u32`
    /// literal or a const identifier (dotted or unqualified). Negative literals
    /// arrive as `Minus Int` and are rejected by the token match; values above
    /// `u32::MAX` are rejected explicitly.
    fn parse_repeat_count(&mut self, stmt_span: Span) -> Result<u32, String> {
        let tok = self.next();
        match tok.kind {
            TokenKind::Int(v) if v <= u64::from(u32::MAX) => Ok(v as u32),
            TokenKind::Int(v) => Err(format!(
                "{}:{}: `repeat` bound must fit in u32 (0..={}), found {v}",
                tok.span.line,
                tok.span.col,
                u32::MAX
            )),
            TokenKind::Ident(s) if s != "true" && s != "false" => {
                if !s.contains('.')
                    && self
                        .local_scopes
                        .iter()
                        .any(|f| f.iter().any(|v| v == &s))
                {
                    return Err(format!(
                        "{}:{}: non-constant repeat bound `{s}` refers to a local or parameter (expected `u32` literal or module `const`)",
                        tok.span.line, tok.span.col
                    ));
                }
                self.repeat_const_bounds
                    .push((stmt_span, s.split('.').map(str::to_string).collect()));
                Ok(0)
            }
            other => Err(format!(
                "{}:{}: expected constant non-negative `u32` or const identifier for `repeat` bound, found `{other:?}`",
                tok.span.line, tok.span.col
            )),
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.with_depth(Self::parse_or)
    }

    fn check_chain_depth(&self, chain_ops: usize) -> Result<(), String> {
        if self.depth.saturating_add(chain_ops) >= MAX_PARSE_DEPTH {
            return Err(self.err(&format!(
                "maximum nesting depth exceeded (limit {MAX_PARSE_DEPTH})"
            )));
        }
        Ok(())
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        let mut chain = 0usize;
        while self.peek_kind() == &TokenKind::OrOr {
            chain += 1;
            self.check_chain_depth(chain)?;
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
        let mut chain = 0usize;
        while self.peek_kind() == &TokenKind::AndAnd {
            chain += 1;
            self.check_chain_depth(chain)?;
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
        let mut chain = 0usize;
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
            chain += 1;
            self.check_chain_depth(chain)?;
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
        let mut lhs = self.parse_mul()?;
        let mut chain = 0usize;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            chain += 1;
            self.check_chain_depth(chain)?;
            self.next();
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        let mut chain = 0usize;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Rem,
                _ => break,
            };
            chain += 1;
            self.check_chain_depth(chain)?;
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
        self.with_depth(Self::parse_unary_inner)
    }

    fn parse_unary_inner(&mut self) -> Result<Expr, String> {
        if self.peek_kind() == &TokenKind::Bang {
            self.next();
            return Ok(Expr::Unary {
                op: UnOp::Not,
                expr: Box::new(self.parse_unary()?),
            });
        }
        if self.peek_kind() == &TokenKind::Minus {
            self.next();
            if let TokenKind::Int(v) = self.peek_kind() {
                let v = *v;
                if v == 2_147_483_648 {
                    self.next();
                    return Ok(Expr::Int(i32::MIN));
                }
            }
            if let TokenKind::Int64(v) = self.peek_kind() {
                let v = *v;
                if v == 9_223_372_036_854_775_808 {
                    self.next();
                    return Ok(Expr::Int64(i64::MIN));
                }
            }
            return Ok(Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(self.parse_unary()?),
            });
        }
        self.parse_primary()
    }

    /// True when the current token is `{` and the two tokens inside begin a
    /// struct-literal field (`Ident :`). This distinguishes
    /// `Name { field: expr }` from a block following a condition such as
    /// `if cond { let ... }`, whose first two inner tokens are never
    /// `Ident :` (blocks only contain `let`/`if`/`return` statements).
    fn at_struct_literal_brace(&self) -> bool {
        if self.peek_kind() != &TokenKind::LBrace {
            return false;
        }
        let brace = self.pos;
        if matches!(
            self.tokens.get(brace + 1).map(|t| &t.kind),
            Some(TokenKind::DotDot)
        ) {
            return true;
        }
        matches!(
            self.tokens.get(brace + 1).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) && matches!(
            self.tokens.get(brace + 2).map(|t| &t.kind),
            Some(TokenKind::Colon)
        )
    }

    fn parse_struct_literal(&mut self, name: String) -> Result<Expr, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut spread: Option<Box<Expr>> = None;
        if self.peek_kind() != &TokenKind::RBrace {
            loop {
                if self.peek_kind() == &TokenKind::DotDot {
                    self.next();
                    spread = Some(Box::new(self.parse_expr()?));
                    if self.peek_kind() == &TokenKind::Comma {
                        self.next();
                    }
                    break;
                }
                let (fname, _) = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let value = self.parse_expr()?;
                fields.push((fname, value));
                if self.peek_kind() == &TokenKind::Comma {
                    self.next();
                    if self.peek_kind() == &TokenKind::RBrace {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::StructLit {
            name,
            fields,
            spread,
        })
    }

    /// Split the lexer's folded `base.field[.field]` identifier into a chain
    /// of [`Expr::Field`] nodes. Qualified closed-enum variants
    /// (`Type.Variant`) share this shape and are resolved by the checker.
    fn parse_dotted_path(&self, s: &str) -> Result<Expr, String> {
        let segments: Vec<&str> = s.split('.').collect();
        if self.depth.saturating_add(segments.len()) >= MAX_PARSE_DEPTH {
            return Err(self.err(&format!(
                "maximum nesting depth exceeded (limit {MAX_PARSE_DEPTH})"
            )));
        }
        let mut parts = segments.into_iter();
        let first = parts.next().unwrap_or("");
        let mut expr = Expr::Ident(first.to_string());
        for segment in parts {
            expr = Expr::Field {
                base: Box::new(expr),
                field: segment.to_string(),
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        self.with_depth(Self::parse_primary_inner)
    }

    fn parse_if_expr_rest(&mut self) -> Result<Expr, String> {
        let cond = self.parse_expr()?;
        self.expect(&TokenKind::LBrace)?;
        let then_expr = self.parse_expr()?;
        self.expect(&TokenKind::RBrace)?;
        self.expect_kw("else")?;
        let else_expr = if self.eat_kw("if") {
            self.with_depth(|p| p.parse_if_expr_rest())?
        } else {
            self.expect(&TokenKind::LBrace)?;
            let e = self.parse_expr()?;
            self.expect(&TokenKind::RBrace)?;
            e
        };
        Ok(Expr::Call {
            callee: "__cairn_if".to_string(),
            args: vec![cond, then_expr, else_expr],
        })
    }

    fn parse_match_expr_rest(&mut self) -> Result<Expr, String> {
        let scrutinee = self.parse_expr()?;
        self.expect(&TokenKind::LBrace)?;
        let mut args = vec![scrutinee];
        while self.peek_kind() != &TokenKind::RBrace {
            let mut pats = Vec::new();
            loop {
                let pat_span = self.peek().span;
                let (raw, _) = self.expect_ident()?;
                let pat = if raw == "_" {
                    Expr::Ident("_".to_string())
                } else if let Some((ty, var)) = raw.split_once('.') {
                    if var.contains('.') {
                        return Err(format!(
                            "{}:{}: invalid match pattern `{raw}` (expected `Variant` or `Enum.Variant`)",
                            pat_span.line, pat_span.col
                        ));
                    }
                    Expr::Field {
                        base: Box::new(Expr::Ident(ty.to_string())),
                        field: var.to_string(),
                    }
                } else {
                    Expr::Ident(raw)
                };
                pats.push(pat);
                if self.peek_kind() == &TokenKind::Pipe {
                    self.next();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::FatArrow)?;
            let value = if self.peek_kind() == &TokenKind::LBrace {
                self.expect(&TokenKind::LBrace)?;
                let value = self.parse_expr()?;
                self.expect(&TokenKind::RBrace)?;
                value
            } else {
                self.parse_expr()?
            };
            pats.push(value);
            args.push(Expr::Call {
                callee: "__cairn_arm".to_string(),
                args: pats,
            });
            if self.peek_kind() == &TokenKind::Comma {
                self.next();
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::Call {
            callee: "__cairn_match".to_string(),
            args,
        })
    }

    fn parse_primary_inner(&mut self) -> Result<Expr, String> {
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
            TokenKind::Int64(v) => {
                let n = i64::try_from(v).map_err(|_| {
                    format!(
                        "{}:{}: i64 literal out of range: {v}i64",
                        tok.span.line, tok.span.col
                    )
                })?;
                Ok(Expr::Int64(n))
            }
            TokenKind::Ident(s) => match s.as_str() {
                "true" => Ok(Expr::Bool(true)),
                "false" => Ok(Expr::Bool(false)),
                "if" => self.parse_if_expr_rest(),
                "match" => self.parse_match_expr_rest(),
                _ => {
                    if self.peek_kind() == &TokenKind::LParen {
                        if matches!(
                            s.as_str(),
                            "__cairn_if" | "__cairn_zero" | "__cairn_match" | "__cairn_arm"
                        ) {
                            return Err(format!(
                                "{}:{}: `{s}` is a reserved compiler intrinsic and cannot be called explicitly",
                                tok.span.line, tok.span.col
                            ));
                        }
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
                        if s == "i64" || s == "i32" {
                            if args.len() != 1 {
                                return Err(format!(
                                    "{}:{}: `{s}(...)` cast expects exactly 1 argument, got {}",
                                    tok.span.line,
                                    tok.span.col,
                                    args.len()
                                ));
                            }
                            let target = if s == "i64" {
                                CastTarget::I64
                            } else {
                                CastTarget::I32
                            };
                            Ok(Expr::Cast {
                                target,
                                expr: Box::new(args.into_iter().next().unwrap()),
                            })
                        } else {
                            Ok(Expr::Call { callee: s, args })
                        }
                    } else if self.at_struct_literal_brace() {
                        self.parse_struct_literal(s)
                    } else {
                        self.parse_dotted_path(&s)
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

#[cfg(test)]
mod struct_parser_tests {
    use super::*;

    #[test]
    fn parses_struct_declaration_into_kind_and_variants_mirror() {
        let unit = parse_unit(
            r#"
unit u v1
type P = { b: bool, n: i32, e: E }
type E = A | B
"#,
        )
        .unwrap();
        let p = &unit.types[0];
        assert_eq!(p.name, "P");
        assert!(p.is_struct());
        assert_eq!(p.variants, Vec::<String>::new());
        let fields = p.fields().expect("struct fields");
        assert_eq!(fields.len(), 3);
        assert_eq!(fields[0].name, "b");
        assert_eq!(fields[0].ty, TypeRef::Bool);
        assert_eq!(fields[1].name, "n");
        assert_eq!(fields[1].ty, TypeRef::I32);
        assert_eq!(fields[2].ty, TypeRef::Named("E".into()));

        let e = &unit.types[1];
        assert!(!e.is_struct());
        assert_eq!(e.variants, vec!["A", "B"]);
        assert!(matches!(&e.kind, TypeKind::Enum { variants } if variants == &["A", "B"]));
    }

    #[test]
    fn parses_struct_literal_into_struct_lit_with_written_field_order() {
        let unit = parse_unit(
            r#"
unit u v1
type P = { a: bool, b: i32 }
op f() -> P
  budget mem <= 64B, steps <= 64
{
  return P { b: 7, a: true };
}
"#,
        )
        .unwrap();
        let body = match &unit.ops[0].body {
            OpBody::Native(stmts) => stmts,
            _ => panic!("native body"),
        };
        let ret = match &body[0] {
            Stmt::Return { expr, .. } => expr,
            _ => panic!("return stmt"),
        };
        match ret {
            Expr::StructLit { name, fields, .. } => {
                assert_eq!(name, "P");
                // Written order is preserved (order-independent checking).
                assert_eq!(fields.len(), 2);
                assert_eq!(fields[0].0, "b");
                assert!(matches!(&fields[0].1, Expr::Int(7)));
                assert_eq!(fields[1].0, "a");
                assert!(matches!(&fields[1].1, Expr::Bool(true)));
            }
            other => panic!("expected StructLit, got {other:?}"),
        }
    }

    #[test]
    fn bare_if_condition_followed_by_block_is_not_struct_literal() {
        // Regression: `if denied {` must parse `denied` as an identifier and the
        // brace as the if-body block, not as a `denied { ... }` struct literal.
        let unit = parse_unit(
            r#"
unit u v1
op f(denied: bool) -> i32
  budget mem <= 64B, steps <= 64
{
  if denied {
    return 1;
  }
  return 0;
}
"#,
        )
        .unwrap();
        let body = match &unit.ops[0].body {
            OpBody::Native(stmts) => stmts,
            _ => panic!("native body"),
        };
        match &body[0] {
            Stmt::If { cond, .. } => match cond {
                Expr::Ident(name) => assert_eq!(name, "denied"),
                other => panic!("expected Ident condition, got {other:?}"),
            },
            other => panic!("expected if stmt, got {other:?}"),
        }
    }

    #[test]
    fn parses_dotted_projection_into_field_chain() {
        let unit = parse_unit(
            r#"
unit u v1
type P = { ok: bool }
op f(p: P) -> i32
  budget mem <= 64B, steps <= 64
{
  if p.ok {
    return 1;
  }
  return 0;
}
"#,
        )
        .unwrap();
        let body = match &unit.ops[0].body {
            OpBody::Native(stmts) => stmts,
            _ => panic!("native body"),
        };
        match &body[0] {
            Stmt::If { cond, .. } => match cond {
                Expr::Field { base, field } => {
                    assert_eq!(field, "ok");
                    assert!(matches!(base.as_ref(), Expr::Ident(name) if name == "p"));
                }
                other => panic!("expected Field projection, got {other:?}"),
            },
            _ => panic!("expected if stmt"),
        }
    }

    #[test]
    fn parses_qualified_enum_variant_as_field_path() {
        let unit = parse_unit(
            r#"
unit u v1
type E = A | B
op f() -> E
  budget mem <= 64B, steps <= 64
{
  return E.B;
}
"#,
        )
        .unwrap();
        let body = match &unit.ops[0].body {
            OpBody::Native(stmts) => stmts,
            _ => panic!("native body"),
        };
        match &body[0] {
            Stmt::Return { expr, .. } => match expr {
                Expr::Field { base, field } => {
                    assert_eq!(field, "B");
                    assert!(matches!(base.as_ref(), Expr::Ident(n) if n == "E"));
                }
                other => panic!("expected Field path, got {other:?}"),
            },
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn parses_i32_min_negative_literal() {
        let unit = parse_unit(
            r#"
unit u v1
op f(x: i32) -> bool
  budget mem <= 64B, steps <= 64
  rule when x == -2147483648 => result == true
{
  return x == -2147483648;
}
"#,
        )
        .unwrap();
        let body = match &unit.ops[0].body {
            OpBody::Native(stmts) => stmts,
            _ => panic!("native body"),
        };
        match &body[0] {
            Stmt::Return {
                expr: Expr::Binary { rhs, .. },
                ..
            } => assert_eq!(rhs.as_ref(), &Expr::Int(i32::MIN)),
            other => panic!("expected return equality with i32::MIN, got {other:?}"),
        }
    }
}

#[cfg(test)]
mod depth_guard_tests {
    use super::*;

    #[test]
    fn deeply_nested_parentheses_return_clean_error() {
        let depth = 10_000;
        let src = format!(
            "unit u v1\nop f() -> i32\n  budget mem <= 64B, steps <= 64\n{{\n  return {}1{};\n}}\n",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        let err = parse_unit(&src).expect_err("deep parentheses must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error, got: {err}"
        );
    }

    #[test]
    fn deeply_nested_unary_not_returns_clean_error() {
        let depth = 10_000;
        let src = format!(
            "unit u v1\nop f() -> bool\n  budget mem <= 64B, steps <= 64\n{{\n  return {}true;\n}}\n",
            "!".repeat(depth)
        );
        let err = parse_unit(&src).expect_err("deep unary ! must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error, got: {err}"
        );
    }

    #[test]
    fn deeply_nested_braces_return_clean_error() {
        let depth = 10_000;
        let src = format!(
            "unit u v1\nop f() -> i32\n  budget mem <= 64B, steps <= 64\n{}{}\n",
            "{".repeat(depth),
            "}".repeat(depth)
        );
        let err = parse_unit(&src).expect_err("deep braces must be rejected");
        assert!(!err.is_empty(), "expected a parse error");
    }

    #[test]
    fn deeply_nested_if_blocks_return_clean_error() {
        let depth = 10_000;
        let src = format!(
            "unit u v1\nop f(x: bool) -> i32\n  budget mem <= 64B, steps <= 64\n{{\n{}  return 0;\n{}\n}}\n",
            "  if x {\n".repeat(depth),
            "  }\n".repeat(depth)
        );
        let err = parse_unit(&src).expect_err("deep nested blocks must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error, got: {err}"
        );
    }

    #[test]
    fn deeply_nested_trace_clauses_return_clean_error() {
        let depth = 1_000;
        let direct = format!(
            "unit u v1\nop f(x: bool) -> i32\n  budget mem <= 64B, steps <= 64\n  trace {}forbid foo\n{{ return 0; }}\n",
            "when x => ".repeat(depth)
        );
        let err = parse_unit(&direct).expect_err("deep direct trace clauses must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error for direct trace, got: {err}"
        );

        let paren = format!(
            "unit u v1\nop f(x: bool) -> i32\n  budget mem <= 64B, steps <= 64\n  trace {}forbid foo{}\n{{ return 0; }}\n",
            "when x => (".repeat(depth),
            ")".repeat(depth)
        );
        let err =
            parse_unit(&paren).expect_err("deep parenthesized trace clauses must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error for parenthesized trace, got: {err}"
        );
    }

    #[test]
    fn long_left_assoc_operator_chain_returns_clean_error() {
        let terms = vec!["1"; 10_000].join(" + ");
        let src = format!(
            "unit u v1\nop f() -> i32\n  budget mem <= 64B, steps <= 64\n{{\n  return {terms};\n}}\n"
        );
        let err = parse_unit(&src).expect_err("long operator chain must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error, got: {err}"
        );
    }

    #[test]
    fn long_dotted_path_returns_clean_error() {
        let path = format!("p{}", ".a".repeat(10_000));
        let src = format!(
            "unit u v1\nop f(p: i32) -> i32\n  budget mem <= 64B, steps <= 64\n{{\n  return {path};\n}}\n"
        );
        let err = parse_unit(&src).expect_err("long dotted path must be rejected");
        assert!(
            err.contains("maximum nesting depth exceeded"),
            "expected depth-limit error, got: {err}"
        );
    }

    #[test]
    fn normal_nesting_still_parses() {
        let src = r#"
unit u v1
op f(x: bool) -> i32
  budget mem <= 64B, steps <= 64
{
  if x {
    if !!x {
      return ((1 + 2) * (3 - (4 / 2)));
    }
  }
  return 0;
}
"#;
        let unit = parse_unit(src).expect("normal nesting must parse");
        assert_eq!(unit.ops.len(), 1);
    }
}
