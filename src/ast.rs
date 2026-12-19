//! Five-primitive closed AST for Cairn (`.ca`):
//! `type`, `op` (native or `extern "c"`), `rule`, `trace`, `budget`.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unit {
    pub name: String,
    pub version: u32,
    pub uses: Vec<String>,
    pub types: Vec<TypeDecl>,
    pub ops: Vec<OpDecl>,
}

/// Primitive 1: Closed Sum Type (enum) or Product Type (struct).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: String,
    pub variants: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeRef {
    Bool,
    I32,
    Named(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: TypeRef,
}

/// Primitive 5: Monotonic additive resource budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    pub mem_bytes: u64,
    pub steps: u64,
}

/// Primitive 3: Logical contract rule (`when <cond> => <pred>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    pub when: Expr,
    pub assert: Expr,
    pub span: Span,
}

/// Primitive 4: Execution path & effect constraint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceClause {
    /// Forbid calling a symbol or effect (`forbid io` or `forbid run_handler`).
    Forbid { target: String, span: Span },
    /// Require calling a symbol at least once on the path.
    Require { target: String, span: Span },
    /// Ordered causal edge (`first -> second`: if both appear, `first` precedes `second`;
    /// and `second` cannot appear without `first`).
    Order {
        first: String,
        second: String,
        span: Span,
    },
    /// Conditional branch trace (`when <cond> => <clauses>`).
    When {
        cond: Expr,
        clauses: Vec<TraceClause>,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpBody {
    /// Native Cairn implementation lowered directly to LLVM IR.
    Native(Vec<Stmt>),
    /// Convergent cross-language black-box binding (C ABI, verified at boundary).
    ExternC { symbol: String },
}

/// Primitive 2: Bounded local computation unit (native or extern black-box).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeRef,
    pub budget: Budget,
    pub traces: Vec<TraceClause>,
    pub rules: Vec<Rule>,
    pub body: OpBody,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Let {
        name: String,
        ty: TypeRef,
        expr: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    Return {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Add,
    Sub,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Bool(bool),
    Int(i32),
    Ident(String),
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
    },
}
