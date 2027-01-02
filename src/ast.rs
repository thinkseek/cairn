//! Five-primitive closed AST for Cairn (`.ca`):
//! `type`, `op` (native, `extern "c"`, or `extern "exec"`), `rule`, `trace`, `budget`.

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
    pub consts: Vec<ConstDecl>,
    pub types: Vec<TypeDecl>,
    pub ops: Vec<OpDecl>,
    pub protocols: Vec<ProtocolDecl>,
    pub repeat_const_bounds: Vec<(Span, Vec<String>)>,
}

/// Module-level typed constant (`const NAME: T = <const_expr>;`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub name: String,
    pub ty: TypeRef,
    pub expr: Expr,
    pub span: Span,
}

/// Multi-step protocol safety invariant (`invariant <name>: <bool_expr>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolInvariant {
    pub name: String,
    pub expr: Expr,
    pub span: Span,
}

/// Cairn v2.0 Stateful Protocol declaration checked via SMT Bounded Model Checking
/// (+ 1-step induction) over interleaved step transitions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolDecl {
    pub name: String,
    pub state_ty: TypeRef,
    pub init_op: String,
    pub step_ops: Vec<String>,
    pub bound: u32,
    pub bound_const: Option<(Vec<String>, Span)>,
    pub invariants: Vec<ProtocolInvariant>,
    pub span: Span,
}

/// Primitive 1: Closed Sum Type (enum) or Product Type (struct).
///
/// `variants` is the flat enum-variant list consumed by the frozen LLVM/verify
/// stage. It is kept as a compatibility mirror: it equals `kind`'s variants for
/// an [`TypeKind::Enum`] and is empty for a [`TypeKind::Struct`]. The richer
/// `kind` carries product fields for the frontend and canonical IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: String,
    pub kind: TypeKind,
    pub variants: Vec<String>,
    pub span: Span,
}

impl TypeDecl {
    pub fn is_struct(&self) -> bool {
        matches!(self.kind, TypeKind::Struct { .. })
    }

    /// Product fields in declaration order, or `None` for an enum.
    pub fn fields(&self) -> Option<&[FieldDecl]> {
        match &self.kind {
            TypeKind::Struct { fields } => Some(fields),
            TypeKind::Enum { .. } => None,
        }
    }
}

/// One named product field: `name: Type`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TypeRef,
}

/// The two closed shapes of the `type` primitive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeKind {
    /// `type Name = A | B | C`.
    Enum { variants: Vec<String> },
    /// `type Name = { f1: T1, f2: T2 }`.
    Struct { fields: Vec<FieldDecl> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeRef {
    Bool,
    I32,
    I64,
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
    /// Process black-box binding (shell-free POSIX exec returning child i32 exit code).
    ExternExec { command: String },
}

/// Primitive 2: Bounded local computation unit (native or extern black-box).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeRef,
    pub budget: Budget,
    /// `true` when the source declared `budget auto` (the checker materializes
    /// the exact tight worst-case bound into `budget`).
    pub budget_auto: bool,
    /// Contract-declared budget ceiling enforced after `budget auto` materialization.
    pub budget_ceiling: Option<Budget>,
    pub traces: Vec<TraceClause>,
    pub rules: Vec<Rule>,
    pub body: OpBody,
    /// `true` for a bodyless `op ...;` declaration in an external contract file.
    pub is_contract_stub: bool,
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
    /// Statically bounded iteration: `repeat <count> { body }`.
    ///
    /// `count` is a compile-time constant non-negative upper bound (`u32`), so
    /// every loop has a statically known iteration count and termination is
    /// guaranteed by construction. The checker multiplies the body's worst-case
    /// step cost by `count` for budget conservation.
    Repeat {
        count: u32,
        body: Vec<Stmt>,
        span: Span,
    },
    /// Reassignment of an existing local/parameter: `name = expr;`.
    Assign {
        name: String,
        expr: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    /// Exhaustive dispatch on a closed sum enum:
    /// `match expr { Enum.A | Enum.B => { ... } _ => { ... } }`.
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Return {
        expr: Expr,
        span: Span,
    },
}

/// One pattern inside a `match` arm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchPat {
    /// Enum variant (`TypeName.Variant` or unqualified `Variant`).
    Variant {
        type_name: Option<String>,
        variant: String,
        span: Span,
    },
    /// Wildcard fallback (`_`).
    Wildcard { span: Span },
}

/// One arm of a `match` statement: `pat1 | pat2 => { body }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArm {
    pub patterns: Vec<MatchPat>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

/// Target integer width for explicit total casts `i32(e)` / `i64(e)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CastTarget {
    I32,
    I64,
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
    Mul,
    Div,
    Rem,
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
    Int64(i64),
    Ident(String),
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    /// Explicit total integer conversion: `i64(expr)` (sign-extending widen)
    /// or `i32(expr)` (deterministic two's-complement wrap).
    Cast {
        target: CastTarget,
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
    /// Product construction: `Name { field: expr, ... }` or struct update
    /// `Name { field: expr, ..base }` (desugared into explicit fields in `check_program`).
    StructLit {
        name: String,
        fields: Vec<(String, Expr)>,
        spread: Option<Box<Expr>>,
    },
    /// Field projection: `base.field`. Also the parsed shape of a qualified
    /// closed-enum variant `TypeName.VariantName`; the checker and backend
    /// resolve that shape to the enum discriminant before struct projection.
    Field {
        base: Box<Expr>,
        field: String,
    },
}

/// Split an `extern "exec"` command string into `[program, arg1, ...]` on
/// ASCII whitespace without invoking any shell.
pub fn split_exec_command(command: &str) -> Vec<&str> {
    command.split_ascii_whitespace().collect()
}

/// Deterministic source spelling of a [`TypeRef`] for the canonical IR.
pub fn type_ref_name(ty: &TypeRef) -> String {
    match ty {
        TypeRef::Bool => "bool".to_string(),
        TypeRef::I32 => "i32".to_string(),
        TypeRef::I64 => "i64".to_string(),
        TypeRef::Named(n) => n.clone(),
    }
}
