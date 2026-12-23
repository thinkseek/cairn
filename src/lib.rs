//! Cairn (`.ca`) — minimal 5-primitive intent & verification language compiling via LLVM.

pub mod ast;
pub mod check;
pub mod ir;
pub mod json;
pub mod lexer;
pub mod llvm;
pub mod parser;
pub mod proof;
pub mod rust_emit;
pub mod sha256;
pub mod smt;
pub mod verified_kernel;
pub mod verify;
