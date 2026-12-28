//! The front of Tautic's compiler: tokens, imports, the names that a file can see, and syntax trees.
//!
//! The grammar is that of `src/main/scala/tautic/syntax`, and `trace` compares the two.
//! Nodes are small records in arrays and refer to each other by 32-bit numbers. A place in a file is
//! two byte offsets. Lines and columns are computed only when something is shown.

mod blocks;
mod former;
pub mod header;
pub mod lexer;
pub mod modules;
pub mod names;
pub mod parser;
pub mod show;
pub mod source;
pub mod sym;
mod tactics;
pub mod trace;
pub mod tree;

pub use source::{FileId, Problem, Session, Span};
pub use tautic_kernel::term::{Fast, Name, Names};

/// A failure ends the declaration that is read. The box keeps the usual path small.
pub(crate) type Res<T> = Result<T, Box<Problem>>;
