//! The last part of Tautic's compiler: from a program without proofs to LLVM IR or WebAssembly.
//!
//! [`prepare`] simplifies the program that erasure gives. [`own`] checks that every value can be freed at a known point
//! and writes moves and borrows into the code. [`llvm`] and [`wasm`] make the output. `trace` compares all of it with the
//! compiler in Scala.

pub mod code;
pub mod debug;
pub mod entry;
mod foreign;
mod last_use;
pub mod llvm;
pub mod native;
pub mod own;
mod paths;
mod library;
pub mod prepare;
mod pure;
pub mod report;
pub mod trace;
pub mod wasm;

