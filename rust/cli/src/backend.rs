//! What the commands need from the parts that are not ported yet. Each one fails with a message until then.

use crate::projects::Program;
use std::path::{Path, PathBuf};

pub struct Compiled {
    /// `llvm` or `wasm`
    pub backend: &'static str,
    pub output: PathBuf,
    pub properties: usize,
    /// How many propositions are not in the program.
    pub erased: usize,
    pub axiom_free: bool,
}

#[derive(Clone, Copy, Default)]
pub struct Options {
    pub wasm: bool,
    pub debug: bool,
    /// Compile faster, without optimization.
    pub dev: bool,
}

pub fn missing<T>(what: &str) -> Result<T, String> {
    Err(format!("The compiler in Rust cannot {what} yet"))
}

/// Checks and compiles a program.
pub fn compile(program: &Program, output: &Path, options: Options) -> Result<Compiled, String> {
    let _ = (program, output, options);
    missing("compile programs")
}

/// The command for a clang that can compile programs.
pub fn clang() -> Option<Vec<String>> {
    None
}

/// Whether a program that uses axioms can run without them, or why not.
pub fn erasable(_e: &mut tautic_elab::Elab) -> Result<(), String> {
    missing("run programs that use axioms")
}
