//! The compiler for the playground in `web/`, as a WebAssembly module. `web/compiler.mjs` calls it.
//!
//! JavaScript writes arguments to memory from [`allocate`]. Every answer is in the output until the next call.

mod program;

use program::Program;
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tautic_syntax::modules::normal;

#[link(wasm_import_module = "tautic")]
unsafe extern "C" {
    /// The module cannot go on. The text says why.
    fn failed(text: *const u8, length: usize);
}

#[derive(Default)]
struct State {
    sources: HashMap<PathBuf, String>,
    /// The checked standard library.
    image: Option<Arc<[u8]>>,
    program: Option<Program>,
    output: Vec<u8>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::default();
}

fn with_state<T>(f: impl FnOnce(&mut State) -> T) -> T {
    STATE.with_borrow_mut(f)
}

/// Memory for one argument, in bytes. The call that gets the argument frees it.
#[unsafe(no_mangle)]
pub extern "C" fn allocate(length: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; length].into_boxed_slice()).cast()
}

/// # Safety
/// `at` is from [`allocate`] with the same length, and is used once.
unsafe fn bytes(at: *mut u8, length: usize) -> Vec<u8> {
    unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(at, length)) }.into_vec()
}

/// # Safety
/// As for [`bytes`].
unsafe fn text(at: *mut u8, length: usize) -> String {
    String::from_utf8(unsafe { bytes(at, length) }).expect("text in UTF-8")
}

#[unsafe(no_mangle)]
pub extern "C" fn start() {
    std::panic::set_hook(Box::new(|panic| {
        let text = panic.to_string();
        unsafe { failed(text.as_ptr(), text.len()) }
    }));
}

#[unsafe(no_mangle)]
pub extern "C" fn output() -> *const u8 {
    with_state(|s| s.output.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn output_length() -> usize {
    with_state(|s| s.output.len())
}

#[unsafe(no_mangle)]
pub extern "C" fn forget_sources() {
    with_state(|s| s.sources.clear());
}

/// # Safety
/// The arguments are from [`allocate`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn add_source(path: *mut u8, path_length: usize, source: *mut u8, source_length: usize) {
    let (path, source) = unsafe { (text(path, path_length), text(source, source_length)) };
    with_state(|s| s.sources.insert(normal(Path::new(&path)), source));
}

/// # Safety
/// The arguments are from [`allocate`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn use_library(image: *mut u8, length: usize) {
    let image = unsafe { bytes(image, length) };
    with_state(|s| s.image = Some(image.into()));
}

/// Checks a file. The output is a report in JSON.
///
/// # Safety
/// The arguments are from [`allocate`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn check(file: *mut u8, file_length: usize, source: *mut u8, source_length: usize) {
    let (file, source) = unsafe { (text(file, file_length), text(source, source_length)) };
    with_state(|s| {
        // Its memory is for the next one.
        s.program = None;
        let (program, report) = Program::check(&file, source, &s.sources, s.image.clone());
        s.program = Some(program);
        s.output = report.compact().into();
    });
}

/// The goals at a position, which counts from 0. The output is JSON.
#[unsafe(no_mangle)]
pub extern "C" fn info(line: u32, column: u32) {
    with_state(|s| {
        let found = s.program.as_mut().and_then(|p| p.info(line, column));
        s.output = found.unwrap_or(tautic_elab::json::Json::Null).compact().into();
    });
}

/// Compiles the checked program. The output is a WebAssembly module, or the reason why there is none.
#[unsafe(no_mangle)]
pub extern "C" fn compile() -> bool {
    with_state(|s| {
        let compiled = s.program.as_mut().ok_or("Nothing is checked yet".to_owned()).and_then(Program::compile);
        let done = compiled.is_ok();
        s.output = compiled.unwrap_or_else(String::into_bytes);
        done
    })
}

/// Whether the last check has taken the module at `path` from the checked library.
///
/// # Safety
/// The arguments are from [`allocate`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn has_used(path: *mut u8, length: usize) -> bool {
    let path = unsafe { text(path, length) };
    with_state(|s| s.program.as_ref().is_some_and(|p| p.library(&path) == Some(true)))
}
