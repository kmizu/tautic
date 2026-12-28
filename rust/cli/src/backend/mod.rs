//! Compiling programs, with clang or to WebAssembly.

pub mod ownership;
pub mod toolchain;

use crate::check::Input;
use crate::projects::Program;
use ownership::Checked;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use tautic_backend::native::{Clang, Mode};
use tautic_backend::{debug, entry, llvm, prepare, wasm};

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

const NEEDS: &str = "Compiling a program needs clang 15 or later. Run `tautic toolchain install` to download one.";
const RULES: &str = "Compiled programs free memory without a garbage collector and need these rules. `tautic run` runs the program without them.";
/// Where the installer of LLVM puts it, which is not on PATH by default.
const ON_WINDOWS: &str = "C:\\Program Files\\LLVM\\bin\\clang.exe";

/// Checks and compiles a program.
pub fn compile(program: &Program, output: &Path, options: Options) -> Result<Compiled, String> {
    if options.wasm {
        return match options {
            Options { debug: true, .. } => Err("Debug information needs --backend llvm.".into()),
            Options { dev: true, .. } => Err("--dev needs --backend llvm.".into()),
            _ => to_wasm(program, output),
        };
    }
    make_parent(output)?;
    native(program, output, options)
}

fn make_parent(path: &Path) -> Result<(), String> {
    let parent = path.parent().unwrap_or(Path::new(""));
    std::fs::create_dir_all(parent).map_err(|e| format!("Error: {}: {e}", parent.display()))
}

fn save(path: &Path, bytes: impl AsRef<[u8]>) -> Result<(), String> {
    std::fs::write(path, bytes).map_err(|e| format!("Error: {}: {e}", path.display()))
}

/// The name of a module for a file.
fn module_name(file: &Path) -> String {
    let name = file.file_stem().unwrap_or_default().to_string_lossy();
    name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

fn told(errors: &[crate::diagnostic::Diagnostic]) -> String {
    let one = |d: &crate::diagnostic::Diagnostic| d.human(std::fs::read_to_string(&d.at.file).ok().as_deref());
    errors.iter().map(one).collect::<Vec<_>>().join("\n")
}

fn compiled(backend: &'static str, output: PathBuf, m: &tautic_erase::Manifest) -> Compiled {
    Compiled { backend, output, properties: m.properties.len(), erased: m.propositions.len(), axiom_free: m.axioms.is_empty() }
}

/// Writes `output.wasm` and the module for browsers `output.mjs`.
fn to_wasm(program: &Program, output: &Path) -> Result<Compiled, String> {
    let (bytes, manifest) = crate::check::with_checker(Input::new(&program.file, &program.paths).strict(program.policy.strict), |e| {
        crate::check::check(e, Input::new(&program.file, &program.paths)).map_err(|errors| told(&errors[..1]))?;
        let options = ownership::options(program.policy, module_name(&program.file));
        let (mut module, manifest) = tautic_erase::extract(e, &options)?;
        let facts = tautic_erase::facts::facts(e, &module);
        e.reading(|session| {
            prepare::integers(&mut module, &mut session.names, &facts);
            if entry::uses_requests(&module, &session.names) {
                return Err("readInput, printError, setExitCode, getEnv, currentMillis, appendFile, deleteFile, listFiles, foldFile, \
                            runCommand and callC need --backend llvm."
                    .to_owned());
            }
            let bytes = wasm::emit(&module, &session.names).map_err(|e| format!("WebAssembly compilation failed: {e}"))?;
            Ok((bytes, manifest))
        })
    })?;
    make_parent(output)?;
    let base = output.display().to_string();
    let base = base.strip_suffix(".wasm").unwrap_or(&base);
    let wasm = PathBuf::from(format!("{base}.wasm"));
    save(Path::new(&format!("{base}.mjs")), include_str!("../../../../src/main/resources/tautic/wasm.mjs"))?;
    save(&wasm, bytes)?;
    Ok(compiled("wasm", wasm, &manifest))
}

/// Runs a compiler. Gives the exit code and everything that it prints.
fn output(command: &[String], args: &[&str]) -> io::Result<(i32, String)> {
    let done = Command::new(&command[0]).args(&command[1..]).args(args).output()?;
    let text = [done.stdout, done.stderr].concat();
    Ok((done.status.code().unwrap_or(-1), String::from_utf8_lossy(&text).into_owned()))
}

/// The command for a clang that reads the output, which has opaque pointers.
pub fn clang() -> Option<Vec<String>> {
    toolchain::command().or_else(|| {
        let on_windows = cfg!(windows).then_some(ON_WINDOWS);
        std::iter::once("clang").chain(on_windows).map(|c| vec![c.to_owned()]).find(|command| {
            let Ok((0, text)) = output(command, &["--version"]) else { return false };
            let version = text.split("version ").nth(1).map(|v| v.chars().take_while(char::is_ascii_digit).collect::<String>());
            version.and_then(|v| v.parse().ok()).is_some_and(|v: u32| v >= 15)
        })
    })
}

fn native(program: &Program, out: &Path, options: Options) -> Result<Compiled, String> {
    let command = clang().ok_or(NEEDS)?;
    let clang = Clang { command: &command, flags: &[], prepared: Some(&toolchain::prepared()), cache: &toolchain::cache() };
    let mode = match options {
        Options { debug: true, .. } => Mode::Debug,
        Options { dev: true, .. } => Mode::Fast,
        _ => Mode::Optimized,
    };
    std::thread::scope(|scope| {
        // If the runtime does not come with the compiler, it is compiled while the program is checked. `build` tells the
        // error if that fails.
        scope.spawn(|| clang.ready(mode));
        // The debugger needs the places in the bodies of the library, which its checked form does not have.
        let input = Input::new(&program.file, &program.paths).strict(options.debug);
        let emitted = ownership::checked(input, program.policy, module_name(&program.file), |e, result| {
            let checked = result.map_err(|errors| with_rules(told(&errors)))?;
            let problems = checked.problems(e);
            if !problems.is_empty() {
                return Err(with_rules(told(&problems)));
            }
            Ok((emit(e, &checked, options)?, checked.manifest))
        });
        let (emitted, manifest) = emitted?;
        let shown = out.display().to_string();
        let exe = if cfg!(windows) && !shown.to_lowercase().ends_with(".exe") { format!("{shown}.exe") } else { shown.clone() };
        save(Path::new(&format!("{shown}.ll")), &emitted.ir)?;
        let work = tempfile::Builder::new().prefix("tautic-build").tempdir().map_err(|e| format!("clang failed: {e}"))?;
        clang.build(&emitted, mode, work.path(), Path::new(&exe))?;
        Ok(compiled("llvm", exe.into(), &manifest))
    })
}

fn emit(e: &mut tautic_elab::Elab, checked: &Checked, options: Options) -> Result<llvm::Output, String> {
    let file = e.file;
    e.reading(|session| {
        let program = &checked.program.program;
        let info = options.debug.then(|| debug::Debug::new(program, session, &checked.facts, file));
        llvm::emit(program, session, &checked.facts, info, llvm::Options { narrow: false, target: llvm::Target::host() })
    })
}

fn with_rules(error: String) -> String {
    if error.contains("error[E120]") || error.contains("error[E121]") { format!("{}\n\n{RULES}", error.trim_end()) } else { error }
}

/// Whether a program that uses axioms can run without them, or why not.
pub fn erasable(e: &mut tautic_elab::Elab) -> Result<(), String> {
    tautic_erase::extract(e, &Default::default()).map(|_| ())
}
