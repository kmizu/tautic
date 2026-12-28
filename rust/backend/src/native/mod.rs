//! From LLVM IR to an executable, with clang.
//!
//! The C runtime comes compiled with the toolchain, see [`Clang::prepare`]: as objects, and as copies of its small functions
//! that clang can inline into a program. For another clang, it is compiled once and kept in a directory. Large modules are
//! compiled in several parts at the same time.

mod parts;

use crate::llvm::Output;
use parts::Ir;
use std::ffi::OsStr;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

/// The sources of the runtime, in the order in which they make one file.
macro_rules! sources {
    ($($name:literal)*) => { concat!($(include_str!(concat!("../../../runtime/c/", $name, ".c")), "\n"),*) };
}
const RUNTIME: &str =
    sources!("value" "integer" "text" "system" "io" "tls" "net" "collections" "bytes" "hash" "float" "foreign" "process");

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Optimized,
    /// Compiles faster.
    Fast,
    /// With the information for a debugger.
    Debug,
}

pub struct Clang<'a> {
    pub command: &'a [String],
    /// More arguments, such as `-DTAUT_CHECK`.
    pub flags: &'a [String],
    /// Where [`Clang::prepare`] has put the runtime, if it did.
    pub prepared: Option<&'a Path>,
    /// Where a runtime is kept that had to be compiled for a program.
    pub cache: &'a Path,
}

/// The names of the directories for one compiler and its flags.
struct Runtime {
    /// The objects of the runtime. A file `lld` tells that the compiler finds LLD, which is faster than the usual linker
    /// of Linux.
    objects: String,
    /// The copies of small functions.
    small: String,
}

/// The files in `dir` with this extension, in order.
fn files(dir: &Path, extension: &str) -> Result<Vec<PathBuf>, String> {
    let all = std::fs::read_dir(dir).map_err(|e| format!("Cannot read {}: {e}", dir.display()))?;
    let mut all: Vec<PathBuf> = all.flatten().map(|f| f.path()).filter(|p| p.extension() == Some(OsStr::new(extension))).collect();
    all.sort();
    Ok(all)
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("Cannot read {}: {e}", path.display()))
}

fn processors() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// Runs a command, and gives what it printed if it fails.
fn run(command: &mut Command) -> Result<(), String> {
    let done = command.stdin(Stdio::null()).output().map_err(|e| format!("Cannot run clang: {e}"))?;
    if done.status.success() {
        return Ok(());
    }
    let text = [done.stdout, done.stderr].concat();
    let exit = done.status.code().map_or("by a signal".into(), |c| c.to_string());
    Err(format!("clang failed (exit {exit}):\n{}", String::from_utf8_lossy(&text)))
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("Cannot write {}: {e}", path.display()))
}

/// Runs `f` for each item, all at the same time, and gives the first error.
fn at_once<T: Sync>(items: &[T], f: impl Fn(&T) -> Result<(), String> + Sync) -> Result<(), String> {
    std::thread::scope(|s| {
        let all: Vec<_> = items.iter().map(|x| s.spawn(|| f(x))).collect();
        all.into_iter().map(|t| t.join().expect("no panic")).collect()
    })
}

impl Clang<'_> {
    fn command<S: AsRef<OsStr>>(&self, args: impl IntoIterator<Item = S>) -> Command {
        let mut c = Command::new(&self.command[0]);
        c.args(&self.command[1..]).args(if cfg!(windows) { &[][..] } else { &["-pthread"] }).args(self.flags);
        c.arg("-Wno-override-module").args(args);
        c
    }

    /// The same for the same compiler in another directory.
    fn runtime(&self) -> Result<Runtime, String> {
        let done = Command::new(&self.command[0]).args(&self.command[1..]).arg("--version").output();
        let text = done.map_err(|e| format!("Cannot run clang: {e}"))?.stdout;
        let text = String::from_utf8_lossy(&text);
        let version: Vec<&str> = text.lines().filter(|l| l.contains("version") || l.starts_with("Target:")).collect();
        let mut key = DefaultHasher::new();
        (RUNTIME, &self.command[1..], self.flags, version, env!("CARGO_PKG_VERSION")).hash(&mut key);
        let key = key.finish();
        Ok(Runtime { objects: format!("runtime-{key:016x}"), small: format!("inline-{key:016x}") })
    }

    /// Compiles the runtime into `dir`, so that no program has to wait for it. In one part, it becomes a bit faster than
    /// the one that is made while somebody waits.
    pub fn prepare(&self, dir: &Path) -> Result<(), String> {
        let runtime = self.runtime()?;
        self.make_runtime(&runtime, dir, true, 1)
    }

    pub fn is_prepared(&self, dir: &Path) -> Result<bool, String> {
        let runtime = self.runtime()?;
        Ok(dir.join(runtime.objects).is_dir() && dir.join(runtime.small).is_dir())
    }

    /// Compiles the runtime for `mode` if there is none yet. [`Clang::build`] does that too.
    pub fn ready(&self, mode: Mode) -> Result<(), String> {
        self.parts_of_runtime(mode).map(|_| ())
    }

    /// The directory of the objects, and the copies of small functions that `mode` needs.
    fn parts_of_runtime(&self, mode: Mode) -> Result<(PathBuf, Vec<PathBuf>), String> {
        // Only one thread compiles it.
        static MAKING: Mutex<()> = Mutex::new(());
        let _one = MAKING.lock().unwrap_or_else(|e| e.into_inner());
        let runtime = self.runtime()?;
        // This may make the objects, too.
        let small = if mode == Mode::Optimized { files(&self.find(&runtime, &runtime.small)?, "bc")? } else { vec![] };
        Ok((self.find(&runtime, &runtime.objects)?, small))
    }

    /// The directory `name`, which is made if there is none.
    fn find(&self, runtime: &Runtime, name: &str) -> Result<PathBuf, String> {
        let known = || self.prepared.into_iter().chain([self.cache]).map(|d| d.join(name)).find(|d| d.is_dir());
        if let Some(dir) = known() {
            return Ok(dir);
        }
        self.make_runtime(runtime, self.cache, name == runtime.small, processors())?;
        known().ok_or_else(|| format!("Cannot write to {}", self.cache.display()))
    }

    /// `small` tells whether to make the copies of small functions too. They take longer than the objects alone.
    fn make_runtime(&self, runtime: &Runtime, dir: &Path, small: bool, parts: usize) -> Result<(), String> {
        let failed = |e: std::io::Error| format!("Cannot write to {}: {e}", dir.display());
        std::fs::create_dir_all(dir).map_err(failed)?;
        let work = tempfile::Builder::new().prefix("making-").tempdir_in(dir).map_err(failed)?;
        let folder = |name: &str| std::fs::create_dir(work.path().join(name)).map(|()| work.path().join(name)).map_err(failed);
        let (objects, copies) = (folder("objects")?, folder("small")?);
        let source = work.path().join("runtime.c");
        let plain = work.path().join("plain.ll");
        write(&source, RUNTIME)?;
        const C: [&str; 8] = ["-x", "c", "-std=c11", "-D_GNU_SOURCE", "-fno-strict-aliasing", "-O2", "-S", "-emit-llvm"];
        const AS_IT_IS: [&str; 2] = ["-Xclang", "-disable-llvm-passes"];
        run(self.command(C).args(AS_IT_IS).arg(&source).arg("-o").arg(&plain))?;
        let shared = Ir::read(&read(&plain)?).shared("taut.");
        let parts: Vec<(usize, String)> = Ir::read(&shared).split(parts).into_iter().enumerate().collect();
        at_once(&parts, |(i, text)| {
            let file = |kind: &str| work.path().join(format!("{kind}{i}.ll"));
            let object = objects.join(format!("runtime{i}.o"));
            write(&file("part"), text)?;
            if !small {
                return run(self.command(["-O2", "-c"]).arg(file("part")).arg("-o").arg(object));
            }
            run(self.command(["-O2", "-S", "-emit-llvm"]).arg(file("part")).arg("-o").arg(file("optimized")))?;
            // The passes make functions and tables that only this part can name. A copy of a small function can need them.
            let optimized = Ir::read(&read(&file("optimized"))?).shared(&format!("taut.{i}."));
            write(&file("optimized"), &optimized)?;
            write(&file("small"), &Ir::read(&optimized).copies())?;
            let bitcode = copies.join(format!("small{i}.bc"));
            run(self.command(["-O2", "-c", "-emit-llvm"]).args(AS_IT_IS).arg(file("small")).arg("-o").arg(bitcode))?;
            run(self.command(["-O2", "-c"]).args(AS_IT_IS).arg(file("optimized")).arg("-o").arg(object))
        })?;
        if cfg!(target_os = "linux") {
            write(&source, "int main(void) { return 0; }\n")?;
            let trial = work.path().join("trial");
            if run(self.command(["-fuse-ld=lld", "-x", "c"]).arg(&source).arg("-o").arg(trial)).is_ok() {
                write(&objects.join("lld"), "")?;
            }
        }
        for (from, name) in [(objects, &runtime.objects), (copies, &runtime.small)] {
            // Another process may have made the same directory in the meantime. Then the renaming fails, which is fine.
            if (small || *name == runtime.objects) && !dir.join(name).is_dir() {
                let _ = std::fs::rename(from, dir.join(name));
            }
        }
        Ok(())
    }

    /// Makes the executable `exe`. The files in between are in `work`, a directory that exists.
    pub fn build(&self, program: &Output, mode: Mode, work: &Path, exe: &Path) -> Result<(), String> {
        let (objects, small) = self.parts_of_runtime(mode)?;
        let texts = match mode {
            // The information for a debugger refers to the whole module.
            Mode::Debug => vec![program.ir.clone()],
            _ => Ir::read(&program.ir).split(processors()),
        };
        let sources: Vec<PathBuf> = (0..texts.len()).map(|i| work.join(format!("part{i}.ll"))).collect();
        let parts: Vec<_> = sources.iter().zip(&texts).collect();
        at_once(&parts, |(file, text)| {
            write(file, text)?;
            let mut c = self.command([if mode == Mode::Optimized { "-O2" } else { "-O0" }, "-c"]);
            if mode == Mode::Debug {
                c.arg("-g");
            }
            for file in &small {
                c.args(["-Xclang", "-mlink-bitcode-file", "-Xclang"]).arg(file);
            }
            run(c.arg(file).arg("-o").arg(file.with_extension("o")))
        })?;
        let mut link = self.command(objects.join("lld").exists().then_some("-fuse-ld=lld"));
        link.args(sources.iter().map(|f| f.with_extension("o"))).args(files(&objects, "o")?).arg("-o").arg(exe);
        if cfg!(windows) {
            // With this variable, clang would only look there and no longer find the libraries of the system.
            if let Some(folders) = std::env::var_os("LIB") {
                link.env_remove("LIB");
                for folder in std::env::split_paths(&folders).filter(|f| !f.as_os_str().is_empty()) {
                    link.arg("-L").arg(folder);
                }
            }
            link.args(["-lshell32", "-lws2_32", "-ladvapi32", "-lsecur32", "-lcrypt32", "-lncrypt", "-lbcrypt"]);
        } else if cfg!(target_os = "linux") {
            link.arg("-ldl");
        }
        run(link.args(&program.flags)).map_err(|e| {
            if program.flags.is_empty() {
                return e;
            }
            let folder = if cfg!(windows) { "LIB" } else { "LIBRARY_PATH" };
            format!(
                "{e}\nThe program calls C functions, so the linker needs {}. \
                 Install the development files of a missing library, or name their folder in {folder}.",
                program.flags.join(" ")
            )
        })?;
        if cfg!(target_os = "macos") && mode == Mode::Debug {
            // There, a program only refers to the information for a debugger in the objects, which will not stay.
            run(Command::new("dsymutil").arg(exe)).map_err(|e| e.replacen("clang", "dsymutil", 1))?;
        }
        Ok(())
    }
}
