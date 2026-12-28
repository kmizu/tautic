//! From a source to a program that runs, with the clang that is installed.

use std::path::Path;
use std::process::Command;
use tautic_backend::native::{Clang, Mode};
use tautic_backend::{debug::Debug, llvm, own, prepare};
use tautic_elab::Elab;
use tautic_syntax::Session;

const PROGRAM: &str = r#"import Prelude.*
import AppIO.*
import List.*
import String.*

def digits(n: BigInt): List[String] = { [bigIntToString(n), bigIntToString(n * n)] }

def main: AppIO[Unit] = { do {
  printLine(strJoin(" ", digits(12345678901234567890z)))
} }
"#;

fn output(program: &str, debug: bool, narrow: bool) -> llvm::Output {
    Elab::run(|e| {
        e.files.paths = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib")];
        e.places.wanted = true;
        let errors = e.check_program(Path::new("Test.taut"), Some(program)).err().unwrap_or_default();
        assert!(errors.is_empty(), "{errors:?}");
        let (mut module, _) = tautic_erase::extract(e, &Default::default()).unwrap();
        let facts = tautic_erase::facts::facts(e, &module);
        let main = e.sources.iter().position(|s| s.path == "Test.taut").unwrap() as u32;
        let mut session = Session { names: std::mem::take(&mut e.k.names), sources: std::mem::take(&mut e.sources) };
        prepare::prepare(&mut module, &mut session.names, &facts);
        let checked = own::check(module, &mut session.names, &facts);
        assert!(checked.errors.is_empty());
        let info = debug.then(|| Debug::new(&checked.program, &session, &facts, main));
        let options = llvm::Options { narrow, target: llvm::Target::host() };
        llvm::emit(&checked.program, &session, &facts, info, options).unwrap()
    })
}

#[test]
fn a_program_runs_in_every_mode() {
    let command = std::env::var("TAUTIC_CLANG").unwrap_or("clang".into());
    let command: Vec<String> = command.split_whitespace().map(str::to_owned).collect();
    let dir = tempfile::tempdir().unwrap();
    let (ready, cache, work) = (dir.path().join("ready"), dir.path().join("cache"), dir.path().join("work"));
    std::fs::create_dir(&work).unwrap();
    let clang = Clang { command: &command, flags: &[], prepared: Some(&ready), cache: &cache };
    let run = |mode: Mode| {
        let exe = dir.path().join("program.exe");
        clang.build(&output(PROGRAM, mode == Mode::Debug, false), mode, &work, &exe).unwrap();
        let done = Command::new(exe).output().unwrap();
        assert!(done.status.success(), "{mode:?}: {done:?}");
        assert_eq!(String::from_utf8(done.stdout).unwrap().trim_end(), "12345678901234567890 152415787532388367501905199875019052100");
    };
    // The runtime is compiled for the first program.
    run(Mode::Fast);
    assert!(cache.is_dir());
    std::fs::remove_dir_all(&cache).unwrap();
    // It comes with the toolchain, so nothing is compiled for a program.
    clang.prepare(&ready).unwrap();
    [Mode::Optimized, Mode::Fast, Mode::Debug].into_iter().for_each(run);
    assert!(!cache.exists());
}

/// With `narrow`, almost every number counts as large, so the code for these runs on small ones too.
#[test]
fn numbers_of_every_size_go_through_the_code_for_large_ones() {
    let programs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs");
    let dir = tempfile::tempdir().unwrap();
    let command = std::env::var("TAUTIC_CLANG").unwrap_or("clang".into());
    let command: Vec<String> = command.split_whitespace().map(str::to_owned).collect();
    let clang = Clang { command: &command, flags: &[], prepared: None, cache: &dir.path().join("cache") };
    for name in ["LargeNumbers", "LlvmCollections", "LlvmOwnership", "DataLibrary"] {
        let program = std::fs::read_to_string(programs.join(format!("{name}.taut"))).unwrap();
        let [small, large] = [true, false].map(|narrow| {
            let exe = dir.path().join("program.exe");
            clang.build(&output(&program, false, narrow), Mode::Fast, dir.path(), &exe).unwrap();
            let done = Command::new(exe).output().unwrap();
            assert!(done.status.success(), "{name}: {done:?}");
            String::from_utf8(done.stdout).unwrap()
        });
        assert_eq!(small, large, "{name}");
    }
}
