//! `tautic-backend [--times] [--texts DIR] TRACE...` compares this part of the compiler with the one in Scala.

use tautic_backend::trace;

/// Enough for deeply nested programs. Pages that are not used cost nothing.
const STACK: usize = 1 << 30;

fn main() {
    let failed = std::thread::Builder::new().stack_size(STACK).spawn(run).expect("a thread").join().expect("no panic");
    std::process::exit(failed as i32);
}

fn run() -> bool {
    let (mut texts, mut times, mut failed) = (None, false, false);
    let mut args = std::env::args().skip(1);
    while let Some(path) = args.next() {
        match &*path {
            "--times" => times = true,
            "--texts" => {
                let dir = std::path::PathBuf::from(args.next().expect("a directory"));
                std::fs::create_dir_all(&dir).expect("a directory for texts");
                texts = Some(dir);
            }
            _ => {
                let mut report = trace::Report::default();
                trace::replay(&std::fs::read_to_string(&path).expect("a trace"), texts.clone(), &mut report);
                let trace::Report { programs, answers, refused, differences, times: [check, llvm, wasm] } = report;
                println!("{path}: {programs} programs, {refused} refused by the check, {answers} answers, {} differences", differences.len());
                if times {
                    println!("  check {check:.1?}, LLVM IR {llvm:.1?}, WebAssembly {wasm:.1?}");
                }
                differences.iter().take(20).for_each(|d| println!("{d}"));
                failed |= !differences.is_empty();
            }
        }
    }
    failed
}
