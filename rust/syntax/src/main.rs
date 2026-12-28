//! `tautic-syntax TRACE...` compares this parser with the Scala one.
//! `tautic-syntax --times FILE...` parses files and tells how long it took.

use std::path::Path;
use std::time::Instant;
use tautic_syntax::modules::{Loader, Options};
use tautic_syntax::{Session, trace};

/// Enough for deeply nested programs. Pages that are not used cost nothing.
const STACK: usize = 1 << 30;

fn main() {
    let failed = std::thread::Builder::new().stack_size(STACK).spawn(run).expect("a thread").join().expect("no panic");
    std::process::exit(failed as i32);
}

fn run() -> bool {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--times") {
        return times(&args[1..]);
    }
    let mut failed = false;
    for path in &args {
        let mut report = trace::Report::default();
        trace::replay(&std::fs::read_to_string(path).expect("a trace"), &mut report);
        println!("{path}: {} sources, {} refused by both, {} differences", report.sources, report.refused, report.differences.len());
        report.differences.iter().take(20).for_each(|d| println!("{d}"));
        failed |= !report.differences.is_empty();
    }
    failed
}

fn times(files: &[String]) -> bool {
    let start = Instant::now();
    let (mut session, mut loader) = (Session::default(), Loader::default());
    let options = Options { paths: vec![".".into()], ..Default::default() };
    let (mut resolving, mut parsing, mut tokens, mut nodes) = (0.0, 0.0, 0, 0);
    let mut failed = false;
    for file in files {
        let from = Instant::now();
        match loader.resolve(&mut session, Path::new(file), None, &options) {
            Err(e) => {
                println!("{file}: {} {}", e.code, e.message);
                failed = true;
            }
            Ok(module) => {
                resolving += from.elapsed().as_secs_f64();
                let from = Instant::now();
                let (tree, errors) = module.parse(&mut session);
                parsing += from.elapsed().as_secs_f64();
                tokens += trace::count(&module);
                nodes += tree.exprs.len() + tree.tactics.len();
                failed |= !errors.is_empty();
            }
        }
    }
    let ms = |s: f64| s * 1000.0;
    println!("{} files, {tokens} tokens, {nodes} nodes", files.len());
    println!("reading and names {:.1} ms, parsing {:.1} ms, all {:.1} ms", ms(resolving), ms(parsing), ms(start.elapsed().as_secs_f64()));
    failed
}
