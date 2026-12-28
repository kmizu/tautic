//! `tautic-lean COMMAND FILE` writes what the compiler does, so that the checks in `verification/lean` can compare it with
//! the models that the proofs are about.

mod graph;
mod observe;
mod owned;
mod raw;
mod recheck;
mod replay;
mod terms;
mod translate;

use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["owned", out] => tautic_kernel::on_stack(|| owned::write(Path::new(out))),
        ["replay", file] => tautic_kernel::with_stack(|k| replay::compare(k, Path::new(file))),
        ["graph", out] => graph::write(Path::new(out)),
        ["observe", out] => tautic_kernel::with_stack(|k| observe::write(k, Path::new(out))),
        _ => Err("Usage: tautic-lean replay|observe|graph|owned FILE".into()),
    };
    if let Err(message) = result {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
