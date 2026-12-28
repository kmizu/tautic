use std::process::ExitCode;
use std::time::Instant;
use tautic_kernel::{trace::Trace, with_stack};

/// Answer the questions of traces again: `tautic-kernel [--times] FILE...`.
fn main() -> ExitCode {
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    let times = files.iter().position(|a| a == "--times").map(|i| files.remove(i)).is_some();
    if files.is_empty() {
        eprintln!("usage: tautic-kernel [--times] FILE...");
        return ExitCode::from(2);
    }
    let mut ok = true;
    for file in files {
        let data = match std::fs::read(&file) {
            Ok(data) => data,
            Err(e) => {
                eprintln!("{file}: {e}");
                return ExitCode::from(2);
            }
        };
        ok &= with_stack(|k| {
            let start = Instant::now();
            let trace = Trace::read(k, &data);
            let read = start.elapsed();
            let r = trace.replay(k);
            println!(
                "{file}: {} questions, {} accepted and {} refused by both ({} with another code), {} where Scala gave up, {} differences",
                trace.len(),
                r.accepted,
                r.refused,
                r.other_code,
                r.gave_up,
                r.differences.len()
            );
            println!("  read in {:.1} ms, answered in {:.1} ms", read.as_secs_f64() * 1e3, r.time.as_secs_f64() * 1e3);
            if times {
                r.slowest.iter().take(15).for_each(|(t, what)| println!("  {:8.1} ms {what}", t.as_secs_f64() * 1e3));
            }
            r.differences.iter().take(20).for_each(|d| println!("  {d}"));
            r.differences.is_empty()
        });
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
