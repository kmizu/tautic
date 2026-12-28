//! Compares the errors with those of the Scala elaborator. `ErrorExport` in `src/test/scala` writes the files that `replay`
//! reads: programs, each with the errors in it.

use crate::Elab;
use std::path::Path;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use tautic_syntax::trace::{escape, unescape};

/// The errors in a program: code, place, message, hint, expected and found. Without errors, the answers of its directives.
fn findings(path: &str, text: &str, image: Option<&Arc<[u8]>>) -> Vec<String> {
    let line = |kind: &str, fields: &[&str]| {
        let fields = fields.iter().map(|f| escape(&f.replace('\t', " ")));
        std::iter::once(kind.to_owned()).chain(fields).collect::<Vec<_>>().join("\t")
    };
    Elab::run(|e| {
        assert!(image.is_none_or(|i| e.use_library(i.clone())), "an image of this version");
        e.files.paths = vec![".".into(), "stdlib".into()];
        let Err(errors) = e.check_program(Path::new(path), Some(text)) else {
            return e.env.reports.iter().map(|r| line("report", &[&r.directive, &r.output])).collect();
        };
        errors
            .iter()
            .map(|d| {
                let (p, source) = (&d.problem, e.sources.get(d.problem.file as usize));
                let at = |n| source.map_or(0, |s| s.offset(n));
                let place = format!("{}-{}", at(p.span.start), at(p.span.end));
                let [hint, expected, found] = [&p.hint, &d.expected, &d.found].map(|t| t.as_deref().unwrap_or("~"));
                line("error", &[p.code, &place, &p.message, hint, expected, found])
            })
            .collect()
    })
}

/// What has to be the same: unknown types may have other numbers, and the kernel words its errors itself.
fn essence(line: &str) -> String {
    let fields: Vec<&str> = line.split('\t').collect();
    if fields[0] == "error" && fields[1].starts_with('K') {
        return fields[..3].join("\t");
    }
    let mut parts = line.split("$meta_");
    let first = parts.next().unwrap().to_owned();
    parts.fold(first, |all, part| all + "$meta" + part.trim_start_matches(|c: char| c.is_ascii_digit()))
}

/// Check every program of `trace` and call `differs` with its number, its text, the wanted errors and the own ones where these
/// are not the same. Returns how many programs there are.
pub fn replay(trace: &str, image: Option<&Arc<[u8]>>, differs: impl Fn(usize, &str, &[&str], &[String]) + Sync) -> usize {
    let mut programs: Vec<(&str, String, Vec<&str>)> = vec![];
    for line in trace.lines() {
        let (kind, rest) = line.split_once('\t').expect("a line of a trace");
        if kind == "source" {
            let (path, text) = rest.split_once('\t').expect("a source");
            programs.push((path, unescape(text), vec![]));
        } else {
            programs.last_mut().expect("a source before its errors").2.push(line);
        }
    }
    let (next, shown) = (AtomicUsize::new(0), Mutex::new(()));
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| {
                loop {
                    let number = next.fetch_add(1, Ordering::Relaxed);
                    let Some((path, text, wanted)) = programs.get(number) else { break };
                    let own = findings(path, text, image);
                    if !own.iter().map(|l| essence(l)).eq(wanted.iter().map(|l| essence(l))) {
                        let _one = shown.lock().unwrap();
                        differs(number, text, wanted, &own);
                    }
                }
            });
        }
    });
    programs.len()
}
