//! `tautic repl`: declarations and questions, one after the other.

use crate::check::{self, shown};
use crate::diagnostic::Diagnostic;
use crate::packages::Store;
use crate::{VERSION, put};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use tautic_elab::{Elab, Name};

fn fresh(paths: &[PathBuf]) -> Elab {
    let mut e = Elab::on_stack();
    e.files.paths = paths.to_vec();
    e.files.packages = Store::default().of(Path::new("."));
    e
}

/// How many brackets a line leaves open.
fn balance(line: &str) -> i32 {
    let code = line.split("//").next().unwrap_or("");
    let one = |c| match c {
        '{' | '(' | '[' => 1,
        '}' | ')' | ']' => -1,
        _ => 0,
    };
    code.chars().map(one).sum()
}

pub fn run(paths: &[PathBuf]) {
    say!("Tautic v{VERSION} — Sound Dependently-Typed Program Verifier (Scala 3 brace syntax)");
    say!("Type declarations (multi-line {{ ... }} supported), #check, #eval, :load <file>, :env, :help, or :quit");
    let mut e = fresh(paths);
    let mut lines = std::io::stdin().lock().split(b'\n').map_while(Result::ok);
    let mut ask = |prompt: &str| {
        put(prompt);
        let _ = std::io::stdout().flush();
        let line = String::from_utf8_lossy(&lines.next()?).into_owned();
        Some(line.strip_suffix('\r').map(str::to_owned).unwrap_or(line))
    };
    while let Some(first) = ask("tautic> ") {
        let command = first.trim();
        if command.is_empty() {
            continue;
        }
        if command == ":quit" || command == ":q" {
            return;
        }
        if command.starts_with(':') {
            obey(&mut e, command, paths);
            continue;
        }
        let mut open = balance(&first);
        let mut text = first;
        while open > 0 {
            let Some(line) = ask("     ... ") else { break };
            open += balance(&line);
            text = text + "\n" + &line;
        }
        let (declared, told) = (e.env.order.len(), e.env.reports.len());
        match e.check_more(Path::new("<repl>"), &text) {
            Err(d) => say!("{}", Diagnostic::of(&e, &d).human(Some(&text))),
            Ok(()) => {
                e.env.order[declared..].iter().for_each(|n| say!("Verified: {}", e.text(*n)));
                e.env.reports[told..].iter().for_each(|r| say!("[#{}] {}", r.directive, r.output));
            }
        }
    }
}

fn obey(e: &mut Elab, command: &str, paths: &[PathBuf]) {
    match command {
        ":help" | ":h" => say!("{}", include_str!("../template/repl.txt")),
        ":reset" => {
            *e = fresh(paths);
            say!("Environment reset.");
        }
        ":env" => {
            let list = |what: &str, f: &dyn Fn(Name) -> bool| {
                let mut names: Vec<&str> = e.env.order.iter().filter(|n| f(**n)).map(|n| e.text(*n)).collect();
                names.sort_unstable();
                names.dedup();
                say!("{what}({}): {}", names.len(), names.join(", "));
            };
            list("Inductives ", &|n| e.inductive(n).is_some());
            list("Functions  ", &|n| e.def(n).is_some_and(|d| !d.property));
            list("Properties   ", &|n| e.def(n).is_some_and(|d| d.property));
            let axioms = shown(e, e.env.order.iter().copied().filter(|n| e.is_axiom(*n)));
            if axioms.is_empty() {
                say!("Trust:     100% axiom-free!");
            } else {
                say!("Axioms:    {}", axioms.join(", "));
            }
        }
        _ => match command.strip_prefix(":load ") {
            Some(path) => load(e, path.trim()),
            None => say!("Unknown REPL command '{command}'. Type :help for available commands."),
        },
    }
}

fn load(e: &mut Elab, path: &str) {
    let told = e.env.reports.len();
    let result = check::source(Path::new(path)).and_then(|text: String| e.check_more(Path::new(path), &text).map_err(|d| Diagnostic::of(e, &d)));
    if let Err(d) = result {
        return say!("{}", d.human(None));
    }
    say!("Loaded and kernel-verified '{path}' ({} total declarations).", e.env.order.len());
    e.env.reports[told..].iter().for_each(|r| say!("[#{}] {}", r.directive, r.output));
}
