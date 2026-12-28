//! `tautic`: the commands, their arguments, what they print and how they exit.

/// Prints a line.
macro_rules! say {
    ($($arg:tt)*) => { crate::put(&(format!($($arg)*) + "\n")) };
}

mod agent;
mod args;
mod backend;
mod check;
mod config;
mod docs;
mod files;
mod format;
mod guide;
mod lsp;
mod mcp;
mod models;
mod packages;
mod projects;
mod repl;
mod reports;
mod run;
mod scenarios;
mod servers;
mod session;
mod surface;
mod synth;
mod watch;

use args::Args;
use backend::ownership::{self, Report};
use check::{Facts, Input, Outcome, Policy, all_json, with_program};
use diagnostic::Diagnostic;
use packages::{Locked, Store, Wanted};
use projects::Program;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::names::OWN;
use tautic_syntax::source::Source;
use tautic_view::{diagnostic, explain};

/// A release sets its own.
pub const VERSION: &str = match option_env!("TAUTIC_VERSION") {
    Some(version) => version,
    None => env!("CARGO_PKG_VERSION"),
};

/// Prints text with the names as the source spells them. A reader that has gone away is no error.
fn put(text: &str) {
    let _ = std::io::stdout().write_all(text.replace(OWN, "").as_bytes());
}

/// A command ends with an exit code, early after an error.
type Exit = Result<(), i32>;

/// Prints an error and ends the command.
fn fail<T>(code: i32, message: impl std::fmt::Display) -> Result<T, i32> {
    eprintln!("{message}");
    Err(code)
}

/// The same, for scripts that read JSON.
fn fail_as<T>(json: bool, code: i32, message: &str) -> Result<T, i32> {
    if json {
        say!("{}", obj! { "ok": false, "error": message }.pretty());
        return Err(code);
    }
    fail(code, message)
}

fn main() {
    let mut args = Args(std::env::args_os().skip(1).map(|a| a.to_string_lossy().into_owned()).collect());
    let stdlib = args.take_stdlib();
    let result = if args.0.is_empty() {
        usage();
        Ok(())
    } else {
        let command = args.0.remove(0);
        run(&command, &args, stdlib.as_deref())
    };
    let _ = std::io::stdout().flush();
    std::process::exit(result.err().unwrap_or(0));
}

fn usage() {
    say!("Tautic v{VERSION} — Pragmatic, Readable, AI-Friendly Dependently-Typed Program Verifier\n\n{}", include_str!("../template/usage.txt"));
}

fn run(command: &str, args: &Args, stdlib: Option<&Path>) -> Exit {
    let paths = &config::search_paths(Path::new("."), stdlib, &[]);
    match command {
        "lsp" => tautic_kernel::on_stack(|| Ok(lsp::Server::run(paths))),
        "run" => run_program(args, stdlib),
        "test" => run_tests(args, stdlib),
        "mcp" => Ok(mcp::run(stdlib)),
        "doctor" => doctor(args, paths, stdlib),
        "init" => init(args),
        "add" => add(args),
        "fetch" => fetch(args),
        "build" => build(args, stdlib),
        "compile" => compile(args, stdlib),
        "surface" => show_surface(args, paths),
        "fmt" => fmt(args),
        "check" => check_one(args, paths),
        "goals" => goals(args, paths),
        "verify-project" => verify_project(args, paths),
        "doc" => doc(args, paths),
        "search" => search(args, paths),
        "guide" => match guide::page(args.0.first().map_or("language", |a| a)) {
            Ok(text) => {
                say!("{text}");
                Ok(())
            }
            Err(message) => fail(2, message),
        },
        "version" | "--version" | "-v" => {
            say!("tautic {VERSION}");
            Ok(())
        }
        "--help" | "-h" | "help" => {
            usage();
            Ok(())
        }
        "model-check" => models::run(args, paths),
        "serve" => tautic_kernel::on_stack(|| Ok(session::run(paths))),
        "repl" => tautic_kernel::on_stack(|| Ok(repl::run(paths))),
        "synth" => synthesize(args, paths),
        "watch" => watch::run(args.plain(&[]).first().map_or(Path::new("."), Path::new), paths, policy(args)),
        "serve-web" => serve_web(args, paths),
        "serve-machine" => serve_machine(args, paths),
        "studio" | "ui" => studio(args, paths),
        "own" => own(args, paths),
        "toolchain" => toolchain(args),
        other => {
            eprintln!("Unknown command '{other}'");
            usage();
            Err(1)
        }
    }
}

fn run_program(args: &Args, stdlib: Option<&Path>) -> Exit {
    const USAGE: &str = "Usage: tautic run [file.taut|project] [--strict] [--total] [-- args...]";
    let (args, given) = match args.0.iter().position(|a| a == "--") {
        Some(at) => (Args(args.0[..at].to_vec()), args.0[at + 1..].to_vec()),
        None => (Args(args.0.clone()), vec![]),
    };
    if args.0.iter().any(|a| a == "--help" || a == "-h") {
        say!("{USAGE}");
        return Ok(());
    }
    if args.0.iter().any(|a| a.starts_with('-') && !["--strict", "--classical", "--total"].contains(&&**a)) {
        return fail(2, USAGE);
    }
    let program = program(&args, &args.plain(&[]), stdlib)?;
    let checked = with_program(Input::new(&program.file, &program.paths).strict(program.policy.strict), |e, result| {
        let text = std::fs::read_to_string(&program.file).ok();
        result.map_err(|errors| errors[0].human(text.as_deref()))?;
        let facts = Facts::of(e, program.policy.strict, program.policy.classical);
        if !facts.rejected.is_empty() {
            let file = program.file.display();
            return Err(format!("Strict run rejected: '{file}' uses axiom(s): {}", facts.rejected.join(", ")));
        }
        if program.policy.total && !facts.partial.is_empty() {
            return Err(format!("Total run rejected: partial definitions: {}", facts.partial.join(", ")));
        }
        let runnable = run::Runnable::of(e)?;
        if !facts.axioms.is_empty() {
            backend::erasable(e)?;
        }
        Ok(runnable)
    });
    let runnable = checked.or_else(|e| fail(1, e))?;
    tautic_runtime::start();
    let result = runnable.run(&run::Live { args: given }, u64::MAX);
    let code = tautic_runtime::end();
    match result {
        Err(e) => fail(1, e),
        Ok(()) if code != 0 => Err(code),
        Ok(()) => Ok(()),
    }
}

fn run_tests(args: &Args, stdlib: Option<&Path>) -> Exit {
    let json = args.has("--json");
    if args.0.iter().any(|a| a.starts_with('-') && !["--strict", "--classical", "--total", "--json"].contains(&&**a)) {
        const USAGE: &str = "Usage: tautic test [file.taut|project] [--strict] [--total] [--json]";
        if args.has("--help") {
            say!("{USAGE}");
            return Ok(());
        }
        return fail_as(json, 2, USAGE);
    }
    let program = program(args, &args.plain(&[]), stdlib)?;
    let tests = scenarios::run(&program).or_else(|e| fail_as(json, 1, &e))?;
    let passed = tests.iter().filter(|t| t.errors.is_empty()).count();
    let ok = passed == tests.len();
    if json {
        say!("{}", obj! { "ok": ok, "tests": tests.iter().map(scenarios::Outcome::json).collect::<Json>() }.pretty());
    } else {
        for test in &tests {
            say!("{} {}", if test.errors.is_empty() { "[PASS]" } else { "[FAIL]" }, test.name);
            test.errors.iter().for_each(|e| say!("  {e}"));
        }
        say!("{passed}/{} passed", tests.len());
    }
    if ok { Ok(()) } else { Err(1) }
}

/// Puts proofs into the holes of a file.
fn synthesize(args: &Args, paths: &[PathBuf]) -> Exit {
    let json = args.has("--json");
    let file = source_file("synth", args, &[])?;
    let shown = file.display();
    if !file.exists() {
        return fail(1, format!("Error: file not found: {shown}"));
    }
    let text = config::read(file).or_else(|e| fail(1, format!("Error: {e}")))?;
    let report = synth::fill(Input::new(file, paths).strict(args.has("--strict")), &text, args.has("--strict")).or_else(|d| refuse(json, &[d]))?;
    let wrote = args.has("--write") && report.accepted();
    if let Some(patched) = report.patched.as_ref().filter(|_| wrote) {
        write(file, patched)?;
    }
    if json {
        say!("{}", report.json().with("wroteFile", wrote).pretty());
        return Ok(());
    }
    if report.found.is_empty() {
        say!("No open holes to synthesize in '{shown}'.");
    }
    for hole in &report.found {
        let place = format!("?{} at {}:{}:{}", hole.name, hole.at.file, hole.at.start.line, hole.at.start.col);
        match &hole.answer {
            synth::Answer::Proved { whole, .. } => say!("[SYNTH OK] {place} -> replace with: {whole}"),
            synth::Answer::Refuted(example) => say!("[REFUTED ] {place} -> counterexample:\n{example}"),
            synth::Answer::Open(_) => say!("[UNPROVED] {place} -> could not synthesize proof"),
        }
    }
    if wrote {
        say!("\nWrote {} kernel-verified patch(es) to '{shown}'.", report.count);
    } else if args.has("--write") && report.count > 0 {
        let why = report.error.as_deref().unwrap_or("unknown error");
        eprintln!("\nDid NOT write patches because re-verification failed: {why}");
    }
    Ok(())
}

/// Opens the port that `--port` gives, or 8080.
fn open_port(args: &Args) -> Result<(tiny_http::Server, u16), i32> {
    servers::open(args.value("--port").and_then(|p| p.parse().ok()).unwrap_or(8080)).or_else(|e| fail(1, e))
}

fn serve_web(args: &Args, paths: &[PathBuf]) -> Exit {
    let strict = args.has("--strict");
    let file = source_file("serve-web", args, &["--port"])?;
    let shown = file.display();
    let checked = with_program(Input::new(file, paths).strict(strict), |e, result| {
        let text = std::fs::read_to_string(file).ok();
        result.map_err(|errors| errors[0].human(text.as_deref()))?;
        let rejected = Facts::of(e, strict, false).rejected;
        if !rejected.is_empty() {
            return Err(format!("Strict serve-web rejected: '{shown}' uses axiom(s): {}", rejected.join(", ")));
        }
        let find = |name| Some((name, e.k.names.find(name).filter(|n| e.def(*n).is_some())?));
        let entry = servers::ENTRIES.into_iter().find_map(find);
        let (name, entry) = entry.ok_or("No `def app: WebApp[S]` (or `webApp` / `main`) found in file.")?;
        Ok((name, run::Runnable::new(e, entry)))
    });
    let (name, program) = checked.or_else(|e| fail(1, e))?;
    let (server, port) = open_port(args)?;
    let ready = || {
        servers::say_running(&[
            format!("Tautic Verified WebApp running at: http://localhost:{port}"),
            format!("Source: {shown} (strict={strict})"),
        ]);
    };
    servers::serve_web(server, &program, name, ready).or_else(|e| fail(1, e))
}

fn serve_machine(args: &Args, paths: &[PathBuf]) -> Exit {
    let strict = args.has("--strict");
    let file = source_file("serve-machine", args, &["--port"])?;
    let name = args.plain(&["--port"]).get(1).copied();
    with_program(Input::new(file, paths).strict(strict), |e, result| {
        result.or_else(|errors| refuse(false, &errors))?;
        let facts = Facts::of(e, strict, false);
        if !facts.rejected.is_empty() {
            return fail(1, format!("Strict mode violation: axioms used: {}", facts.rejected.join(", ")));
        }
        let app = servers::MachineApp::new(e, name).or_else(|e| fail(1, e))?;
        let (server, port) = open_port(args)?;
        servers::say_running(&[
            format!("Tautic Verified Machine ({}) running at: http://127.0.0.1:{port}", app.name(e)),
            format!("Source: {} (strict={strict}, axiomFree={})", file.display(), facts.axioms.is_empty()),
            "Endpoints: GET /state, GET /spec, POST /action/<name>".into(),
        ]);
        servers::serve_machine(server, e, app);
        Ok(())
    })
}

fn studio(args: &Args, paths: &[PathBuf]) -> Exit {
    let (server, port) = open_port(args)?;
    servers::say_running(&[
        format!("Tautic Studio is running at: http://localhost:{port}"),
        "Features: Live Kernel Infoview | Interactive Proof Tree | Kindful Docs".into(),
    ]);
    tautic_kernel::on_stack(|| servers::serve_studio(server, paths));
    Ok(())
}

/// The first argument, which has to be there.
fn source_file<'a>(command: &str, args: &'a Args, with_value: &[&str]) -> Result<&'a Path, i32> {
    match args.plain(with_value).first() {
        Some(file) => Ok(Path::new(*file)),
        None => fail(1, format!("Error: '{command}' requires a source file path")),
    }
}

/// An error with its line in the source. It can lie in an imported file.
fn human(d: &Diagnostic) -> String {
    explained(d, &[])
}

/// The same, with a failed property in words first.
fn explained(d: &Diagnostic, paths: &[PathBuf]) -> String {
    let path = Path::new(&d.at.file);
    let source = if path.is_file() { std::fs::read_to_string(path).ok() } else { None };
    let words = source.as_ref().and_then(|text| explain::refuted(d, text, paths, Store::default().of(Path::new(&d.at.file))));
    words.map_or(String::new(), |w| w + "\n\n") + &d.human(source.as_deref())
}

/// Prints the first error, for commands that need a file without errors.
fn refuse<T>(json: bool, errors: &[Diagnostic]) -> Result<T, i32> {
    if json {
        say!("{}", obj! { "ok": false, "diagnostics": all_json(&errors[..1]) }.pretty());
    } else {
        eprint!("{}", human(&errors[0]));
    }
    Err(1)
}

// Checking.

fn policy(args: &Args) -> Policy {
    Policy { strict: args.has("--strict"), total: args.has("--total"), classical: args.has("--classical") }
}

fn format_of(args: &Args) -> String {
    args.value("--format").map_or(if args.has("--json") { "json" } else { "text" }.into(), str::to_lowercase)
}

fn check_one(args: &Args, paths: &[PathBuf]) -> Exit {
    let (format, policy) = (format_of(args), policy(args));
    let file = source_file("check", args, &["--format"])?;
    let input = Input::new(file, paths).strict(policy.strict);
    if format == "sarif" || format == "junit" {
        let outcomes = [Outcome::of(input, policy, true)];
        if format == "sarif" {
            say!("{}", reports::sarif(&outcomes).pretty());
        } else {
            put(&reports::junit(&file.display().to_string(), &outcomes));
        }
        return if outcomes[0].ok { Ok(()) } else { Err(1) };
    }
    let ai = format == "ai";
    let json = ai || format == "json";
    with_program(input, |e, result| {
        if let Err(errors) = result {
            if json {
                let mut out = obj! { "ok": false };
                if ai {
                    out = out.with("status", if errors[0].code == "E090" { "REFUTED" } else { "ERROR" });
                }
                say!("{}", out.with("diagnostics", all_json(&errors)).pretty());
            } else {
                eprint!("{}", errors.iter().map(|d| explained(d, paths)).collect::<Vec<_>>().join("\n"));
                if errors.len() > 1 {
                    eprintln!("\n{} errors", errors.len());
                }
            }
            return Err(1);
        }
        let facts = Facts::of(e, policy.strict, policy.classical);
        let failed = facts.failed(policy.total);
        let shown = file.display().to_string();
        if json {
            say!("{}", checked_json(e, &facts, &shown, failed, ai).pretty());
        } else {
            e.env.reports.iter().for_each(|r| say!("[#{}] {}", r.directive, r.output));
            facts.warnings.iter().for_each(|w| eprintln!("{}", human(w)));
            say_checked(&facts, &shown, policy.total);
            let note = if failed { None } else { explain::Report::of(e, &|| false) };
            note.map(|r| r.short()).filter(|s| !s.is_empty()).iter().for_each(|s| say!("\n{s}"));
        }
        if failed { Err(1) } else { Ok(()) }
    })
}

fn checked_json(e: &mut tautic_elab::Elab, facts: &Facts, file: &str, failed: bool, ai: bool) -> Json {
    let holes = check::holes(e);
    let (axiom_free, total) = (facts.axioms.is_empty(), facts.partial.is_empty());
    let (axioms, warnings) = (facts.axioms.clone(), all_json(&facts.warnings));
    if ai {
        let mut contracts: Vec<String> = e.env.postconditions.iter().map(|(n, _)| e.text(n).to_owned()).collect();
        contracts.sort();
        return obj! {
            "ok": !failed,
            "status": if failed { "POLICY_FAILED" } else { "VERIFIED" },
            "file": file,
            "counts": obj! { "inductives": facts.types, "functions": facts.functions, "properties": facts.properties },
            "axiomsUsed": axioms,
            "isAxiomFree": axiom_free,
            "isTotal": total,
            "diagnostics": warnings,
            "contracts": contracts,
            "holes": holes,
        };
    }
    obj! {
        "ok": !failed,
        "file": file,
        "inductives": facts.types,
        "functions": facts.functions,
        "properties": facts.properties,
        "axiomsUsed": axioms,
        "partialFunctions": facts.partial.clone(),
        "isAxiomFree": axiom_free,
        "isTotal": total,
        "diagnostics": warnings,
        "directives": e.env.reports.iter().map(|r| check::directive(e, r)).collect::<Json>(),
        "holes": holes,
    }
}

fn say_checked(facts: &Facts, file: &str, total: bool) {
    let partial = facts.partial.join(", ");
    if !facts.rejected.is_empty() {
        eprintln!("STRICT CHECK FAILED: '{file}' uses axiom(s): {}", facts.rejected.join(", "));
    } else if facts.failed(total) {
        eprintln!("TOTAL CHECK FAILED: '{file}' contains partial function(s): {partial}");
    } else {
        let trust = if !facts.axioms.is_empty() {
            format!("uses axiom(s): {}", facts.axioms.join(", "))
        } else if partial.is_empty() {
            "100% axiom-free, total".into()
        } else {
            format!("100% axiom-free, partial: {partial}")
        };
        say!("OK: Verified '{file}' ({} types, {} functions, {} properties; {trust})", facts.types, facts.functions, facts.properties);
    }
}

/// One line for each file, as `verify-project` and `build` print it. `width` is that of the status.
fn say_outcome(o: &Outcome, width: usize) {
    if o.ok {
        say!("  [{:width$}] {:<35}  properties={:>2}  axiomFree={:<5}  ({}ms)", "PASS", o.file, o.properties, o.axiom_free, o.ms);
    } else {
        say!("  [{:width$}] {}", "FAIL", o.file);
        o.error_lines().iter().for_each(|line| say!("     {:width$}{line}", ""));
    }
    o.warning_lines().iter().for_each(|line| say!("     {:width$}{line}", ""));
}

fn verify_project(args: &Args, paths: &[PathBuf]) -> Exit {
    let (format, policy) = (format_of(args), policy(args));
    let dir = args.plain(&["--format"]).first().map_or(PathBuf::from("."), PathBuf::from);
    let files = projects::sources(&dir).or_else(|e| fail(1, format!("Error: {e}")))?;
    let outcomes: Vec<Outcome> = if files.is_empty() {
        vec![Outcome::no_sources(&dir)]
    } else {
        files.iter().map(|f| Outcome::of(Input::new(f, paths), policy, true)).collect()
    };
    let ok = outcomes.iter().all(|o| o.ok);
    match format.as_str() {
        "sarif" => say!("{}", reports::sarif(&outcomes).pretty()),
        "junit" => put(&reports::junit(&dir.display().to_string(), &outcomes)),
        "json" => {
            let one = |o: &Outcome| {
                if !o.ok {
                    return o.with_errors(obj! { "file": &o.file, "ok": false, "elapsedMs": o.ms });
                }
                obj! {
                    "file": &o.file,
                    "ok": true,
                    "properties": o.properties,
                    "isAxiomFree": o.axiom_free,
                    "isTotal": o.total,
                    "elapsedMs": o.ms,
                    "diagnostics": all_json(&o.diagnostics),
                }
            };
            let reports: Json = outcomes.iter().filter(|_| !files.is_empty()).map(one).collect();
            let mut out = obj! { "ok": ok, "fileCount": files.len(), "files": reports };
            if files.is_empty() {
                out = out.with("error", one(&outcomes[0]).get("error").cloned());
            }
            say!("{}", out.pretty());
        }
        _ => {
            outcomes.iter().for_each(|o| say_outcome(o, 12));
            say!("\nVerified {} file(s); status: {}", files.len(), if ok { "ALL PASSED" } else { "FAILED" });
        }
    }
    if ok { Ok(()) } else { Err(1) }
}

fn goals(args: &Args, paths: &[PathBuf]) -> Exit {
    let json = args.has("--json");
    let file = source_file("goals", args, &[])?;
    with_program(Input { collect_holes: true, ..Input::new(file, paths) }, |e, result| {
        result.or_else(|errors| refuse(json, &errors))?;
        let goals = check::goals(e);
        let shown = file.display();
        if json {
            let holes: Json = goals.iter().map(|g| g.json.clone()).collect();
            say!("{}", obj! { "ok": true, "holeCount": goals.len(), "holes": holes }.pretty());
        } else if goals.is_empty() {
            say!("No open proof holes in '{shown}'.");
        } else {
            say!("Found {} open proof hole(s) in '{shown}':\n", goals.len());
            for g in &goals {
                say!("At {}:{}:{}:\n{}", g.at.file, g.at.start.line, g.at.start.col, g.human);
            }
        }
        Ok(())
    })
}

fn search(args: &Args, paths: &[PathBuf]) -> Exit {
    let plain = args.plain(&[]);
    let [file, query, ..] = plain[..] else { return fail(1, "Error: 'search' requires <file.taut> and <query>") };
    let wanted = query.to_lowercase();
    with_program(Input::new(Path::new(file), paths), |e, result| {
        result.or_else(|errors| {
            eprint!("{}", errors[0].human(None));
            Err(1)
        })?;
        let names = e.env.order.iter().filter(|n| !e.env.copies.has(**n));
        let all = names.filter_map(|n| {
            let d = e.def(*n)?;
            Some((e.text(*n), if d.property { "property" } else { "def" }, e.show_with(d.ty, &[])))
        });
        let mut found: Vec<_> = all.filter(|(n, _, ty)| n.to_lowercase().contains(&wanted) || ty.to_lowercase().contains(&wanted)).collect();
        found.sort();
        if args.has("--json") {
            let matches: Json = found.into_iter().map(|(n, kind, ty)| obj! { "name": n, "kind": kind, "type": ty }).collect();
            say!("{}", obj! { "ok": true, "query": query, "matches": matches }.pretty());
        } else {
            found.iter().for_each(|(n, kind, ty)| say!("{kind} {n} : {ty}"));
        }
        Ok(())
    })
}

fn doc(args: &Args, paths: &[PathBuf]) -> Exit {
    let file = source_file("doc", args, &["--out"])?;
    let text = with_program(Input::new(file, paths), |e, result| -> Result<String, i32> {
        result.or_else(|errors| refuse(false, &errors))?;
        Ok(docs::markdown(e, &file.display().to_string()).replace(OWN, ""))
    })?;
    let Some(out) = args.value("--out").map(Path::new) else {
        put(&text);
        return Ok(());
    };
    write(out, &text)?;
    say!("Generated specification docs at '{}'", out.display());
    Ok(())
}

/// Writes a file and the directories around it.
fn write(path: &Path, text: &str) -> Exit {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
    let result = parent.map_or(Ok(()), std::fs::create_dir_all).and_then(|_| std::fs::write(path, text));
    result.or_else(|e| fail(1, format!("Error: Cannot write {}: {e}", path.display())))
}

fn show_surface(args: &Args, paths: &[PathBuf]) -> Exit {
    let json = args.has("--json");
    let files: Vec<&String> = args.0.iter().filter(|a| *a != "--json").collect();
    let [file] = files[..] else { return fail(1, "Usage: tautic surface <file.taut> [--json]") };
    match surface::of(Input::new(Path::new(file), paths)) {
        Err(d) => {
            if json {
                say!("{}", d.json().compact());
            } else {
                eprint!("{}", human(&d));
            }
            return Err(1);
        }
        Ok(s) if json => say!("{}", s.json().compact()),
        Ok(s) => say!("{}", s.signatures.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join("\n")),
    }
    Ok(())
}

fn doctor(args: &Args, paths: &[PathBuf], stdlib: Option<&Path>) -> Exit {
    if args.0.iter().any(|a| a != "--json" && a != "--native") {
        return fail(2, "Usage: tautic doctor [--stdlib <dir>] [--native] [--json]");
    }
    // Report an invalid explicit location even when there is another library to fall back to.
    let configured = stdlib.map(Path::to_owned).or_else(config::stdlib_variable);
    let dirs = configured.as_ref().map_or(paths, std::slice::from_ref);
    let candidates = dirs.iter().flat_map(|d| [d.join("Prelude.taut"), d.join("stdlib/Prelude.taut")]);
    let (found, library) = match candidates.map(|p| tautic_syntax::modules::normal(&p)).find(|p| p.is_file()) {
        None => {
            let place = configured.map_or("on the search path".into(), |p| format!("under {}", p.display()));
            (false, format!("Missing Prelude.taut {place}. Set --stdlib or TAUTIC_STDLIB."))
        }
        Some(path) => with_program(Input::new(&path, paths).strict(true), |e, result| {
            let shown = path.display();
            if let Err(errors) = result {
                return (false, format!("{shown} — {}: {}", errors[0].code, errors[0].message));
            }
            let has = |t: &&str| e.k.names.find(t).is_some_and(|n| e.inductive(n).is_some());
            let missing: Vec<&str> = ["True", "False", "Bool", "Unit"].into_iter().filter(|t| !has(t)).collect();
            if missing.is_empty() {
                return (true, shown.to_string());
            }
            (false, format!("{shown} — missing Prelude types: {}", missing.join(", ")))
        }),
    };
    let clang = backend::clang();
    let advice = "`tautic compile` needs clang 15 or later. Run `tautic toolchain install`, or install clang.";
    let checks = [
        ("stdlib", found, true, library),
        ("native", clang.is_some(), args.has("--native"), clang.map_or(advice.into(), |c| c.join(" "))),
    ];
    let ok = checks.iter().all(|c| c.1 || !c.2);
    if args.has("--json") {
        let one = |(name, passed, required, detail): &(&str, bool, bool, String)| {
            obj! { "name": *name, "passed": *passed, "required": *required, "detail": detail }
        };
        say!("{}", obj! { "version": VERSION, "ok": ok, "checks": checks.iter().map(one).collect::<Json>() }.pretty());
    } else {
        say!("Tautic {VERSION}");
        for (name, passed, required, detail) in &checks {
            let status = if *passed { "OK" } else if *required { "FAIL" } else { "OPTIONAL" };
            say!("[{status}] {name}: {detail}");
        }
    }
    if ok { Ok(()) } else { Err(1) }
}

// Projects and packages.

fn init(args: &Args) -> Exit {
    let plain = args.plain(&["--name"]);
    let dir = Path::new(plain.first().copied().unwrap_or("."));
    let created = projects::init(dir, args.value("--name")).or_else(|e| fail(1, format!("Error: {e}")))?;
    say!("Initialized Tautic project in '{}':", tautic_syntax::modules::normal(dir).display());
    created.iter().for_each(|p| say!("  + {}", p.display()));
    say!("\nNext steps:");
    if !plain.is_empty() {
        say!("  cd \"{}\"", dir.display());
    }
    let program = Path::new("dist").join(if cfg!(windows) { "Main.exe" } else { "Main" });
    say!("  tautic run -- Alice\n  tautic test\n  tautic build\n  {} Alice\n  tautic watch src --strict", program.display());
    Ok(())
}

fn add(args: &Args) -> Exit {
    let usage = "Usage: tautic add <git url|dir> [--tag v1.2.0|--rev commit] [--name Name] [--json]";
    if args.has("--help") {
        say!("{usage}");
        return Ok(());
    }
    let flags = ["--tag", "--rev", "--name"];
    let plain = args.plain(&flags);
    let no_value = flags.iter().any(|f| args.has(f) && args.value(f).is_none());
    if plain.len() != 1 || args.unknown(&["--tag", "--rev", "--name", "--json"]) || no_value || (args.has("--tag") && args.has("--rev")) {
        return fail(2, usage);
    }
    let wanted = Wanted { address: plain[0], name: args.value("--name"), tag: args.value("--tag"), rev: args.value("--rev") };
    say_packages(args, Store::default().add(Path::new("."), &wanted, &mut |line| eprintln!("{line}")))
}

fn fetch(args: &Args) -> Exit {
    let usage = "Usage: tautic fetch [dir] [--json]";
    if args.has("--help") {
        say!("{usage}");
        return Ok(());
    }
    let plain = args.plain(&[]);
    if plain.len() > 1 || args.unknown(&["--json"]) {
        return fail(2, usage);
    }
    let dir = Path::new(plain.first().copied().unwrap_or("."));
    say_packages(args, Store::default().fetch(dir, &mut |line| eprintln!("{line}")))
}

fn say_packages(args: &Args, result: Result<Vec<Locked>, packages::Problem>) -> Exit {
    let json = args.has("--json");
    match result {
        Err(e) if json => return fail_as(true, 1, &e.0),
        Err(e) => return fail(1, format!("Error: {}", e.0)),
        Ok(locked) if json => say!("{}", obj! { "ok": true, "packages": locked.iter().map(Locked::json).collect::<Json>() }.pretty()),
        Ok(locked) if locked.is_empty() => say!("No downloaded packages"),
        Ok(locked) => locked.iter().for_each(|l| say!("{}  {}", l.label(), &l.commit[..12])),
    }
    Ok(())
}

fn build(args: &Args, stdlib: Option<&Path>) -> Exit {
    let plain = args.plain(&[]);
    let dir = Path::new(plain.first().copied().unwrap_or("."));
    let report = projects::build(dir, stdlib).or_else(|e| fail(1, format!("Error: {e}")))?;
    if args.has("--json") {
        say!("{}", report.json().pretty());
    } else {
        let config = &report.config;
        say!("Building Tautic project '{}' (strict={}, total={})...", config.name, config.strict, config.total);
        report.outcomes.iter().for_each(|o| say_outcome(o, 4));
        if let Some((_, c)) = &report.compiled {
            say!("\nCompiled:\n  -> [{}] {}", c.backend, c.output.display());
        }
        if let Some(message) = &report.error {
            say!("\n{}", message.trim_end());
        }
        say!("\nBuild status: {}", if report.ok { "SUCCEEDED" } else { "FAILED" });
    }
    if report.ok { Ok(()) } else { Err(1) }
}

fn program(args: &Args, plain: &[&str], stdlib: Option<&Path>) -> Result<Program, i32> {
    let found = if plain.len() > 1 {
        Err("Expected one file or project. Pass program arguments after --".into())
    } else {
        Program::find(plain.first().copied(), stdlib, policy(args))
    };
    let json = args.has("--json");
    found.or_else(|m| fail_as(json, 1, &if json { m } else { format!("Error: {m}") }))
}

fn compile(args: &Args, stdlib: Option<&Path>) -> Exit {
    let json = args.has("--json");
    if args.has("--help") || args.has("-h") {
        usage();
        return Ok(());
    }
    let with_value = ["-o", "--out", "--backend"];
    for (i, arg) in args.0.iter().enumerate() {
        if with_value.contains(&arg.as_str()) {
            if args.0.get(i + 1).is_none_or(|v| v.starts_with('-')) {
                return fail_as(json, 2, &format!("Missing value for {arg}"));
            }
        } else if arg.starts_with('-') && !["--strict", "--classical", "--total", "--json", "--dev", "--debug"].contains(&arg.as_str()) {
            return fail_as(json, 2, &format!("Unknown compile option '{arg}'"));
        }
    }
    let name = args.value("--backend").unwrap_or("llvm").to_lowercase();
    if name != "llvm" && name != "wasm" {
        return fail_as(json, 2, &format!("Unknown backend '{name}'. The backends are llvm and wasm."));
    }
    let program = program(args, &args.plain(&with_value), stdlib)?;
    let output = args.value("-o").or(args.value("--out")).map_or(program.output.clone(), PathBuf::from);
    let options = backend::Options { wasm: name == "wasm", debug: args.has("--debug"), dev: args.has("--dev") };
    let c = backend::compile(&program, &output, options).or_else(|e| fail_as(json, 1, &e))?;
    let shown = c.output.display().to_string();
    if json {
        let out = obj! {
            "ok": true,
            "backend": c.backend,
            "outputPath": shown,
            "verifiedProperties": c.properties,
            "erasedPropositions": c.erased,
            "isAxiomFree": c.axiom_free,
        };
        say!("{}", out.pretty());
    } else {
        let (backend, properties, erased, free) = (c.backend, c.properties, c.erased, c.axiom_free);
        say!("[COMPILED] backend={backend} output={shown} (properties={properties}, erasedProps={erased}, axiomFree={free})");
    }
    Ok(())
}

fn toolchain(args: &Args) -> Exit {
    match &args.0.iter().map(|a| &**a).collect::<Vec<_>>()[..] {
        ["install"] => {
            let place = backend::toolchain::install(|line| say!("{line}")).or_else(|e| fail(1, format!("Error: {e}")))?;
            say!("The toolchain is ready in {}", place.display());
        }
        ["remove"] => {
            let found = backend::toolchain::remove().or_else(|e| fail(1, format!("Error: {e}")))?;
            say!("{}", if found { "Removed the toolchain." } else { "No toolchain is installed." });
        }
        _ => return fail(2, "Usage: tautic toolchain install|remove"),
    }
    Ok(())
}

// Ownership.

/// Writes `own` and the like before the parameters that `report` misses them for.
fn mark_parameters(file: &Path, report: &Report) -> Exit {
    let missing = report.errors.iter().filter(|d| d.code == "E121");
    let place = |d: &Diagnostic| Some((d.at.start.offset as usize, d.hint.as_ref()?.strip_prefix("Write '")?.split('\'').next()?.to_owned()));
    let mut places: Vec<(usize, String)> = missing.filter_map(place).collect();
    if places.is_empty() {
        return Ok(());
    }
    places.sort_by(|a, b| b.cmp(a));
    places.dedup();
    let text = config::read(file).or_else(|e| fail(1, format!("Error: {e}")))?;
    let mut text: Vec<u16> = text.encode_utf16().collect();
    for (at, marked) in places {
        let name = marked.rsplit(' ').next().unwrap_or("").encode_utf16().count();
        text.splice(at..at + name, marked.encode_utf16());
    }
    write(file, &String::from_utf16_lossy(&text))
}

fn own(args: &Args, paths: &[PathBuf]) -> Exit {
    let (options, plain): (Vec<&String>, Vec<&String>) = args.0.iter().partition(|a| a.starts_with("--"));
    if plain.is_empty() || options.iter().any(|o| !["--signatures", "--write", "--json"].contains(&o.as_str())) {
        return fail(2, "Usage: tautic own <path...> [--signatures] [--write] [--json]");
    }
    if let Some(p) = plain.iter().find(|p| !Path::new(p).exists()) {
        return fail(1, format!("Error: File not found: {p}"));
    }
    let roots: Vec<PathBuf> = plain.iter().map(PathBuf::from).collect();
    let files = files::scan(&roots, Default::default()).or_else(|e| fail(1, format!("Error: {e}")))?;
    let report = |f: &PathBuf| ownership::report(Input::new(f, paths));
    if args.has("--write") {
        for f in &files {
            if let Ok(r) = report(f) {
                mark_parameters(f, &r)?;
            }
        }
    }
    let results: Vec<_> = files.iter().map(|f| (f, report(f))).collect();
    if args.has("--json") {
        say!("{}", results.iter().map(|(f, r)| ownership_json(f, r)).collect::<Json>().pretty());
    } else {
        say_ownership(&results, args.has("--signatures"), paths);
    }
    let passed = |r: &Result<Report, _>| r.as_ref().is_ok_and(|r| r.errors.is_empty() && r.imported.is_empty());
    if results.iter().all(|(_, r)| passed(r)) { Ok(()) } else { Err(1) }
}

fn ownership_json(file: &Path, result: &Result<Report, Vec<Diagnostic>>) -> Json {
    let file = file.display().to_string();
    let r = match result {
        Err(errors) => return obj! { "file": file, "ok": false, "diagnostics": all_json(errors) },
        Ok(r) => r,
    };
    let signature = |s: &ownership::Signature| {
        let params = s.params.iter().map(|(n, way)| obj! { "name": n, "passing": way.word() });
        obj! { "name": &s.name, "params": params.collect::<Json>() }
    };
    obj! {
        "file": file,
        "ok": r.errors.is_empty() && r.imported.is_empty(),
        "diagnostics": all_json(&r.errors),
        "importedErrors": r.imported.clone(),
        "signatures": r.signatures.iter().map(signature).collect::<Json>(),
    }
}

fn say_ownership(results: &[(&PathBuf, Result<Report, Vec<Diagnostic>>)], signatures: bool, paths: &[PathBuf]) {
    let told = |errors: &[&Diagnostic]| errors.iter().map(|d| explained(d, paths)).collect::<Vec<_>>().join("\n");
    let normal = tautic_syntax::modules::normal;
    let (mut reported, mut count): (Vec<&Diagnostic>, usize) = (vec![], 0);
    for (file, result) in results {
        let r = match result {
            // Files that import a broken file repeat its errors.
            Err(errors) => {
                let new: Vec<&Diagnostic> = errors.iter().filter(|d| !reported.contains(d)).collect();
                eprint!("{}", told(&new));
                reported.extend(new);
                continue;
            }
            Ok(r) => r,
        };
        for s in r.signatures.iter().filter(|_| signatures) {
            let params: Vec<String> = s.params.iter().map(|(n, way)| format!("{} {n}", way.word())).collect();
            say!("def {}({})", s.name, params.join(", "));
        }
        eprint!("{}", told(&r.errors.iter().collect::<Vec<_>>()));
        count += r.errors.len();
        for i in r.imported.iter().filter(|i| !results.iter().any(|(f, _)| normal(f) == Path::new(i))) {
            eprintln!("{} imports a file with ownership errors. Run: tautic own {i}", file.display());
        }
    }
    say!("{} file(s) checked, {} error(s)", results.len(), reported.len() + count);
}

// Formatting.

/// Formats the text of a file. The error is ready to be printed.
fn formatted(path: &str, text: &str) -> Result<String, String> {
    format::format(text).map_err(|p| {
        // The only file that the formatter knows is this one.
        let none = Source::new(String::new(), "".into());
        Diagnostic::of_problem(&[none, Source::new(path.into(), text.into())], &p).human(Some(text))
    })
}

fn fmt(args: &Args) -> Exit {
    let (options, paths): (Vec<&String>, Vec<&String>) = args.0.iter().partition(|a| a.starts_with("--"));
    let (check, stdin) = (args.has("--check"), args.has("--stdin"));
    if options.iter().any(|o| *o != "--check" && *o != "--stdin") || (stdin && (check || !paths.is_empty())) {
        return fail(2, "Usage: tautic fmt [path...] [--check | --stdin]");
    }
    if stdin {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).or_else(|e| fail(1, format!("Error: {e}")))?;
        match formatted("<stdin>", &text) {
            // Not through `put`, which changes names.
            Ok(text) => _ = std::io::stdout().write_all(text.as_bytes()),
            Err(message) => {
                eprint!("{message}");
                return Err(1);
            }
        }
        return Ok(());
    }
    let roots: Vec<PathBuf> = if paths.is_empty() { vec![".".into()] } else { paths.iter().map(PathBuf::from).collect() };
    if let Some(p) = roots.iter().find(|p| !p.exists()) {
        return fail(1, format!("Error: File not found: {}", p.display()));
    }
    let files = files::scan(&roots, Default::default()).or_else(|e| fail(1, format!("Error: {e}")))?;
    let (mut changed, mut failed) = (0, 0);
    for file in &files {
        let shown = file.display().to_string();
        let text = config::read(file).or_else(|e| fail(1, format!("Error: {e}")))?;
        match formatted(&shown, &text) {
            Err(message) => {
                failed += 1;
                eprint!("{message}");
            }
            Ok(new) if new == text => (),
            Ok(new) => {
                changed += 1;
                if check {
                    say!("{shown} needs formatting");
                } else {
                    write(file, &new)?;
                    say!("Formatted {shown}");
                }
            }
        }
    }
    let count = files.len();
    match (check, changed) {
        (true, 0) => say!("{count} file(s) checked"),
        (true, _) => say!("{changed} of {count} file(s) need formatting. Run: tautic fmt"),
        (false, _) => say!("{changed} of {count} file(s) changed"),
    }
    if failed > 0 || (check && changed > 0) { Err(1) } else { Ok(()) }
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_version_is_that_of_the_build() {
        let build = include_str!("../../../build.sbt");
        assert!(build.contains(&format!("version := \"{}\"", super::VERSION)));
    }
}
