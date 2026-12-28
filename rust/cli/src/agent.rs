//! Tools for AI agents. Each call is independent and answers in short plain text.
//!
//! A result is an error only when the call itself is wrong. A program that fails to check is an ordinary answer.

use crate::check::{Input, shown, warnings, with_checker, with_program};
use crate::config::{self, Config, MANIFEST};
use crate::diagnostic::Diagnostic;
use crate::explain::Report;
use crate::run::{Runnable, VirtualWorld};
use crate::{backend::ownership, guide, surface};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use tautic_elab::attempts::Stuck;
use tautic_elab::context::EMPTY;
use tautic_elab::goals::Goal;
use tautic_elab::json::Json;
use tautic_elab::{Elab, Name, Term, obj};
use tautic_syntax::modules::normal;

// Long answers cost the agent more than they tell it.
const ANSWER: usize = 24000;
const GOAL: usize = 1500;
const OUTPUT: usize = 8000;
const ERRORS: usize = 10;
const RUN_STEPS: u64 = 200_000_000;

const DEFAULT_IMPORTS: &str = "import Prelude.*\nimport BigUInt.*\nimport List.*\nimport WellFounded.*";

/// Any goal follows from these, so they say nothing about the goal at hand.
const FITS_ANY: [&str; 8] =
    ["absurd", "absurdProp", "modusPonens", "clone", "eqTrans", "eqSym", "andBoolEqTrueLeft", "andBoolEqTrueRight"];

/// The module name of the primitive operations.
const BUILT_IN: &str = "built in";
const PRIMITIVES: [(&str, &str); 14] = [
    ("strLen", "String => BigInt"),
    ("strConcat", "String => String => String"),
    ("strContains", "String => String => Bool"),
    ("strSlice", "String => BigInt => BigInt => String"),
    ("strIndexOf", "String => String => BigInt"),
    ("strReplace", "String => String => String => String"),
    ("strTrim", "String => String"),
    ("strStartsWith", "String => String => Bool"),
    ("strCodeAt", "String => BigInt => BigInt"),
    ("strFromCode", "BigInt => String"),
    ("bigIntToString", "BigInt => String"),
    ("strIsBigInt", "String => Bool"),
    ("strToBigInt", "String => BigInt"),
    ("bigIntMod", "BigInt => BigInt => BigInt"),
];

/// An answer that ends the call early.
pub struct Stop {
    pub text: String,
    pub is_error: bool,
}

type Text = Result<String, Stop>;

fn stop<T>(text: impl Into<String>) -> Result<T, Stop> {
    Err(Stop { text: text.into(), is_error: false })
}

fn clip(text: &str, limit: usize) -> String {
    match text.char_indices().nth(limit) {
        None => text.into(),
        Some((at, _)) => format!("{}\n... ({} more characters)", &text[..at], text[at..].chars().count()),
    }
}

/// The answer of a tool, and whether it is an error. None if there is no such tool.
pub fn call(stdlib: Option<&Path>, name: &str, arguments: &Json) -> Option<(String, bool)> {
    let tools = Tools { stdlib, arguments };
    let tool = match name {
        "check" => Tools::check,
        "prove" => Tools::prove,
        "run" => Tools::run,
        "search" => Tools::search,
        "guide" => Tools::guide,
        _ => return None,
    };
    let answer = std::panic::catch_unwind(|| tool(&tools));
    let (text, is_error) = match answer {
        Ok(Ok(text)) => (text, false),
        Ok(Err(stop)) => (stop.text, stop.is_error),
        Err(_) => ("Internal error".into(), true),
    };
    Some((clip(text.trim(), ANSWER), is_error))
}

struct Tools<'a> {
    stdlib: Option<&'a Path>,
    arguments: &'a Json,
}

struct Source {
    path: Option<PathBuf>,
    file: PathBuf,
    text: String,
    paths: Vec<PathBuf>,
}

impl Source {
    fn input(&self) -> Input<'_> {
        Input { text: Some(&self.text), ..Input::new(&self.file, &self.paths) }
    }

    fn report(&self, errors: &[Diagnostic]) -> String {
        let one = |d: &Diagnostic| {
            let other;
            let source = if Path::new(&d.at.file) == self.file {
                Some(&*self.text)
            } else {
                other = std::fs::read_to_string(&d.at.file).ok();
                other.as_deref()
            };
            let found = d.ai.as_ref().and_then(|ai| ai.get("suggestions")).and_then(Json::arr).unwrap_or(&[]);
            let found = found.iter().filter_map(|s| s.get("tactic")?.str()).map(str::to_owned);
            clip(d.human(source).trim(), GOAL) + &tries(found)
        };
        let mut lines = vec![format!("{} error(s)", errors.len())];
        lines.extend(errors.iter().take(ERRORS).map(one));
        if errors.len() > ERRORS {
            lines.push(format!("{} more error(s)", errors.len() - ERRORS));
        }
        lines.join("\n")
    }
}

/// The best tactics on a line of their own, if there are any.
fn tries(found: impl Iterator<Item = String>) -> String {
    let mut best: Vec<String> = vec![];
    for t in found {
        let says_nothing = t.strip_prefix("apply(").and_then(|t| t.strip_suffix(')')).is_some_and(|n| FITS_ANY.contains(&n));
        if !says_nothing && !best.contains(&t) {
            best.push(t);
        }
    }
    best.truncate(4);
    if best.is_empty() { String::new() } else { format!("\n  try: {}", best.join(" | ")) }
}

/// A goal with tactics to try. Only the first `known` declarations can help.
fn show(e: &mut Elab, g: Goal, known: usize) -> String {
    let text = e.show_goal(g).unwrap_or_default();
    let lines: Vec<&str> = text.lines().skip(1).filter(|l| !l.trim().starts_with("---")).collect();
    let found = e.suggest(g.ctx, g.target, known, false);
    clip(&lines.join("\n"), GOAL) + &tries(found.into_iter().map(|s| s.tactic))
}

fn uses(e: &Elab, axioms: Vec<Name>) -> String {
    if axioms.is_empty() { String::new() } else { format!(" (uses {})", shown(e, axioms).join(", ")) }
}

fn refutation(e: &mut Elab, goal: Term) -> Option<String> {
    let found = e.refuted(EMPTY, goal).ok().flatten()?;
    Some(format!("FALSE. {}", clip(&found.to_string(), GOAL)))
}

/// Tries one proof. What it declares is forgotten again.
fn attempt(e: &mut Elab, goal: Term, script: &str) -> Result<String, String> {
    let mark = e.mark();
    let known = e.env.order.len();
    let answer = match e.try_proof(goal, script) {
        Ok(axioms) => Ok(uses(e, axioms)),
        Err(Stuck::Syntax(d)) => {
            let d = Diagnostic::of(e, &d);
            Err(format!("syntax error at {}:{}: {}", d.at.start.line, d.at.start.col, d.message))
        }
        Err(Stuck::Step(written, d, goal)) => {
            let hint = d.problem.hint.as_ref().map_or(String::new(), |h| format!("\n  hint: {h}"));
            let goal = goal.map_or(String::new(), |g| format!("\n{}", show(e, g, known)));
            Err(format!("failed at `{written}`: {}{hint}{goal}", clip(&d.problem.message, GOAL)))
        }
        Err(Stuck::Open(count, goal)) => Err(format!("{count} goal(s) left\n{}", show(e, goal, known))),
        Err(Stuck::Rejected(why)) => Err(format!("rejected by the kernel: {why}")),
        Err(Stuck::Sorry) => Err("`sorry` leaves the goal open".into()),
    };
    e.undo(mark);
    answer
}

fn explore(e: &mut Elab, goal: Term) -> String {
    if let Some(found) = refutation(e, goal) {
        return found;
    }
    // The search can end in a term that the kernel does not accept.
    if let Ok(axioms) = attempt(e, goal, "auto_verify") {
        return format!("PROVED{axioms}\n= verify");
    }
    let known = e.env.order.len();
    let open = e.introduced(goal);
    let mut out = format!("NOT PROVED automatically\n{}", show(e, open, known));
    let related = e.fitting(open.ctx, open.target, known, 7);
    for (name, ty) in related.into_iter().filter(|r| !FITS_ANY.contains(&&*r.0)) {
        out += &format!("\n  may apply: {name} : {}", clip(&ty, 200));
    }
    out
}

impl Tools<'_> {
    fn text(&self, key: &str) -> Option<&str> {
        self.arguments.get(key).and_then(Json::str)
    }

    fn texts(&self, key: &str) -> Vec<&str> {
        self.arguments.get(key).and_then(Json::arr).unwrap_or(&[]).iter().filter_map(Json::str).collect()
    }

    fn guide(&self) -> Text {
        guide::page(self.text("topic").unwrap_or("language")).map(str::to_owned).map_err(|text| Stop { text, is_error: true })
    }

    fn source(&self) -> Result<Source, Stop> {
        let path = self.text("path").map(PathBuf::from);
        let text = match (self.text("source"), &path) {
            (Some(text), _) => text.to_owned(),
            (None, Some(p)) if p.is_file() => match std::fs::read_to_string(p) {
                Ok(text) => text,
                Err(e) => return stop(format!("Cannot read {}: {e}", p.display())),
            },
            (None, Some(p)) => return stop(format!("File not found: {}. Use an absolute path", normal(p).display())),
            (None, None) => return stop("Give `path` or `source`"),
        };
        let paths = self.search_paths(path.as_deref())?;
        Ok(Source { file: path.clone().unwrap_or("Draft.taut".into()), path, text, paths })
    }

    /// A file in a project sees the sources and extra paths of its `tautic.toml`.
    fn search_paths(&self, file: Option<&Path>) -> Result<Vec<PathBuf>, Stop> {
        let file = file.map(normal);
        let root = file.as_ref().and_then(|p| p.ancestors().find(|d| d.join(MANIFEST).is_file()));
        let Some(root) = root else { return Ok(config::search_paths(Path::new("."), self.stdlib, &[])) };
        let config = Config::load(root).or_else(|e| stop(format!("Cannot read {e}")))?;
        let extra: Vec<PathBuf> = std::iter::once(&config.src).chain(&config.paths).map(|p| root.join(p)).collect();
        Ok(config::search_paths(root, self.stdlib, &extra))
    }

    fn check(&self) -> Text {
        let source = self.source()?;
        let native = self.arguments.get("native").and_then(Json::bool) == Some(true);
        let input = Input { collect_holes: true, ..source.input() };
        let (mut out, holes) = with_program(input, |e, result| {
            result.or_else(|errors| stop(source.report(&errors)))?;
            let holes: Vec<_> = e.env.holes.iter().filter(|h| h.at.file == e.file).cloned().collect();
            let all = e.env.order.clone();
            let axioms = shown(e, all.iter().copied().filter(|n| e.is_axiom(*n)));
            let mut partial: Vec<&str> = all.iter().filter(|n| e.def(**n).is_some_and(|d| d.partial)).map(|n| e.text(*n)).collect();
            partial.sort();
            let mut out = vec![if !holes.is_empty() {
                format!("INCOMPLETE: {} hole(s), no errors", holes.len())
            } else if !axioms.is_empty() {
                format!("OK, but not fully proved. Depends on: {}", axioms.join(", "))
            } else {
                "OK: verified without axioms".into()
            }];
            if !partial.is_empty() {
                out.push(format!("Not proved to terminate: {}", partial.join(", ")));
            }
            let warnings = warnings(e);
            out.extend(warnings.iter().take(ERRORS).map(|w| clip(w.human(Some(&source.text)).trim(), GOAL)));
            if warnings.len() > ERRORS {
                out.push(format!("{} more warning(s)", warnings.len() - ERRORS));
            }
            let line = |e: &Elab, at: tautic_elab::env::Place| e.sources[at.file as usize].place(at.span.start).0;
            let answers = e.env.reports.iter().filter(|r| r.at.file == e.file);
            out.extend(answers.map(|r| format!("{}: #{} {}", line(e, r.at), r.directive, clip(&r.output, GOAL))));
            for h in &holes {
                let label = h.name.map_or("?".into(), |n| format!("?{}", e.text(n)));
                let goal = e.goal_of(h);
                out.push(format!("\n{label} at line {}\n{}", line(e, h.at), show(e, goal, h.known)));
            }
            if holes.is_empty() {
                out.extend(Report::of(e, &|| false).map(|r| r.short()).filter(|s| !s.is_empty()));
            }
            Ok((out, !holes.is_empty()))
        })?;
        if native && !holes {
            if source.path.is_none() {
                return stop("`native` needs `path`: the ownership check reads the file");
            }
            if self.text("source").is_some() {
                return stop("`native` checks the saved file. Omit `source`");
            }
            out.push(match ownership::report(Input::new(&source.file, &source.paths)) {
                Err(errors) => source.report(&errors),
                Ok(r) if !r.errors.is_empty() => source.report(&r.errors),
                Ok(r) if !r.imported.is_empty() => format!("Ownership errors in imported files: {}", r.imported.join(", ")),
                Ok(_) => "OK: ownership".into(),
            });
        }
        Ok(out.join("\n"))
    }

    fn prove(&self) -> Text {
        let Some(statement) = self.text("statement") else { return stop("Missing `statement`") };
        let attempts = self.texts("attempts");
        let mut source = if self.text("path").or(self.text("source")).is_some() {
            self.source()?
        } else {
            let arguments = &obj! { "source": DEFAULT_IMPORTS };
            Tools { stdlib: self.stdlib, arguments }.source()?
        };
        let text = std::mem::take(&mut source.text);
        with_checker(source.input(), |e| {
            // Errors elsewhere in a file under construction must not keep the agent from proving one part of it.
            let checked = e.check_usable(&source.file, &text);
            let read = |e: &Elab, all: Vec<_>| -> Vec<Diagnostic> { all.iter().map(|d| Diagnostic::of(e, d)).collect() };
            let broken = match checked {
                Ok(broken) => read(e, broken),
                Err(errors) => {
                    let errors = read(e, errors);
                    return stop(Source { text: text.clone(), path: None, file: source.file.clone(), paths: vec![] }.report(&errors));
                }
            };
            let goal = e.proposition(statement).or_else(|d| {
                let mut why = format!("The statement is not valid.\n{}", Diagnostic::of(e, &d).human(Some(statement)));
                if let Some(first) = broken.first() {
                    why += &format!("\nThe file has errors too. {}", first.human(None).trim());
                }
                stop(why)
            })?;
            let answer = if attempts.is_empty() {
                explore(e, goal)
            } else {
                let mut failures = vec![];
                let mut proved = None;
                for (i, script) in attempts.iter().enumerate() {
                    match attempt(e, goal, script) {
                        Ok(axioms) => {
                            let lines: Vec<String> = script.trim().lines().map(|l| format!("  {l}")).collect();
                            proved = Some(format!("PROVED by attempt {}{axioms}\nby {{\n{}\n}}", i + 1, lines.join("\n")));
                            break;
                        }
                        Err(why) => failures.push(format!("[{}] {why}", i + 1)),
                    }
                }
                proved.unwrap_or_else(|| {
                    let mut all: Vec<String> = refutation(e, goal).into_iter().collect();
                    all.push("NOT PROVED".into());
                    all.extend(failures);
                    all.join("\n")
                })
            };
            if broken.is_empty() {
                return Ok(answer);
            }
            let mut lines: Vec<String> = broken.iter().map(|d| d.at.start.line.to_string()).collect();
            lines.dedup();
            Ok(format!("{answer}\n(left out: the declarations with errors at line {})", lines.join(", ")))
        })
    }

    fn run(&self) -> Text {
        let source = self.source()?;
        let program = with_program(source.input(), |e, result| {
            result.or_else(|errors| stop(source.report(&errors)))?;
            Ok(Runnable::of(e))
        })?;
        let args = self.texts("args").into_iter().map(str::to_owned).collect();
        let world = VirtualWorld::new(args, self.text("stdin").unwrap_or(""), OUTPUT);
        let result = program.and_then(|p| p.run(&world, RUN_STEPS));
        let (printed, files) = world.done();
        let mut out = vec![printed];
        out.extend(files.iter().map(|(p, text)| format!("--- would write {}\n{}", p.display(), clip(text, OUTPUT))));
        out.extend(result.err().map(|e| format!("--- failed\n{e}")));
        out.retain(|s| !s.is_empty());
        Ok(if out.is_empty() { "(no output)".into() } else { out.join("\n") })
    }

    fn search(&self) -> Text {
        let query = self.text("query").unwrap_or("");
        let limit = self.arguments.get("limit").and_then(Json::int).unwrap_or(20).clamp(1, 200) as usize;
        let near = self.text("path").map(|p| normal(Path::new(p)));
        let own = near.as_deref().and_then(|p| if p.is_dir() { Some(p) } else { p.parent() });
        let paths = self.search_paths(near.as_deref())?;
        let mut dirs: Vec<PathBuf> = own.map(Path::to_owned).into_iter().collect();
        dirs.extend(paths.iter().cloned());
        let modules = modules(&dirs, &paths);
        let chosen: Vec<&Module> = match self.text("module") {
            None => modules.iter().collect(),
            Some(name) => {
                let found: Vec<&Module> = modules.iter().filter(|m| m.name == name).collect();
                if found.is_empty() {
                    let all: Vec<&str> = modules.iter().map(|m| &*m.name).collect();
                    return stop(format!("No module '{name}'. Modules: {}", all.join(", ")));
                }
                found
            }
        };
        if query.trim().is_empty() && chosen.len() > 1 {
            let all: Vec<String> = chosen.iter().map(|m| format!("{} ({})", m.name, m.entries.len())).collect();
            return Ok(format!("Modules: {}", all.join(", ")));
        }
        let inside = matching(&chosen, query);
        let is_inside = !inside.is_empty();
        let found = if is_inside { inside } else { matching(&modules.iter().collect::<Vec<_>>(), query) };
        if found.is_empty() {
            return Ok(format!("Nothing matches every word of '{query}'. Try fewer words, a type name, or no query to list the modules"));
        }
        let mut out = vec![];
        if !is_inside {
            let names: Vec<&str> = chosen.iter().map(|m| &*m.name).collect();
            out.push(format!("Not in {}, but:", names.join(", ")));
        }
        // Results stay in order of relevance. Modules appear in the order of their best match.
        let best = &found[..limit.min(found.len())];
        let mut told: Vec<&str> = vec![];
        for (module, _) in best {
            if told.contains(module) {
                continue;
            }
            told.push(module);
            out.push(if *module == BUILT_IN { "built in, no import".into() } else { format!("import {module}.*") });
            for (_, signature) in best.iter().filter(|f| f.0 == *module) {
                out.push(match signature.char_indices().nth(400) {
                    Some((at, _)) => format!("  {} ...", &signature[..at]),
                    None => format!("  {signature}"),
                });
            }
        }
        if found.len() > limit {
            out.push(format!("({} more. Add a word or `module`)", found.len() - limit));
        }
        Ok(out.join("\n"))
    }
}

struct Module {
    name: String,
    /// Names with their signatures.
    entries: Vec<(String, String)>,
}

/// The modules of these directories in order, after the primitive operations. The first directory wins, as it does for
/// `import`. A file under edit may not parse. It has nothing to offer until it does.
fn modules(dirs: &[PathBuf], paths: &[PathBuf]) -> Vec<Module> {
    let mut files: BTreeMap<String, PathBuf> = BTreeMap::new();
    for dir in dirs {
        let Ok(found) = std::fs::read_dir(dir) else { continue };
        for path in found.filter_map(|f| Some(f.ok()?.path())).filter(|p| p.is_file()) {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()?.strip_suffix(".taut")) {
                files.entry(name.to_owned()).or_insert(path);
            }
        }
    }
    let primitives = PRIMITIVES.iter().map(|(name, ty)| (name.to_string(), format!("{name}: {ty}"))).collect();
    let mut all = vec![Module { name: BUILT_IN.into(), entries: primitives }];
    all.extend(files.into_iter().map(|(name, file)| {
        let entries = surface::of(Input::new(&file, paths)).map_or(vec![], |s| s.signatures);
        Module { name, entries: entries.into_iter().map(|s| (s.name, s.text)).collect() }
    }));
    all
}

/// Module and signature of the declarations that have every word of the query, with matching names first.
fn matching<'a>(modules: &[&'a Module], query: &str) -> Vec<(&'a str, &'a str)> {
    let query = query.to_lowercase();
    let words: Vec<&str> = query.split_whitespace().collect();
    let mut found = vec![];
    for m in modules {
        for (name, signature) in &m.entries {
            let all = format!("{} {signature}", m.name).to_lowercase();
            if !words.iter().all(|w| all.contains(w)) {
                continue;
            }
            let short = name.to_lowercase();
            let rank = if words.contains(&&*short) {
                0
            } else if words.iter().all(|w| short.contains(w)) {
                1
            } else if words.iter().any(|w| short.contains(w)) {
                2
            } else {
                3
            };
            found.push(((rank, signature.encode_utf16().count()), (&*m.name, &**signature)));
        }
    }
    found.sort_by_key(|f| f.0);
    found.into_iter().map(|f| f.1).collect()
}

fn string(about: &str) -> Json {
    obj! { "type": "string", "description": about }
}

fn strings(about: &str) -> Json {
    obj! { "type": "array", "items": obj! { "type": "string" }, "description": about }
}

fn spec(name: &str, title: &str, about: &str, required: &[&str], properties: Json) -> Json {
    obj! {
        "name": name,
        "title": title,
        "description": about,
        "inputSchema": obj! {
            "type": "object",
            "properties": properties,
            "required": required.iter().copied().collect::<Json>(),
            "additionalProperties": false,
        },
        "annotations": obj! { "readOnlyHint": true, "openWorldHint": false },
    }
}

/// The tools with their arguments. Kept short: clients put these definitions in front of every conversation.
pub fn specs() -> Json {
    let path = || string("Absolute path of a .taut file");
    let draft = || string("Text to use in place of the file's content, or on its own");
    let topics: Vec<String> = guide::TOPICS.iter().map(|(name, about)| format!("{name} ({about})")).collect();
    Json::Arr(vec![
        spec(
            "check",
            "Check a file",
            "Type-check a Tautic file and verify its proofs. Returns every independent error, #eval results, and the goal with \
             suggested tactics for each `?hole`. Give `path` or `source`.",
            &[],
            obj! {
                "path": path(),
                "source": draft(),
                "native": obj! { "type": "boolean", "description": "Also check ownership for native code" },
            },
        ),
        spec(
            "prove",
            "Try proofs",
            "Try proofs of a statement and return the first that the kernel accepts, or where each one fails. Without \
             `attempts`, search for a proof or a counterexample. The file gives the definitions and imports.",
            &["statement"],
            obj! {
                "statement": string("Proposition, such as: forall (a: BigUInt, b: BigUInt) => a + b === b + a"),
                "attempts": strings("Tactic scripts, such as: intros(a, b); arith"),
                "path": path(),
                "source": draft(),
            },
        ),
        spec(
            "run",
            "Run a program",
            "Check a program and run its `main`. File writes are shown and not performed. Give `path` or `source`.",
            &[],
            obj! { "path": path(), "source": draft(), "args": strings("Command line arguments"), "stdin": string("Standard input") },
        ),
        spec(
            "search",
            "Search the library",
            "Find functions, types and proved properties by name or by words of their signature. Returns signatures and the \
             import to use. Without `query`, list the modules, or the content of `module`.",
            &[],
            obj! {
                "query": string("Words that must all occur, such as: filter length"),
                "module": string("Only this module, such as: List"),
                "path": string("A file or directory whose modules to include"),
                "limit": obj! { "type": "integer", "description": "Default 20" },
            },
        ),
        spec(
            "guide",
            "Read the language guide",
            &format!("Short guide to Tautic for AI agents. Topics: {}.", topics.join("; ")),
            &[],
            obj! {
                "topic": obj! {
                    "type": "string",
                    "enum": guide::TOPICS.iter().map(|t| t.0).collect::<Json>(),
                    "description": "Default: language",
                },
            },
        ),
    ])
}
