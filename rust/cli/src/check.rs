//! Checking files, and what the commands tell about them.

use crate::config::library_image;
use crate::diagnostic::{At, Diagnostic};
use crate::packages::Store;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::time::Instant;
use tautic_elab::context::EMPTY;
use tautic_elab::json::Json;
use tautic_elab::suggest::Suggestion;
use tautic_elab::{Ctx, Elab, Name, Term, obj};
use tautic_kernel::env::Decl;

/// Where a program and its modules are, and how it is checked.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    pub file: &'a Path,
    /// Replaces the content of the file.
    pub text: Option<&'a str>,
    pub paths: &'a [PathBuf],
    /// Go on after a hole, so that all of them are found.
    pub collect_holes: bool,
    /// Pass over `#model_check`.
    pub skip_model_checks: bool,
    /// Check the standard library too, instead of taking it as it was checked before.
    pub whole: bool,
}

impl<'a> Input<'a> {
    pub fn new(file: &'a Path, paths: &'a [PathBuf]) -> Input<'a> {
        Input { file, text: None, paths, collect_holes: false, skip_model_checks: false, whole: false }
    }

    /// A strict check does not rely on an earlier one.
    pub fn strict(self, strict: bool) -> Input<'a> {
        Input { whole: self.whole || strict, ..self }
    }
}

/// Checks a file and gives the environment, or all errors, to `f`.
pub fn with_program<T: Send>(input: Input, f: impl FnOnce(&mut Elab, Result<(), Vec<Diagnostic>>) -> T + Send) -> T {
    with_checker(input, |e| {
        let result = check(e, input);
        f(e, result)
    })
}

/// The text of a file.
pub fn source(file: &Path) -> Result<String, Diagnostic> {
    std::fs::read_to_string(file).map_err(|error| {
        let missing = error.kind() == std::io::ErrorKind::NotFound;
        let file = file.display();
        let message = if missing { format!("File not found: {file}") } else { format!("Cannot read {file}: {error}") };
        Diagnostic::error("E001", message, At::nowhere("<synthetic>"))
    })
}

/// Gives a checker for a file to `f`, before it reads anything.
pub fn with_checker<T: Send>(input: Input, f: impl FnOnce(&mut Elab) -> T + Send) -> T {
    let packages = Store::default().of(input.file);
    Elab::run(|e| {
        e.files.paths = input.paths.to_vec();
        e.files.packages = packages;
        if !input.whole && let Some(image) = library_image() {
            // One of another version is not used.
            e.use_library(image);
        }
        e.now.holes_are_sorry = input.collect_holes;
        e.now.skip_model_checks = input.skip_model_checks;
        f(e)
    })
}

/// Checks the file of `input`.
pub fn check(e: &mut Elab, input: Input) -> Result<(), Vec<Diagnostic>> {
    let read;
    let text = match input.text {
        Some(text) => text,
        None => {
            read = source(input.file).map_err(|d| vec![d])?;
            &read
        }
    };
    e.check_program(input.file, Some(text)).map_err(|errors| errors.iter().map(|d| Diagnostic::of(e, d)).collect())
}

/// What is known about a file without errors.
pub struct Facts {
    pub types: usize,
    pub functions: usize,
    pub properties: usize,
    /// In source spelling.
    pub axioms: Vec<String>,
    pub partial: Vec<String>,
    /// The axioms that a strict check does not accept.
    pub rejected: Vec<String>,
    pub warnings: Vec<Diagnostic>,
}

impl Facts {
    pub fn of(e: &Elab, strict: bool, classical: bool) -> Facts {
        let all: Vec<Name> = e.env.order.clone();
        let own = || all.iter().copied().filter(|n| !e.env.copies.has(*n));
        let axioms: Vec<Name> = all.iter().copied().filter(|n| e.is_axiom(*n)).collect();
        let rejected = axioms.iter().copied().filter(|n| strict && !(classical && is_classical(e, *n)));
        let mut partial: Vec<String> =
            all.iter().filter(|n| e.def(**n).is_some_and(|d| d.partial)).map(|n| e.text(*n).to_owned()).collect();
        partial.sort();
        partial.dedup();
        Facts {
            types: own().filter(|n| e.inductive(*n).is_some()).count(),
            functions: own().filter(|n| e.def(*n).is_some_and(|d| !d.property)).count(),
            properties: own().filter(|n| e.def(*n).is_some_and(|d| d.property)).count(),
            axioms: shown(e, axioms.iter().copied()),
            partial,
            rejected: shown(e, rejected),
            warnings: warnings(e),
        }
    }

    pub fn failed(&self, total: bool) -> bool {
        !self.rejected.is_empty() || (total && !self.partial.is_empty())
    }
}

/// The warnings about the main file, in its order.
pub fn warnings(e: &Elab) -> Vec<Diagnostic> {
    let mut all: Vec<_> = e.env.warnings.iter().filter(|d| d.problem.file == e.file).collect();
    all.sort_by_key(|d| d.problem.span.start);
    let mut all: Vec<Diagnostic> = all.into_iter().map(|d| Diagnostic::of(e, d)).collect();
    all.dedup();
    all
}

/// These names in source spelling, in order. One that the library also declares says that it is the project's.
pub fn shown(e: &Elab, names: impl IntoIterator<Item = Name>) -> Vec<String> {
    let one = |n| tautic_syntax::names::readable(&e.text(n).replace(tautic_syntax::names::OWN, " (of this project)")).into_owned();
    let mut all: Vec<String> = names.into_iter().map(one).collect();
    all.sort();
    all.dedup();
    all
}

/// Whether an axiom is one of the three in `stdlib/Classical.taut`, by its statement and not only by its name.
fn is_classical(e: &Elab, axiom: Name) -> bool {
    let statement = match e.text(axiom) {
        "funext" => {
            "(a: Type) => (b: Type) => (c: (c: a) => b) => (d: (d: a) => b) => (e: (e: a) => Eq(b)(c(e))(d(e))) => \
             Eq((f: a) => b)(c)(d)"
        },
        "propext" => "(a: Prop) => (b: Prop) => (c: (c: a) => b) => (d: (d: b) => a) => Eq(Prop)(a)(b)",
        "choice" => "(a: Type) => (b: (b: a) => Prop) => (c: Exists(a)([c: a] b(c))) => Subset(a)([d: a] b(d))",
        _ => return false,
    };
    // The types that the statements mention.
    let types = [
        ("Eq", "(a: Type) => (b: a) => (c: a) => Prop", "(a: Type) => (b: a) => Eq(a)(b)(b)"),
        (
            "Exists",
            "(a: Type) => (b: (b: a) => Prop) => Prop",
            "(a: Type) => (b: (b: a) => Prop) => (c: a) => (d: b(c)) => Exists(a)(b)",
        ),
        (
            "Subset",
            "(a: Type) => (b: (b: a) => Prop) => Type",
            "(a: Type) => (b: (b: a) => Prop) => (c: a) => (d: b(c)) => Subset(a)(b)",
        ),
    ];
    let is = |t: Term, text: &str| statement_of(e, t, 0) == text;
    matches!(e.k.env.get(axiom).map(|d| &**d), Some(Decl::Axiom(ty)) if is(*ty, statement))
        && types.iter().all(|(name, family, ctor)| {
            let entry = e.k.names.find(name).and_then(|n| e.k.env.get(n));
            matches!(entry.map(|d| &**d), Some(Decl::Inductive(_, full, ctors)) if is(*full, family) && ctors.len() == 1 && is(ctors[0], ctor))
        })
}

/// A statement with its variables named `a`, `b` and so on from the outside. Unlike the text for people, it is never the
/// same for two different statements.
fn statement_of(e: &Elab, t: Term, depth: u32) -> String {
    use tautic_elab::terms::View;
    let letter = |level: u32| char::from_u32('a' as u32 + level).unwrap_or('?');
    let of = |t| statement_of(e, t, depth);
    match e.view(t) {
        View::Sort(_) => e.show(t, EMPTY),
        View::Var(i) if i < depth => letter(depth - 1 - i).to_string(),
        View::Ind(n) => e.text(n).to_owned(),
        View::App(f, x) => format!("{}({})", of(f), of(x)),
        View::Pi(a, b) => format!("({}: {}) => {}", letter(depth), of(a), statement_of(e, b, depth + 1)),
        View::Lam(a, b) => format!("[{}: {}] {}", letter(depth), of(a), statement_of(e, b, depth + 1)),
        // The three statements have nothing else.
        _ => "?".into(),
    }
}

/// The variables of a context with their types, the outermost first.
fn variables(e: &Elab, ctx: Ctx) -> Vec<(String, String)> {
    let mut found = vec![];
    let mut at = ctx;
    while let Some((entry, outer)) = e.contexts.last(at) {
        found.push((e.text(entry.name).to_owned(), e.show(entry.ty, outer)));
        at = outer;
    }
    found.reverse();
    found
}

/// A term in its simplest form, or as it is if that takes too long.
fn simplest(e: &mut Elab, ctx: Ctx, t: Term) -> Term {
    e.normalize(ctx, t).unwrap_or(t)
}

pub fn holes(e: &mut Elab) -> Json {
    let all = e.env.holes.clone();
    all.iter().map(|h| hole(e, h)).collect()
}

fn hole(e: &mut Elab, h: &tautic_elab::env::Hole) -> Json {
    let ty = simplest(e, h.ctx, h.ty);
    let variables = variables(e, h.ctx).into_iter().map(|(name, ty)| obj! { "name": name, "type": ty });
    obj! {
        "name": h.name.map(|n| e.text(n).to_owned()),
        "span": At::place(&e.sources, h.at).json(),
        "hypotheses": variables.collect::<Json>(),
        "expectedType": e.show(ty, h.ctx),
    }
}

/// An open hole as `goals` shows it.
pub struct Goal {
    pub at: At,
    pub json: Json,
    pub human: String,
}

pub fn goals(e: &mut Elab) -> Vec<Goal> {
    let all = e.env.holes.clone();
    let one = |(i, h): (usize, &tautic_elab::env::Hole)| {
        let readable = |s: &str| tautic_syntax::names::readable(s).into_owned();
        let label = h.name.map_or(format!("hole_{i}"), |n| e.text(n).to_owned());
        let internal = |n: &str| n.starts_with("_ih_") || n.starts_with("_ind_");
        let visible: Vec<_> = variables(e, h.ctx).into_iter().filter(|v| !internal(&v.0)).collect();
        let width = visible.iter().map(|v| v.0.chars().count()).max().unwrap_or(0);
        let target = simplest(e, h.ctx, h.ty);
        let mut human = format!("Goal #{i} ({label}):\n");
        for (name, ty) in &visible {
            human += &format!("  {name:width$} : {}\n", readable(ty));
        }
        human += &format!("  ----------------------------------------\n  ⊢ {}\n", readable(&e.show(target, h.ctx)));
        let suggestions = e.suggest(h.ctx, h.ty, h.known, false);
        let json = obj! {
            "hole": hole(e, h),
            "goalShape": e.goal_shape(target),
            "suggestions": suggestions.iter().map(Suggestion::json).collect::<Json>(),
        };
        let best: Vec<String> = suggestions.iter().take(4).map(|s| format!("{} ({}%)", s.tactic, s.confidence)).collect();
        human += &format!("  suggestions: {}\n", best.join(", "));
        Goal { at: At::place(&e.sources, h.at), json, human }
    };
    all.iter().enumerate().map(one).collect()
}

/// The result for one file of a project.
pub struct Outcome {
    pub file: String,
    pub ok: bool,
    pub properties: usize,
    pub axiom_free: bool,
    pub total: bool,
    /// Errors, and then warnings.
    pub diagnostics: Vec<Diagnostic>,
    pub ms: u64,
    pub has_main: bool,
}

/// What a project asks of its files.
#[derive(Clone, Copy, Default)]
pub struct Policy {
    pub strict: bool,
    pub total: bool,
    pub classical: bool,
}

/// What a directive such as `#eval` has answered.
pub fn directive(e: &Elab, r: &tautic_elab::env::Report) -> Json {
    let out = obj! { "directive": &r.directive, "output": &r.output, "span": At::place(&e.sources, r.at).json() };
    match &r.data {
        Some(report) => out.with("report", report.clone()),
        None => out,
    }
}

impl Outcome {
    pub fn failed(file: &Path, diagnostics: Vec<Diagnostic>) -> Outcome {
        let file = file.display().to_string();
        Outcome { file, ok: false, properties: 0, axiom_free: false, total: false, diagnostics, ms: 0, has_main: false }
    }

    pub fn no_sources(path: &Path) -> Outcome {
        let shown = path.display();
        let message = if path.exists() { format!("No .taut sources found in {shown}") } else { format!("Path does not exist: {shown}") };
        Outcome::failed(path, vec![Diagnostic::error("E001", message, At::nowhere("<synthetic>"))])
    }

    /// Checks one file. `explain` adds an error if the file does not meet the policy.
    pub fn of(input: Input, policy: Policy, explain: bool) -> Outcome {
        Outcome::with_lookups(input, policy, explain).0
    }

    /// Also gives all places where the file and its imports looked for a module.
    pub fn with_lookups(input: Input, policy: Policy, explain: bool) -> (Outcome, HashSet<PathBuf>) {
        let start = Instant::now();
        let (mut outcome, looked) = with_program(input.strict(policy.strict), |e, result| {
            let looked = e.files.loader.looked.keys().cloned().collect();
            if let Err(errors) = result {
                return (Outcome::failed(input.file, errors), looked);
            }
            let facts = Facts::of(e, policy.strict, policy.classical);
            let file = input.file.display().to_string();
            let broken = if !facts.rejected.is_empty() {
                Some(("S001", format!("Strict check failed: uses axiom(s): {}", facts.rejected.join(", "))))
            } else if facts.failed(policy.total) {
                Some(("S002", format!("Total check failed: contains partial function(s): {}", facts.partial.join(", "))))
            } else {
                None
            };
            let ok = broken.is_none();
            let error = broken.filter(|_| explain).map(|(code, message)| Diagnostic::error(code, message, At::nowhere(&file)));
            let outcome = Outcome {
                ok,
                properties: facts.properties,
                axiom_free: facts.axioms.is_empty(),
                total: facts.partial.is_empty(),
                diagnostics: error.into_iter().chain(facts.warnings).collect(),
                ms: 0,
                has_main: e.k.names.find("main").is_some_and(|n| e.def(n).is_some()),
                file,
            };
            (outcome, looked)
        });
        outcome.ms = start.elapsed().as_millis() as u64;
        (outcome, looked)
    }

    fn errors(&self) -> impl Iterator<Item = &Diagnostic> {
        self.diagnostics.iter().filter(|d| !d.is_warning())
    }

    pub fn first_error(&self) -> Option<&Diagnostic> {
        self.errors().next()
    }

    /// One line for each error, without the source.
    pub fn error_lines(&self) -> Vec<String> {
        let lines: Vec<String> = self.errors().map(line).collect();
        if lines.is_empty() { vec!["failed".into()] } else { lines }
    }

    pub fn warning_lines(&self) -> Vec<String> {
        self.diagnostics.iter().filter(|d| d.is_warning()).map(|d| format!("warning: {}", line(d))).collect()
    }

    /// The first error, and all diagnostics.
    pub fn with_errors(&self, json: Json) -> Json {
        json.with("error", self.first_error().map(|d| format!("{}: {}", d.code, d.message))).with("diagnostics", all_json(&self.diagnostics))
    }
}

fn line(d: &Diagnostic) -> String {
    let at = if d.at.start.line > 0 { format!("{}:{}: ", d.at.start.line, d.at.start.col) } else { String::new() };
    format!("{at}{}: {}", d.code, d.message)
}

pub fn all_json(all: &[Diagnostic]) -> Json {
    all.iter().map(Diagnostic::json).collect()
}
