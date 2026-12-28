//! An open document: what its check has found, and answers that need the checker.

use super::bench::{Bench, Opened, World};
use super::completion::{Completion, Item, kind, listed, tactic_items, types};
use super::definitions::Definitions;
use super::findings::Findings;
use super::info::{Info, Problem};
use super::modules::{Headers, Modules};
use super::ownership::{Ownership, inlays};
use super::places::{Loc, offset, uri_of};
use super::probe::{self, Cursor, Position};
use super::templates::TEMPLATES;
use crate::check::{shown, warnings};
use crate::diagnostic::Diagnostic;
use crate::explain::{Words, comment_above, is_japanese};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tautic_elab::context::EMPTY;
use tautic_elab::json::Json;
use tautic_elab::mistakes::definitions;
use tautic_elab::trace::Trace;
use tautic_elab::{Elab, Name, obj};
use tautic_syntax::Span;
use tautic_syntax::modules::{Packages, normal};
use tautic_syntax::names::readable;
use tautic_syntax::tree::Spanned;

const KEYWORDS: [&str; 25] = [
    "def", "property", "enum", "case class", "import", "requires", "ensures", "assert", "refine", "prove", "refl", "by", "calc", "match",
    "if", "else", "termination_by", "decreasing_by", "partial def", "export", "mutual", "forall", "exists", "and", "or",
];

pub struct Doc {
    pub uri: String,
    /// Its path, or the address if it has none.
    pub file: String,
    pub text: String,
    pub definitions: Definitions,
    /// Whether it has no errors. Its declarations are then in `bench`.
    pub checked: bool,
    pub info: Option<Info>,
    /// The files that were looked for, with the import that led there.
    pub looked: HashMap<PathBuf, Span>,
    pub bench: Bench,
    /// For variants of the text.
    pub probe: Bench,
    /// Which replacements of holes work in this version.
    fills: HashMap<(Span, String), bool>,
    /// How it uses its values, once something has asked. The inner value is None for a program that is not complete.
    own: Option<Option<Rc<Ownership>>>,
    /// The last complete version.
    complete: Option<(String, Rc<Ownership>)>,
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The library without an index, where only names from the document are asked for.
fn no_modules<'a>(overrides: &'a HashMap<PathBuf, String>, headers: &'a mut Headers) -> Modules<'a> {
    Modules::new(&[], &Packages::default(), overrides, headers)
}

impl Doc {
    pub fn new(uri: &str, file: String, text: String) -> Doc {
        let definitions = Definitions::new(&mut Default::default(), &file, &text, None, None);
        Doc {
            uri: uri.into(),
            file,
            text,
            definitions,
            checked: false,
            info: None,
            looked: HashMap::new(),
            bench: Bench::default(),
            probe: Bench::default(),
            fills: HashMap::new(),
            own: None,
            complete: None,
        }
    }

    /// Checks the text. Gives the errors, or else the warnings.
    pub fn check(&mut self, text: String, world: &World) -> Vec<Problem> {
        self.text = text;
        self.fills.clear();
        self.own = None;
        self.checked = false;
        let opened = self.bench.open(Path::new(&self.file), &self.text, world);
        let e = self.bench.elab();
        self.definitions = opened.definitions(e, &self.file, &self.text, false);
        self.looked = opened.looked.clone();
        let own = |d: Diagnostic, span| {
            let span = Some(span).filter(|_| d.at.file == self.file);
            Problem { diagnostic: d, span }
        };
        let mut found: Vec<Problem> = vec![];
        let mut trace = Trace::new(0);
        if opened.is_whole()
            && let Opened { module: Ok(module), tree, problems, .. } = opened
        {
            e.trace = Some(Trace::new(module.file));
            // For errors of ownership, which are only shown for the document itself.
            e.places.wanted = true;
            match e.check_read(module, tree, problems) {
                Ok(()) => self.checked = true,
                Err(errors) => found.extend(errors.iter().map(|d| own(Diagnostic::of(e, d), d.problem.span))),
            }
            trace = e.trace.take().unwrap_or(trace);
        } else {
            let first = opened.module.as_ref().err().into_iter();
            let errors = first.chain(opened.problems.iter().filter(|p| !p.warning));
            found.extend(errors.map(|p| own(Diagnostic::of_problem(&e.sources, p), p.span)));
        }
        self.info = Some(Info::new(e, trace, self.checked, found.first().cloned()));
        if self.checked {
            found.extend(warnings(e).into_iter().map(|d| Problem { diagnostic: d, span: None }));
        }
        found
    }

    /// The open holes: place, name, type and tactics to try.
    pub fn holes(&mut self) -> Vec<(Loc, String)> {
        let (Some(info), true) = (&mut self.info, self.checked) else { return vec![] };
        let e = self.bench.elab();
        let (all, file) = (e.env.holes.clone(), e.file);
        let one = |h: tautic_elab::env::Hole| {
            let tactics = info.suggestions_at(e, h.at.span.start);
            let tactics = if tactics.is_empty() { String::new() } else { format!(" (try: {})", tactics[..tactics.len().min(3)].join(", ")) };
            let (name, ty) = (h.name.map_or("_", |n| e.text(n)), e.show(h.ty, h.ctx));
            (self.definitions.loc(h.at.span), format!("Open proof hole ?{name} : {}{tactics}", readable(&ty)))
        };
        all.into_iter().filter(|h| h.at.file == file).map(one).collect()
    }

    /// Whether the document has the same holes without the one at `at`, if `text` stands there.
    pub fn accepts(&mut self, at: Span, text: &str, world: &World) -> bool {
        let key = (at, text.to_owned());
        if let Some(&known) = self.fills.get(&key) {
            return known;
        }
        let e = self.bench.elab();
        let file = e.file;
        let place = |h: &tautic_elab::env::Hole| {
            let start = h.at.span.start as i64;
            let moved = if h.at.file == file && h.at.span.start >= at.end { text.len() as i64 - (at.end - at.start) as i64 } else { 0 };
            (h.at.file == file, start + moved)
        };
        let all = e.env.holes.len();
        let expected: Vec<(bool, i64)> = e.env.holes.iter().filter(|h| h.at.file != file || h.at.span != at).map(place).collect();
        let source = format!("{}{text}{}", &self.text[..at.start as usize], &self.text[at.end as usize..]);
        let opened = self.probe.open(Path::new(&self.file), &source, world);
        let mut works = false;
        if opened.is_whole()
            && let Opened { module: Ok(module), tree, problems, .. } = opened
        {
            let e = self.probe.elab();
            let file = module.file;
            works = all == expected.len() + 1 && e.check_read(module, tree, problems).is_ok() && {
                let left = e.env.holes.iter().map(|h| (h.at.file == file, h.at.span.start as i64));
                left.eq(expected)
            };
        }
        self.fills.insert(key, works);
        works
    }

    /// How the document uses its run-time values. Nothing is computed until this is asked.
    pub fn ownership(&mut self) -> Option<Rc<Ownership>> {
        if !self.checked {
            return None;
        }
        if self.own.is_none() {
            self.own = Some(Ownership::of(self.bench.elab(), &self.definitions).map(Rc::new));
        }
        self.own.clone().flatten()
    }

    /// While the text has an error or a hole, the marks of the last complete version stay, so that lines do not jump
    /// during typing.
    pub fn passing_hints(&mut self, range: Option<&Json>) -> Vec<Json> {
        if let Some(own) = self.ownership() {
            self.complete = Some((self.text.clone(), own));
        }
        self.complete.as_ref().map_or(vec![], |(text, own)| inlays(own, text, &self.text, range))
    }

    /// A place for a `.clone` of `name` that leaves fewer errors than `count`. The nearest one before the error at
    /// `from` comes first.
    pub fn clone_place(&mut self, name: &str, from: u32, count: usize, world: &World) -> Option<u32> {
        let (before, after): (Vec<Span>, Vec<Span>) =
            self.definitions.uses_around(name, from).into_iter().partition(|s| s.start < from);
        let places = after.into_iter().take(1).chain(before.into_iter().rev()).map(|s| s.end as usize);
        let places: Vec<usize> = places.filter(|at| !self.text[*at..].starts_with(".clone")).take(8).collect();
        let fewer = |at: &usize| {
            let source = format!("{}.clone{}", &self.text[..*at], &self.text[*at..]);
            let opened = self.probe.open(Path::new(&self.file), &source, world);
            if !opened.is_whole() {
                return false;
            }
            let e = self.probe.elab();
            let definitions = opened.definitions(e, &self.file, &source, false);
            let Opened { module: Ok(module), tree, problems, .. } = opened else { return false };
            e.check_read(module, tree, problems).is_ok() && Ownership::of(e, &definitions).is_some_and(|o| o.errors.len() < count)
        };
        places.into_iter().find(fewer).map(|at| at as u32)
    }

    /// The definitions of the start of a document, for the signature of a call that is not complete.
    pub fn recover(&mut self, prefix: &str, world: &World) -> Option<Definitions> {
        let opened = self.probe.open(Path::new(&self.file), prefix, world);
        opened.is_whole().then(|| opened.definitions(self.probe.elab(), &self.file, prefix, false))
    }

    // Names for the cursor.

    /// Names for the cursor at `at`, and whether typing more can add others.
    pub fn completions(&mut self, at: usize, world: &World, headers: &mut Headers, snippets: bool) -> (Vec<Json>, bool) {
        let part = |c: char| is_word(c) || c == '\'';
        let start = at - self.text[..at].chars().rev().take_while(|c| part(*c)).map(char::len_utf8).sum::<usize>();
        let end = at + self.text[at..].chars().take_while(|c| part(*c)).map(char::len_utf8).sum::<usize>();
        let word = self.text[start..at].to_owned();
        if word.starts_with(|c: char| c.is_numeric()) {
            return (vec![], false);
        }
        let cursor = Cursor { file: &self.file, world };
        let (position, definitions) = probe::at(&mut self.probe, cursor, &self.text, start, end);
        let modules = Modules::new(world.paths, &world.packages, &world.overrides, headers);
        let mut completion = Completion { e: self.probe.elab(), definitions: definitions.as_ref(), modules, snippets };
        let items = completion.items(&position, &self.text, &word, self.text[end..].starts_with('('));
        let mut all: Vec<Json> = items.iter().map(|i| i.json(&self.uri)).collect();
        match position {
            Position::Expression(s) if !s.tactic => all.extend(everything(&self.uri, tactic_items(snippets, 9))),
            Position::Unknown(None) => all.extend(self.all_names(snippets)),
            _ => (),
        }
        (all, word.is_empty())
    }

    /// Everything that a file can contain.
    pub fn all_names(&mut self, snippets: bool) -> Vec<Json> {
        let mut all = everything(&self.uri, tactic_items(snippets, 8));
        if !self.checked {
            return all;
        }
        let e = self.bench.elab();
        let sorted = |e: &Elab, mut names: Vec<Name>| {
            names.retain(|n| listed(e, &self.definitions, *n));
            names.sort_by(|a, b| e.text(*a).cmp(e.text(*b)));
            names.dedup();
            names
        };
        let own = |n: &Name| !e.env.copies.has(*n) && e.def(*n).is_some();
        for n in sorted(e, e.env.order.iter().copied().filter(own).collect()) {
            let ty = e.show(e.def(n).unwrap().ty, EMPTY);
            all.push(obj! { "label": &*readable(e.text(n)), "kind": kind::FUNCTION, "detail": &*readable(&ty) });
        }
        for n in sorted(e, types(e)) {
            let sort = {
                let level = e.data(n).sort;
                let sort = e.sort(level);
                e.show(sort, EMPTY)
            };
            all.push(obj! { "label": &*readable(e.text(n)), "kind": kind::CLASS, "detail": sort });
        }
        all
    }

    /// The type of a local value or of a selected field or method.
    fn local_type(&mut self, line: u32, col: u32, world: &World) -> Option<String> {
        let span = self.definitions.identifier_at(line, col)?;
        let (start, end) = (span.start as usize, span.end as usize);
        let name = &self.text[start..end];
        let selected = self.text[..start].trim_end().ends_with('.');
        if !selected && self.definitions.is_global(line, col) {
            return None;
        }
        let cursor = Cursor { file: &self.file, world };
        let (position, definitions) = probe::at(&mut self.probe, cursor, &self.text, start, end);
        let (nothing, mut headers) = (HashMap::new(), Headers::default());
        let modules = no_modules(&nothing, &mut headers);
        let mut completion = Completion { e: self.probe.elab(), definitions: definitions.as_ref(), modules, snippets: false };
        let items = completion.items(&position, &self.text, "", false);
        let found: Item = items.into_iter().find(|i| i.label == name && (selected || i.kind == kind::VARIABLE))?;
        (!found.detail.is_empty() && found.symbol.is_none()).then_some(found.detail)
    }

    /// What a declaration is, with its comment.
    fn declaration(&mut self, line: u32, col: u32, world: &World, findings: &Findings) -> Option<String> {
        if !self.checked {
            return None;
        }
        let word = word_at(&self.text, line, col)?.to_owned();
        let global = self.definitions.global_at(line, col).map_or_else(|| self.definitions.global(&word), str::to_owned);
        let comment = self.comment_of(&global, world).map_or(String::new(), |c| format!("\n\n{c}"));
        let passing = self.ownership().and_then(|o| o.describe(&readable(&word))).map_or(String::new(), |t| format!("\n\n{t}"));
        let e = self.bench.elab();
        let name = e.k.names.find(&global)?;
        if let Some(d) = e.def(name) {
            let kind = if d.property { "property" } else if d.partial { "partial def" } else { "def" };
            let axioms = shown(e, e.k.env.axioms(name).iter().copied());
            let axioms = if axioms.is_empty() { "axiom-free".into() } else { format!("axioms: {}", axioms.join(", ")) };
            let ty = e.show(d.ty, EMPTY);
            let code = format!("{kind} {} : {}", readable(&word), readable(&ty));
            let words = if d.property { self.explained(name, findings) } else { String::new() };
            return Some(format!("{words}```tautic\n{code}\n```\n*Kernel-verified ({axioms})*{passing}{comment}"));
        }
        let d = e.inductive(name)?.clone();
        let ctors: Vec<String> = d.ctors.iter().map(|c| e.text(c.name).to_owned()).collect();
        let sort = e.sort(d.sort);
        let sort = e.show(sort, EMPTY);
        Some(format!("```tautic\nenum {} : {sort}\n```\nConstructors: `{}`", readable(&global), ctors.join(", ")))
    }

    /// The statement of a property in words at once, and the findings of the search as soon as they are there.
    fn explained(&mut self, name: Name, findings: &Findings) -> String {
        let e = self.bench.elab();
        let Some((at, def)) = definitions(&e.tree, e.tree.top).into_iter().find(|d| d.1.name == name) else { return String::new() };
        let words = Words::new(&e.tree, &e.k.names, &e.sources[e.file as usize], &def);
        let said = words.statement(&def).replace('\n', "**\n\n**");
        let label = readable(e.text(name));
        let found = findings.of(&self.uri, &self.text, |r| r.and_then(|r| r.property(&label)).unwrap_or_default());
        let found = found.unwrap_or_else(|| {
            let ja = is_japanese(&self.text);
            if ja { "\n\n*間違いに気づけるかを調べています…*" } else { "\n\n*Looking for mistakes that go unnoticed…*" }.into()
        });
        let steps = self.info.as_mut().and_then(|i| i.outline(e, at.span(&e.tree), &words));
        let steps = steps.map_or(String::new(), |s| format!("\n\n{}\n\n{s}", words.say("証明の流れ", "Proof")));
        format!("**{said}**{found}{steps}\n\n---\n\n")
    }

    pub fn hover(&mut self, line: u32, col: u32, world: &World, findings: &Findings) -> Option<String> {
        let proof = self.at(line, col).and_then(|at| self.info.as_mut()?.hover(self.bench.elab(), at));
        proof
            .or_else(|| self.local_type(line, col, world).map(|t| format!("```tautic\n{t}\n```")))
            .or_else(|| self.declaration(line, col, world, findings))
    }

    /// The goals at a position, or what else is known about it.
    pub fn goals(&mut self, line: u32, col: u32, world: &World, findings: &Findings) -> Option<Json> {
        self.proof(line, col).or_else(|| self.declaration(line, col, world, findings).map(|text| markdown(&text)))
    }

    /// The goals at a position in a proof.
    pub fn proof(&mut self, line: u32, col: u32) -> Option<Json> {
        let at = self.at(line, col)?;
        self.info.as_mut()?.at(self.bench.elab(), &self.definitions.source, at)
    }

    fn at(&self, line: u32, col: u32) -> Option<u32> {
        offset(&self.text, line, col).map(|at| at as u32)
    }

    /// The comment above the declaration of a global name.
    pub fn comment_of(&self, name: &str, world: &World) -> Option<String> {
        let at = self.definitions.find(name)?.at;
        let line = at.start.0 as usize - 1;
        if *at.file == *self.file {
            return comment_above(&self.text, line);
        }
        let path = normal(Path::new(&*at.file));
        match world.overrides.get(&path) {
            Some(text) => comment_above(text, line),
            None => comment_above(&std::fs::read_to_string(path).ok()?, line),
        }
    }

    /// An error in an imported file is shown at the import, with its own place added.
    pub fn visible(&self, p: &Problem) -> (Json, Option<(PathBuf, Diagnostic)>) {
        let d = &p.diagnostic;
        let path = normal(Path::new(&d.at.file));
        let site = self.looked.get(&path).filter(|_| p.span.is_none() && d.at.file != self.file);
        let Some(site) = site else { return (to_editor(d, super::places::range_at(&d.at), &d.message), None) };
        let file = path.file_name().unwrap_or_default().to_string_lossy();
        let message = format!("{file}:{}: {}", d.at.start.line, d.message);
        (to_editor(d, self.definitions.loc(*site).range(), &message), Some((path, d.clone())))
    }
}

pub fn markdown(text: &str) -> Json {
    obj! { "contents": obj! { "kind": "markdown", "value": text } }
}

pub fn to_editor(d: &Diagnostic, range: Json, message: &str) -> Json {
    use crate::diagnostic::Severity::*;
    let severity = match d.severity {
        Error => 1,
        Warning => 2,
        Info => 3,
    };
    let mut lines = message.to_owned();
    for (what, text) in [("expected", &d.expected), ("found", &d.found), ("hint", &d.hint)] {
        if let Some(text) = text {
            lines += &format!("\n{what}: {text}");
        }
    }
    obj! {
        "range": range,
        "severity": severity,
        "code": &d.code,
        "source": "tautic",
        "message": lines,
        "data": d.ai.clone(),
    }
}

/// Examples, keywords and tactics.
pub fn everything(uri: &str, tactics: Vec<Item>) -> Vec<Json> {
    let example = |t: &super::templates::Template| {
        obj! { "label": t.label, "kind": kind::SNIPPET, "sortText": format!("8{}", t.label), "insertText": t.text, "detail": t.detail }
    };
    let mut all: Vec<Json> = TEMPLATES.iter().map(example).collect();
    let words = KEYWORDS.iter().chain(&["BigInt"]);
    all.extend(words.map(|w| obj! { "label": *w, "kind": kind::KEYWORD, "sortText": format!("7{w}") }));
    all.extend(tactics.iter().map(|t| t.json(uri)));
    all
}

/// The word at a position, or the one that ends there.
fn word_at(text: &str, line: u32, col: u32) -> Option<&str> {
    let line = text.split('\n').nth(line as usize)?;
    let at = offset(line, 0, col).unwrap_or(line.len());
    let start = at - line[..at].chars().rev().take_while(|c| is_word(*c)).map(char::len_utf8).sum::<usize>();
    let end = at + line[at..].chars().take_while(|c| is_word(*c)).map(char::len_utf8).sum::<usize>();
    (start < end).then(|| &line[start..end])
}

pub fn path_uri(file: &str) -> String {
    uri_of(Path::new(file))
}
