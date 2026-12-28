//! Compares this parser with the one in Scala. `SyntaxExport` in `src/test/scala` writes the files that `replay` reads.
//!
//! `source` begins a file and `edit` replaces a part of it. The lines after it are the answers of the Scala parser:
//! the text of errors, and hashes of everything else.

use crate::lexer::Kind;
use crate::modules::{Loader, Module, Options};
use crate::{Fast, Name, Problem, Session, show};
use std::path::Path;

fn hash(s: &str) -> String {
    format!("{:x}", s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3)))
}

pub fn escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\n', "\\n").replace('\r', "\\r")
}

pub fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' => match chars.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                _ => '\\',
            },
            c => c,
        });
    }
    out
}

fn lines(items: impl Iterator<Item = String>) -> String {
    let mut all: Vec<_> = items.collect();
    all.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
    all.join("\n")
}

/// Everything that the front says about a source, in the order of the Scala side.
pub fn answers(session: &mut Session, loader: &mut Loader, path: &str, text: &str) -> Vec<(&'static str, String)> {
    let options = Options { paths: vec![".".into()], ..Default::default() };
    match loader.resolve(session, Path::new(path), Some(text), &options) {
        Err(e) => vec![("error", error(session, &e))],
        Ok(module) => {
            let (tree, errors) = module.parse(session);
            let mut all = meanings(session, &module);
            all.extend(errors.iter().map(|e| ("error", error(session, e))));
            all.extend(tree.get(tree.top).iter().map(|d| ("decl", show::declaration(session, module.file, &tree, *d))));
            all
        }
    }
}

fn error(session: &Session, e: &Problem) -> String {
    let source = &session.sources[e.file as usize];
    format!("{} {}-{} {}", e.code, source.offset(e.span.start), source.offset(e.span.end), e.message)
}

fn meanings(session: &Session, m: &Module) -> Vec<(&'static str, String)> {
    let (h, s) = (&m.scanned.header, &m.scope);
    let text = |n: Name| session.names.get(n);
    let list = |ns: &[Name], by: &str| ns.iter().map(|n| text(*n)).collect::<Vec<_>>().join(by);
    let offset = |at: u32| session.sources[m.file as usize].offset(at);
    let map = |m: &Fast<Name, Name>| lines(m.iter().map(|(k, v)| format!("{}={}", text(*k), text(*v))));
    let set = |keys: Vec<Name>| lines(keys.into_iter().map(|n| text(n).to_owned()));
    let mut exports: Vec<_> = h.exports.keys().map(|n| text(*n)).collect();
    exports.sort_unstable();
    let reexports: Vec<_> = h.reexports.iter().map(|(n, at)| format!("{}{}", text(*n), offset(at.start))).collect();
    let imports: Vec<_> = h
        .imports
        .iter()
        .map(|i| {
            let only = i.only.as_ref().map_or("*".into(), |ns| list(ns, ","));
            format!("{} {} {only} {}", text(i.module), i.alias.map_or("~", text), offset(i.span.start))
        })
        .collect();
    let header =
        [text(h.module), &list(&h.declarations, " "), &exports.join(" "), &reexports.join(" "), &imports.join("\n")].join("\n");
    vec![
        ("header", header),
        ("aliases", map(&s.aliases)),
        ("renames", map(&s.renames)),
        ("members", lines(s.members.iter().map(|(k, v)| format!("{}={}\n{}", text(*k), text(v.key), map(&v.names))))),
        ("clashes", lines(s.clashes.iter().map(|(k, v)| format!("{}={}", text(*k), list(v, ","))))),
        ("former", map(&s.former)),
        ("unexported", set(s.unexported.keys().copied().collect())),
        ("unopened", set(s.unopened.keys().copied().collect())),
        ("targets", lines(m.targets.iter().map(|(k, v)| format!("{}={}", text(*k), text(v.key))))),
    ]
}

#[derive(Default)]
pub struct Report {
    pub sources: usize,
    /// Sources that both sides refuse.
    pub refused: usize,
    /// The difference, with the arguments that make `SyntaxExport --show` print the Scala side.
    pub differences: Vec<String>,
}

pub fn replay(trace: &str, report: &mut Report) {
    let (mut session, mut loader) = (Session::default(), Loader::default());
    let mut source = (String::new(), String::new());
    let mut rest = trace.lines().peekable();
    while let Some(line) = rest.next() {
        if let Some(of) = line.strip_prefix("source ") {
            let (path, text) = of.split_once(' ').expect("a path and a text");
            let text = if text.is_empty() { std::fs::read_to_string(path).expect("a source") } else { unescape(text) };
            source = (path.to_owned(), text);
            continue;
        }
        let mut edit = line.strip_prefix("edit ").expect("an edit").splitn(3, ' ');
        let mut part = || edit.next().unwrap_or("");
        let (from, to, new) = (part(), part(), unescape(part()));
        let (path, text) = &source;
        // Offsets are UTF-16 units.
        let byte = |n: &str| {
            let mut left: usize = n.parse().expect("an offset");
            text.char_indices().find(|(_, c)| left == 0 || { left -= c.len_utf16(); false }).map_or(text.len(), |c| c.0)
        };
        let changed = [&text[..byte(from)], &new, &text[byte(to)..]].concat();
        let mine = answers(&mut session, &mut loader, path, &changed);
        let mut theirs = Vec::new();
        while let Some(line) = rest.next_if(|l| !l.starts_with("source ") && !l.starts_with("edit ")) {
            theirs.push(line.split_once(' ').unwrap_or((line, "")));
        }
        report.sources += 1;
        report.refused += (mine.iter().any(|m| m.0 == "error") && theirs.iter().any(|t| t.0 == "error")) as usize;
        let shown = |(name, answer): &(&'static str, String)| (*name, if *name == "error" { escape(answer) } else { hash(answer) });
        let ours: Vec<_> = mine.iter().map(shown).collect();
        let same = ours.len() == theirs.len() && ours.iter().zip(&theirs).all(|(a, b)| a.0 == b.0 && a.1 == b.1);
        if !same {
            let at = ours.iter().zip(&theirs).position(|(a, b)| a.0 != b.0 || a.1 != b.1).unwrap_or(ours.len().min(theirs.len()));
            let place = if path == "Snippet.taut" { format!("{path} {}", escape(&changed)) } else { format!("{path} {from} {to} '{new}'") };
            report.differences.push(format!(
                "{place}\n  answer {at}, Scala: {:?}\n  Rust: {:?}",
                theirs.get(at),
                mine.get(at).map(|m| (m.0, m.1.chars().take(3000).collect::<String>()))
            ));
        }
    }
}

/// How often the largest parts of the work take place, for measurements.
pub fn count(m: &Module) -> usize {
    m.scanned.tokens.iter().filter(|t| t.kind != Kind::Eof).count()
}
