//! What the properties of a file say in words, and which mistakes they would let through.

mod japanese;
pub mod proof;
mod reading;

use crate::diagnostic::Diagnostic;
use crate::packages::Store;
use japanese::{Japanese, answer, listing, question};
use reading::Reading;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use tautic_elab::json::Json;
use tautic_elab::mistakes::{Change, Values, definitions};
use tautic_elab::{Elab, Names};
use tautic_syntax::Session;
use tautic_syntax::modules::{Loader, Options};
use tautic_syntax::source::Source;
use tautic_syntax::tree::{Def, Expr, Spanned, Tree};

/// How long the search for mistakes may take.
const BUDGET: Duration = Duration::from_secs(5);

/// Whether the sentences are Japanese. They follow the comments of the file, so that nobody has to choose a language.
pub fn is_japanese(text: &str) -> bool {
    let chosen = || ["LC_ALL", "LC_MESSAGES", "LANG"].iter().filter_map(|v| std::env::var(v).ok()).find(|v| !v.is_empty());
    text.chars().any(|c| ('\u{3040}'..='\u{30ff}').contains(&c)) || chosen().is_some_and(|v| v.starts_with("ja"))
}

/// The comment lines directly above a line, which counts from 0. Annotations may stand between.
pub fn comment_above(text: &str, line: usize) -> Option<String> {
    let above: Vec<&str> = text.lines().take(line).map(str::trim).collect();
    let above = above.into_iter().rev().skip_while(|l| l.starts_with('@')).take_while(|l| l.starts_with("//"));
    let mut lines: Vec<&str> = above.map(|l| l.trim_start_matches('/').trim()).collect();
    lines.retain(|l| l.is_empty() || !l.chars().all(|c| "=-*#".contains(c)));
    lines.reverse();
    lines.iter().any(|l| !l.is_empty()).then(|| lines.join("\n").trim().to_owned())
}

fn comment(source: &Source, tree: &Tree, d: tautic_syntax::tree::DeclId) -> Option<String> {
    comment_above(&source.text, source.place(d.span(tree).start).0 as usize - 1)
}

/// The words for one property of a file.
pub enum Words<'a> {
    English(Reading<'a>),
    Japanese(Japanese<'a>),
}

impl<'a> Words<'a> {
    pub fn new(tree: &'a Tree, names: &'a Names, source: &'a Source, p: &Def) -> Words<'a> {
        let reading = Reading::new(tree, names, &source.text);
        if !is_japanese(&source.text) {
            return Words::English(reading);
        }
        let mut questions = std::collections::HashMap::new();
        for (d, def) in definitions(tree, tree.top) {
            let is_bool = |e| matches!(tree[e], Expr::Var { name } if names.get(name) == "Bool");
            if !def.property
                && def.result.is_some_and(is_bool)
                && let Some(q) = comment(source, tree, d).and_then(|c| question(&c))
            {
                questions.insert(reading.name(def.name), q);
            }
        }
        let variables = tree.get(p.value_params).iter().map(|b| reading.name(b.name)).collect();
        Words::Japanese(Japanese { reading, questions, variables })
    }

    fn reading(&self) -> &Reading<'a> {
        match self {
            Words::English(r) => r,
            Words::Japanese(j) => &j.reading,
        }
    }

    pub fn say(&self, ja: &'static str, en: &'static str) -> &'static str {
        if matches!(self, Words::Japanese(_)) { ja } else { en }
    }

    pub fn statement(&self, p: &Def) -> String {
        match self {
            Words::English(r) => r.statement(p),
            Words::Japanese(j) => j.statement(p),
        }
    }

    fn failure(mut self, p: &Def, values: Values) -> String {
        match &mut self {
            Words::English(r) => {
                r.values = values.into_iter().collect();
                format!("→ {}", r.failure(p))
            }
            Words::Japanese(j) => j.failure(p, &values),
        }
    }
}

/// `5z` as `5`.
fn plain(value: &str) -> String {
    let mut out = String::new();
    let mut rest = value.chars().peekable();
    while let Some(c) = rest.next() {
        let ends = !rest.peek().is_some_and(|n| n.is_ascii_alphanumeric() || *n == '_');
        if !(c == 'z' && ends && out.ends_with(|c: char| c.is_ascii_digit())) {
            out.push(c);
        }
    }
    out
}

fn plain_values(values: Values) -> Values {
    values.into_iter().map(|(name, value)| (name, plain(&value))).collect()
}

/// The property that failed in words, at the values of its counterexample.
pub fn refuted(d: &Diagnostic, text: &str, paths: &[PathBuf]) -> Option<String> {
    let bindings = d.ai.as_ref().filter(|_| d.code == "E090")?.get("bindings").and_then(Json::arr)?;
    let one = |b: &Json| Some((b.get("name")?.str()?.to_owned(), b.get("value")?.str()?.to_owned()));
    let values = plain_values(bindings.iter().filter_map(one).collect());
    let file = Path::new(&d.at.file);
    let mut session = Session::default();
    let options = Options { paths: paths.to_vec(), packages: Store::default().of(file), ..Default::default() };
    let module = Loader::default().resolve(&mut session, file, Some(text), &options).ok()?;
    let (tree, problems) = module.parse(&mut session);
    let source = &session.sources[module.file as usize];
    let holds_it = |def: &Def| {
        let span = def.span;
        source.offset(span.start) <= d.at.start.offset && d.at.start.offset <= source.offset(span.end)
    };
    let def = definitions(&tree, tree.top).into_iter().map(|d| d.1).find(|d| d.property && holds_it(d))?;
    if problems.iter().any(|p| !p.warning) {
        return None;
    }
    Some(Words::new(&tree, &session.names, source, &def).failure(&def, values))
}

/// A change that no property notices. `now` and `then` are the results at `example`.
struct Gap {
    change: String,
    example: Values,
    now: String,
    then: String,
}

/// `tried` counts the changes that make a difference. `unknown` of them were neither refuted nor proved.
struct Function {
    name: String,
    comment: Option<String>,
    tried: usize,
    unknown: usize,
    gaps: Vec<Gap>,
}

pub struct Report {
    japanese: bool,
    /// The properties with an input that meets their conditions.
    properties: Vec<(String, Option<Values>)>,
    functions: Vec<Function>,
}

impl Report {
    /// The report after a check of `e`'s main file without errors, or nothing if it has no property. The declarations of the
    /// file are gone afterwards. The search ends early with what it has once `stopped` is true.
    pub fn of(e: &mut Elab, stopped: &dyn Fn() -> bool) -> Option<Report> {
        let start = Instant::now();
        let all = definitions(&e.tree, e.tree.top);
        if !all.iter().any(|(_, d)| d.property) {
            return None;
        }
        let mut properties = vec![];
        for (_, d) in all.iter().filter(|(_, d)| d.property && !d.anonymous) {
            let example = e.example_for(d.name).map(plain_values);
            properties.push((tautic_syntax::names::readable(e.text(d.name)).into_owned(), example));
        }
        let tried = e.mistakes(&|| stopped() || start.elapsed() > BUDGET);
        let source = &e.sources[e.file as usize];
        let reading = Reading::new(&e.tree, &e.k.names, &source.text);
        let change = |c: Change| match c {
            Change::Always(value) => format!("always returns {value}"),
            Change::Replaced { old, new } => format!("has `{}` in place of `{}`", reading.code(new), reading.code(old)),
        };
        let functions = tried.into_iter().map(|t| Function {
            name: reading.name(t.function.name),
            comment: all.iter().find(|(_, d)| d.name == t.function.name).and_then(|(at, _)| comment(source, &e.tree, *at)),
            tried: t.count,
            unknown: t.unknown,
            gaps: t
                .gaps
                .into_iter()
                .map(|g| Gap { change: change(g.change), example: plain_values(g.example), now: plain(&g.now), then: plain(&g.then) })
                .collect(),
        });
        Some(Report { japanese: is_japanese(&source.text), properties, functions: functions.collect() })
    }

    fn at(values: &Values) -> String {
        values.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ")
    }

    /// The few lines that `check` adds. Empty if there is nothing to act on.
    pub fn short(&self) -> String {
        let one = |f: &Function| {
            let g = f.gaps.first()?;
            let more = f.gaps.len() - 1;
            let said = |value: &str| {
                let q = f.comment.as_deref().and_then(question);
                q.zip(value.parse().ok()).map_or(value.to_owned(), |(q, value)| answer(&q, value))
            };
            let mut out = if self.japanese {
                format!(
                    "⚠ {} を間違えても、今の property では気づけないことがあります\n  {}\n  今の答え: {}\n  これが「{}」に変わっても、証明は通ってしまいます",
                    f.name,
                    listing(&g.example),
                    said(&g.now),
                    said(&g.then)
                )
            } else {
                format!(
                    "Note: every property still holds if {} {}.\n  Example: at {} the answer is {}. The mistake gives {}, and nothing notices.",
                    f.name,
                    g.change,
                    Self::at(&g.example),
                    g.now,
                    g.then
                )
            };
            if more > 0 {
                out += &if self.japanese { format!("\n  （ほかにも {more} つあります）") } else { format!("\n  {more} more mistake(s) would go unnoticed.") };
            }
            Some(out)
        };
        self.functions.iter().filter_map(one).take(3).collect::<Vec<_>>().join("\n")
    }

    /// What the search found out about a property.
    pub fn property(&self, name: &str) -> Option<String> {
        let ja = self.japanese;
        let (_, example) = self.properties.iter().find(|p| p.0 == name)?;
        let mut out = match example {
            Some(e) if e.is_empty() => String::new(),
            Some(e) if ja => format!("\n\n例）{}", listing(e)),
            Some(e) => format!("\n\nApplies to, for example: {}", Self::at(e)),
            None if ja => "\n\n⚠ この条件に当てはまる例が見つかりませんでした。何も確かめていない主張かもしれません。".into(),
            None => "\n\n⚠ Found no input that meets the conditions".into(),
        };
        let gaps = self.short();
        if !gaps.is_empty() {
            out += &format!("\n\n{}{}", if ja { "" } else { "⚠ " }, gaps.replace('\n', "\n\n"));
        }
        let checked: Vec<String> = self
            .functions
            .iter()
            .filter(|f| f.tried > 0)
            .map(|f| {
                let (name, tried, missed, unknown) = (&f.name, f.tried, f.gaps.len(), f.unknown);
                let caught = tried - unknown - missed;
                if ja {
                    format!("{name} をわざと {tried} 通りに間違えた結果: 気づける {caught}、気づけない {missed}、不明 {unknown}")
                } else {
                    format!("{name} broken on purpose in {tried} ways: {caught} noticed, {missed} not noticed, {unknown} undecided")
                }
            })
            .collect();
        if !checked.is_empty() {
            out += &format!("\n\n*{}*", checked.join("\n\n"));
        }
        Some(out)
    }
}
