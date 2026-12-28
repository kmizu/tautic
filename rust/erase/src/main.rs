//! `tautic-erase TRACE...` checks and erases the programs of a trace of `BackendExport`, and compares the results with
//! those of the Scala compiler.
//!
//! With `--library IMAGE` before the traces, the checked standard library comes from an image of `tautic-elab --pack`.
//! Its bodies have no places, so those are not compared.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tautic_backend::trace;
use tautic_elab::Elab;
use tautic_extracted::*;
use tautic_kernel::term::Names;
use tautic_syntax::Session;
use tautic_syntax::source::Source;

/// A program as texts, by the kind and name of each part.
type Parts = BTreeMap<String, String>;

fn main() {
    let mut failed = false;
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut image = None;
    if args.first().is_some_and(|a| a == "--library") {
        image = Some(Arc::<[u8]>::from(std::fs::read(&args[1]).expect("an image")));
        args.drain(..2);
    }
    for path in args {
        let trace = std::fs::read_to_string(&path).expect("a trace");
        let mut wanted: Vec<(String, Parts)> = vec![];
        tautic_kernel::on_stack(|| {
            trace::programs(&trace, |session: &Session, main, m, facts| {
                wanted.push((session.sources[main as usize].path.clone(), parts(&session.names, &session.sources, m, facts)));
            });
        });
        let (mut differences, mut time) = (vec![], Duration::ZERO);
        for (file, wanted) in &wanted {
            match Elab::run(|e| erased(e, file, image.clone(), &mut time)) {
                Ok(mut found) => {
                    // A library gets a `main` for the backend.
                    if !found.contains_key("def main") {
                        for key in ["def main", "places main"] {
                            found.insert(key.into(), wanted[key].clone());
                        }
                    }
                    let keys: BTreeSet<&String> = wanted.keys().chain(found.keys()).collect();
                    for key in keys {
                        let (a, b) = (wanted.get(key), found.get(key));
                        let equal = match (a, b) {
                            (Some(a), Some(_)) if key.starts_with("places ") && image.is_some() && in_library(a) => true,
                            (Some(a), Some(b)) if key.starts_with("places ") => same_places(key, a, b),
                            _ => a == b,
                        };
                        if !equal {
                            differences.push(format!("{file}: {key}\n  Scala: {}\n  Rust:  {}", shown(a), shown(b)));
                        }
                    }
                }
                Err(error) => differences.push(format!("{file}: {error}")),
            }
        }
        println!("{path}: {} programs, {} differences, {time:.1?}", wanted.len(), differences.len());
        differences.iter().take(20).for_each(|d| println!("{d}"));
        failed |= !differences.is_empty();
    }
    std::process::exit(failed as i32);
}

/// Whether a definition with these places is in the standard library.
fn in_library(places: &str) -> bool {
    places.lines().any(|at| Path::new(at).parent().is_some_and(|d| d.ends_with("stdlib")))
}

/// Whether the places of the expressions of a definition are the same, one in each line. Scala forgets the place of a term
/// that it uses at two places. Only there, terms that a proof builds have places.
fn same_places(key: &str, scala: &str, rust: &str) -> bool {
    let by_proof = key.starts_with("places whenTrue");
    scala.lines().count() == rust.lines().count()
        && scala.lines().zip(rust.lines()).all(|(a, b)| a == b || a == NOWHERE || b == NOWHERE && by_proof)
}

const NOWHERE: &str = "-";

fn shown(part: Option<&String>) -> String {
    part.map_or("nothing".into(), |p| p.chars().take(1500).collect())
}

fn erased(e: &mut Elab, file: &str, image: Option<Arc<[u8]>>, time: &mut Duration) -> Result<Parts, String> {
    assert!(image.is_none_or(|i| e.use_library(i)), "an image of this version");
    e.files.paths = vec![std::env::current_dir().expect("a directory").join("stdlib")];
    e.places.wanted = true;
    if let Err(errors) = e.check_program(Path::new(file), None) {
        return Err(errors.first().map_or("failed".into(), |d| format!("{} {}", d.problem.code, d.problem.message)));
    }
    let start = Instant::now();
    let (module, _) = tautic_erase::extract(e, &Default::default())?;
    let facts = tautic_erase::facts::facts(e, &module);
    *time += start.elapsed();
    Ok(parts(&e.k.names, &e.sources, &module, &facts))
}

fn written(sources: &[Source], a: At) -> String {
    format!("{}:{}-{}", sources[a.file as usize].path, a.span.start, a.span.end)
}

fn parts(names: &Names, sources: &[Source], m: &Module, facts: &Facts) -> Parts {
    let mut out = Parts::new();
    let mut w = Writer { names, m, sources, places: String::new(), out: String::new() };
    let at = |a: At| written(sources, a);
    for (i, d) in m.data.iter().enumerate() {
        w.word(&format!("{i} {}", d.is_record));
        d.params.iter().for_each(|p| w.name(*p));
        for c in &d.constructors {
            w.word("|");
            w.name(c.name);
            c.fields.iter().for_each(|f| w.param(f));
        }
        out.insert(format!("data {}", names.get(d.name)), w.take());
    }
    for (i, d) in m.defs.iter().enumerate() {
        // The one that the exporter adds is at another place.
        w.word(&if names.get(d.name) == "main" { "-".into() } else { i.to_string() });
        d.type_params.iter().for_each(|p| w.name(*p));
        w.word("|");
        d.params.iter().for_each(|p| w.param(p));
        w.ty(d.result);
        w.word("=");
        w.expr(d.body);
        out.insert(format!("def {}", names.get(d.name)), w.take());
        out.insert(format!("places {}", names.get(d.name)), std::mem::take(&mut w.places));
    }
    for (kind, set) in [("trait", &facts.traits), ("unexported", &facts.unexported), ("fast", &facts.fast)] {
        set.keys().for_each(|n| drop(out.insert(format!("{kind} {}", names.get(*n)), "yes".into())));
    }
    for (n, a) in &facts.sites {
        out.insert(format!("site {}", names.get(*n)), at(*a));
    }
    for (i, p) in facts.params.iter().enumerate() {
        let text = format!("{} {} {:?} {}", names.get(p.def), names.get(p.name), p.passing, at(p.at));
        out.insert(format!("param {i}"), text);
    }
    out.insert("library".into(), format!("{} {}", facts.numbers, facts.divisions));
    out
}

struct Writer<'a> {
    names: &'a Names,
    m: &'a Module,
    sources: &'a [Source],
    places: String,
    out: String,
}

impl Writer<'_> {
    fn take(&mut self) -> String {
        std::mem::take(&mut self.out)
    }
    fn word(&mut self, s: &str) {
        self.out.push_str(s);
        self.out.push(' ');
    }
    fn name(&mut self, n: u32) {
        let text = format!("{:?}", self.names.get(n));
        self.word(&text);
    }
    fn param(&mut self, (name, ty): &(u32, Ty)) {
        self.name(*name);
        self.ty(*ty);
    }
    fn ty(&mut self, t: Ty) {
        match self.m.types.get(t) {
            Type::Var(n) => self.name(n),
            Type::Data(n, args) => {
                self.name(n);
                self.word("[");
                self.m.types.args(args).iter().for_each(|a| self.ty(*a));
                self.word("]");
            }
            Type::Fun(a, b) => {
                self.word("(");
                self.ty(a);
                self.word("=>");
                self.ty(b);
                self.word(")");
            }
            simple => self.word(&format!("{simple:?}")),
        }
    }
    fn exprs(&mut self, args: Seq<Expr>) {
        self.word("(");
        self.m.exprs.get(args).iter().for_each(|a| self.expr(*a));
        self.word(")");
    }
    fn types(&mut self, args: Seq<Ty>) {
        self.word("[");
        self.m.type_args.get(args).iter().for_each(|a| self.ty(*a));
        self.word("]");
    }
    fn expr(&mut self, e: Expr) {
        let at = self.m.at(e);
        self.places.push_str(&if at.is_some() { written(self.sources, at) } else { NOWHERE.into() });
        self.places.push('\n');
        match self.m.get(e) {
            Node::Unit => self.word("()"),
            n @ (Node::Int(_) | Node::BigInt(_)) => self.word(&self.m.number(n).expect("a number").to_string()),
            Node::IntOp(op, args) => {
                self.word(&format!("{op:?}"));
                self.exprs(args);
            }
            Node::TextOp(op, args) => {
                self.word(&format!("text{op:?}"));
                self.exprs(args);
            }
            Node::Text(s) => {
                self.word("text");
                self.name(s);
            }
            Node::Unreachable(s) => {
                self.word("unreachable");
                self.name(s);
            }
            Node::Var(n) => self.name(n),
            Node::Const(n, types) => {
                self.word("const");
                self.name(n);
                self.types(types);
            }
            Node::Ctor { ind, ctor, types, args } => {
                self.word("new");
                self.name(ind);
                self.name(ctor);
                self.types(types);
                self.exprs(args);
            }
            Node::Lam(n, t, body) => {
                self.word("fun");
                self.param(&(n, t));
                self.expr(body);
            }
            Node::App(f, a) => {
                self.word("app");
                self.expr(f);
                self.expr(a);
            }
            Node::Let(n, value, body) => {
                self.word("let");
                self.name(n);
                self.expr(value);
                self.expr(body);
            }
            Node::Match(ind, value, branches) => {
                self.word("match");
                self.name(ind);
                self.expr(value);
                for b in self.m.branches.get(branches) {
                    self.word("{");
                    self.name(b.ctor);
                    self.m.names.get(b.fields).iter().for_each(|n| self.name(*n));
                    self.word("->");
                    self.expr(b.body);
                    self.word("}");
                }
            }
        }
    }
}
