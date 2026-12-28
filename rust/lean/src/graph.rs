//! Writes which declarations each program of this repository has, on what they depend, and how their types and terms are
//! built. `Audit.lean` checks these graphs with the rules that are proved to be sound.
//!
//! This finds the dependencies on its own, and does not ask the kernel for them.

use crate::terms::{T, constant, let_};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use tautic_elab::Elab;
use tautic_kernel::Kernel;
use tautic_kernel::check::{Flags, Local};
use tautic_kernel::env::{Decl, Inductive};
use tautic_kernel::term::{Level, Name, PROP, Tag, Term};

type Res<A> = Result<A, String>;

/// The parts of a term, each with the number of variables bound around it, and the name that it mentions.
fn parts(k: &Kernel, t: Term) -> (Vec<(Term, u32)>, Option<Name>) {
    let n = k.terms.node(t);
    let word = |i: u32| k.terms.word((n.a + i) as usize);
    let part = |i: u32| Term(word(i));
    let of = match n.tag {
        Tag::Sort | Tag::Var | Tag::IntType | Tag::Int | Tag::BigInt | Tag::StrType | Tag::Str => {
            vec![]
        }
        Tag::Const | Tag::Ind | Tag::Ctor => return (vec![], Some(n.a)),
        Tag::Pi | Tag::Lam => vec![(Term(n.a), 0), (Term(n.b), 1)],
        Tag::App => vec![(Term(n.a), 0), (Term(n.b), 0)],
        Tag::Let => vec![(Term(n.a), 0), (Term(n.b), 0), (Term(n.c), 1)],
        Tag::Fix => vec![(Term(n.b), 0), (Term(n.c), 1)],
        Tag::Op => (0..n.c).map(|i| (part(i), 0)).collect(),
        // The type, the number of parameters, these, the motive, the scrutinee, the number of branches, and these.
        Tag::Match => {
            let count = word(1);
            let mut all: Vec<_> = (0..count + 2).map(|i| (part(2 + i), 0)).collect();
            let branches = count + 5;
            all.extend(
                (0..word(count + 4))
                    .map(|i| (part(branches + 3 * i + 2), word(branches + 3 * i + 1))),
            );
            return (all, Some(word(0)));
        }
        Tag::Mutual => (0..n.c / 3)
            .flat_map(|i| [(part(3 * i + 1), 0), (part(3 * i + 2), n.c / 3)])
            .collect(),
        Tag::Farkas => std::iter::once((part(0), 0))
            .chain((2..n.c).step_by(2).map(|i| (part(i), 0)))
            .collect(),
    };
    (of, None)
}

/// Adds the names in `t` to `names`, and gives each match to `visit`, once however often it occurs.
fn globals(
    k: &Kernel,
    t: Term,
    seen: &mut BTreeSet<u32>,
    names: &mut BTreeSet<Name>,
    visit: &mut dyn FnMut(Term),
) {
    if !seen.insert(t.0) {
        return;
    }
    if k.terms.node(t).tag == Tag::Match {
        visit(t);
    }
    let (of, name) = parts(k, t);
    names.extend(name);
    of.into_iter()
        .for_each(|(t, _)| globals(k, t, seen, names, visit));
}

fn names_in(k: &Kernel, terms: impl IntoIterator<Item = Term>) -> BTreeSet<Name> {
    let (mut seen, mut names) = Default::default();
    terms
        .into_iter()
        .for_each(|t| globals(k, t, &mut seen, &mut names, &mut |_| ()));
    names
}

/// How often a variable with some index is under some number of others. A term at two places under equally many variables
/// counts once.
#[derive(Default)]
struct Scopes {
    seen: BTreeSet<(u32, u32)>,
    counts: BTreeMap<(u32, u32), u64>,
}

impl Scopes {
    fn visit(&mut self, k: &Kernel, t: Term, depth: u32) {
        if !self.seen.insert((t.0, depth)) {
            return;
        }
        let n = k.terms.node(t);
        if n.tag == Tag::Var {
            *self.counts.entry((depth, n.a)).or_default() += 1;
        }
        parts(k, t)
            .0
            .into_iter()
            .for_each(|(t, bound)| self.visit(k, t, depth + bound));
    }
}

fn sort(l: Level) -> String {
    if l == PROP {
        "P".into()
    } else {
        (l - PROP - 1).to_string()
    }
}
fn list<A: ToString>(all: impl IntoIterator<Item = A>, between: &str) -> String {
    all.into_iter()
        .map(|a| a.to_string())
        .collect::<Vec<_>>()
        .join(between)
}

/// More variables than any type here has around it.
const FAR: i32 = 1 << 20;

fn normal(k: &mut Kernel, locals: &[Local], t: Term) -> Res<Term> {
    k.normalize(locals, t).map_err(|e| e.message)
}

/// How the types `names` occur in the normal type `t`. All domains of a function and the head of the result are kept
/// apart. An instance of a container lists the fields of its constructors, and `seen` has the instances around it.
fn shape(
    k: &mut Kernel,
    names: &[Name],
    locals: &mut Vec<Local>,
    t: Term,
    seen: &mut Vec<(Name, Vec<Term>)>,
) -> Res<String> {
    let has = |k: &Kernel, ts: &[Term]| {
        names_in(k, ts.iter().copied())
            .iter()
            .any(|n| names.contains(n))
    };
    let n = k.terms.node(t);
    if n.tag == Tag::Pi {
        let first = if has(k, &[Term(n.a)]) { "N" } else { "P" };
        locals.push((Term(n.a), None));
        let rest = shape(k, names, locals, Term(n.b), seen);
        locals.pop();
        return Ok(first.to_owned() + &rest?);
    }
    let (head, args) = k.terms.split_apps(t);
    let head = k.terms.node(head);
    if head.tag == Tag::Ind && names.contains(&head.a) {
        return Ok(if has(k, &args) { "A" } else { "R" }.into());
    }
    if !has(k, &[t]) {
        return Ok("F".into());
    }
    if head.tag != Tag::Ind {
        return Ok("X".into());
    }
    let decl = k.inductive(head.a).ok_or("A type without a declaration")?;
    let Decl::Inductive(d, ..) = &*decl else {
        unreachable!()
    };
    let (params, indices) = args.split_at(d.params.len());
    let mut key = vec![];
    for &p in params {
        let p = normal(k, locals, p)?;
        key.push(k.terms.shift(p, FAR - locals.len() as i32));
    }
    let key = (head.a, key);
    if seen.contains(&key) {
        return Ok("R".into());
    }
    let instance =
        |k: &mut Kernel, t: Term, inner: usize| k.terms.instantiate(t, params, inner as u32);
    let mut bad = has(k, indices);
    for (i, &index) in d.indices.iter().enumerate() {
        let index = instance(k, index, i);
        bad |= has(k, &[index]);
    }
    seen.push(key);
    let mut fields = vec![];
    let depth = locals.len();
    for c in &d.ctors {
        for (i, &field) in c.fields.iter().enumerate() {
            let field = instance(k, field, i);
            let view = normal(k, locals, field)?;
            fields.push(shape(k, names, locals, view, seen)?);
            locals.push((field, None));
        }
        locals.truncate(depth);
        for &index in &c.indices {
            let index = instance(k, index, c.fields.len());
            bad |= has(k, &[index]);
        }
    }
    seen.pop();
    let fields = fields
        .into_iter()
        .rfold("F".to_owned(), |rest, f| format!("B{f}{rest}"));
    Ok(if bad { "J" } else { "I" }.to_owned() + &fields)
}

fn inductive(k: &mut Kernel, d: &Inductive) -> Res<String> {
    let family = d.family();
    let mut ctors = vec![];
    for c in &d.ctors {
        if c.proofs.len() != c.fields.len() {
            return Err("A constructor without a flag for each field".into());
        }
        let mut locals: Vec<Local> = d.params.iter().map(|t| (*t, None)).collect();
        let mut fields = vec![];
        for (i, &field) in c.fields.iter().enumerate() {
            let ty = k.infer_term(&locals, field).map_err(|e| e.message)?;
            let ty = k.terms.node(ty);
            if ty.tag != Tag::Sort {
                return Err("A field without a type".into());
            }
            let view = normal(k, &locals, field)?;
            let view = shape(k, &family, &mut locals, view, &mut vec![])?;
            let own = (c.fields.len() - 1 - i) as u32;
            let forced = c.indices.iter().any(|&t| {
                let n = k.terms.node(t);
                n.tag == Tag::Var && n.a == own
            });
            fields.push(format!("{}:{}:{forced}:{view}", sort(ty.a), c.proofs[i]));
            locals.push((field, None));
        }
        let mut indices = vec![];
        for &index in &c.indices {
            let index = normal(k, &locals, index)?;
            indices.push(names_in(k, [index]).iter().any(|n| family.contains(n)));
        }
        ctors.push(format!("{}/{}", fields.join(","), list(indices, ",")));
    }
    let simple = family.len() == 1 && d.containers.is_empty();
    Ok(format!(
        "ind|{}|{}|{}|{simple}|{}",
        k.names.get(d.name),
        sort(d.sort),
        d.singleton,
        ctors.join(";")
    ))
}

fn matched(k: &Kernel, t: Term) -> String {
    let m = k.terms.match_parts(k.terms.node(t));
    let Some(Decl::Inductive(d, ..)) = k.env.get(m.ind).map(|d| &**d) else {
        return "match of no type".into();
    };
    let expected = d
        .ctors
        .iter()
        .enumerate()
        .map(|(i, c)| format!("{i}:{}", c.fields.len()));
    let branches = (0..m.num_branches).map(|i| k.terms.branch(m, i));
    let actual = branches.map(|b| {
        format!(
            "{}:{}",
            d.ctor(b.ctor).map_or("none".into(), |i| i.to_string()),
            b.arity
        )
    });
    format!(
        "match|{}|{}|{}",
        k.names.get(m.ind),
        list(expected, ","),
        list(actual, ",")
    )
}

/// The terms of an inductive type, without those that follow from them.
fn terms_of(d: &Inductive) -> impl Iterator<Item = Term> + '_ {
    let ctors = d
        .ctors
        .iter()
        .flat_map(|c| c.fields.iter().chain(&c.indices));
    d.params.iter().chain(&d.indices).chain(ctors).copied()
}

/// Writes all declarations of `k`. Their order shows that no total definition depends on itself.
fn module(k: &mut Kernel, label: &str, out: &mut String) -> Res<()> {
    let order = k.env.since(0);
    let ids: HashMap<Name, usize> = order.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    let numbers = |names: &mut dyn Iterator<Item = &Name>| -> Res<String> {
        let mut all = vec![];
        for n in names {
            all.push(
                *ids.get(n)
                    .ok_or_else(|| format!("{label}: a name without a declaration"))?,
            );
        }
        all.sort_unstable();
        Ok(list(all, ","))
    };
    writeln!(out, "module {label} {}", order.len()).unwrap();
    let (mut views, mut scopes) = (vec![], Scopes::default());
    for (id, &name) in order.iter().enumerate() {
        let decl = k
            .env
            .get(name)
            .ok_or("A name without a declaration")?
            .clone();
        let (mut seen, mut names) = Default::default();
        let mut matches = vec![];
        let mut flags = [false; 5];
        match &*decl {
            Decl::Def(d) => {
                flags = [d.partial, d.transparent, d.property, false, false];
                for t in [d.ty, d.body] {
                    scopes.visit(k, t, 0);
                    globals(k, t, &mut seen, &mut names, &mut |t| matches.push(t));
                }
            }
            Decl::Axiom(ty) => {
                flags[3] = true;
                scopes.visit(k, *ty, 0);
                globals(k, *ty, &mut seen, &mut names, &mut |t| matches.push(t));
            }
            Decl::Inductive(d, full, ctors) => {
                flags[4] = true;
                [*full]
                    .iter()
                    .chain(ctors)
                    .for_each(|t| scopes.visit(k, *t, 0));
                views.push(inductive(k, d)?);
                terms_of(d)
                    .for_each(|t| globals(k, t, &mut seen, &mut names, &mut |t| matches.push(t)));
                // Types declared together share the dependencies of the block, and depend on it only up to themselves.
                let family = d.family();
                for other in family.iter().filter(|n| **n != name) {
                    let Some(Decl::Inductive(d, ..)) = k.env.get(*other).map(|d| &**d) else {
                        return Err("Not a type".into());
                    };
                    names.extend(names_in(k, terms_of(d)));
                }
                names.retain(|n| !family.contains(n) || ids.get(n).is_some_and(|i| *i <= id));
            }
            Decl::Family(_) => return Err(format!("{label}: a type that is still being checked")),
        }
        views.extend(matches.into_iter().map(|t| matched(k, t)));
        let used = numbers(&mut k.env.axioms(name).iter())?;
        writeln!(
            out,
            "{id}|{}|{}|{used}|{}",
            list(flags, "|"),
            numbers(&mut names.iter())?,
            k.names.get(name)
        )
        .unwrap();
    }
    views.extend(
        scopes
            .counts
            .iter()
            .map(|((d, i), n)| format!("scope|{d}|{i}|{n}")),
    );
    writeln!(out, "views {}", views.len()).unwrap();
    views.iter().for_each(|v| writeln!(out, "{v}").unwrap());
    Ok(())
}

/// The source files below `dir`, without generated directories.
fn sources(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in dir.read_dir()? {
        let path = entry?.path();
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        if path.is_dir() && !path.is_symlink() {
            if !name.starts_with('.') && !["target", "dist", "node_modules"].contains(&&*name) {
                sources(&path, out)?;
            }
        } else if name.ends_with(".taut") {
            out.push(path);
        }
    }
    Ok(())
}

fn program(file: &Path) -> Res<String> {
    let name = file.strip_prefix(".").unwrap_or(file).display().to_string();
    Elab::run(|e| {
        e.files.paths = vec![".".into(), "stdlib".into()];
        let failed = |e: String| format!("{name}: {e}");
        if let Err(errors) = e.check_program(file, None) {
            return Err(failed(errors.first().map_or("no reason".into(), |d| {
                format!("{} {}", d.problem.code, d.problem.message)
            })));
        }
        // It may use only the three classical axioms, with their statements and not only their names.
        let axioms: BTreeSet<Name> =
            e.k.env
                .since(0)
                .into_iter()
                .filter(|n| e.is_axiom(*n))
                .collect();
        let strict = tautic_erase::Options {
            axiom_free: true,
            classical: true,
            ..Default::default()
        };
        let rejected = tautic_erase::policy::rejected(e, &axioms, &strict);
        if !rejected.is_empty() {
            return Err(failed(format!("unexpected axioms {}", rejected.join(", "))));
        }
        let label = if axioms.is_empty() { "" } else { "classical:" };
        let mut out = String::new();
        module(&mut e.k, &format!("{label}{name}"), &mut out).map_err(failed)?;
        Ok(out)
    })
}

/// Axioms and a cycle, which the programs do not have.
fn control(k: &mut Kernel) -> Res<String> {
    let mut term = |t: T| t.build(k);
    let (ty, seed, uses) = (
        term(T::IntType),
        term(constant("seed")),
        term(constant("usesSeed")),
    );
    let (f, g) = (
        term(constant("f")),
        term(let_(T::IntType, constant("usesSeed"), constant("f"))),
    );
    let to_g = term(constant("g"));
    let name = |k: &Kernel, t| k.terms.node(t).a;
    let told = |e: tautic_kernel::Error| e.message;
    k.check_axiom(name(k, seed), ty).map_err(told)?;
    k.check_def(
        name(k, uses),
        ty,
        seed,
        Flags {
            transparent: true,
            ..Flags::default()
        },
    )
    .map_err(told)?;
    k.check_partial_group(&[(name(k, f), ty, to_g), (name(k, to_g), ty, g)])
        .map_err(told)?;
    let mut out = String::new();
    module(k, "audit-control", &mut out)?;
    Ok(out)
}

pub fn write(out: &Path) -> Res<()> {
    let mut files = vec![];
    sources(Path::new("."), &mut files).map_err(|e| e.to_string())?;
    files.sort();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let mut done = vec![];
        while let Some(file) = files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            done.push((file, program(file)?));
        }
        Ok(done)
    };
    let threads = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(4);
    let done: Vec<Res<Vec<(&PathBuf, String)>>> = std::thread::scope(|s| {
        let all: Vec<_> = (0..threads).map(|_| s.spawn(work)).collect();
        all.into_iter()
            .map(|t| t.join().expect("a thread that ends"))
            .collect()
    });
    let mut parts: Vec<_> = done
        .into_iter()
        .collect::<Res<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect();
    parts.sort();
    let mut text: String = parts.into_iter().map(|p| p.1).collect();
    text += &tautic_kernel::with_stack(control)?;
    writeln!(text, "end {}", files.len() + 1).unwrap();
    std::fs::write(out, text).map_err(|e| e.to_string())?;
    println!("Wrote the declarations of {} programs", files.len());
    Ok(())
}
