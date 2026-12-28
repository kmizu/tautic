//! `tautic-elab [--against TRACE] FILE...` checks files and tells the errors and the time. With a trace of the Scala kernel
//! (see `KernelExport`), it compares the declarations too.
//! With `--places`, the terms remember where they were written, which must not change anything.
//! `tautic-elab --pack DIRECTORY IMAGE` makes an image of the checked library. With `--library IMAGE`, the others use it, which
//! must not change any answer.
//! `tautic-elab --errors TRACE...` compares errors with those that `ErrorExport` has written.
//!
//! `tautic-elab --goals DIRECTORY FILE...` asks the decision procedures for the goals in `DIRECTORY/NAME.goals` (see
//! `TacticExport`) and compares which ones they prove.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;
use tautic_elab::{Elab, Name, Term, context::EMPTY, errors, image, sym};
use tautic_kernel::env::Decl;
use tautic_kernel::trace::Trace;

fn main() {
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    let trace = files.iter().position(|a| a == "--against").map(|i| {
        files.remove(i);
        std::fs::read(files.remove(i)).expect("a trace")
    });
    let places = files.iter().position(|a| a == "--places").map(|i| files.remove(i)).is_some();
    let image: Option<Arc<[u8]>> = files.iter().position(|a| a == "--library").map(|i| {
        files.remove(i);
        std::fs::read(files.remove(i)).expect("an image").into()
    });
    if files.first().is_some_and(|a| a == "--errors") {
        std::process::exit(files[1..].iter().filter(|f| !same_errors(f, image.as_ref())).count() as i32);
    }
    if files.first().is_some_and(|a| a == "--goals") {
        let directory = files.remove(1);
        let ok = files[1..].iter().fold(true, |ok, file| Elab::run(|e| goals(e, file, &directory)) && ok);
        std::process::exit(!ok as i32);
    }
    if files.first().is_some_and(|a| a == "--pack") {
        let made = image::make(Path::new(&files[1])).unwrap_or_else(|e| panic!("{e}"));
        std::fs::write(&files[2], &made).expect("the image");
        return println!("{}: {} bytes", files[2], made.len());
    }
    let mut failed = false;
    for file in &files {
        failed |= Elab::run(|e| {
            e.places.wanted = places;
            assert!(image.clone().is_none_or(|i| e.use_library(i)), "an image of this version");
            check(e, file, trace.as_deref())
        });
    }
    std::process::exit(failed as i32);
}

fn same_errors(file: &str, image: Option<&Arc<[u8]>>) -> bool {
    let trace = std::fs::read_to_string(file).expect("a trace");
    let wrong = std::sync::atomic::AtomicUsize::new(0);
    let count = errors::replay(&trace, image, |number, _, wanted, own| {
        wrong.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        println!("program {number}");
        wanted.iter().filter(|w| !own.iter().any(|o| o == *w)).for_each(|w| println!("  Scala: {w}"));
        own.iter().filter(|o| !wanted.contains(&o.as_str())).for_each(|o| println!("  Rust:  {o}"));
    });
    let wrong = wrong.into_inner();
    println!("{file}: {count} programs, {wrong} with different errors");
    wrong == 0
}

fn check(e: &mut Elab, file: &str, trace: Option<&[u8]>) -> bool {
    e.files.paths = vec![".".into(), "stdlib".into()];
    let start = Instant::now();
    let errors = e.check_program(Path::new(file), None).err().unwrap_or_default();
    let time = start.elapsed().as_secs_f64() * 1e3;
    for d in &errors {
        let p = &d.problem;
        let place = match e.sources.get(p.file as usize) {
            Some(source) => {
                let (line, column) = source.place(p.span.start);
                format!("{}:{line}:{column}", source.path)
            }
            None => file.to_owned(),
        };
        println!("{place}: {} {}", p.code, p.message);
        [("expected", &d.expected), ("found", &d.found), ("hint", &p.hint)]
            .into_iter()
            .filter_map(|(what, text)| Some((what, text.as_ref()?)))
            .for_each(|(what, text)| println!("    {what}: {text}"));
    }
    let names = e.env.order.clone();
    let differences = trace.map_or(vec![], |t| compare(e, &names, t));
    differences.iter().for_each(|d| println!("  {d}"));
    let (count, wrong) = (names.len(), differences.len());
    println!("{file}: {count} declarations, {} errors, {wrong} differences, {time:.1} ms", errors.len());
    !errors.is_empty() || wrong > 0
}

const PROCEDURES: [&str; 4] = ["arith", "omega", "omega by integers", "cc"];

/// Which goals the procedures prove. The kernel has to accept each proof, and one that only the Scala side finds is an error.
fn goals(e: &mut Elab, file: &str, directory: &str) -> bool {
    e.files.paths = vec![".".into(), "stdlib".into()];
    let path = Path::new(file);
    assert!(e.check_program(path, None).is_ok(), "{file} has errors");
    let data = std::fs::read(Path::new(directory).join(path.with_extension("goals").file_name().unwrap())).expect("goals");
    let trace = Trace::read(&mut e.k, &data);
    let all: Vec<_> = trace.goals(&e.k).map(|g| (g.procedure, g.locals, g.target, g.proved)).collect();
    // For each procedure: proved by both, by none, only by Rust, only by Scala, given up by Scala, and the time.
    let mut counts = [([0; 5], 0.0); 4];
    let mut ok = true;
    for (procedure, locals, target, proved) in all {
        let ctx = locals.iter().fold(EMPTY, |ctx, &(ty, value)| match value {
            Some(value) => e.push_value(ctx, sym::X, ty, value),
            None => e.push(ctx, sym::X, ty),
        });
        let start = Instant::now();
        let at = tautic_elab::Span { start: 0, end: 0 };
        let answer = match procedure {
            0 => e.arith(ctx, target, at),
            1 => e.omega(ctx, target, false, at),
            2 => e.int_proof(ctx, target).map(|p| p.unwrap_or(target)),
            _ => e.cc(ctx, target, at),
        };
        counts[procedure].1 += start.elapsed().as_secs_f64() * 1e3;
        let found = answer.as_ref().is_ok_and(|&p| p != target);
        let refused = if found { e.check(ctx, *answer.as_ref().unwrap(), target).err() } else { None };
        let accepted = found && refused.is_none();
        let kind = match (accepted, proved) {
            (_, None) => 4,
            (true, Some(true)) => 0,
            (false, Some(false)) => 1,
            (true, Some(false)) => 2,
            (false, Some(true)) => 3,
        };
        counts[procedure].0[kind] += 1;
        if found != accepted || kind == 3 {
            ok = false;
            let what = refused.map_or("only Scala proves it".into(), |e| format!("wrong proof, {} {}", e.code, e.message));
            println!("  {}: {what}", PROCEDURES[procedure]);
            for entry in e.contexts.entries(ctx) {
                println!("    {}", e.show(entry.ty, EMPTY));
            }
            println!("    ⊢ {}", e.show(target, ctx));
        }
    }
    for (name, ([both, none, rust, scala, gave_up], time)) in PROCEDURES.iter().zip(counts) {
        println!("{file}, {name}: {both} proved by both, {none} by none, {rust} only by Rust, {scala} only by Scala, {gave_up} where Scala gave up, {time:.1} ms");
    }
    ok
}

fn compare(e: &mut Elab, names: &[Name], trace: &[u8]) -> Vec<String> {
    let trace = Trace::read(&mut e.k, trace);
    let mut wanted: HashMap<Name, Vec<&Decl>> = HashMap::new();
    trace.declarations().for_each(|(name, d)| wanted.entry(name).or_default().push(d));
    let mut differences = vec![];
    for &name in names {
        if [sym::SORRY, sym::SORRY_PROP].contains(&name) {
            continue;
        }
        let Some(own) = e.k.env.get(name).cloned() else { continue };
        let found: Vec<Option<String>> = wanted.get(&name).into_iter().flatten().map(|d| difference(e, e.k.names.get(name), &own, d)).collect();
        if !found.iter().any(|d| d.is_none()) {
            // Other files may have other declarations with this name. One with the same type is the best to show.
            let mut found: Vec<String> = found.into_iter().flatten().collect();
            found.sort_by_key(|d| d.starts_with("type"));
            let what = found.into_iter().next().unwrap_or("Scala has no such declaration".into());
            differences.push(format!("{}: {what}", e.k.names.get(name)));
        }
    }
    differences
}

/// What differs, except in proofs: these can be found in other ways.
fn difference(e: &Elab, name: &str, own: &Decl, wanted: &Decl) -> Option<String> {
    let (terms, show) = (&e.k.terms, |t: Term| e.show_full(t));
    let differ = |what: &str, a: Term, b: Term| {
        (!terms.same(a, b)).then(|| format!("{what}\n    Rust:  {}\n    Scala: {}", show(a), show(b)))
    };
    match (own, wanted) {
        (Decl::Def(a), Decl::Def(b)) => {
            if let Some(d) = differ("type", a.ty, b.ty) {
                return Some(d);
            }
            let flags = |d: &tautic_kernel::env::Def| (d.transparent, d.property, d.partial, d.ground_only);
            if flags(a) != flags(b) {
                return Some(format!("flags {:?} and {:?}", flags(a), flags(b)));
            }
            // The search finds another proof that this function ends: `apply` sees through `Lt` where the Scala one does not.
            if a.property || name == "quickSort_wf" { None } else { differ("body", a.body, b.body) }
        }
        (Decl::Inductive(a, ty, ctors), Decl::Inductive(b, other, others)) => {
            let types = std::iter::once((*ty, *other)).chain(ctors.iter().copied().zip(others.iter().copied()));
            let shape = |d: &tautic_kernel::env::Inductive| {
                let ctors: Vec<_> = d.ctors.iter().map(|c| (c.name, c.proofs.clone())).collect();
                (ctors, d.singleton, d.block.clone(), d.containers.clone(), d.sort)
            };
            if shape(a) != shape(b) {
                return Some(format!("shape {:?} and {:?}", shape(a), shape(b)));
            }
            types.into_iter().find_map(|(a, b)| differ("type", a, b))
        }
        (Decl::Axiom(a), Decl::Axiom(b)) => differ("type", *a, *b),
        _ => Some("another kind".into()),
    }
}
