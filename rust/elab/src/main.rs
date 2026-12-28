//! `tautic-elab [--against TRACE] FILE...` checks files and tells the errors and the time. With a trace of the Scala kernel
//! (see `KernelExport`), it compares the declarations too.

use std::collections::HashMap;
use std::path::Path;
use std::time::Instant;
use tautic_elab::{Elab, Name, Term, sym};
use tautic_kernel::env::Decl;
use tautic_kernel::trace::Trace;

fn main() {
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    let trace = files.iter().position(|a| a == "--against").map(|i| {
        files.remove(i);
        std::fs::read(files.remove(i)).expect("a trace")
    });
    let mut failed = false;
    for file in &files {
        failed |= Elab::run(|e| check(e, file, trace.as_deref()));
    }
    std::process::exit(failed as i32);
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
        let found: Vec<Option<String>> = wanted.get(&name).into_iter().flatten().map(|d| difference(e, &own, d)).collect();
        if !found.iter().any(|d| d.is_none()) {
            let what = found.into_iter().flatten().next().unwrap_or("Scala has no such declaration".into());
            differences.push(format!("{}: {what}", e.k.names.get(name)));
        }
    }
    differences
}

/// What differs, except in proofs: these can be found in other ways. Terms with proofs that are not ported yet are left out.
fn difference(e: &Elab, own: &Decl, wanted: &Decl) -> Option<String> {
    let (terms, show) = (&e.k.terms, |t: Term| e.show_full(t));
    let differ = |what: &str, a: Term, b: Term| {
        (!terms.same(a, b) && !show(a).contains("$sorry")).then(|| format!("{what}\n    Rust:  {}\n    Scala: {}", show(a), show(b)))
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
            if a.property { None } else { differ("body", a.body, b.body) }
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
