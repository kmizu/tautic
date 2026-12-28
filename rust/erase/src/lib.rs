//! From checked declarations to a program without proofs and types.
//!
//! - Types, properties, and arguments and fields that are proofs are left out.
//! - Taking a proof apart needs no proof at run time: an impossible case is unreachable, and an equation is its only
//!   branch.
//! - A copy of a declaration for a larger universe, such as `List^1`, becomes the declaration itself.

pub mod facts;
pub mod policy;
mod terms;

use std::collections::{BTreeSet, VecDeque};
use tautic_elab::env::Res;
use tautic_elab::context::EMPTY;
use tautic_elab::{Elab, Fast, Name, sym};
use tautic_extracted::{Constructor, Data, Def, Expr, Module, Node};
use terms::{Eraser, Role};

#[derive(Clone, Debug)]
pub struct Options {
    pub module: String,
    /// Refuse programs that use axioms.
    pub axiom_free: bool,
    /// Accept the axioms of Classical.taut nevertheless.
    pub classical: bool,
    /// Refuse programs with a `partial def`.
    pub total: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options { module: "ExtractedTautic".into(), axiom_free: false, classical: false, total: false }
    }
}

/// What was left out, and on what the program depends.
#[derive(Default, Debug)]
pub struct Manifest {
    pub propositions: Vec<Name>,
    pub properties: Vec<Name>,
    pub partial: Vec<Name>,
    pub axioms: BTreeSet<Name>,
}

/// Erase all declarations of a checked program.
pub fn extract(e: &mut Elab, options: &Options) -> Result<(Module, Manifest), String> {
    let mut manifest = Manifest::default();
    for &name in &e.env.order {
        manifest.axioms.extend(e.k.env.axioms(name));
    }
    let rejected = policy::rejected(e, &manifest.axioms, options);
    if !rejected.is_empty() {
        return Err(format!("Strict extraction rejected: environment uses axiom(s): {}", rejected.join(", ")));
    }
    if options.total {
        let partial = |n: &&Name| e.def(**n).is_some_and(|d| d.partial);
        let all: BTreeSet<&str> = e.env.order.iter().filter(partial).map(|n| e.text(*n)).collect();
        if !all.is_empty() {
            let all = Vec::from_iter(all).join(", ");
            return Err(format!("Total extraction rejected: environment contains partial function(s): {all}"));
        }
    }
    let mut module = erase(e, &mut manifest).map_err(|e| e.problem.message)?;
    module.name = options.module.clone();
    match axiom_in_main(e, &module) {
        Some((name, reason)) => Err(format!("'main' cannot run, because '{}' computes with an axiom: {}", e.text(name), e.text(reason))),
        None => Ok((module, manifest)),
    }
}

fn erase(e: &mut Elab, manifest: &mut Manifest) -> Res<Module> {
    let order = e.env.order.clone();
    let mut eraser = Eraser::new(e);
    for name in order {
        if eraser.e.env.no_extract.has(name) || eraser.e.env.copies.has(name) {
            continue;
        }
        if eraser.e.inductive(name).is_some() {
            match data(&mut eraser, name)? {
                Some(d) => eraser.m.data.push(d),
                None => manifest.propositions.push(name),
            }
        } else if let Some(partial) = eraser.e.def(name).map(|d| d.partial) {
            match definition(&mut eraser, name)? {
                Some(d) => {
                    eraser.m.defs.push(d);
                    if partial {
                        manifest.partial.push(name);
                    }
                }
                None => manifest.properties.push(name),
            }
        }
    }
    Ok(eraser.m)
}

/// Nothing for a proposition.
fn data(s: &mut Eraser, name: Name) -> Res<Option<Data>> {
    let shape = s.shape(name)?;
    if shape.is_prop {
        return Ok(None);
    }
    let binders = s.params(name);
    let params = binders.iter().zip(&shape.keep).filter(|(_, keep)| **keep).map(|(b, _)| b.name).collect();
    let outer = binders.iter().fold(EMPTY, |ctx, b| s.e.push(ctx, b.name, b.ty));
    let mut constructors = vec![];
    for (i, c) in shape.ctors.iter().enumerate() {
        let names = s.e.field_names(name, i);
        let types = s.e.data(name).ctors[i].fields.clone();
        let (mut ctx, mut fields) = (outer, vec![]);
        for ((&field, ty), keep) in names.iter().zip(types).zip(&c.keep) {
            if *keep {
                fields.push((field, s.ty(ctx, ty)?));
            }
            ctx = s.e.push(ctx, field, ty);
        }
        constructors.push(Constructor { name: c.name, fields });
    }
    Ok(Some(Data { name, params, is_record: s.e.env.records.has(name), constructors }))
}

/// Nothing for a proof or a type.
fn definition(s: &mut Eraser, name: Name) -> Res<Option<Def>> {
    let Some(signature) = s.signature(name)? else { return Ok(None) };
    let roles = &signature.roles;
    let type_params: Vec<Name> = roles.iter().filter_map(|r| if let Role::Type(n) = r { Some(*n) } else { None }).collect();
    let params = roles.iter().filter_map(|r| if let Role::Value(n, t) = r { Some((*n, *t)) } else { None }).collect();
    let result = s.ty(signature.ctx, signature.result)?;
    let (body, ctx, peeled) = s.enter(name, &signature);
    s.known.clone_from(&type_params);
    let mut body = s.term(ctx, body)?;
    s.locals.clear();
    // The type can have more arguments than the body has lambdas, as in `def f(x: A): B => C = { g(x) }`.
    for role in &roles[peeled..] {
        body = match role {
            Role::Value(n, _) => s.apply_to(body, *n),
            Role::Type(_) | Role::LaterType => s.apply_to_unit(body),
            Role::Proof => body,
        };
    }
    Ok(Some(Def { name, type_params, params, result, body }))
}

/// The first function that `main` can reach and that needs the value of an axiom, with the reason.
fn axiom_in_main(e: &Elab, m: &Module) -> Option<(Name, Name)> {
    let main = e.k.names.find("main")?;
    let bodies: Fast<Name, Expr> = m.defs.iter().map(|d| (d.name, d.body)).collect();
    let mut seen: Fast<Name, ()> = Fast::default();
    let mut queue = VecDeque::from([main]);
    while let Some(name) = queue.pop_front() {
        let Some(&body) = bodies.get(&name) else { continue };
        if seen.insert(name, ()).is_some() {
            continue;
        }
        let mut open = vec![body];
        while let Some(x) = open.pop() {
            match m.get(x) {
                Node::Unreachable(reason) if e.text(reason).starts_with(terms::AXIOM) => return Some((name, reason)),
                Node::Const(next, _) => queue.push_back(next),
                _ => {
                    let from = open.len();
                    m.each(x, |c| open.push(c));
                    open[from..].reverse();
                }
            }
        }
    }
    None
}

/// Whether `name` is written `_` or not at all.
fn is_blank(name: Name) -> bool {
    name == sym::WILD || name == sym::EMPTY
}
