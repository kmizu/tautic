//! Which axioms a strict check accepts.

use crate::Options;
use std::collections::BTreeSet;
use tautic_elab::context::EMPTY;
use tautic_elab::terms::View;
use tautic_elab::{Elab, Name, Term};
use tautic_kernel::env::Decl;
use tautic_syntax::names::shown;

/// The axioms of Classical.taut. They count by their statement, not only by their name.
const STATEMENTS: [(&str, &str); 3] = [
    ("funext", "(A: Type) => (B: Type) => (f: A => B) => (g: A => B) => ((x: A) => f(x) === g(x)) => f === g"),
    ("propext", "(P: Prop) => (Q: Prop) => (P => Q) => (Q => P) => P === Q"),
    ("choice", "(A: Type) => (P: A => Prop) => Exists(A, (x: A) => P(x)) => Subset(A, (x: A) => P(x))"),
];

/// The types that the statements mention, with their constructors.
const TYPES: [(&str, &str); 3] = [
    ("Eq", "(A: Type) => A => A => Prop; Refl: (A: Type) => (left: A) => left === left"),
    (
        "Exists",
        "(Domain: Type) => (Domain => Prop) => Prop; Intro: (Domain: Type) => (Predicate: Domain => Prop) => (witness: Domain) => Predicate(witness) => Exists(Domain, Predicate)",
    ),
    (
        "Subset",
        "(Domain: Type) => (Domain => Prop) => Type; Mk: (Domain: Type) => (Predicate: Domain => Prop) => (value: Domain) => Predicate(value) => Subset(Domain, Predicate)",
    ),
];

/// The axioms among `used` that `options` do not allow, as a person writes them.
pub fn rejected(e: &mut Elab, used: &BTreeSet<Name>, options: &Options) -> Vec<String> {
    if !options.axiom_free {
        return vec![];
    }
    let classical = options.classical && TYPES.iter().all(|(name, shape)| shape_of(e, name).is_some_and(|s| s == *shape));
    let allowed = |name: Name| {
        classical
            && STATEMENTS.iter().any(|(axiom, statement)| {
                *axiom == e.text(name) && matches!(e.k.env.get(name).map(|d| &**d), Some(Decl::Axiom(ty)) if e.show(*ty, EMPTY) == *statement)
            })
    };
    shown(used.iter().filter(|n| !allowed(**n)).map(|n| e.text(*n)))
}

fn shape_of(e: &mut Elab, name: &str) -> Option<String> {
    let ind = e.k.names.find(name)?;
    let Decl::Inductive(d, ty, ctors) = (**e.k.env.get(ind)?).clone() else { return None };
    let params = e.env.types.get(ind).map(|t| t.params.clone()).unwrap_or_default();
    let ty = named(e, ty, &params);
    let mut shape = e.show(ty, EMPTY);
    for (i, ty) in ctors.into_iter().enumerate() {
        let names = [params.clone(), e.field_names(ind, i)].concat();
        let ty = named(e, ty, &names);
        shape += &format!("; {}: {}", e.text(d.ctors[i].name), e.show(ty, EMPTY));
    }
    Some(shape)
}

/// The function type `t` with these names for its first parameters.
fn named(e: &mut Elab, t: Term, names: &[Name]) -> Term {
    match (e.view(t), names) {
        (View::Pi(domain, result), [name, rest @ ..]) => {
            let result = named(e, result, rest);
            e.pi(*name, domain, result)
        }
        _ => t,
    }
}
