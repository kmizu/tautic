//! The declarations that the kernel has accepted.

use crate::{Kernel, policy};
use crate::term::{Fast, LAST_LEVEL, Level, Name, Node, PROP, Tag, Term};
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Def {
    pub ty: Term,
    pub body: Term,
    pub transparent: bool,
    pub property: bool,
    pub partial: bool,
    /// Whether it is unfolded only when all of its arguments are data without variables.
    pub ground_only: bool,
    /// How many arguments the declared type takes.
    pub arity: u32,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Constructor {
    pub name: Name,
    /// The types of the fields, under the parameters and the fields before.
    pub fields: Vec<Term>,
    /// The indices of the result, under the parameters and all fields.
    pub indices: Vec<Term>,
    /// For each field whether it is a proof. Set by the kernel.
    pub proofs: Vec<bool>,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Inductive {
    pub name: Name,
    pub params: Vec<Term>,
    pub indices: Vec<Term>,
    pub sort: Level,
    pub ctors: Vec<Constructor>,
    /// Whether a proof of it may be taken apart to compute. Set by the kernel.
    pub singleton: bool,
    /// The types declared together with it, if there are others. Set by the kernel.
    pub block: Vec<Name>,
    /// The earlier types through which the block refers to itself. Set by the kernel.
    pub containers: Vec<Name>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Decl {
    Def(Def),
    /// With the full type of the type and those of its constructors.
    Inductive(Inductive, Term, Vec<Term>),
    Axiom(Term),
    /// A type whose block is being checked. Only its full type may be used.
    Family(Term),
}

impl Inductive {
    pub fn family(&self) -> Vec<Name> {
        if self.block.is_empty() { vec![self.name] } else { self.block.clone() }
    }

    pub fn ctor(&self, name: Name) -> Option<usize> {
        self.ctors.iter().position(|c| c.name == name)
    }
}

/// A declaration and the axioms on which it depends, in the order of their numbers.
pub type Entry = (Rc<Decl>, Rc<Vec<Name>>);

#[derive(Default)]
pub struct Env {
    /// By the number of the name.
    entries: Vec<Option<Entry>>,
    /// What each change replaced, so that changes can be taken back.
    changes: Vec<(Name, Option<Entry>)>,
    version: u64,
}

impl Env {
    #[inline]
    pub fn get(&self, name: Name) -> Option<&Rc<Decl>> {
        self.entries.get(name as usize)?.as_ref().map(|e| &e.0)
    }

    #[inline]
    pub fn def(&self, name: Name) -> Option<&Def> {
        match self.entries.get(name as usize)? {
            Some((decl, _)) => match &**decl {
                Decl::Def(d) => Some(d),
                _ => None,
            },
            None => None,
        }
    }

    pub fn axioms(&self, name: Name) -> &[Name] {
        self.entries.get(name as usize).and_then(|e| e.as_ref()).map_or(&[], |e| &e.1)
    }

    /// Trust `entry`. Only the kernel, and a test that puts it in a given state, may call this.
    pub(crate) fn insert(&mut self, name: Name, entry: Entry) {
        let i = name as usize;
        if self.entries.len() <= i {
            self.entries.resize(i + 1, None);
        }
        self.version += 1;
        let old = self.entries[i].replace(entry);
        self.changes.push((name, old));
    }

    /// A number that is different after each change, and never 0.
    pub fn version(&self) -> u64 {
        self.version + 1
    }

    /// How many changes there were, for [`Env::undo`].
    pub fn mark(&self) -> usize {
        self.changes.len()
    }

    /// The declarations since `mark`, in their order.
    pub fn since(&self, mark: usize) -> Vec<Name> {
        let mut seen = Fast::default();
        let new = self.changes[mark..].iter().map(|c| c.0);
        new.filter(|n| self.get(*n).is_some() && seen.insert(*n, ()).is_none()).collect()
    }

    /// Forget every declaration since `mark`.
    pub fn undo(&mut self, mark: usize) {
        while self.changes.len() > mark {
            let (name, old) = self.changes.pop().unwrap();
            self.entries[name as usize] = old;
            self.version += 1;
        }
    }

    pub(crate) fn remove(&mut self, name: Name) {
        self.version += 1;
        let old = self.entries[name as usize].take();
        self.changes.push((name, old));
    }

    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.changes.clear();
        self.version += 1;
    }
}

impl Kernel {
    pub fn inductive(&self, name: Name) -> Option<Rc<Decl>> {
        self.env.get(name).filter(|d| matches!(***d, Decl::Inductive(..))).cloned()
    }

    /// `d` with the types that follow from it.
    pub(crate) fn complete(&mut self, d: Inductive) -> Decl {
        let sort = self.terms.sort(d.sort);
        let under_params = self.terms.pis(&d.indices, sort);
        let full = self.terms.pis(&d.params, under_params);
        let p = d.params.len() as u32;
        let ctors = (0..d.ctors.len())
            .map(|i| {
                let c = &d.ctors[i];
                let r = c.fields.len() as u32;
                let mut result = self.terms.ind(d.name);
                for j in 0..p {
                    let v = self.terms.var(r + p - 1 - j);
                    result = self.terms.app(result, v);
                }
                let result = self.terms.apps(result, c.indices.iter().copied());
                let under_params = self.terms.pis(&c.fields, result);
                self.terms.pis(&d.params, under_params)
            })
            .collect();
        Decl::Inductive(d, full, ctors)
    }

    /// The axioms on which `terms` depend, and the partial definitions that they name.
    pub(crate) fn dependencies(&self, terms: impl IntoIterator<Item = Term>) -> (Vec<Name>, Vec<Name>) {
        let (mut axioms, mut partial) = (vec![], vec![]);
        let mut seen = Fast::default();
        for t in terms {
            self.terms.visit(t, &mut seen, &mut |n: Node| {
                let name = match n.tag {
                    Tag::Const | Tag::Ind | Tag::Ctor => n.a,
                    Tag::Match => self.terms.word(n.a as usize),
                    _ => return,
                };
                axioms.extend_from_slice(self.env.axioms(name));
                if n.tag == Tag::Const && self.env.def(name).is_some_and(|d| d.partial) {
                    partial.push(name);
                }
            });
        }
        for names in [&mut axioms, &mut partial] {
            names.sort_unstable();
            names.dedup();
        }
        (axioms, partial)
    }

    /// Whether `Bool` is the type with exactly the constructors `True` and `False`, which primitive operations return.
    pub(crate) fn primitive_bool(&self) -> bool {
        let Some(Decl::Inductive(d, ..)) = self.env.get(self.known.bool_).map(|d| &**d) else { return false };
        let names: Vec<Name> = d.ctors.iter().map(|c| c.name).collect();
        let k = self.known;
        let plain = d.ctors.iter().all(|c| c.fields.is_empty() && c.indices.is_empty());
        policy::primitive_bool(
            d.sort == PROP + 1,
            d.params.is_empty() && d.indices.is_empty(),
            plain && names == [k.true_, k.false_],
            plain && names == [k.false_, k.true_],
        )
    }

    /// Whether `Eq` is the usual equality, `Eq[A: Type, x: A](y: A)` with only `Refl: Eq[A, x](x)`.
    pub(crate) fn primitive_eq(&mut self) -> bool {
        let (ty, x, y) = (self.terms.sort(PROP + 1), self.terms.var(0), self.terms.var(1));
        let Some(Decl::Inductive(d, ..)) = self.env.get(self.known.eq).map(|d| &**d) else { return false };
        policy::primitive_eq(
            d.sort == PROP,
            d.params == [ty, x],
            d.indices == [y],
            matches!(&d.ctors[..], [c] if c.name == self.known.refl && c.fields.is_empty() && c.indices == [x]),
        )
    }

    /// Whether `And` is `And[P: Prop, Q: Prop]: Prop` with only `Intro(left: P, right: Q)`.
    pub(crate) fn primitive_and(&mut self) -> bool {
        let (prop, v) = (self.terms.sort(PROP), self.terms.var(1));
        let Some(Decl::Inductive(d, ..)) = self.env.get(self.known.and).map(|d| &**d) else { return false };
        d.sort == PROP
            && d.params == [prop, prop]
            && d.indices.is_empty()
            && matches!(&d.ctors[..], [c] if c.name == self.known.intro && c.fields == [v, v])
    }
}

/// Whether a universe exists and has one above it.
pub(crate) fn level_ok(level: Level) -> bool {
    policy::level_ok(false, level >= LAST_LEVEL)
}
