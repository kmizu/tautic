//! Where the parts of a term were written. The label of a term has the number of its place.
//!
//! Terms at two places are then two terms, so this costs time. It is only for programs that are compiled, where errors of
//! ownership and the debugger need the places. They never change what is accepted.

use crate::env::Place;
use crate::context::EMPTY;
use crate::{Ctx, Elab, Entry, Fast, Name, Term};
use std::collections::HashMap;
use tautic_syntax::source::Span;
use tautic_syntax::tree::ExprId;

#[derive(Default)]
pub struct Places {
    /// Whether the places in the bodies of definitions are needed.
    pub wanted: bool,
    /// Whether they are noted now. Types and proofs have none, so that one written twice is still one term.
    noting: bool,
    /// The bodies with places. The environment has them without.
    bodies: Fast<Name, Term>,
    unplaced: Fast<Term, Term>,
    all: Vec<Place>,
    numbers: HashMap<(u32, u32, u32), u32>,
}

impl Places {
    /// The number of a place, from 1.
    pub fn number(&mut self, at: Place) -> u32 {
        *self.numbers.entry((at.file as u32, at.span.start, at.span.end)).or_insert_with(|| {
            self.all.push(at);
            self.all.len() as u32
        })
    }

    pub fn get(&self, number: u32) -> Option<Place> {
        self.all.get(number.checked_sub(1)? as usize).copied()
    }
}

impl Elab {
    /// `term`, which stands for `e`, with its place. The first, innermost expression that a term stands for counts.
    pub(crate) fn located(&mut self, term: Term, e: ExprId) -> Term {
        self.located_at(term, self.span(e))
    }

    pub(crate) fn located_at(&mut self, term: Term, span: Span) -> Term {
        if !self.places.noting || span.start == span.end || self.k.terms.place(term) != 0 {
            return term;
        }
        let place = self.places.number(self.at(span));
        self.k.terms.placed(term, place)
    }

    pub(crate) fn notes_places(&self) -> bool {
        self.places.noting
    }

    /// Run `f` while places are noted, if somebody wants them, or while they are not.
    fn noting<T>(&mut self, on: bool, f: impl FnOnce(&mut Elab) -> T) -> T {
        let before = std::mem::replace(&mut self.places.noting, on && self.places.wanted);
        let result = f(self);
        self.places.noting = before;
        result
    }

    /// Read the body of a definition with `f`.
    pub(crate) fn with_places<T>(&mut self, f: impl FnOnce(&mut Elab) -> T) -> T {
        self.noting(true, f)
    }

    /// Run `f`, which looks for a proof of `target`, with terms that have no places.
    pub(crate) fn without_places<T>(&mut self, ctx: Ctx, target: Term, f: impl FnOnce(&mut Elab, Ctx, Term) -> T) -> T {
        if !self.places.noting {
            return f(self, ctx, target);
        }
        let target = self.unplaced(target);
        let ctx = self.contexts.entries(ctx).into_iter().fold(EMPTY, |out, entry| {
            let (ty, value) = (self.unplaced(entry.ty), entry.value.map(|v| self.unplaced(v)));
            self.contexts.push(out, Entry { ty, value, ..entry })
        });
        self.noting(false, |e| f(e, ctx, target))
    }

    pub(crate) fn unplaced(&mut self, t: Term) -> Term {
        self.k.terms.unplaced(t, &mut self.places.unplaced)
    }

    /// The body of `name` for the kernel. The one with places is kept.
    pub(crate) fn placed_body(&mut self, name: Name, body: Term) -> Term {
        if !self.places.wanted {
            return body;
        }
        self.places.bodies.insert(name, body);
        self.unplaced(body)
    }

    /// The body of the definition `name`, with places if they were noted.
    pub fn body(&self, name: Name) -> Option<Term> {
        self.places.bodies.get(&name).copied().or_else(|| self.k.env.def(name).map(|d| d.body))
    }

    /// Where `t` was written, if that is known. A term without a place belongs to the closest one around it that has one.
    pub fn place_of_term(&self, t: Term) -> Option<Place> {
        self.places.get(self.k.terms.place(t))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn calls_and_variables_have_places() {
        let text = "def double(n: BigInt): BigInt = { n + n }\n\ndef twice(m: BigInt): BigInt = {\n  val d = double(m)\n  double(d)\n}\n";
        let found = Elab::run(|e| {
            e.places.wanted = true;
            e.files.paths = vec![concat!(env!("CARGO_MANIFEST_DIR"), "/../../stdlib").into()];
            assert_eq!(e.check_program(Path::new("Test.taut"), Some(text)), Ok(()));
            let name = e.name("twice");
            let mut found = vec![];
            let mut waiting = vec![e.body(name).unwrap()];
            while let Some(t) = waiting.pop() {
                if let Some(at) = e.place_of_term(t) {
                    found.push(text[at.span.start as usize..at.span.end as usize].to_owned());
                }
                waiting.extend(e.parts(t).into_iter().map(|p| p.0));
            }
            // The kernel has the same body without places.
            let plain = e.k.env.def(name).unwrap().body;
            assert!(e.k.terms.same(plain, e.body(name).unwrap()) && plain != e.body(name).unwrap());
            found.sort();
            found
        });
        assert_eq!(found, ["d", "double", "double", "double(d)", "double(m)", "m", "val d = double(m)"]);
    }
}
