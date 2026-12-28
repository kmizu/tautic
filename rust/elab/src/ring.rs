//! Equations that hold in every commutative ring.
//!
//! Both sides are written as a `RingFormula` over the terms that are not understood, and `byRing` in
//! `stdlib/Ring.taut` turns a computation on these formulas into the proof.

use crate::terms::View;
use crate::{Ctx, Elab, Name, Res, Term, sym};

impl Elab {
    /// Whether `Ring.taut` is imported.
    pub fn has_ring_laws(&self) -> bool {
        self.env.traits.has(sym::COMM_RING) && self.declared(sym::BY_RING)
    }

    /// The value of `CommRing[ty]` that a `using` parameter would get here.
    pub(crate) fn ring_of(&mut self, ctx: Ctx, ty: Term) -> Res<Option<Term>> {
        let goal = self.ind_apps(sym::COMM_RING, &[ty]);
        self.summon(ctx, goal)
    }

    pub(crate) fn ring_proof(&mut self, ctx: Ctx, target: Term, ring: Term, ty: Term, left: Term, right: Term) -> Res<Option<Term>> {
        let mut member = |name| self.project(ring, sym::COMM_RING, &[ty], name).expect("a field of CommRing").0;
        let constants = [(sym::RING_ZERO, member(sym::ZERO_FIELD)), (sym::RING_ONE, member(sym::ONE_FIELD))];
        let binary = [(sym::RING_PLUS, member(sym::PLUS)), (sym::RING_TIMES, member(sym::TIMES))];
        let negate = member(sym::NEGATE);
        let mut reader = Reader { e: self, ctx, constants, binary, negate, atoms: vec![] };
        let formulas = [reader.read(left)?, reader.read(right)?];
        let atoms = reader.atoms;
        let nil = self.ctor_apps(sym::LIST, sym::NIL, &[ty]);
        let atoms = atoms.into_iter().rev().fold(nil, |rest, a| self.ctor_apps(sym::LIST, sym::CONS, &[ty, a, rest]));
        let (bool, yes) = (self.ind(sym::BOOL), self.bool_term(true));
        let same = self.refl_of(bool, yes);
        let proof = self.lemma(sym::BY_RING, &[ty, ring, atoms, formulas[0], formulas[1], same]);
        self.if_checked(ctx, Some(proof), target)
    }
}

/// Reads terms as formulas.
struct Reader<'e> {
    e: &'e mut Elab,
    ctx: Ctx,
    constants: [(Name, Term); 2],
    binary: [(Name, Term); 2],
    negate: Term,
    atoms: Vec<Term>,
}

impl Reader<'_> {
    fn same(&mut self, a: Term, b: Term) -> Res<bool> {
        Ok(self.e.k.terms.same(a, b) || self.e.convertible(self.ctx, a, b)?)
    }

    fn formula(&mut self, name: Name, args: &[Term]) -> Term {
        self.e.ctor_apps(sym::RING_FORMULA, name, args)
    }

    fn read(&mut self, term: Term) -> Res<Term> {
        // A definition may hide an operation.
        let mut now = Some(term);
        while let Some(t) = now {
            if let Some(found) = self.operation(t)? {
                return Ok(found);
            }
            now = self.unfold(t);
        }
        for i in 0..self.atoms.len() {
            if self.same(self.atoms[i], term)? {
                return Ok(self.atom(i));
            }
        }
        self.atoms.push(term);
        Ok(self.atom(self.atoms.len() - 1))
    }

    fn atom(&mut self, i: usize) -> Term {
        let i = self.e.numeral(i as i64);
        self.formula(sym::RING_ATOM, &[i])
    }

    /// Replace the function that `t` calls by its body, or read a field of a record that is written out.
    fn unfold(&mut self, t: Term) -> Option<Term> {
        let e = &mut *self.e;
        let (head, args) = e.split(t);
        match e.view(head) {
            View::Const(name) => {
                let body = e.def(name).filter(|d| d.transparent)?.body;
                Some(args.into_iter().fold(body, |f, arg| match e.view(f) {
                    View::Lam(_, body) => e.instantiate(body, &[arg]),
                    _ => e.app(f, arg),
                }))
            }
            View::Match(m) => {
                let mut record = m.scrutinee;
                loop {
                    let (head, values) = self.e.split(record);
                    if let View::Ctor(_, ctor) = self.e.view(head)
                        && let Some(fields) = values.get(m.num_params..)
                    {
                        let e = &mut *self.e;
                        let branch = (0..m.num_branches)
                            .map(|i| e.k.terms.branch(m, i))
                            .find(|b| b.ctor == ctor && b.arity as usize == fields.len())?;
                        let body = e.instantiate(branch.body, fields);
                        return Some(e.apps(body, &args));
                    }
                    record = self.unfold(record)?;
                }
            }
            _ => None,
        }
    }

    fn operation(&mut self, t: Term) -> Res<Option<Term>> {
        for (name, value) in self.constants {
            if self.same(t, value)? {
                return Ok(Some(self.formula(name, &[])));
            }
        }
        let View::App(f, b) = self.e.view(t) else { return Ok(None) };
        if let View::App(f, a) = self.e.view(f) {
            for (name, op) in self.binary {
                if self.same(f, op)? {
                    let args = [self.read(a)?, self.read(b)?];
                    return Ok(Some(self.formula(name, &args)));
                }
            }
        }
        if self.same(f, self.negate)? {
            let arg = self.read(b)?;
            return Ok(Some(self.formula(sym::RING_NEGATE, &[arg])));
        }
        Ok(None)
    }
}
