//! Equations between sums and products of `BigUInt`, and the tactic `arith`.
//!
//! Both sides are brought into a normal form, a sum of products, and each step on the way has a proof. Steps that hold
//! by computation are left out of the proof.

use crate::terms::View;
use crate::{Ctx, Diag, Elab, Fast, Name, Res, Span, Term, sym};
use std::rc::Rc;

/// A product of terms, in the order of their numbers. The empty one is 1.
pub type Mono = Vec<Term>;

/// `constant + monos[0] + monos[1] + …`, in order. A product that occurs twice is there twice.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Poly {
    pub constant: i64,
    pub monos: Vec<Mono>,
}

const LAWS: [Name; 9] = [
    sym::ADD_ZERO_RIGHT,
    sym::ADD_COMM,
    sym::ADD_ASSOC,
    sym::MUL_ZERO_RIGHT,
    sym::MUL_ONE_LEFT,
    sym::MUL_ONE_RIGHT,
    sym::MUL_COMM,
    sym::MUL_ASSOC,
    sym::MUL_DISTRIB_RIGHT,
];

impl Poly {
    pub fn constant(constant: i64) -> Poly {
        Poly { constant, monos: vec![] }
    }

    pub fn is_zero(&self) -> bool {
        self.constant == 0 && self.monos.is_empty()
    }

    pub fn sorted(constant: i64, mut monos: Vec<Mono>) -> Poly {
        monos.sort();
        Poly { constant, monos }
    }

    /// Two parts whose terms, with a plus between them, are the term of a sum with more than one part.
    fn split(&self) -> (Poly, Poly) {
        let first = if self.constant > 0 { 0 } else { 1 };
        let (head, tail) = self.monos.split_at(first);
        (Poly { constant: self.constant, monos: head.to_vec() }, Poly { constant: 0, monos: tail.to_vec() })
    }
}

impl Elab {
    /// Whether everything in `names` is declared.
    pub(crate) fn has_all(&self, names: &[Name]) -> bool {
        names.iter().all(|&n| self.declared(n))
    }

    pub(crate) fn has_sum_laws(&self) -> bool {
        self.has_all(&LAWS)
    }

    pub fn is_add(&self, head: Term) -> bool {
        self.function_name(head) == Some(sym::ADD)
    }

    pub fn is_mul(&self, head: Term) -> bool {
        self.function_name(head) == Some(sym::MUL)
    }

    pub(crate) fn lemma(&mut self, name: Name, args: &[Term]) -> Term {
        let head = self.constant(name);
        self.apps(head, args)
    }

    pub(crate) fn equal(&mut self, ty: Term, a: Term, b: Term) -> Term {
        self.ind_apps(sym::EQ, &[ty, a, b])
    }

    pub(crate) fn refl_of(&mut self, ty: Term, a: Term) -> Term {
        self.ctor_apps(sym::EQ, sym::REFL_CTOR, &[ty, a])
    }

    fn is_refl(&self, proof: Term) -> bool {
        matches!(self.view(self.split(proof).0), View::Ctor(sym::EQ, sym::REFL_CTOR))
    }

    /// The proof of `b === a` from that of `a === b`.
    pub(crate) fn turned(&mut self, ty: Term, a: Term, proof: Term) -> Term {
        if self.is_refl(proof) {
            return proof;
        }
        let (own, y, left) = (self.shift(ty, 1), self.var(0), self.shift(a, 1));
        let goal = self.equal(own, y, left);
        let refl = self.refl_of(ty, a);
        self.transport(sym::EQ, ty, a, goal, proof, refl)
    }

    /// Anything follows from a proof of `False`.
    pub(crate) fn absurd(&mut self, target: Term, proof: Term) -> Term {
        let (no, goal) = (self.ind(sym::FALSE), self.shift(target, 1));
        let motive = self.k.terms.lam(no, goal);
        self.k.terms.match_(sym::FALSE, &[], motive, proof, &[])
    }

    fn side(&mut self, p: Term, q: Term, proof: Term, left: bool) -> Term {
        let both = self.ind_apps(sym::AND, &[p, q]);
        let goal = self.shift(if left { p } else { q }, 1);
        let motive = self.k.terms.lam(both, goal);
        let field = self.var(left as u32);
        self.k.terms.match_(sym::AND, &[p, q], motive, proof, &[(sym::INTRO, 2, field)])
    }

    /// The proof of `p` from one of `p and q`.
    pub fn and_left(&mut self, p: Term, q: Term, proof: Term) -> Term {
        self.side(p, q, proof, true)
    }

    /// The proof of `q` from one of `p and q`.
    pub fn and_right(&mut self, p: Term, q: Term, proof: Term) -> Term {
        self.side(p, q, proof, false)
    }

    pub(crate) fn succ(&mut self, t: Term) -> Term {
        let succ = self.ctor(sym::BIG_UINT, sym::SUCC);
        self.app(succ, t)
    }

    /// `n` applications of `Succ`.
    pub(crate) fn numeral(&mut self, n: i64) -> Term {
        let zero = self.ctor(sym::BIG_UINT, sym::ZERO);
        (0..n).fold(zero, |t, _| self.succ(t))
    }

    /// How often `t` applies `Succ`, and to what.
    pub(crate) fn peel(&self, mut t: Term) -> (i64, Term) {
        let mut count = 0;
        while let View::App(f, x) = self.view(t)
            && let View::Ctor(sym::BIG_UINT, sym::SUCC) = self.view(f)
        {
            (count, t) = (count + 1, x);
        }
        (count, t)
    }

    pub(crate) fn is_zero(&self, t: Term) -> bool {
        matches!(self.view(t), View::Ctor(sym::BIG_UINT, sym::ZERO))
    }

    /// `t`, which is in normal form, as a sum of products.
    pub fn polynomial(&mut self, t: Term) -> Poly {
        Arith::new(self, crate::context::EMPTY).read(t).0
    }

    pub fn poly_term(&mut self, p: &Poly) -> Term {
        Arith::new(self, crate::context::EMPTY).term(p)
    }

    /// The proof of an equation by the laws of sums and products.
    pub fn arith(&mut self, ctx: Ctx, goal: Term, at: Span) -> Res<Term> {
        let place = self.at(at);
        let equation = self.as_equation(ctx, goal)?;
        let Some((_, [ty, left, right])) = equation else {
            return Err(match self.undeclared(&LAWS) {
                Some(names) => Diag::new("T060", format!("'arith' requires BigUInt algebra rules (import BigUInt.*); missing: {names}"), place),
                None => Diag::new("T061", "'arith' requires an equality of BigUInt or BigInt ('===')", place),
            });
        };
        let normal = self.normalize(ctx, ty)?;
        if matches!(self.view(normal), View::IntType) {
            let proof = self.farkas_proof(ctx, goal)?;
            return proof.ok_or_else(|| Diag::new("T062", "'arith' could not prove this equality of BigInt polynomials", place));
        }
        let is_number = matches!(self.view(normal), View::Ind(sym::BIG_UINT));
        if !is_number && self.has_ring_laws() {
            // The operations of a given are visible only as long as nothing is computed.
            let (head, args) = self.split(goal);
            let (written, l, r) = match (self.view(head), &args[..]) {
                (View::Ind(sym::EQ), &[t, a, b]) => (t, a, b),
                _ => (normal, left, right),
            };
            if let Some(laws) = self.ring_of(ctx, written)? {
                let message = "'ring' could not prove this equation. It has to follow from the laws of a commutative ring alone";
                let proof = self.ring_proof(ctx, goal, laws, written, l, r)?;
                return proof.ok_or_else(|| Diag::new("T062", message, place));
            }
        }
        if let Some(names) = self.undeclared(&LAWS) {
            return Err(Diag::new("T060", format!("'arith' requires BigUInt algebra rules (import BigUInt.*); missing: {names}"), place));
        }
        if !is_number {
            let shown = self.show(normal, ctx);
            let message = format!("'arith' applies to equalities of BigUInt, BigInt and types with a given CommRing, found equality on '{shown}'");
            return Err(Diag::new("T061", message, place).hint("Import Ring.* and declare a 'given' of CommRing for the type"));
        }
        let mut a = Arith::new(self, ctx);
        if let Some(proof) = a.prove(left, right)? {
            return Ok(proof);
        }
        let sides = [a.normalize(left)?.0, a.normalize(right)?.0].map(|p| a.term(&p));
        let [l, r] = sides.map(|t| self.show(t, ctx));
        Err(Diag::new("T062", format!("'arith' could not prove equality:\n  left normal form:  {l}\n  right normal form: {r}"), place))
    }

    pub(crate) fn undeclared(&self, names: &[Name]) -> Option<String> {
        let missing: Vec<&str> = names.iter().filter(|&&n| !self.declared(n)).map(|&n| self.text(n)).collect();
        (!missing.is_empty()).then(|| missing.join(", "))
    }
}

/// Computes with sums in one context. Each operation gives the result and a proof that it is equal.
pub(crate) struct Arith<'e> {
    pub e: &'e mut Elab,
    pub ctx: Ctx,
    pub big_uint: Term,
    /// The normal forms of terms, with their proofs.
    known: Fast<Term, (Rc<Poly>, Term)>,
    /// For a term without labels the first one like it. Atoms are equal exactly when their numbers are.
    atoms: Fast<Term, Term>,
    numerals: Vec<Term>,
}

impl<'e> Arith<'e> {
    pub fn new(e: &'e mut Elab, ctx: Ctx) -> Arith<'e> {
        let (big_uint, zero) = (e.ind(sym::BIG_UINT), e.ctor(sym::BIG_UINT, sym::ZERO));
        Arith { e, ctx, big_uint, known: Default::default(), atoms: Default::default(), numerals: vec![zero] }
    }

    pub fn numeral(&mut self, n: i64) -> Term {
        while self.numerals.len() <= n as usize {
            let next = self.e.succ(*self.numerals.last().unwrap());
            self.numerals.push(next);
        }
        self.numerals[n as usize]
    }

    pub fn add(&mut self, a: Term, b: Term) -> Term {
        self.e.lemma(sym::ADD, &[a, b])
    }

    fn mul(&mut self, a: Term, b: Term) -> Term {
        self.e.lemma(sym::MUL, &[a, b])
    }

    pub fn refl(&mut self, t: Term) -> Term {
        self.e.refl_of(self.big_uint, t)
    }

    pub fn turned(&mut self, a: Term, proof: Term) -> Term {
        self.e.turned(self.big_uint, a, proof)
    }

    /// The proof that the first of `stops` equals the last one, from proofs for each step.
    fn path<const N: usize>(&mut self, stops: [Term; N], steps: &[Term]) -> Term {
        let mut rest = None;
        for (i, &step) in steps.iter().enumerate().rev() {
            if self.e.is_refl(step) {
                continue;
            }
            rest = Some(match rest {
                None => step,
                Some(rest) => self.e.chain(sym::EQ, self.big_uint, [stops[i], stops[i + 1]], step, rest),
            });
        }
        rest.unwrap_or_else(|| self.refl(stops[N - 1]))
    }

    /// The proof of `op(a, b) === op(a2, b2)` from those for the arguments.
    fn both(&mut self, op: Name, [a, a2]: [Term; 2], [b, b2]: [Term; 2], left: Term, right: Term) -> Term {
        let start = self.e.lemma(op, &[a, b]);
        let middle = self.e.lemma(op, &[a2, b]);
        let end = self.e.lemma(op, &[a2, b2]);
        let left = self.inside(start, left, a, |s, y| {
            let b = s.e.shift(b, 1);
            s.e.lemma(op, &[y, b])
        });
        let right = self.inside(middle, right, b, |s, y| {
            let a = s.e.shift(a2, 1);
            s.e.lemma(op, &[a, y])
        });
        self.path([start, middle, end], &[left, right])
    }

    /// From `proof: from === to`, a proof that `whole`, which is `f(from)`, equals `f(to)`.
    fn inside(&mut self, whole: Term, proof: Term, from: Term, f: impl FnOnce(&mut Self, Term) -> Term) -> Term {
        let refl = self.refl(whole);
        if self.e.is_refl(proof) {
            return refl;
        }
        let y = self.e.var(0);
        let (to, whole) = (f(self, y), self.e.shift(whole, 1));
        let goal = self.e.equal(self.big_uint, whole, to);
        self.e.transport(sym::EQ, self.big_uint, from, goal, proof, refl)
    }

    fn mono_term(&mut self, m: &[Term]) -> Term {
        match m.split_last() {
            None => self.numeral(1),
            Some((&last, before)) => before.iter().rev().fold(last, |t, &a| self.mul(a, t)),
        }
    }

    fn sum_term(&mut self, monos: &[Mono]) -> Term {
        match monos.split_last() {
            None => self.numeral(0),
            Some((last, before)) => {
                let last = self.mono_term(last);
                before.iter().rev().fold(last, |t, m| {
                    let m = self.mono_term(m);
                    self.add(m, t)
                })
            }
        }
    }

    pub fn term(&mut self, p: &Poly) -> Term {
        if p.monos.is_empty() {
            return self.numeral(p.constant);
        }
        let sum = self.sum_term(&p.monos);
        if p.constant == 0 {
            return sum;
        }
        let constant = self.numeral(p.constant);
        self.add(constant, sum)
    }

    /// `atom * m`, where `m` is not empty.
    fn insert_atom(&mut self, atom: Term, m: &[Term]) -> (Mono, Term) {
        let Some((&head, tail)) = m.split_first() else { return (vec![atom], self.e.lemma(sym::MUL_ONE_RIGHT, &[atom])) };
        if atom <= head {
            let all: Mono = std::iter::once(atom).chain(m.iter().copied()).collect();
            let term = self.mono_term(&all);
            return (all, self.refl(term));
        }
        let swap = self.e.lemma(sym::MUL_COMM, &[atom, head]);
        if tail.is_empty() {
            return (vec![head, atom], swap);
        }
        let (mut result, rest) = self.insert_atom(atom, tail);
        let (old, new) = (self.mono_term(tail), self.mono_term(&result));
        let proof = self.insert(sym::MUL, sym::MUL_ASSOC, [atom, head, old, new], swap, rest);
        result.insert(0, head);
        (result, proof)
    }

    /// The proof of `x + (head + old) === head + new` from those of `x + head === head + x` and `x + old === new`,
    /// or the same for products.
    fn insert(&mut self, op: Name, assoc: Name, [x, head, old, new]: [Term; 4], swap: Term, rest: Term) -> Term {
        let e = &mut *self.e;
        let (inner, pair, turned, moved) = (e.lemma(op, &[head, old]), e.lemma(op, &[x, head]), e.lemma(op, &[head, x]), e.lemma(op, &[x, old]));
        let (start, first) = (e.lemma(op, &[x, inner]), e.lemma(op, &[pair, old]));
        let (second, third, end) = (e.lemma(op, &[turned, old]), e.lemma(op, &[head, moved]), e.lemma(op, &[head, new]));
        let regroup = e.lemma(assoc, &[x, head, old]);
        let back = e.lemma(assoc, &[head, x, old]);
        let (same_old, same_head) = (self.refl(old), self.refl(head));
        let steps = [
            self.turned(first, regroup),
            self.both(op, [pair, turned], [old, old], swap, same_old),
            back,
            self.both(op, [head, head], [moved, new], same_head, rest),
        ];
        self.path([start, first, second, third, end], &steps)
    }

    /// `a * b` for two products that are not empty.
    fn mul_monos(&mut self, a: &[Term], b: &[Term]) -> (Mono, Term) {
        let (&head, tail) = a.split_first().expect("a product of atoms");
        if tail.is_empty() {
            return self.insert_atom(head, b);
        }
        let (rest, first) = self.mul_monos(tail, b);
        let (result, second) = self.insert_atom(head, &rest);
        let proof = self.regroup(sym::MUL, sym::MUL_ASSOC, head, [tail, b, &rest, &result], |s, m| s.mono_term(m), first, second);
        (result, proof)
    }

    /// The proof of `(head + tail) + b === result` from those of `tail + b === rest` and `head + rest === result`,
    /// or the same for products.
    #[allow(clippy::too_many_arguments)]
    fn regroup<T: ?Sized>(
        &mut self,
        op: Name,
        assoc: Name,
        head: Term,
        parts: [&T; 4],
        term: impl Fn(&mut Self, &T) -> Term,
        first: Term,
        second: Term,
    ) -> Term {
        let [tail, b, rest, result] = parts.map(|p| term(self, p));
        let e = &mut *self.e;
        let (a, both) = (e.lemma(op, &[head, tail]), e.lemma(op, &[tail, b]));
        let (start, one, two) = (e.lemma(op, &[a, b]), e.lemma(op, &[head, both]), e.lemma(op, &[head, rest]));
        let moved = e.lemma(assoc, &[head, tail, b]);
        let same = self.refl(head);
        let inner = self.both(op, [head, head], [both, rest], same, first);
        self.path([start, one, two, result], &[moved, inner, second])
    }

    /// `m + sum`
    fn insert_mono(&mut self, m: &Mono, sum: &[Mono]) -> (Vec<Mono>, Term) {
        let own = self.mono_term(m);
        let Some((head, tail)) = sum.split_first() else {
            return (vec![m.clone()], self.e.lemma(sym::ADD_ZERO_RIGHT, &[own]));
        };
        if m <= head {
            let all: Vec<Mono> = std::iter::once(m).chain(sum).cloned().collect();
            let term = self.sum_term(&all);
            return (all, self.refl(term));
        }
        let first = self.mono_term(head);
        let swap = self.e.lemma(sym::ADD_COMM, &[own, first]);
        if tail.is_empty() {
            return (vec![head.clone(), m.clone()], swap);
        }
        let (mut result, rest) = self.insert_mono(m, tail);
        let (old, new) = (self.sum_term(tail), self.sum_term(&result));
        let proof = self.insert(sym::ADD, sym::ADD_ASSOC, [own, first, old, new], swap, rest);
        result.insert(0, head.clone());
        (result, proof)
    }

    /// `a + b` for sums that are not empty.
    fn add_sums(&mut self, a: &[Mono], b: &[Mono]) -> (Vec<Mono>, Term) {
        let (head, tail) = a.split_first().expect("a sum of products");
        if tail.is_empty() {
            return self.insert_mono(head, b);
        }
        let (rest, first) = self.add_sums(tail, b);
        let (result, second) = self.insert_mono(head, &rest);
        let own = self.mono_term(head);
        let proof = self.regroup(sym::ADD, sym::ADD_ASSOC, own, [tail, b, &rest, &result], |s, m| s.sum_term(m), first, second);
        (result, proof)
    }

    fn add_polys(&mut self, p: &Poly, q: &Poly) -> (Poly, Term) {
        if q.is_zero() && !p.is_zero() {
            let own = self.term(p);
            return (p.clone(), self.e.lemma(sym::ADD_ZERO_RIGHT, &[own]));
        }
        if p.monos.is_empty() {
            // `add` computes on its first argument, so a number there needs no proof.
            let sum = Poly { constant: p.constant + q.constant, monos: q.monos.clone() };
            let term = self.term(&sum);
            return (sum, self.refl(term));
        }
        if p.constant == 0 && q.constant == 0 {
            let (monos, proof) = self.add_sums(&p.monos, &q.monos);
            return (Poly { constant: 0, monos }, proof);
        }
        let (a, b) = (self.term(p), self.term(q));
        if p.constant == 0 {
            let (sum, rest) = self.add_polys(q, p);
            let (start, turned, end) = (self.add(a, b), self.add(b, a), self.term(&sum));
            let swap = self.e.lemma(sym::ADD_COMM, &[a, b]);
            return (sum, self.path([start, turned, end], &[swap, rest]));
        }
        // `(k + s) + b` computes to `k + (s + b)`.
        let s = Poly { constant: 0, monos: p.monos.clone() };
        let (inner, rest) = self.add_polys(&s, q);
        let (k, s, new) = (self.numeral(p.constant), self.term(&s), self.term(&inner));
        let (old, same) = (self.add(s, b), self.refl(k));
        let proof = self.both(sym::ADD, [k, k], [old, new], same, rest);
        (Poly { constant: p.constant + inner.constant, monos: inner.monos }, proof)
    }

    /// `k * p` for a number.
    fn scale(&mut self, k: i64, p: &Poly) -> (Poly, Term) {
        let own = self.term(p);
        if k == 0 || p.is_zero() {
            let zero = self.numeral(0);
            return (Poly::default(), self.refl(zero));
        }
        if k == 1 {
            return (p.clone(), self.e.lemma(sym::MUL_ONE_LEFT, &[own]));
        }
        // `k * p` computes to `p + (k - 1) * p`.
        let (rest, first) = self.scale(k - 1, p);
        let (sum, second) = self.add_polys(p, &rest);
        let less = self.numeral(k - 1);
        let (old, new, same) = (self.mul(less, own), self.term(&rest), self.refl(own));
        let (start, middle, end) = (self.add(own, old), self.add(own, new), self.term(&sum));
        let inner = self.both(sym::ADD, [own, own], [old, new], same, first);
        (sum, self.path([start, middle, end], &[inner, second]))
    }

    /// The sum of two products, where `start`, the product of the sum, equals `a + b` by `split`.
    fn add_products(&mut self, start: Term, split: Term, [a, b]: [Term; 2], (p, first): (Poly, Term), (q, second): (Poly, Term)) -> (Poly, Term) {
        let (sum, third) = self.add_polys(&p, &q);
        let (p, q) = (self.term(&p), self.term(&q));
        let (one, two, end) = (self.add(a, b), self.add(p, q), self.term(&sum));
        let inner = self.both(sym::ADD, [a, p], [b, q], first, second);
        (sum, self.path([start, one, two, end], &[split, inner, third]))
    }

    fn mul_mono(&mut self, m: &Mono, p: &Poly) -> (Poly, Term) {
        let own = self.mono_term(m);
        if p.is_zero() {
            return (Poly::default(), self.e.lemma(sym::MUL_ZERO_RIGHT, &[own]));
        }
        if p.monos.is_empty() {
            let k = self.numeral(p.constant);
            let (sum, rest) = self.scale(p.constant, &Poly { constant: 0, monos: vec![m.clone()] });
            let (start, turned, end) = (self.mul(own, k), self.mul(k, own), self.term(&sum));
            let swap = self.e.lemma(sym::MUL_COMM, &[own, k]);
            return (sum, self.path([start, turned, end], &[swap, rest]));
        }
        if let (0, [one]) = (p.constant, &p.monos[..]) {
            let (product, proof) = self.mul_monos(m, one);
            return (Poly { constant: 0, monos: vec![product] }, proof);
        }
        let (a, b) = p.split();
        let (left, right) = (self.mul_mono(m, &a), self.mul_mono(m, &b));
        let [a, b] = [a, b].map(|p| self.term(&p));
        // `own * (a + b) === (a + b) * own === a * own + b * own === own * a + own * b`
        let sum = self.add(a, b);
        let [start, turned, am, bm, ma, mb] = [[own, sum], [sum, own], [a, own], [b, own], [own, a], [own, b]].map(|[x, y]| self.mul(x, y));
        let (apart, end) = (self.add(am, bm), self.add(ma, mb));
        let [swap, swap_a, swap_b] = [[own, sum], [a, own], [b, own]].map(|args| self.e.lemma(sym::MUL_COMM, &args));
        let distribute = self.e.lemma(sym::MUL_DISTRIB_RIGHT, &[a, b, own]);
        let swaps = self.both(sym::ADD, [am, ma], [bm, mb], swap_a, swap_b);
        let split = self.path([start, turned, apart, end], &[swap, distribute, swaps]);
        self.add_products(start, split, [ma, mb], left, right)
    }

    fn mul_polys(&mut self, p: &Poly, q: &Poly) -> (Poly, Term) {
        if p.monos.is_empty() {
            return self.scale(p.constant, q);
        }
        if let (0, [one]) = (p.constant, &p.monos[..]) {
            return self.mul_mono(one, q);
        }
        let (a, b) = p.split();
        let (left, right) = (self.mul_polys(&a, q), self.mul_polys(&b, q));
        let [a, b, q] = [&a, &b, q].map(|p| self.term(p));
        let sum = self.add(a, b);
        let [start, aq, bq] = [sum, a, b].map(|x| self.mul(x, q));
        let split = self.e.lemma(sym::MUL_DISTRIB_RIGHT, &[a, b, q]);
        self.add_products(start, split, [aq, bq], left, right)
    }

    /// `t`, which is in normal form, as a sum of products, and a proof that it equals the term of this sum.
    pub fn read(&mut self, t: Term) -> (Poly, Term) {
        let (count, inner) = self.e.peel(t);
        if self.e.is_zero(inner) {
            return (Poly::constant(count), self.refl(t));
        }
        if count > 0 {
            // `Succ(Succ(x))` computes to `2 + x`.
            let (p, first) = self.read(inner);
            let (k, new) = (self.numeral(count), self.term(&p));
            let same = self.refl(k);
            let proof = self.both(sym::ADD, [k, k], [inner, new], same, first);
            return (Poly { constant: count + p.constant, monos: p.monos }, proof);
        }
        let (head, args) = self.e.split(t);
        let (adds, muls) = (self.e.is_add(head), self.e.is_mul(head));
        if let (true, &[a, b]) = (adds || muls, &args[..]) {
            let ((p, first), (q, second)) = (self.read(a), self.read(b));
            let (op, (result, third)) = if adds { (sym::ADD, self.add_polys(&p, &q)) } else { (sym::MUL, self.mul_polys(&p, &q)) };
            let (p, q) = (self.term(&p), self.term(&q));
            let inner = self.both(op, [a, p], [b, q], first, second);
            let (middle, end) = (self.e.lemma(op, &[p, q]), self.term(&result));
            return (result, self.path([t, middle, end], &[inner, third]));
        }
        let atom = *self.atoms.entry(self.e.k.terms.plain(t)).or_insert(t);
        (Poly { constant: 0, monos: vec![vec![atom]] }, self.refl(atom))
    }

    /// The same for any term.
    pub fn normalize(&mut self, t: Term) -> Res<(Rc<Poly>, Term)> {
        if let Some(known) = self.known.get(&t) {
            return Ok(known.clone());
        }
        let normal = self.e.normalize(self.ctx, t)?;
        let (p, proof) = self.read(normal);
        let result = (Rc::new(p), proof);
        self.known.insert(t, result.clone());
        Ok(result)
    }

    /// The proof of `left === right`, if both are the same sum.
    pub fn prove(&mut self, left: Term, right: Term) -> Res<Option<Term>> {
        if left == right {
            return Ok(Some(self.refl(left)));
        }
        let ((p, first), (q, second)) = (self.normalize(left)?, self.normalize(right)?);
        if p != q {
            return Ok(None);
        }
        let middle = self.term(&p);
        let second = self.turned(right, second);
        Ok(Some(self.path([left, middle, right], &[first, second])))
    }
}
