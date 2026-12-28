//! Linear arithmetic over `BigUInt`: sums, `<=`, `<` and equations, and the tactic `omega`.
//!
//! The hypotheses become facts `sum <= sum`. A fact about at most one product on each side is also an edge of a graph,
//! `from <= to + weight`, and shortest ways through it give new facts. Each fact has a proof by the lemmas of
//! `BigUInt.taut`. Statements about `BigInt` go to `integers.rs`.

use crate::arith::{Arith, Mono, Poly};
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Fast, Name, Res, Span, Term, sym};
use std::rc::Rc;

const LAWS: [Name; 19] = [
    sym::ZERO_LE,
    sym::LE_REFL,
    sym::LE_TRANS,
    sym::LE_ANTISYM,
    sym::LE_ADD_RIGHT,
    sym::LE_ADD_BOTH,
    sym::LE_ADD_CANCEL_RIGHT,
    sym::LE_ADD_INTRO_RIGHT,
    sym::LE_SUCC_ZERO_FALSE,
    sym::LE_SUCC_SELF_FALSE,
    sym::LE_TO_BLE,
    sym::BLE_TO_LE,
    sym::BLE_FALSE_TO_LE_SUCC,
    sym::LE_SUCC_TO_BLE_FALSE,
    sym::BLT_FALSE_TO_LE,
    sym::LE_TO_BLT_FALSE,
    sym::BEQ_TO_EQ,
    sym::EQ_TO_BEQ,
    sym::LE_TRANSPORT,
];

/// With more nodes than this, the graph is not completed.
const MAX_NODES: usize = 24;
/// How deep conjunctions in a hypothesis are read.
const MAX_NESTING: u32 = 4;

/// A statement about numbers. `truth` is the answer of the test, and with `flipped` it stands on the left.
#[derive(Clone, Copy)]
pub(crate) enum Fact {
    True,
    False,
    AtMost(Term, Term),
    Less(Term, Term),
    TestAtMost { a: Term, b: Term, truth: bool, flipped: bool },
    TestLess { a: Term, b: Term, truth: bool, flipped: bool },
    TestEqual { a: Term, b: Term, flipped: bool },
    Equal(Term, Term),
}

impl Elab {
    fn has_order_laws(&self) -> bool {
        self.has_sum_laws() && self.has_all(&LAWS)
    }

    /// The proof of `goal` by arithmetic from the hypotheses. `written` is for the tactic in a proof, which also tries a
    /// way with larger proofs. The search does without it, because functions with `termination_by` compute with the
    /// proofs that it finds.
    ///
    /// The caller adds the text of the goal to the error `T071`.
    pub fn omega(&mut self, ctx: Ctx, goal: Term, written: bool, at: Span) -> Res<Term> {
        if let Some(proof) = self.omega_proof(ctx, goal)? {
            return Ok(proof);
        }
        if written && let Some(proof) = self.int_proof(ctx, goal)? {
            return Ok(proof);
        }
        let place = self.at(at);
        if !self.has_order_laws() && !(self.is_about_integers(ctx, goal)? && !self.has_sum_laws()) {
            let message = match self.undeclared(&LAWS).filter(|_| self.has_sum_laws()) {
                Some(names) => format!("'omega' requires BigUInt ordering rules (import BigUInt.*); missing: {names}"),
                None => "'omega' requires BigUInt algebra rules (import BigUInt.*)".into(),
            };
            return Err(Diag::new("T070", message, place));
        }
        Err(Diag::new("T071", "'omega' could not prove goal:", place))
    }

    /// The proof of `target` from the hypotheses, if linear arithmetic gives one.
    pub fn omega_proof(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        if let Some(proof) = self.farkas_proof(ctx, target)? {
            return Ok(Some(proof));
        }
        if self.has_order_laws() { self.order_proof(ctx, target, true) } else { Ok(None) }
    }

    /// What `t` says about numbers. `Lt(a, b)` and the tests are recognized before they are computed, and where a test
    /// was computed for one step.
    pub(crate) fn read_fact(&mut self, ctx: Ctx, t: Term) -> Res<Option<Fact>> {
        if let Some(fact) = self.read_folded(ctx, t)? {
            return Ok(Some(fact));
        }
        let norm = self.normalize(ctx, t)?;
        if self.k.terms.same(norm, t) { Ok(None) } else { self.read_folded(ctx, norm) }
    }

    fn read_folded(&mut self, ctx: Ctx, t: Term) -> Res<Option<Fact>> {
        let (head, args) = self.split(t);
        Ok(match (self.view(head), &args[..]) {
            (View::Ind(sym::TRUE), _) => Some(Fact::True),
            (View::Ind(sym::FALSE), _) => Some(Fact::False),
            (View::Ind(sym::LE), &[a, b]) => Some(Fact::AtMost(a, b)),
            (View::Const(sym::LT), &[a, b]) => Some(Fact::Less(a, b)),
            (View::Ind(sym::EQ), &[ty, a, b]) => {
                let ty = self.normalize(ctx, ty)?;
                match self.view(ty) {
                    View::Ind(sym::BIG_UINT) => Some(Fact::Equal(a, b)),
                    View::Ind(sym::BOOL) => self.read_test(a, b, false).or_else(|| self.read_test(b, a, true)),
                    _ => None,
                }
            }
            _ => None,
        })
    }

    fn read_test(&mut self, test: Term, answer: Term, flipped: bool) -> Option<Fact> {
        let truth = self.truth(answer)?;
        let (head, args) = self.split(test);
        if let &[a, b] = &args[..] {
            match self.function_name(head) {
                Some(sym::BLE) => return Some(Fact::TestAtMost { a, b, truth, flipped }),
                Some(sym::BLT) => return Some(Fact::TestLess { a, b, truth, flipped }),
                Some(sym::BEQ) if truth => return Some(Fact::TestEqual { a, b, flipped }),
                _ => {}
            }
        }
        // `ble(Succ(a), b)` computes to `b match { case Zero => false; case Succ(p) => ble(a, p) }`.
        let View::Match(m) = self.view(test) else { return None };
        if m.ind != sym::BIG_UINT || m.num_params != 0 || m.num_branches != 2 {
            return None;
        }
        let (zero, next) = (self.k.terms.branch(m, 0), self.k.terms.branch(m, 1));
        if zero.ctor != sym::ZERO || self.truth(zero.body) != Some(false) || next.ctor != sym::SUCC || next.arity != 1 {
            return None;
        }
        let (head, args) = self.split(next.body);
        match args[..] {
            [a, p] if self.function_name(head) == Some(sym::BLE) && matches!(self.view(p), View::Var(0)) && !self.mentions_var(a, 0) => {
                let a = self.shift(a, -1);
                Some(Fact::TestAtMost { a: self.succ(a), b: m.scrutinee, truth, flipped })
            }
            _ => None,
        }
    }

    /// `beq(a, b) === false`, with either side first.
    pub(crate) fn read_unequal(&self, t: Term) -> Option<(Term, Term, bool)> {
        let (head, args) = self.split(t);
        let (View::Ind(sym::EQ), &[_, l, r]) = (self.view(head), &args[..]) else { return None };
        [(l, r, false), (r, l, true)].into_iter().find_map(|(test, answer, flipped)| {
            let (head, args) = self.split(test);
            match args[..] {
                [a, b] if self.function_name(head) == Some(sym::BEQ) && self.truth(answer) == Some(false) => Some((a, b, flipped)),
                _ => None,
            }
        })
    }

    pub(crate) fn bool_term(&mut self, truth: bool) -> Term {
        self.ctor(sym::BOOL, if truth { sym::TRUE } else { sym::FALSE })
    }

    /// The proof of `answer === test(a, b)` if `flipped`, from that of `test(a, b) === answer`.
    pub(crate) fn test_shown(&mut self, flipped: bool, test: Name, [a, b]: [Term; 2], proof: Term) -> Term {
        if !flipped {
            return proof;
        }
        let (bool, test) = (self.ind(sym::BOOL), self.lemma(test, &[a, b]));
        self.turned(bool, test, proof)
    }

    /// The proof of `test(a, b) === answer`, from that of `answer === test(a, b)` if `flipped`.
    pub(crate) fn test_given(&mut self, flipped: bool, truth: bool, proof: Term) -> Term {
        if !flipped {
            return proof;
        }
        let (bool, answer) = (self.ind(sym::BOOL), self.bool_term(truth));
        self.turned(bool, answer, proof)
    }

    /// `P` in `Not(P)` as it is written.
    fn written_negation(&self, t: Term) -> Option<Term> {
        match self.view(t) {
            View::App(f, p) if matches!(self.view(f), View::Const(sym::NOT)) => Some(p),
            _ => None,
        }
    }

    fn order_proof(&mut self, ctx: Ctx, target: Term, decide: bool) -> Res<Option<Term>> {
        let norm = self.normalize(ctx, target)?;
        // `Not(P)`: assume `P`, as it is written if possible.
        if let Some(domain) = self.written_negation(target).or_else(|| self.negated(norm)) {
            let name = self.binder(norm);
            let (inner, no) = (self.push(ctx, name, domain), self.ind(sym::FALSE));
            let body = self.order_proof(inner, no, decide)?;
            return Ok(body.map(|b| self.lam(name, domain, b)));
        }
        let (head, args) = self.split(norm);
        match (self.view(head), &args[..]) {
            (View::Ind(sym::TRUE), _) => return Ok(Some(self.ctor(sym::TRUE, sym::INTRO))),
            (View::Ind(sym::AND), &[p, q]) => {
                let Some(left) = self.order_proof(ctx, p, decide)? else { return Ok(None) };
                let Some(right) = self.order_proof(ctx, q, decide)? else { return Ok(None) };
                return Ok(Some(self.ctor_apps(sym::AND, sym::INTRO, &[p, q, left, right])));
            }
            _ => {}
        }
        let mut solver = Solver::new(Arith::new(self, ctx));
        solver.read_context()?;
        if let Some(proof) = solver.contradiction()? {
            return Ok(Some(self.absurd(proof, target)));
        }
        if let Some(proof) = solver.prove(target)? {
            return Ok(Some(proof));
        }
        if decide { self.by_deciding(ctx, target) } else { Ok(None) }
    }

    /// Prove a comparison by looking at what its test gives. In the other case there has to be a contradiction.
    fn by_deciding(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        let Some(fact) = self.read_fact(ctx, target)? else { return Ok(None) };
        let (a, b, truth, flipped) = match fact {
            Fact::AtMost(a, b) => (a, b, true, false),
            Fact::Less(a, b) => (self.succ(a), b, true, false),
            Fact::TestAtMost { a, b, truth, flipped } => (a, b, truth, flipped),
            Fact::TestLess { a, b, truth, flipped } => (self.succ(a), b, truth, flipped),
            _ => return Ok(None),
        };
        let (bool, no, test) = (self.ind(sym::BOOL), self.ind(sym::FALSE), self.lemma(sym::BLE, &[a, b]));
        let under = self.shift(target, 1);
        // Refute the other answer.
        let other = self.bool_term(!truth);
        let assumed = self.equal(bool, test, other);
        let inner = self.push(ctx, sym::WILD, assumed);
        let Some(proof) = self.order_proof(inner, no, false)? else { return Ok(None) };
        let refuted = self.absurd(proof, under);
        let refuted = self.k.terms.lam(assumed, refuted);
        let answer = self.bool_term(truth);
        let assumed = self.equal(bool, test, answer);
        let (v, own) = (self.var(0), [self.shift(a, 1), self.shift(b, 1)]);
        let shown = match fact {
            Fact::AtMost(..) => self.lemma(sym::BLE_TO_LE, &[own[0], own[1], v]),
            _ => self.test_shown(flipped, sym::BLE, own, v),
        };
        let shown = self.k.terms.lam(assumed, shown);
        let (own_test, own_answer) = (self.shift(test, 1), self.var(0));
        let domain = self.equal(bool, own_test, own_answer);
        let goal = self.shift(target, 2);
        let goal = self.k.terms.pi(domain, goal);
        let motive = self.k.terms.lam(bool, goal);
        let (yes, no) = if truth { (shown, refuted) } else { (refuted, shown) };
        let cases = self.k.terms.match_(sym::BOOL, &[], motive, test, &[(sym::TRUE, 0, yes), (sym::FALSE, 0, no)]);
        let refl = self.eq_refl(bool, test);
        Ok(Some(self.app(cases, refl)))
    }
}

/// `left <= right`
#[derive(Clone)]
struct AtMost {
    left: Rc<Poly>,
    right: Rc<Poly>,
    proof: Term,
}

/// `from <= to + weight`, or `from - weight <= to` if the weight is negative. Both are numbers of nodes.
#[derive(Clone, Copy)]
struct Edge {
    from: usize,
    to: usize,
    weight: i64,
    proof: Term,
}

/// The node for the number 0.
const ZERO: usize = 0;

struct Solver<'e> {
    a: Arith<'e>,
    facts: Vec<AtMost>,
    /// `P` with a proof of `Not(P)`.
    negated: Vec<(Term, Term)>,
    /// For each node the product that it stands for.
    nodes: Vec<Poly>,
    numbers: std::collections::HashMap<Mono, usize>,
    edges: Vec<Edge>,
    edge_of: Fast<(usize, usize), usize>,
    contradiction: Option<Term>,
}

/// What occurs only in `p`, only in `q`, and in both.
fn compare(p: &Poly, q: &Poly) -> (Poly, Poly, Poly) {
    let common = p.constant.min(q.constant);
    let (mut left, mut both, mut right) = (vec![], vec![], q.monos.clone());
    for m in &p.monos {
        match right.iter().position(|n| n == m) {
            Some(i) => both.push(right.remove(i)),
            None => left.push(m.clone()),
        }
    }
    let of = |constant, monos| Poly::sorted(constant, monos);
    (of(p.constant - common, left), of(q.constant - common, right), of(common, both))
}

impl<'e> Solver<'e> {
    fn new(a: Arith<'e>) -> Solver<'e> {
        Solver {
            a,
            facts: vec![],
            negated: vec![],
            nodes: vec![Poly::default()],
            numbers: Default::default(),
            edges: vec![],
            edge_of: Default::default(),
            contradiction: None,
        }
    }

    fn lemma(&mut self, name: Name, args: &[Term]) -> Term {
        self.a.e.lemma(name, args)
    }

    fn term(&mut self, p: &Poly) -> Term {
        self.a.term(p)
    }

    fn sum(&self, p: &Poly, q: &Poly) -> Poly {
        Poly::sorted(p.constant + q.constant, p.monos.iter().chain(&q.monos).cloned().collect())
    }

    fn node(&mut self, m: Option<&Mono>) -> usize {
        let Some(m) = m else { return ZERO };
        if let Some(&n) = self.numbers.get(m) {
            return n;
        }
        self.nodes.push(Poly { constant: 0, monos: vec![m.clone()] });
        self.numbers.insert(m.clone(), self.nodes.len() - 1);
        self.nodes.len() - 1
    }

    fn edge(&self, from: usize, to: usize) -> Option<Edge> {
        self.edge_of.get(&(from, to)).map(|&i| self.edges[i])
    }

    /// From a proof of `a <= b` one of `a2 <= b2`, where the sides are the same sums.
    fn transport(&mut self, [a, a2]: [Term; 2], [b, b2]: [Term; 2], proof: Term) -> Res<Option<Term>> {
        if a == a2 && b == b2 {
            return Ok(Some(proof));
        }
        let Some(left) = self.a.prove(a, a2)? else { return Ok(None) };
        let Some(right) = self.a.prove(b, b2)? else { return Ok(None) };
        Ok(Some(self.lemma(sym::LE_TRANSPORT, &[a, a2, b, b2, left, right, proof])))
    }

    /// The same between sums.
    fn restate(&mut self, [a, a2]: [&Poly; 2], [b, b2]: [&Poly; 2], proof: Term) -> Res<Option<Term>> {
        let [a, a2, b, b2] = [a, a2, b, b2].map(|p| self.term(p));
        self.transport([a, a2], [b, b2], proof)
    }

    /// The proof of `a + c <= b + c` as sums, from that of `a <= b`.
    fn add_both(&mut self, a: &Poly, b: &Poly, c: &Poly, proof: Term) -> Res<(Poly, Poly, Option<Term>)> {
        let (left, right) = (self.sum(a, c), self.sum(b, c));
        if c.is_zero() {
            return Ok((left, right, Some(proof)));
        }
        let [a, b, c] = [a, b, c].map(|p| self.term(p));
        let more = self.lemma(sym::LE_ADD_RIGHT, &[a, b, c, proof]);
        let (l, r) = (self.a.add(a, c), self.a.add(b, c));
        let ends = [self.term(&left), self.term(&right)];
        let proof = self.transport([l, ends[0]], [r, ends[1]], more)?;
        Ok((left, right, proof))
    }

    /// The proof of `p <= whole`, where `whole` is `p + rest`.
    fn widen(&mut self, p: &Poly, rest: &Poly, whole: &Poly) -> Res<Option<Term>> {
        let [own, rest_term, whole] = [p, rest, whole].map(|p| self.term(p));
        if rest.is_zero() {
            let proof = self.lemma(sym::LE_REFL, &[own]);
            return self.transport([own, own], [own, whole], proof);
        }
        let proof = self.lemma(sym::LE_ADD_INTRO_RIGHT, &[own, rest_term]);
        let sum = self.a.add(own, rest_term);
        self.transport([own, own], [sum, whole], proof)
    }

    fn trans(&mut self, [a, b, c]: [&Poly; 3], first: Term, second: Term) -> Term {
        let [a, b, c] = [a, b, c].map(|p| self.term(p));
        self.lemma(sym::LE_TRANS, &[a, b, c, first, second])
    }

    /// `left <= right` without what is on both sides.
    fn cancel(&mut self, left: &Poly, right: &Poly, proof: Term) -> Res<AtMost> {
        let (l, r, common) = compare(left, right);
        if !common.is_zero() {
            let [a, b, c, from, to] = [&l, &r, &common, left, right].map(|p| self.term(p));
            let (x, y) = (self.a.add(a, c), self.a.add(b, c));
            if let Some(shown) = self.transport([from, x], [to, y], proof)? {
                let proof = self.lemma(sym::LE_ADD_CANCEL_RIGHT, &[a, b, c, shown]);
                return Ok(AtMost { left: l.into(), right: r.into(), proof });
            }
        }
        Ok(AtMost { left: left.clone().into(), right: right.clone().into(), proof })
    }

    /// Whether `fact` says that a positive number is at most zero.
    fn look(&mut self, fact: &AtMost) -> Res<()> {
        if self.contradiction.is_none() && fact.right.is_zero() && fact.left.constant >= 1 {
            let before = Poly { constant: fact.left.constant - 1, monos: fact.left.monos.clone() };
            let [before, left, zero] = [&before, &fact.left, &fact.right].map(|p| self.term(p));
            let next = self.a.e.succ(before);
            if let Some(proof) = self.transport([left, next], [zero, zero], fact.proof)? {
                self.contradiction = Some(self.lemma(sym::LE_SUCC_ZERO_FALSE, &[before, proof]));
            }
        }
        Ok(())
    }

    /// The sides of the inequality that an edge stands for.
    fn ends(&self, from: usize, to: usize, weight: i64) -> (Poly, Poly) {
        let (mut left, mut right) = (self.nodes[from].clone(), self.nodes[to].clone());
        if weight >= 0 { right.constant += weight } else { left.constant -= weight }
        (left, right)
    }

    /// Whether the edge is new or better than the one before.
    fn add_edge(&mut self, edge: Edge) -> bool {
        // A node is never less than itself: `look` has found the contradiction already.
        if edge.from == edge.to {
            return false;
        }
        match self.edge_of.get(&(edge.from, edge.to)) {
            Some(&i) if self.edges[i].weight <= edge.weight => return false,
            Some(&i) => self.edges[i] = edge,
            None => {
                self.edge_of.insert((edge.from, edge.to), self.edges.len());
                self.edges.push(edge);
            }
        }
        true
    }

    /// Learn `left <= right` from a hypothesis.
    fn learn(&mut self, left: Term, right: Term, proof: Term) -> Res<()> {
        let ((p, _), (q, _)) = (self.a.normalize(left)?, self.a.normalize(right)?);
        let ends = [self.term(&p), self.term(&q)];
        let proof = self.transport([left, ends[0]], [right, ends[1]], proof)?.expect("a term equals its normal form");
        let fact = self.cancel(&p, &q, proof)?;
        self.look(&fact)?;
        if self.contradiction.is_some() {
            return Ok(());
        }
        self.facts.push(fact.clone());
        let AtMost { left, right, proof } = fact;
        if right.monos.len() > 1 || left.monos.is_empty() && right.monos.is_empty() {
            return Ok(());
        }
        let to = self.node(right.monos.first());
        let weight = right.constant - left.constant;
        if left.monos.len() <= 1 {
            let from = self.node(left.monos.first());
            return self.edge_from(from, to, weight, &left, &right, proof);
        }
        // Each product on the left is at most the whole sum.
        for i in 0..left.monos.len() {
            let mut rest = left.monos.clone();
            let part = Poly { constant: left.constant, monos: vec![rest.remove(i)] };
            let rest = Poly { constant: 0, monos: rest };
            if let Some(step) = self.widen(&part, &rest, &left)? {
                let proof = self.trans([&part, &left, &right], step, proof);
                let from = self.node(part.monos.first());
                self.edge_from(from, to, weight, &part, &right, proof)?;
            }
        }
        Ok(())
    }

    fn edge_from(&mut self, from: usize, to: usize, weight: i64, left: &Poly, right: &Poly, proof: Term) -> Res<()> {
        let fact = self.cancel(left, right, proof)?;
        self.look(&fact)?;
        let (l, r) = self.ends(from, to, weight);
        if let Some(proof) = self.restate([&fact.left, &l], [&fact.right, &r], fact.proof)? {
            self.add_edge(Edge { from, to, weight, proof });
        }
        Ok(())
    }

    /// The way along two edges.
    fn compose(&mut self, first: Edge, second: Edge) -> Res<Option<Edge>> {
        let ((l1, r1), (l2, r2)) = (self.ends(first.from, first.to, first.weight), self.ends(second.from, second.to, second.weight));
        let middle = r1.constant.max(l2.constant);
        let (pad1, pad2) = (Poly::constant(middle - r1.constant), Poly::constant(middle - l2.constant));
        let (left, between, proof1) = self.add_both(&l1, &r1, &pad1, first.proof)?;
        let (_, right, proof2) = self.add_both(&l2, &r2, &pad2, second.proof)?;
        let (Some(proof1), Some(proof2)) = (proof1, proof2) else { return Ok(None) };
        let proof = self.trans([&left, &between, &right], proof1, proof2);
        let fact = self.cancel(&left, &right, proof)?;
        self.look(&fact)?;
        let (from, to, weight) = (first.from, second.to, first.weight + second.weight);
        if from == to {
            return Ok(None);
        }
        let (l, r) = self.ends(from, to, weight);
        let proof = self.restate([&fact.left, &l], [&fact.right, &r], fact.proof)?;
        Ok(proof.map(|proof| Edge { from, to, weight, proof }))
    }

    /// Learn from `proof`, which proves `ty`.
    fn assume(&mut self, proof: Term, ty: Term, depth: u32) -> Res<()> {
        if depth == 0 || self.contradiction.is_some() {
            return Ok(());
        }
        if let Some(p) = self.a.e.written_negation(ty) {
            self.negated.push((p, proof));
            return Ok(());
        }
        let ctx = self.a.ctx;
        let Some(fact) = self.a.e.read_fact(ctx, ty)? else {
            let norm = self.a.e.normalize(ctx, ty)?;
            let (head, args) = self.a.e.split(norm);
            if let (View::Ind(sym::AND), &[p, q]) = (self.a.e.view(head), &args[..]) {
                let (left, right) = (self.a.e.and_left(p, q, proof), self.a.e.and_right(p, q, proof));
                self.assume(left, p, depth - 1)?;
                self.assume(right, q, depth - 1)?;
            } else if let Some(p) = self.a.e.negated(norm) {
                self.negated.push((p, proof));
            }
            return Ok(());
        };
        match fact {
            Fact::True => Ok(()),
            Fact::False => {
                self.contradiction = Some(proof);
                Ok(())
            }
            Fact::Equal(a, b) => self.learn_equal(a, b, proof),
            Fact::TestEqual { a, b, flipped } => {
                let proof = self.a.e.test_given(flipped, true, proof);
                let proof = self.lemma(sym::BEQ_TO_EQ, &[a, b, proof]);
                self.learn_equal(a, b, proof)
            }
            Fact::AtMost(a, b) => self.learn(a, b, proof),
            _ => {
                let (a, b, proof) = self.a.e.at_most_of(fact, proof);
                self.learn(a, b, proof)
            }
        }
    }

    fn learn_equal(&mut self, a: Term, b: Term, proof: Term) -> Res<()> {
        let (same, refl) = (self.a.refl(a), self.lemma(sym::LE_REFL, &[a]));
        let up = self.lemma(sym::LE_TRANSPORT, &[a, a, a, b, same, proof, refl]);
        let down = self.lemma(sym::LE_TRANSPORT, &[a, b, a, a, proof, same, refl]);
        self.learn(a, b, up)?;
        self.learn(b, a, down)
    }

    fn read_context(&mut self) -> Res<()> {
        for i in 0..self.a.e.depth(self.a.ctx) {
            let ty = self.a.e.type_of_var(self.a.ctx, i).expect("a variable");
            let v = self.a.e.var(i);
            self.assume(v, ty, MAX_NESTING)?;
        }
        self.complete()
    }

    /// Find the shortest ways between all nodes.
    fn complete(&mut self) -> Res<()> {
        if self.contradiction.is_some() {
            return Ok(());
        }
        let count = self.nodes.len();
        for n in 1..count {
            let node = self.nodes[n].clone();
            let t = self.term(&node);
            let proof = self.lemma(sym::ZERO_LE, &[t]);
            self.add_edge(Edge { from: ZERO, to: n, weight: 0, proof });
        }
        if count > MAX_NODES {
            return Ok(());
        }
        for middle in 0..count {
            for from in 0..count {
                let Some(first) = self.edge(from, middle) else { continue };
                for to in 0..count {
                    let Some(second) = self.edge(middle, to) else { continue };
                    let weight = first.weight + second.weight;
                    let better = if from == to { weight < 0 } else { self.edge(from, to).is_none_or(|e| weight < e.weight) };
                    if better {
                        if let Some(edge) = self.compose(first, second)? {
                            self.add_edge(edge);
                        }
                        if self.contradiction.is_some() {
                            return Ok(());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// A proof of `False` from the hypotheses.
    fn contradiction(&mut self) -> Res<Option<Term>> {
        for (p, no) in std::mem::take(&mut self.negated) {
            if self.contradiction.is_some() {
                break;
            }
            if let Some(proof) = self.prove(p)? {
                self.contradiction = Some(self.a.e.app(no, proof));
            }
        }
        Ok(self.contradiction)
    }

    fn prove(&mut self, target: Term) -> Res<Option<Term>> {
        let ctx = self.a.ctx;
        let norm = self.a.e.normalize(ctx, target)?;
        let (head, args) = self.a.e.split(norm);
        if let (View::Ind(sym::EQ), &[ty, a, b]) = (self.a.e.view(head), &args[..])
            && self.a.e.k.terms.same(a, b)
        {
            return Ok(Some(self.a.e.eq_refl(ty, a)));
        }
        let Some(fact) = self.a.e.read_fact(ctx, target)? else { return Ok(None) };
        Ok(match fact {
            Fact::True => Some(self.a.e.ctor(sym::TRUE, sym::INTRO)),
            Fact::False => self.contradiction,
            Fact::Equal(a, b) => self.prove_equal(a, b)?,
            Fact::TestEqual { a, b, flipped } => self.prove_equal(a, b)?.map(|proof| {
                let proof = self.lemma(sym::EQ_TO_BEQ, &[a, b, proof]);
                self.a.e.test_shown(flipped, sym::BEQ, [a, b], proof)
            }),
            _ => {
                let (a, b) = self.a.e.needed_for(fact);
                self.prove_at_most(a, b)?.map(|proof| self.a.e.shown_by(fact, proof))
            }
        })
    }

    fn prove_equal(&mut self, a: Term, b: Term) -> Res<Option<Term>> {
        if let Some(proof) = self.a.prove(a, b)? {
            return Ok(Some(proof));
        }
        let Some(up) = self.prove_at_most(a, b)? else { return Ok(None) };
        let Some(down) = self.prove_at_most(b, a)? else { return Ok(None) };
        Ok(Some(self.lemma(sym::LE_ANTISYM, &[a, b, up, down])))
    }

    fn prove_at_most(&mut self, a: Term, b: Term) -> Res<Option<Term>> {
        let ((p, _), (q, _)) = (self.a.normalize(a)?, self.a.normalize(b)?);
        let (left, right, common) = compare(&p, &q);
        let proof = if left.is_zero() {
            let right = self.term(&right);
            Some(self.lemma(sym::ZERO_LE, &[right]))
        } else {
            self.prove_reduced(&left, &right)?
        };
        let Some(proof) = proof else { return Ok(None) };
        let (l, r, proof) = self.add_both(&left, &right, &common, proof)?;
        let Some(proof) = proof else { return Ok(None) };
        let ends = [self.term(&l), self.term(&r)];
        self.transport([ends[0], a], [ends[1], b], proof)
    }

    /// Prove `left <= right`, which have nothing in common.
    fn prove_reduced(&mut self, left: &Poly, right: &Poly) -> Res<Option<Term>> {
        if left.monos.len() <= 1
            && right.monos.len() <= 1
            && let Some(proof) = self.prove_by_edge(left, right)?
        {
            return Ok(Some(proof));
        }
        for fact in self.facts.clone() {
            // `left <= fact.left <= fact.right <= right`
            let (extra, before, _) = compare(left, &fact.left);
            let (missing, after, _) = compare(&fact.right, right);
            if extra.is_zero()
                && missing.is_zero()
                && let Some(first) = self.widen(left, &before, &fact.left)?
                && let Some(last) = self.widen(&fact.right, &after, right)?
            {
                let proof = self.trans([left, &fact.left, &fact.right], first, fact.proof);
                return Ok(Some(self.trans([left, &fact.right, right], proof, last)));
            }
        }
        if left.monos.is_empty() { Ok(None) } else { self.prove_by_parts(left, right) }
    }

    fn prove_by_edge(&mut self, left: &Poly, right: &Poly) -> Res<Option<Term>> {
        let slack = right.constant - left.constant;
        let find = |s: &Self, p: &Poly| p.monos.first().map_or(Some(ZERO), |m| s.numbers.get(m).copied());
        let (Some(from), Some(to)) = (find(self, left), find(self, right)) else { return Ok(None) };
        if from == to {
            return if slack >= 0 { self.widen(left, &Poly::constant(slack), right) } else { Ok(None) };
        }
        let Some(edge) = self.edge(from, to).filter(|e| e.weight <= slack) else { return Ok(None) };
        let (l, r) = self.ends(from, to, edge.weight);
        self.loosen(&l, &r, edge.proof, left, right)
    }

    /// Prove `left <= right` from `proof: l <= r`, by adding a number to both sides and one to the right side, or taking
    /// one from the left side. `right` may have more products.
    fn loosen(&mut self, l: &Poly, r: &Poly, proof: Term, left: &Poly, right: &Poly) -> Res<Option<Term>> {
        let more = Poly::constant((left.constant - l.constant).max(0));
        let (l, r, proof) = self.add_both(l, r, &more, proof)?;
        let Some(mut proof) = proof else { return Ok(None) };
        let (missing, extra, _) = compare(&r, right);
        if !missing.is_zero() {
            return Ok(None);
        }
        if l.constant > left.constant {
            let Some(first) = self.widen(left, &Poly::constant(l.constant - left.constant), &l)? else { return Ok(None) };
            proof = self.trans([left, &l, &r], first, proof);
        }
        if !extra.is_zero() {
            let Some(last) = self.widen(&r, &extra, right)? else { return Ok(None) };
            proof = self.trans([left, &r, right], proof, last);
        }
        Ok(Some(proof))
    }

    /// Give each product on the left an edge to another one on the right, or to zero, and add them.
    fn prove_by_parts(&mut self, left: &Poly, right: &Poly) -> Res<Option<Term>> {
        let mut free: Vec<Option<usize>> = right.monos.iter().map(|m| self.numbers.get(m).copied()).collect();
        let mut sum: Option<(Poly, Poly, Term)> = None;
        let mut total = 0;
        for m in &left.monos {
            let Some(&from) = self.numbers.get(m) else { return Ok(None) };
            let to_part = free.iter().enumerate().filter_map(|(i, &to)| Some((Some(i), self.edge(from, to?)?)));
            let to_zero = self.edge(from, ZERO).map(|e| (None, e));
            let Some((used, edge)) = to_part.chain(to_zero).min_by_key(|(_, e)| e.weight) else { return Ok(None) };
            if let Some(i) = used {
                free.remove(i);
            }
            total += edge.weight;
            let (l, r) = self.ends(edge.from, edge.to, edge.weight);
            sum = Some(match sum {
                None => (l, r, edge.proof),
                Some((l0, r0, before)) => {
                    let (new_l, new_r) = (self.sum(&l0, &l), self.sum(&r0, &r));
                    let [a, b, c, d] = [&l0, &r0, &l, &r].map(|p| self.term(p));
                    let both = self.lemma(sym::LE_ADD_BOTH, &[a, b, c, d, before, edge.proof]);
                    let (x, y) = (self.a.add(a, c), self.a.add(b, d));
                    let ends = [self.term(&new_l), self.term(&new_r)];
                    let Some(proof) = self.transport([x, ends[0]], [y, ends[1]], both)? else { return Ok(None) };
                    (new_l, new_r, proof)
                }
            });
        }
        if total > right.constant - left.constant {
            return Ok(None);
        }
        let (l, r, proof) = sum.expect("a product on the left");
        self.loosen(&l, &r, proof, left, right)
    }
}

impl Elab {
    /// The numbers `a` and `b` for which a proof of `a <= b` shows an order fact.
    pub(crate) fn needed_for(&mut self, fact: Fact) -> (Term, Term) {
        match fact {
            Fact::AtMost(a, b) | Fact::TestAtMost { a, b, truth: true, .. } => (a, b),
            Fact::Less(a, b) | Fact::TestLess { a, b, truth: true, .. } => (self.succ(a), b),
            Fact::TestAtMost { a, b, truth: false, .. } => (self.succ(b), a),
            Fact::TestLess { a, b, truth: false, .. } => (b, a),
            _ => unreachable!("not about the order"),
        }
    }

    /// The proof of an order fact from that of what [`Elab::needed_for`] gives.
    pub(crate) fn shown_by(&mut self, fact: Fact, proof: Term) -> Term {
        match fact {
            Fact::AtMost(..) => proof,
            Fact::Less(a, b) => {
                let a = self.succ(a);
                self.lemma(sym::LE_TO_BLE, &[a, b, proof])
            }
            Fact::TestAtMost { a, b, truth, flipped } => {
                let proof = self.lemma(if truth { sym::LE_TO_BLE } else { sym::LE_SUCC_TO_BLE_FALSE }, &[a, b, proof]);
                self.test_shown(flipped, sym::BLE, [a, b], proof)
            }
            Fact::TestLess { a, b, truth: true, flipped } => {
                let a = self.succ(a);
                let proof = self.lemma(sym::LE_TO_BLE, &[a, b, proof]);
                self.test_shown(flipped, sym::BLE, [a, b], proof)
            }
            Fact::TestLess { a, b, truth: false, flipped } => {
                let proof = self.lemma(sym::LE_TO_BLT_FALSE, &[a, b, proof]);
                self.test_shown(flipped, sym::BLT, [a, b], proof)
            }
            _ => unreachable!("not about the order"),
        }
    }

    /// What the proof of an order fact gives: `a`, `b` and a proof of `a <= b`.
    pub(crate) fn at_most_of(&mut self, fact: Fact, proof: Term) -> (Term, Term, Term) {
        let (x, y) = self.needed_for(fact);
        let (rule, a, b, proof) = match fact {
            Fact::AtMost(..) => return (x, y, proof),
            Fact::Less(..) => (sym::BLE_TO_LE, x, y, proof),
            Fact::TestAtMost { a, b, truth, flipped } => {
                (if truth { sym::BLE_TO_LE } else { sym::BLE_FALSE_TO_LE_SUCC }, a, b, self.test_given(flipped, truth, proof))
            }
            Fact::TestLess { truth: true, flipped, .. } => (sym::BLE_TO_LE, x, y, self.test_given(flipped, true, proof)),
            Fact::TestLess { a, b, truth: false, flipped } => (sym::BLT_FALSE_TO_LE, a, b, self.test_given(flipped, false, proof)),
            _ => unreachable!("not about the order"),
        };
        (x, y, self.lemma(rule, &[a, b, proof]))
    }
}
