//! Proves facts about `BigUInt` by proving them about `BigInt`.
//!
//! The hypotheses and the goal are carried over with the lemmas `bigUIntBig…` of `BigUInt.taut`. Subtraction and
//! inequalities (`!==`) split the proof into two cases each. `integers.rs` proves the cases.

use crate::omega::Fact;
use crate::terms::View;
use crate::{Ctx, Elab, Fail, Fast, Name, Res, Term, sym};
use num_bigint::BigInt;
use tautic_kernel::term::op;

const LEMMAS: [Name; 22] = [
    sym::BIG_UINT_TO_BIG_INT,
    sym::BIG_PLUS,
    sym::BIG_TIMES,
    sym::BIG_SUCC,
    sym::BIG_NON_NEGATIVE,
    sym::BIG_LE,
    sym::BIG_LE_BACK,
    sym::BIG_NOT_LE,
    sym::BIG_EQ,
    sym::BIG_EQ_BACK,
    sym::BIG_DIFFERS,
    sym::BEQ_FALSE_TO_DIFFERS,
    sym::DIFFERS_TO_BEQ_FALSE,
    sym::BIG_MINUS,
    sym::LE_TO_BLE,
    sym::BLE_TO_LE,
    sym::LE_SUCC_TO_BLE_FALSE,
    sym::LE_TO_BLT_FALSE,
    sym::BLE_FALSE_TO_LE_SUCC,
    sym::BLT_FALSE_TO_LE,
    sym::EQ_TO_BEQ,
    sym::BEQ_TO_EQ,
];

/// Every case doubles the work.
const MAX_SPLITS: usize = 5;
/// A numeral takes one step for each unit.
const MAX_NUMERAL: i64 = 2000;
/// How deep conjunctions in a hypothesis are read.
const MAX_NESTING: u32 = 4;

/// The integer for the number `term`, multiplied out, and a proof that `bigUIntToBigInt(term)` equals it.
#[derive(Clone, Copy)]
struct Image {
    term: Term,
    value: Term,
    proof: Term,
}

/// The value of the difference `a - b` in one case.
#[derive(Clone, Copy)]
struct Known {
    image: Image,
    a: Term,
    b: Term,
}

enum Stop {
    TooLarge,
    /// The value of `term`, which is `a - b`, depends on which of them is larger.
    Subtraction { term: Term, a: Image, b: Image },
    Fail(Fail),
}

impl<E: Into<Fail>> From<E> for Stop {
    fn from(e: E) -> Stop {
        Stop::Fail(e.into())
    }
}

type Try<T> = Result<T, Stop>;

/// `proof` proves `left or right`.
#[derive(Clone, Copy)]
struct Split {
    left: Term,
    right: Term,
    proof: Term,
}

/// How the goal follows from what is proved about integers.
enum Back {
    Same,
    Order(Fact, Image, Image),
    Equal(Image, Image),
    TestEqual(Term, Term, bool, Image, Image),
}

impl Elab {
    /// The proof of `target` by way of `BigInt`, or nothing where the lemmas are not imported.
    pub fn int_proof(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        if !self.has_all(&LEMMAS) || self.inductive(sym::OR).is_none() {
            return Ok(None);
        }
        let proof = match self.carry(ctx, target) {
            Ok(proof) => proof,
            Err(Stop::Fail(e)) => return Err(e),
            Err(_) => None,
        };
        self.if_checked(ctx, proof, target)
    }

    fn carry(&mut self, ctx: Ctx, target: Term) -> Try<Option<Term>> {
        let norm = self.normalize(ctx, target)?;
        if let Some(domain) = self.negated(norm) {
            let name = self.binder(norm);
            let (inner, no) = (self.push(ctx, name, domain), self.ind(sym::FALSE));
            let body = self.carry(inner, no)?;
            return Ok(body.map(|b| self.lam(name, domain, b)));
        }
        let (head, args) = self.split(norm);
        if let (View::Ind(sym::AND), &[p, q]) = (self.view(head), &args[..]) {
            let Some(left) = self.carry(ctx, p)? else { return Ok(None) };
            let Some(right) = self.carry(ctx, q)? else { return Ok(None) };
            return Ok(Some(self.ctor_apps(sym::AND, sym::INTRO, &[p, q, left, right])));
        }
        if let Some((a, b, flipped)) = self.read_unequal(norm) {
            let (number, no) = (self.ind(sym::BIG_UINT), self.ind(sym::FALSE));
            let equal = self.equal(number, a, b);
            let differ = self.k.terms.pi(equal, no);
            let Some(proof) = self.carry(ctx, differ)? else { return Ok(None) };
            let proof = self.lemma(sym::DIFFERS_TO_BEQ_FALSE, &[a, b, proof]);
            return Ok(Some(self.test_shown(flipped, sym::BEQ, [a, b], proof)));
        }
        self.translate(ctx, target, norm, vec![])
    }

    fn holds(&mut self, o: u32, a: Term, b: Term) -> Term {
        let (bool, yes, test) = (self.ind(sym::BOOL), self.bool_term(true), self.k.terms.op(o, &[a, b]));
        self.equal(bool, test, yes)
    }

    fn about(&mut self, lemma: Name, a: Image, b: Image, more: &[Term]) -> Term {
        let args = [&[a.term, b.term, a.value, b.value, a.proof, b.proof], more].concat();
        self.lemma(lemma, &args)
    }

    fn shift_image(&mut self, i: Image) -> Image {
        Image { term: self.shift(i.term, 1), value: self.shift(i.value, 1), proof: self.shift(i.proof, 1) }
    }

    /// `known` holds the differences whose value is known in this case.
    fn translate(&mut self, ctx: Ctx, target: Term, norm: Term, known: Vec<Known>) -> Try<Option<Term>> {
        let attempt = Translation { e: self, ctx, known: &known, facts: vec![], splits: vec![], images: Default::default() }.prove(target, norm);
        let (term, a, b) = match attempt {
            Err(Stop::Subtraction { term, a, b }) => (term, a, b),
            other => return other,
        };
        if known.len() >= MAX_SPLITS {
            return Ok(None);
        }
        let (int, zero, minus) = (self.k.terms.int_type(), self.int(&BigInt::ZERO), self.k.terms.op(op::SUB, &[a.value, b.value]));
        let own = self.lemma(sym::BIG_UINT_TO_BIG_INT, &[term]);
        let enough = (self.holds(op::LE, b.value, a.value), minus);
        let too_small = (self.holds(op::LT, a.value, b.value), zero);
        let (mut sides, mut proofs) = (vec![], vec![]);
        for (order, value) in [enough, too_small] {
            let equation = self.equal(int, own, value);
            let both = self.ind_apps(sym::AND, &[order, equation]);
            let v = self.var(0);
            let (p, q) = (self.shift(order, 1), self.shift(equation, 1));
            let image = Image { term: self.shift(term, 1), value: self.shift(value, 1), proof: self.and_right(p, q, v) };
            let mut now = vec![Known { image, a: self.shift(a.term, 1), b: self.shift(b.term, 1) }];
            for k in &known {
                now.push(Known { image: self.shift_image(k.image), a: self.shift(k.a, 1), b: self.shift(k.b, 1) });
            }
            let inner = self.push(ctx, sym::WILD, both);
            let (target, norm) = (self.shift(target, 1), self.shift(norm, 1));
            let Some(proof) = self.translate(inner, target, norm, now)? else { return Ok(None) };
            sides.push(both);
            proofs.push(proof);
        }
        let proof = self.about(sym::BIG_MINUS, a, b, &[]);
        Ok(Some(self.either([sides[0], sides[1]], target, proof, [proofs[0], proofs[1]])))
    }

    /// Prove `target` from a proof of `p or q` and proofs of it for both cases.
    fn either(&mut self, [p, q]: [Term; 2], target: Term, proof: Term, [left, right]: [Term; 2]) -> Term {
        let (domain, goal) = (self.ind_apps(sym::OR, &[p, q]), self.shift(target, 1));
        let motive = self.k.terms.lam(domain, goal);
        self.k.terms.match_(sym::OR, &[p, q], motive, proof, &[(sym::INL, 1, left), (sym::INR, 1, right)])
    }

    /// Prove `needed` for each combination of cases. `facts` are statements with their proofs.
    fn cases(&mut self, ctx: Ctx, splits: &[Split], facts: &[(Term, Term)], needed: Term) -> Res<Option<Term>> {
        let Some((first, rest)) = splits.split_first() else {
            // Every fact becomes a hypothesis.
            let mut inner = ctx;
            let mut props = vec![];
            for (i, &(prop, _)) in facts.iter().enumerate() {
                props.push(self.shift(prop, i as i32));
                inner = self.push(inner, sym::WILD, props[i]);
            }
            let needed = self.shift(needed, facts.len() as i32);
            let Some(proof) = self.farkas_proof(inner, needed)? else { return Ok(None) };
            let function = props.iter().rev().fold(proof, |t, &p| self.k.terms.lam(p, t));
            let proofs: Vec<Term> = facts.iter().map(|f| f.1).collect();
            return Ok(Some(self.apps(function, &proofs)));
        };
        let rest: Vec<Split> = rest
            .iter()
            .map(|s| Split { left: self.shift(s.left, 1), right: self.shift(s.right, 1), proof: self.shift(s.proof, 1) })
            .collect();
        let facts: Vec<_> = facts.iter().map(|f| (self.shift(f.0, 1), self.shift(f.1, 1))).collect();
        let under = self.shift(needed, 1);
        let mut proofs = [needed; 2];
        for (proof, side) in proofs.iter_mut().zip([first.left, first.right]) {
            let inner = self.push(ctx, sym::WILD, side);
            let Some(found) = self.cases(inner, &rest, &facts, under)? else { return Ok(None) };
            *proof = found;
        }
        Ok(Some(self.either([first.left, first.right], needed, first.proof, proofs)))
    }
}

struct Translation<'e> {
    e: &'e mut Elab,
    ctx: Ctx,
    known: &'e [Known],
    facts: Vec<(Term, Term)>,
    splits: Vec<Split>,
    images: Fast<Term, Image>,
}

impl Translation<'_> {
    fn prove(mut self, target: Term, norm: Term) -> Try<Option<Term>> {
        let Some((needed, back)) = self.goal(target, norm)? else { return Ok(None) };
        for i in 0..self.e.depth(self.ctx) {
            let ty = self.e.type_of_var(self.ctx, i).expect("a variable");
            let v = self.e.var(i);
            self.assume(v, ty, MAX_NESTING)?;
        }
        // The parts of a difference are not negative.
        for k in self.known {
            self.image(k.a)?;
            self.image(k.b)?;
        }
        if self.splits.len() > MAX_SPLITS {
            return Ok(None);
        }
        let Some(proof) = self.e.cases(self.ctx, &self.splits, &self.facts, needed)? else { return Ok(None) };
        let e = self.e;
        Ok(Some(match back {
            Back::Same => proof,
            Back::Order(fact, x, y) => {
                let proof = e.about(sym::BIG_LE_BACK, x, y, &[proof]);
                e.shown_by(fact, proof)
            }
            Back::Equal(x, y) => e.about(sym::BIG_EQ_BACK, x, y, &[proof]),
            Back::TestEqual(a, b, flipped, x, y) => {
                let proof = e.about(sym::BIG_EQ_BACK, x, y, &[proof]);
                let proof = e.lemma(sym::EQ_TO_BEQ, &[a, b, proof]);
                e.test_shown(flipped, sym::BEQ, [a, b], proof)
            }
        }))
    }

    /// What has to be proved about integers.
    fn goal(&mut self, target: Term, norm: Term) -> Try<Option<(Term, Back)>> {
        if matches!(self.e.view(norm), View::Ind(sym::FALSE)) || self.e.is_about_integers(self.ctx, norm)? {
            return Ok(Some((norm, Back::Same)));
        }
        let Some(fact) = self.e.read_fact(self.ctx, target)? else { return Ok(None) };
        Ok(Some(match fact {
            Fact::True | Fact::False => return Ok(None),
            Fact::Equal(a, b) | Fact::TestEqual { a, b, .. } => {
                let (x, y) = (self.image(a)?, self.image(b)?);
                let back = if let Fact::TestEqual { flipped, .. } = fact { Back::TestEqual(a, b, flipped, x, y) } else { Back::Equal(x, y) };
                (self.equal(x, y), back)
            }
            _ => {
                let (a, b) = self.e.needed_for(fact);
                let (x, y) = (self.image(a)?, self.image(b)?);
                (self.e.holds(op::LE, x.value, y.value), Back::Order(fact, x, y))
            }
        }))
    }

    fn equal(&mut self, x: Image, y: Image) -> Term {
        let int = self.e.k.terms.int_type();
        self.e.equal(int, x.value, y.value)
    }

    /// Learn from a proof of `a <= b`.
    fn at_most(&mut self, a: Term, b: Term, proof: Term) -> Try<()> {
        let (x, y) = (self.image(a)?, self.image(b)?);
        let fact = (self.e.holds(op::LE, x.value, y.value), self.e.about(sym::BIG_LE, x, y, &[proof]));
        self.facts.push(fact);
        Ok(())
    }

    fn same(&mut self, a: Term, b: Term, proof: Term) -> Try<()> {
        let (x, y) = (self.image(a)?, self.image(b)?);
        let fact = (self.equal(x, y), self.e.about(sym::BIG_EQ, x, y, &[proof]));
        self.facts.push(fact);
        Ok(())
    }

    fn differ(&mut self, a: Term, b: Term, proof: Term) -> Try<()> {
        let (x, y) = (self.image(a)?, self.image(b)?);
        let (left, right) = (self.e.holds(op::LT, x.value, y.value), self.e.holds(op::LT, y.value, x.value));
        let proof = self.e.about(sym::BIG_DIFFERS, x, y, &[proof]);
        self.splits.push(Split { left, right, proof });
        Ok(())
    }

    /// Learn from a proof of `Not(a <= b)`.
    fn not_at_most(&mut self, a: Term, b: Term, proof: Term) -> Try<()> {
        let (x, y) = (self.image(a)?, self.image(b)?);
        let fact = (self.e.holds(op::LT, y.value, x.value), self.e.about(sym::BIG_NOT_LE, x, y, &[proof]));
        self.facts.push(fact);
        Ok(())
    }

    /// The same from a proof of `Not(ble(a, b) === true)`.
    fn not_test(&mut self, a: Term, b: Term, proof: Term) -> Try<()> {
        let e = &mut *self.e;
        let (domain, v) = (e.ind_apps(sym::LE, &[a, b]), e.var(0));
        let args = [e.shift(a, 1), e.shift(b, 1), v];
        let (test, no) = (e.lemma(sym::LE_TO_BLE, &args), e.shift(proof, 1));
        let body = e.app(no, test);
        let proof = e.k.terms.lam(domain, body);
        self.not_at_most(a, b, proof)
    }

    /// Carry over what `proof` proves, if it is about `BigUInt`.
    fn assume(&mut self, proof: Term, prop: Term, depth: u32) -> Try<()> {
        match self.e.read_fact(self.ctx, prop)? {
            Some(Fact::True | Fact::False) => return Ok(()),
            Some(Fact::Equal(a, b)) => return self.same(a, b, proof),
            Some(Fact::TestEqual { a, b, flipped }) => {
                let proof = self.e.test_given(flipped, true, proof);
                let proof = self.e.lemma(sym::BEQ_TO_EQ, &[a, b, proof]);
                return self.same(a, b, proof);
            }
            Some(fact) => {
                let (a, b, proof) = self.e.at_most_of(fact, proof);
                return self.at_most(a, b, proof);
            }
            None => {}
        }
        let norm = self.e.normalize(self.ctx, prop)?;
        if let Some(domain) = self.e.negated(norm) {
            return match self.e.read_fact(self.ctx, domain)? {
                Some(Fact::Equal(a, b)) => self.differ(a, b, proof),
                Some(Fact::AtMost(a, b)) => self.not_at_most(a, b, proof),
                Some(Fact::Less(a, b)) => {
                    let a = self.e.succ(a);
                    self.not_test(a, b, proof)
                }
                Some(Fact::TestAtMost { a, b, truth: true, flipped: false }) => self.not_test(a, b, proof),
                _ => Ok(()),
            };
        }
        let (head, args) = self.e.split(norm);
        if let (View::Ind(sym::AND), &[p, q]) = (self.e.view(head), &args[..])
            && depth > 0
        {
            let (left, right) = (self.e.and_left(p, q, proof), self.e.and_right(p, q, proof));
            self.assume(left, p, depth - 1)?;
            return self.assume(right, q, depth - 1);
        }
        if let Some((a, b, flipped)) = self.e.read_unequal(norm) {
            let proof = self.e.test_given(flipped, false, proof);
            let proof = self.e.lemma(sym::BEQ_FALSE_TO_DIFFERS, &[a, b, proof]);
            return self.differ(a, b, proof);
        }
        Ok(())
    }

    fn image(&mut self, term: Term) -> Try<Image> {
        if let Some(&known) = self.images.get(&term) {
            return Ok(known);
        }
        let image = self.find_image(term)?;
        self.images.insert(term, image);
        Ok(image)
    }

    fn literal(&mut self, term: Term, n: i64) -> Image {
        let (int, value) = (self.e.k.terms.int_type(), self.e.int(&n.into()));
        Image { term, value, proof: self.e.eq_refl(int, value) }
    }

    fn combine(&mut self, term: Term, o: u32, lemma: Name, x: Image, y: Image) -> Image {
        Image { term, value: self.e.k.terms.op(o, &[x.value, y.value]), proof: self.e.about(lemma, x, y, &[]) }
    }

    fn find_image(&mut self, term: Term) -> Try<Image> {
        let (count, rest) = self.e.peel(term);
        if count > MAX_NUMERAL {
            return Err(Stop::TooLarge);
        }
        if self.e.is_zero(rest) {
            return Ok(self.literal(term, count));
        }
        if count > 0 {
            let number = self.e.numeral(count);
            let (x, y) = (self.literal(number, count), self.image(rest)?);
            return Ok(self.combine(term, op::ADD, sym::BIG_PLUS, x, y));
        }
        let (head, args) = self.e.split(term);
        if let (View::Const(sym::BIG_UINT_LITERAL), &[digits]) = (self.e.view(head), &args[..])
            && let Some(n) = self.e.big_uint_value(term)
            && self.e.declared(sym::BIG_LITERAL)
        {
            return Ok(Image { term, value: self.e.int(&n), proof: self.e.lemma(sym::BIG_LITERAL, &[digits]) });
        }
        if let &[a, b] = &args[..] {
            if self.e.is_add(head) {
                let (x, y) = (self.image(a)?, self.image(b)?);
                return Ok(self.combine(term, op::ADD, sym::BIG_PLUS, x, y));
            }
            if self.e.is_mul(head) {
                let (x, y) = (self.image(a)?, self.image(b)?);
                return Ok(self.combine(term, op::MUL, sym::BIG_TIMES, x, y));
            }
        }
        let norm = self.e.normalize(self.ctx, term)?;
        if let (Some(sym::SUB), &[a, b]) = (self.e.function_name(head), &args[..]) {
            if let Some(known) = self.known.iter().find(|k| self.e.k.terms.same(k.image.term, norm)) {
                return Ok(Image { term, ..known.image });
            }
            let (a, b) = (self.image(a)?, self.image(b)?);
            return Err(Stop::Subtraction { term: norm, a, b });
        }
        if !self.e.k.terms.same(norm, term) {
            return Ok(Image { term, ..self.image(norm)? });
        }
        // Nothing is known about `term` but that it is not negative.
        let (int, value) = (self.e.k.terms.int_type(), self.e.lemma(sym::BIG_UINT_TO_BIG_INT, &[norm]));
        let zero = self.e.int(&BigInt::ZERO);
        let fact = (self.e.holds(op::LE, zero, value), self.e.lemma(sym::BIG_NON_NEGATIVE, &[norm]));
        if !self.facts.contains(&fact) {
            self.facts.push(fact);
        }
        Ok(Image { term, value, proof: self.e.eq_refl(int, value) })
    }
}
