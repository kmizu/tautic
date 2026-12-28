//! Certificates for linear arithmetic over `BigInt`. Both sides of a comparison are read as polynomials.
//! Each hypothesis is an expression that is at most zero or equal to zero, and the certificate adds them
//! with weights. The sum has to imply the goal.

use crate::check::Ctx;
use crate::eval::{Cell, V, Val};
use crate::term::{Node, PROP, Term, op, small};
use crate::{Kernel, Res, fail, policy};
use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;

/// A product with more terms than this is not multiplied out, and the certificate is refused.
const MAX_TERMS: usize = 4096;
const CODE: &str = "K035";

/// How often each term occurs in a product, in the order of the terms.
pub type Monomial = Vec<(Term, u32)>;

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Poly {
    pub constant: BigInt,
    /// No coefficient is zero.
    pub terms: BTreeMap<Monomial, BigInt>,
}

impl Poly {
    pub fn constant(n: BigInt) -> Poly {
        Poly { constant: n, terms: BTreeMap::new() }
    }

    /// A term about which nothing is known. It has no labels.
    pub fn atom(t: Term) -> Poly {
        Poly { constant: BigInt::ZERO, terms: BTreeMap::from([(vec![(t, 1)], BigInt::from(1))]) }
    }

    /// `self + factor * other`
    pub fn add(mut self, other: &Poly, factor: &BigInt) -> Poly {
        if factor.sign() == Sign::NoSign {
            return self;
        }
        self.constant += &other.constant * factor;
        for (m, k) in &other.terms {
            self.add_term(m.clone(), k * factor);
        }
        self
    }

    fn add_term(&mut self, m: Monomial, k: BigInt) {
        let sum = self.terms.remove(&m).unwrap_or_default() + k;
        if sum.sign() != Sign::NoSign {
            self.terms.insert(m, sum);
        }
    }

    pub fn minus(self, other: &Poly) -> Poly {
        self.add(other, &BigInt::from(-1))
    }

    pub fn plus_one(mut self) -> Poly {
        self.constant += 1;
        self
    }

    /// The product, unless it is too large.
    pub fn times(&self, other: &Poly) -> Option<Poly> {
        if self.terms.len() * other.terms.len() > MAX_TERMS {
            return None;
        }
        let mut product = Poly::constant(&self.constant * &other.constant);
        for (m, k) in &self.terms {
            product.add_term(m.clone(), k * &other.constant);
        }
        for (m, k) in &other.terms {
            product.add_term(m.clone(), k * &self.constant);
        }
        for (a, x) in &self.terms {
            for (b, y) in &other.terms {
                let mut both: BTreeMap<Term, u32> = a.iter().copied().collect();
                for &(t, n) in b {
                    *both.entry(t).or_default() += n;
                }
                product.add_term(both.into_iter().collect(), x * y);
            }
        }
        Some(product)
    }

    /// Whether `self <= 0` implies `goal <= 0`.
    fn implies(&self, goal: &Poly) -> bool {
        policy::linear_implication(
            self.terms.is_empty(),
            self.constant.sign() == Sign::Plus,
            self.terms == goal.terms,
            self.constant >= goal.constant,
        )
    }

    fn contradiction(&self) -> bool {
        policy::linear_implication(self.terms.is_empty(), self.constant.sign() == Sign::Plus, false, false)
    }
}

/// What a proposition says about numbers.
enum Fact {
    /// The expression is at most zero.
    AtMostZero(Poly),
    Equal(Poly, Poly),
    NotEqual(Poly, Poly),
}

impl Kernel {
    /// The type of a certificate, which is its goal.
    pub(crate) fn infer_farkas(&mut self, ctx: Ctx, n: Node) -> Res<Val> {
        if !self.primitive_eq() {
            return fail(CODE, "A certificate needs Eq[A: Type, x: A](y: A) with only Refl: Eq[A, x](x)");
        }
        let goal = self.terms.term_at(n.a as usize);
        if self.sort_of(ctx, goal)? != PROP {
            return fail(CODE, "The goal of a certificate must be a proposition");
        }
        let goal = self.delay(ctx.scope, goal);
        let (first, second) = self.terms.witnesses(n);
        let (_, g) = self.force(goal)?;
        let fact = if self.is_false(g) {
            None
        } else {
            match self.goal_fact(ctx, g)? {
                Some(fact) => Some(fact),
                None => return fail(CODE, "The goal of a certificate is not a statement about BigInt"),
            }
        };
        // Every proof must be checked, so a list that the goal does not need cannot be there.
        if !second.is_empty() && !matches!(fact, Some(Fact::Equal(..))) {
            return fail(CODE, "Only equality accepts a second list of proofs");
        }
        let sum = self.combine(ctx, &first)?;
        let implied = match fact {
            None => sum.contradiction(),
            Some(Fact::AtMostZero(goal)) => sum.implies(&goal),
            Some(Fact::NotEqual(l, r)) => sum.implies(&l.clone().minus(&r).plus_one()) || sum.implies(&r.minus(&l).plus_one()),
            Some(Fact::Equal(l, r)) => {
                let other = self.combine(ctx, &second)?;
                sum.implies(&l.clone().minus(&r)) && other.implies(&r.minus(&l))
            }
        };
        if implied { Ok(goal) } else { fail(CODE, "The certificate does not imply its goal") }
    }

    fn is_false(&self, c: Cell) -> bool {
        c.tag == V::Ind && c.a == self.known.false_ && c.len == 0
    }

    fn goal_fact(&mut self, ctx: Ctx, g: Cell) -> Res<Option<Fact>> {
        if g.tag != V::Pi {
            return self.fact(ctx.depth, g);
        }
        // `Not(Eq[BigInt, a](b))`
        let v = self.heap.var(ctx.depth);
        let result = self.open(g, v)?;
        if !self.is_false(self.heap.cell(result)) {
            return Ok(None);
        }
        let (_, domain) = self.force(Val(g.a))?;
        if !self.is_equality(domain) || self.force(self.heap.arg(domain, 0))?.1.tag != V::IntType {
            return Ok(None);
        }
        let both = self.both(ctx.depth, self.heap.arg(domain, 1), self.heap.arg(domain, 2))?;
        Ok(both.map(|(l, r)| Fact::NotEqual(l, r)))
    }

    fn is_equality(&self, c: Cell) -> bool {
        c.tag == V::Ind && c.a == self.known.eq && c.len == 3
    }

    /// What an equation of numbers, or of a comparison with `True` or `False`, says.
    fn fact(&mut self, depth: u32, c: Cell) -> Res<Option<Fact>> {
        if !self.is_equality(c) {
            return Ok(None);
        }
        let (_, ty) = self.force(self.heap.arg(c, 0))?;
        let (left, right) = (self.heap.arg(c, 1), self.heap.arg(c, 2));
        if ty.tag == V::IntType {
            return Ok(self.both(depth, left, right)?.map(|(l, r)| Fact::Equal(l, r)));
        }
        if ty.tag != V::Ind || ty.a != self.known.bool_ || ty.len != 0 {
            return Ok(None);
        }
        let (l, r) = (self.force(left)?.1, self.force(right)?.1);
        let Some((o, truth)) = self.comparison(l, r).or_else(|| self.comparison(r, l)) else { return Ok(None) };
        let (x, y) = (self.heap.op_arg(o, 0), self.heap.op_arg(o, 1));
        let Some((x, y)) = self.both(depth, x, y)? else { return Ok(None) };
        Ok(Some(match (o.b & 0xff, truth) {
            (op::EQ, true) => Fact::Equal(x, y),
            (op::EQ, false) => Fact::NotEqual(x, y),
            (op::LE, true) => Fact::AtMostZero(x.minus(&y)),
            (op::LE, false) => Fact::AtMostZero(y.minus(&x).plus_one()),
            (_, true) => Fact::AtMostZero(x.minus(&y).plus_one()),
            (_, false) => Fact::AtMostZero(y.minus(&x)),
        }))
    }

    /// If `o` is a comparison of numbers and `truth` is `True` or `False`: the comparison, and which one it is.
    fn comparison(&self, o: Cell, truth: Cell) -> Option<(Cell, bool)> {
        let k = self.known;
        let literal = truth.tag == V::Ctor && truth.a == k.bool_ && truth.len == 0 && (truth.b == k.true_ || truth.b == k.false_);
        let compares = o.tag == V::Op && o.len == 0 && matches!(o.b & 0xff, op::EQ | op::LE | op::LT);
        (literal && compares).then_some((o, truth.b == k.true_))
    }

    fn both(&mut self, depth: u32, x: Val, y: Val) -> Res<Option<(Poly, Poly)>> {
        let Some(x) = self.polynomial(depth, x)? else { return Ok(None) };
        Ok(self.polynomial(depth, y)?.map(|y| (x, y)))
    }

    /// `v` as a polynomial. There is none if multiplying it out gives too many terms.
    fn polynomial(&mut self, depth: u32, v: Val) -> Res<Option<Poly>> {
        self.step()?;
        let (v, c) = self.force(v)?;
        match c.tag {
            V::Int => return Ok(Some(Poly::constant(small(c.a, c.b).into()))),
            V::BigInt => return Ok(Some(Poly::constant(self.terms.big(c.a).clone()))),
            V::Op if c.len == 0 => match c.b & 0xff {
                op::NEG => {
                    let x = self.polynomial(depth, self.heap.op_arg(c, 0))?;
                    return Ok(x.map(|x| Poly::default().minus(&x)));
                }
                o @ (op::ADD | op::SUB | op::MUL) => {
                    let Some((x, y)) = self.both(depth, self.heap.op_arg(c, 0), self.heap.op_arg(c, 1))? else { return Ok(None) };
                    return Ok(match o {
                        op::ADD => Some(x.add(&y, &BigInt::from(1))),
                        op::SUB => Some(x.minus(&y)),
                        _ => x.times(&y),
                    });
                }
                _ => {}
            },
            _ => {}
        }
        let atom = self.quote(depth, v)?;
        let atom = self.terms.plain(atom);
        Ok(Some(Poly::atom(atom)))
    }

    /// The sum of what the proofs say, each times its weight. It is at most zero.
    fn combine(&mut self, ctx: Ctx, witnesses: &[(Term, Term)]) -> Res<Poly> {
        let mut sum = Poly::default();
        for &(proof, weight) in witnesses {
            let ty = self.infer(ctx, proof)?;
            self.new_judgment();
            let (_, c) = self.force(ty)?;
            let weight = self.terms.int_value(weight);
            match self.hypothesis(ctx.depth, c)? {
                Some(Fact::Equal(l, r)) => sum = sum.add(&l.minus(&r), &weight),
                Some(Fact::AtMostZero(_)) if weight.sign() == Sign::Minus => {
                    return fail(CODE, "The weight of an inequality is negative");
                }
                Some(Fact::AtMostZero(e)) => sum = sum.add(&e, &weight),
                _ => return fail(CODE, "A proof in a certificate does not say anything about BigInt"),
            }
        }
        Ok(sum)
    }

    fn hypothesis(&mut self, depth: u32, c: Cell) -> Res<Option<Fact>> {
        if c.tag != V::Ind || c.a != self.known.and || c.len != 2 || !self.primitive_and() {
            return self.fact(depth, c);
        }
        // Two expressions that are at most zero have a product that is at least zero.
        let (l, r) = (self.force(self.heap.arg(c, 0))?.1, self.force(self.heap.arg(c, 1))?.1);
        Ok(match (self.fact(depth, l)?, self.fact(depth, r)?) {
            (Some(Fact::AtMostZero(x)), Some(Fact::AtMostZero(y))) => x.times(&y).map(|p| Fact::AtMostZero(Poly::default().minus(&p))),
            _ => None,
        })
    }
}
