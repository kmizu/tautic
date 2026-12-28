//! Linear arithmetic over `BigInt`, also with the ranges of `Int32` and its like.
//!
//! The hypotheses and the negated goal are inequalities between polynomials. Fourier-Motzkin elimination combines them
//! until one says that a positive number is at most zero. The weights on the way there are a certificate, which the
//! kernel checks.

use crate::env::attempt;
use crate::terms::View;
use crate::{Ctx, Elab, Name, Res, Term, sym};
use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;
use tautic_kernel::farkas::{Monomial, Poly};
use tautic_kernel::term::op;

/// A fact about numbers: `expr` is at most zero, or equal to it.
struct Base {
    proof: Term,
    expr: Poly,
    is_equation: bool,
    /// What `proof` proves.
    prop: Term,
}

/// Proofs, by their position, with weights.
type Weights = BTreeMap<usize, BigInt>;

/// A sum of facts, each with its weight. `goal` is the weight of the negated goal.
#[derive(Clone)]
struct Row {
    expr: Poly,
    weights: Weights,
    goal: BigInt,
}

/// How often facts are combined, and how many there may be at a time.
const MAX_STEPS: usize = 24;
const MAX_ROWS: usize = 200;
const MAX_NEW_ROWS: usize = 240;
/// With more inequalities than this, they are not multiplied with each other.
const MAX_FACTORS: usize = 16;
const MAX_NESTING: u32 = 6;

fn one() -> BigInt {
    BigInt::from(1)
}

fn negative(p: &Poly) -> Poly {
    Poly::default().minus(p)
}

fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while b.sign() != Sign::NoSign {
        (a, b) = (b.clone(), a % b);
    }
    a
}

impl Row {
    fn is_contradiction(&self) -> bool {
        self.expr.terms.is_empty() && self.expr.constant.sign() == Sign::Plus
    }

    /// The weights of the facts, if the row is a contradiction that uses the negated goal at most once.
    fn witness(&self) -> Option<Weights> {
        if !self.is_contradiction() {
            return None;
        }
        if self.goal <= one() {
            return Some(self.weights.clone());
        }
        let fits = self.weights.values().all(|w| (w % &self.goal).sign() == Sign::NoSign);
        fits.then(|| self.weights.iter().map(|(&i, w)| (i, w / &self.goal)).collect())
    }

    /// `k * self + n * other`
    fn combine(&self, k: &BigInt, other: &Row, n: &BigInt) -> Row {
        let mut weights: Weights = self.weights.iter().map(|(&i, w)| (i, w * k)).collect();
        for (&i, w) in &other.weights {
            *weights.entry(i).or_default() += w * n;
        }
        weights.retain(|_, w| w.sign() != Sign::NoSign);
        Row { expr: Poly::default().add(&self.expr, k).add(&other.expr, n), weights, goal: &self.goal * k + &other.goal * n }
    }

    fn sign(&self, m: &Monomial) -> Sign {
        self.expr.terms.get(m).map_or(Sign::NoSign, |k| k.sign())
    }
}

/// Weights with which `facts` prove that `goal` is at most zero, or a contradiction if there is no goal.
/// An equation may have a negative weight.
fn combine(facts: &[Base], goal: Option<&Poly>) -> Option<Weights> {
    if goal.is_some_and(|g| g.terms.is_empty() && g.constant.sign() != Sign::Plus) {
        return Some(Weights::new());
    }
    let mut rows = vec![];
    for (i, f) in facts.iter().enumerate() {
        rows.push(Row { expr: f.expr.clone(), weights: [(i, one())].into(), goal: BigInt::ZERO });
        if f.is_equation {
            rows.push(Row { expr: negative(&f.expr), weights: [(i, -one())].into(), goal: BigInt::ZERO });
        }
    }
    if let Some(goal) = goal {
        rows.push(Row { expr: negative(goal).plus_one(), weights: Weights::new(), goal: one() });
    }
    for _ in 0..=MAX_STEPS {
        if let Some(found) = rows.iter().find_map(Row::witness) {
            return Some(found);
        }
        if rows.len() > MAX_ROWS {
            return None;
        }
        // Eliminate the product that gives the fewest new rows.
        let mut signs: BTreeMap<&Monomial, (usize, usize)> = BTreeMap::new();
        for (m, k) in rows.iter().flat_map(|r| &r.expr.terms) {
            let count = signs.entry(m).or_default();
            if k.sign() == Sign::Plus { count.0 += 1 } else { count.1 += 1 }
        }
        let chosen = (*signs.iter().min_by_key(|(_, (p, n))| p * n)?.0).clone();
        let (used, mut next): (Vec<Row>, Vec<Row>) = rows.into_iter().partition(|r| r.sign(&chosen) != Sign::NoSign);
        let (above, below): (Vec<Row>, Vec<Row>) = used.into_iter().partition(|r| r.sign(&chosen) == Sign::Plus);
        for (p, n) in above.iter().flat_map(|p| below.iter().map(move |n| (p, n))) {
            if next.len() > MAX_NEW_ROWS {
                break;
            }
            let (x, y) = (p.expr.terms[&chosen].clone(), -&n.expr.terms[&chosen]);
            let common = gcd(x.clone(), y.clone());
            let row = p.combine(&(y / &common), n, &(x / &common));
            if let Some(found) = row.witness() {
                return Some(found);
            }
            next.push(row);
        }
        rows = next;
    }
    None
}

/// A comparison of numbers that is true or false.
struct Comparison {
    op: u32,
    left: Term,
    right: Term,
    truth: bool,
}

impl Elab {
    /// `t`, which is in normal form, as a polynomial.
    fn linear(&self, t: Term) -> Option<Poly> {
        match self.view(t) {
            View::Int => return Some(Poly::constant(self.k.terms.int_value(t))),
            View::Op(o @ (op::NEG | op::ADD | op::SUB | op::MUL)) => {
                let args = self.parts(t);
                let x = self.linear(args[0].0)?;
                if o == op::NEG {
                    return Some(negative(&x));
                }
                let y = self.linear(args[1].0)?;
                return match o {
                    op::ADD => Some(x.add(&y, &one())),
                    op::SUB => Some(x.minus(&y)),
                    _ => x.times(&y),
                };
            }
            _ => {}
        }
        Some(Poly::atom(self.k.terms.plain(t)))
    }

    fn difference(&self, a: Term, b: Term) -> Option<Poly> {
        Some(self.linear(a)?.minus(&self.linear(b)?))
    }

    /// `op(a, b) === true` or `false`, with either side first.
    fn read_comparison(&self, l: Term, r: Term) -> Option<Comparison> {
        [(l, r), (r, l)].into_iter().find_map(|(test, answer)| {
            let truth = self.truth(answer)?;
            let View::Op(op @ (op::EQ | op::LE | op::LT)) = self.view(test) else { return None };
            let args = self.parts(test);
            Some(Comparison { op, left: args[0].0, right: args[1].0, truth })
        })
    }

    /// Whether `t` is `true` or `false`.
    pub(crate) fn truth(&self, t: Term) -> Option<bool> {
        match self.view(t) {
            View::Ctor(sym::BOOL, sym::TRUE) => Some(true),
            View::Ctor(sym::BOOL, sym::FALSE) => Some(false),
            _ => None,
        }
    }

    /// What a comparison other than `==` says, as an expression that is at most zero.
    fn bound(&self, c: &Comparison) -> Option<Poly> {
        Some(match (c.op, c.truth) {
            (op::LE, true) => self.difference(c.left, c.right)?,
            (op::LE, false) => self.difference(c.right, c.left)?.plus_one(),
            (op::LT, true) => self.difference(c.left, c.right)?.plus_one(),
            (op::LT, false) => self.difference(c.right, c.left)?,
            _ => return None,
        })
    }

    /// The type and the sides of an equation in normal form.
    fn sides(&self, t: Term) -> Option<[Term; 3]> {
        let (head, args) = self.split(t);
        matches!(self.view(head), View::Ind(sym::EQ)).then(|| args.try_into().ok())?
    }

    fn is_type(&self, t: Term, name: Name) -> bool {
        matches!(self.view(t), View::Ind(n) if n == name)
    }

    /// `value match { case ctor(v, p) => v }` or `… => p`, for a type with two fields.
    fn field_of(&mut self, ind: Name, params: &[Term], ctor: Name, motive: Term, value: Term, first: bool) -> Term {
        let field = self.var(first as u32);
        self.k.terms.match_(ind, params, motive, value, &[(ctor, 2, field)])
    }

    /// The facts about numbers in `proof`, which proves `ty`.
    fn collect(&mut self, ctx: Ctx, proof: Term, ty: Term, out: &mut Vec<Base>, depth: u32) -> Res<()> {
        if depth > MAX_NESTING {
            return Ok(());
        }
        let norm = self.normalize(ctx, ty)?;
        let (head, args) = self.split(norm);
        match (self.view(head), &args[..]) {
            (View::Ind(sym::AND), &[p, q]) => {
                let (left, right) = (self.and_left(p, q, proof), self.and_right(p, q, proof));
                self.collect(ctx, left, p, out, depth + 1)?;
                self.collect(ctx, right, q, out, depth + 1)?;
            }
            (View::Ind(sym::SUBSET), &[of, holds]) if matches!(self.view(of), View::IntType) => {
                // `value` is a number for which `holds` is true.
                let own = self.shift_all(&args, 1);
                let under = self.shift(norm, 1);
                let (outer, inner) = (self.k.terms.lam(norm, of), self.k.terms.lam(under, of));
                let value = self.field_of(sym::SUBSET, &args, sym::MK, outer, proof, true);
                let v = self.var(0);
                let own_value = self.field_of(sym::SUBSET, &own, sym::MK, inner, v, true);
                let (fact, goal) = (self.app(holds, value), self.app(own[1], own_value));
                let motive = self.k.terms.lam(norm, goal);
                let proof = self.field_of(sym::SUBSET, &args, sym::MK, motive, proof, false);
                self.collect(ctx, proof, fact, out, depth + 1)?;
            }
            (View::Ind(name @ (sym::INT32 | sym::INT64 | sym::UINT32 | sym::UINT64)), []) => {
                // The second field says that the first one is in range.
                let fields = self.inductive(name).and_then(|d| Some(d.ctors[d.ctor(sym::MK)?].fields.clone()));
                let Some(&[number, in_range]) = fields.as_deref() else { return Ok(()) };
                let motive = self.k.terms.lam(norm, number);
                let v = self.var(0);
                let [value, own_value] = [proof, v].map(|of| self.field_of(name, &[], sym::MK, motive, of, true));
                let (fact, goal) = (self.instantiate(in_range, &[value]), self.instantiate(in_range, &[own_value]));
                let motive = self.k.terms.lam(norm, goal);
                let proof = self.field_of(name, &[], sym::MK, motive, proof, false);
                self.collect(ctx, proof, fact, out, depth + 1)?;
            }
            (View::Ind(sym::EQ), &[ty, l, r]) => {
                let (is_equation, expr) = if matches!(self.view(ty), View::IntType) {
                    (true, self.difference(l, r))
                } else if self.is_type(ty, sym::BOOL)
                    && let Some(c) = self.read_comparison(l, r)
                {
                    let is_equation = c.op == op::EQ && c.truth;
                    (is_equation, if is_equation { self.difference(c.left, c.right) } else { self.bound(&c) })
                } else {
                    return Ok(());
                };
                out.extend(expr.map(|expr| Base { proof, expr, is_equation, prop: norm }));
            }
            _ => {}
        }
        Ok(())
    }

    /// The products of two inequalities that share a product of variables with the problem.
    fn products(&mut self, facts: &[Base], goal: Option<&Poly>) -> Vec<Base> {
        let is_product = |m: &&Monomial| m.iter().map(|f| f.1).sum::<u32>() > 1;
        let wanted: Vec<&Monomial> = facts.iter().map(|f| &f.expr).chain(goal).flat_map(|p| p.terms.keys()).filter(is_product).collect();
        let mut bounds: Vec<&Base> = vec![];
        for f in facts.iter().filter(|f| !f.is_equation && !f.expr.terms.is_empty()) {
            if !bounds.iter().any(|b| b.expr == f.expr) {
                bounds.push(f);
            }
        }
        let mut found = vec![];
        if wanted.is_empty() || bounds.len() > MAX_FACTORS {
            return found;
        }
        for (i, a) in bounds.iter().enumerate() {
            for b in &bounds[i..] {
                let Some(product) = a.expr.times(&b.expr).filter(|p| p.terms.keys().any(|m| wanted.contains(&m))) else { continue };
                let proof = self.ctor_apps(sym::AND, sym::INTRO, &[a.prop, b.prop, a.proof, b.proof]);
                let prop = self.ind_apps(sym::AND, &[a.prop, b.prop]);
                found.push(Base { proof, expr: negative(&product), is_equation: false, prop });
            }
        }
        found
    }

    /// Proofs with their weights that show that `goal` is at most zero, or a contradiction if there is no goal.
    fn witnesses(&mut self, facts: &[Base], goal: Option<&Poly>) -> Option<Vec<(Term, Term)>> {
        let more;
        let (weights, facts) = match combine(facts, goal) {
            Some(found) => (found, facts),
            None => {
                let products = self.products(facts, goal);
                if products.is_empty() {
                    return None;
                }
                let own = facts.iter().map(|f| Base { expr: f.expr.clone(), ..*f });
                more = own.chain(products).collect::<Vec<_>>();
                (combine(&more, goal)?, &more[..])
            }
        };
        Some(weights.into_iter().map(|(i, w)| (facts[i].proof, self.int(&w))).collect())
    }

    /// The certificate for `a === b`, or for its negation.
    fn certify(&mut self, facts: &[Base], target: Term, a: Term, b: Term, equal: bool) -> Option<Term> {
        let less = self.difference(a, b)?;
        let more = negative(&less);
        if equal {
            let (first, second) = (self.witnesses(facts, Some(&less))?, self.witnesses(facts, Some(&more))?);
            return Some(self.k.terms.farkas(target, &first, &second));
        }
        let found = self.witnesses(facts, Some(&less.plus_one())).or_else(|| self.witnesses(facts, Some(&more.plus_one())))?;
        Some(self.k.terms.farkas(target, &found, &[]))
    }

    /// Whether `target` compares integers.
    pub(crate) fn is_about_integers(&mut self, ctx: Ctx, target: Term) -> Res<bool> {
        let norm = self.normalize(ctx, target)?;
        Ok(self.sides(norm).is_some_and(|[ty, a, b]| matches!(self.view(ty), View::IntType) || self.read_comparison(a, b).is_some()))
    }

    /// The domain of `P => False`, for a type in normal form.
    pub(crate) fn negated(&self, t: Term) -> Option<Term> {
        match self.view(t) {
            View::Pi(domain, result) if self.is_type(result, sym::FALSE) => Some(domain),
            _ => None,
        }
    }

    /// The proof of a statement about integers from the hypotheses.
    pub fn farkas_proof(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        let norm = self.normalize(ctx, target)?;
        let (head, args) = self.split(norm);
        if let (View::Ind(sym::AND), &[p, q]) = (self.view(head), &args[..]) {
            let Some(left) = self.farkas_proof(ctx, p)? else { return Ok(None) };
            let Some(right) = self.farkas_proof(ctx, q)? else { return Ok(None) };
            return Ok(Some(self.ctor_apps(sym::AND, sym::INTRO, &[p, q, left, right])));
        }
        // What has to be shown, before the hypotheses are read.
        enum Goal {
            False,
            Equal(Term, Term, bool),
            AtMostZero(Poly),
        }
        let goal = if self.is_type(norm, sym::FALSE) {
            Goal::False
        } else if let Some(domain) = self.negated(norm) {
            match self.sides(domain) {
                Some([ty, a, b]) if matches!(self.view(ty), View::IntType) => Goal::Equal(a, b, false),
                _ => return Ok(None),
            }
        } else if let Some([ty, a, b]) = self.sides(norm) {
            if matches!(self.view(ty), View::IntType) {
                Goal::Equal(a, b, true)
            } else {
                match self.read_comparison(a, b).filter(|_| self.is_type(ty, sym::BOOL)) {
                    Some(c) if c.op == op::EQ => Goal::Equal(c.left, c.right, c.truth),
                    Some(c) => match self.bound(&c) {
                        Some(goal) => Goal::AtMostZero(goal),
                        None => return Ok(None),
                    },
                    None => return Ok(None),
                }
            }
        } else {
            return Ok(None);
        };
        let mut facts = vec![];
        for i in 0..self.depth(ctx) {
            let ty = self.type_of_var(ctx, i).expect("a variable");
            let v = self.var(i);
            self.collect(ctx, v, ty, &mut facts, 0)?;
        }
        let found = match goal {
            Goal::False => self.witnesses(&facts, None).map(|w| self.k.terms.farkas(target, &w, &[])),
            Goal::Equal(a, b, equal) => self.certify(&facts, target, a, b, equal),
            Goal::AtMostZero(p) => self.witnesses(&facts, Some(&p)).map(|w| self.k.terms.farkas(target, &w, &[])),
        };
        self.if_checked(ctx, found, target)
    }

    /// `proof`, if the kernel accepts it.
    pub(crate) fn if_checked(&mut self, ctx: Ctx, proof: Option<Term>, target: Term) -> Res<Option<Term>> {
        let Some(proof) = proof else { return Ok(None) };
        Ok(attempt(self.check(ctx, proof, target))?.ok().map(|()| proof))
    }
}
