//! Looks for values for which a proposition is false, by trying small ones. It finds a mistake in a property before
//! anybody tries to prove it.
//!
//! The number of attempts and their steps are limited, not the time, so the answer is always the same.

use crate::context::EMPTY;
use crate::terms::View;
use crate::{Ctx, Elab, Fast, Name, Res, Span, Tag, Term, json::Json, obj, sym};
use num_bigint::BigInt;
use std::fmt;
use tautic_kernel::Res as Answer;
use tautic_kernel::eval::{Cell, V, Val};

/// How many combinations of values are tried.
const TESTS: usize = 256;
/// How many steps one combination may take.
const STEPS: u32 = 100_000;
/// How many steps all of them may take together.
const ALL_STEPS: u32 = 4_000_000;
/// How many values a variable may get, and a field of a constructor.
const VALUES: usize = 12;
const FIELD_VALUES: usize = 4;
/// How many combinations of fields are tried for a constructor.
const FIELD_TESTS: usize = 8;

/// Values for which a proposition is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// The variables with their values.
    pub bindings: Vec<(String, String)>,
    /// What the proposition says for them.
    pub goal: String,
    /// The part of a conjunction that is false.
    pub clause: Option<String>,
}

impl fmt::Display for Counterexample {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.bindings.is_empty() {
            f.write_str("  (closed proposition — no free variables)\n")?;
        }
        for (name, value) in &self.bindings {
            writeln!(f, "  {name} = {value}")?;
        }
        if let Some(clause) = &self.clause {
            writeln!(f, "  failed clause: {clause}")?;
        }
        write!(f, "  evaluates to: {}", self.goal)
    }
}

impl Counterexample {
    pub fn json(&self) -> Json {
        let bindings: Json = self.bindings.iter().map(|(name, value)| obj! { "name": name, "value": value }).collect();
        obj! { "status": "REFUTED", "bindings": bindings, "failedClause": self.clause.clone(), "evaluatedGoal": &self.goal }
    }
}

/// What to put for a variable.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// One of several values.
    Tried,
    /// The value that it has.
    Known(Term),
    /// A proof that it holds, which has to be built only if something later depends on it.
    Proof { needed: bool },
}

struct Variable {
    name: Name,
    ty: Term,
    kind: Kind,
}

/// The proofs that were built, or nothing where that failed.
type Proofs = Fast<Term, Option<Term>>;

impl Elab {
    /// Values for the variables of `ctx`, and for those that `goal` binds, that make `goal` false.
    pub fn refuted(&mut self, ctx: Ctx, goal: Term) -> Res<Option<Counterexample>> {
        self.refuted_within(ctx, goal, TESTS)
    }

    /// The same with at most `tests` combinations of values.
    pub fn refuted_within(&mut self, ctx: Ctx, goal: Term, tests: usize) -> Res<Option<Counterexample>> {
        // A search for the proof of a condition may declare something.
        let mark = self.mark();
        let found = self.falsify(ctx, goal, tests);
        self.undo(mark);
        found
    }

    fn falsify(&mut self, outer: Ctx, target: Term, tests: usize) -> Res<Option<Counterexample>> {
        let (mut ctx, mut goal) = (outer, target);
        while let View::Pi(domain, result) = self.view(goal) {
            ctx = self.push(ctx, self.binder(goal), domain);
            goal = result;
        }
        let entries = self.contexts.entries(ctx);
        let count = entries.len();

        let mut written = vec![];
        integers(self, target, &|_| true, &mut written);
        entries.iter().for_each(|e| integers(self, e.ty, &|_| true, &mut written));
        let numbers = candidates(written);

        let mut proofs = Proofs::default();
        let mut variables: Vec<Variable> = vec![];
        let mut axes = vec![];
        for (i, e) in entries.iter().enumerate() {
            let before = self.contexts.outer(ctx, (count - i) as u32);
            let kind = if let Some(value) = e.value {
                Kind::Known(value)
            } else if matches!(self.sort_of(before, e.ty), Ok(0)) {
                let later = (i + 1..count).any(|j| self.mentions_var(entries[j].ty, (j - i - 1) as u32));
                Kind::Proof { needed: later || self.mentions_var(goal, (count - i - 1) as u32) }
            } else {
                let mut values = self.values(before, e.ty, &numbers, 0, &mut proofs)?;
                values.truncate(VALUES);
                if values.is_empty() {
                    return Ok(None);
                }
                axes.push(values);
                Kind::Tried
            };
            variables.push(Variable { name: e.name, ty: e.ty, kind });
        }

        let mut left = ALL_STEPS;
        for values in combinations(&axes, tests) {
            let found = self.try_values(&variables, goal, &values, &mut proofs, &mut left)?;
            if found.is_some() || left == 0 {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// Whether `goal` is false for `values`. An attempt that takes too many steps says nothing.
    fn try_values(&mut self, all: &[Variable], goal: Term, values: &[Term], proofs: &mut Proofs, left: &mut u32) -> Res<Option<Counterexample>> {
        // Each is a term under the variables before it.
        let mut assigned: Vec<Term> = vec![];
        let mut values = values.iter();
        let mut scope = self.first_scope(&assigned);
        for v in all {
            let term = match v.kind {
                Kind::Known(value) => value,
                Kind::Tried => *values.next().expect("a value for each variable"),
                Kind::Proof { needed } => {
                    let holds = self.truth_in(scope, v.ty).ok();
                    let Some((_, Some(true))) = holds else {
                        self.spend(left);
                        return Ok(None);
                    };
                    let mut proof = None;
                    if needed {
                        let d = self.k.delay(scope, v.ty);
                        let Ok(statement) = self.k.quote(0, d) else { return Ok(None) };
                        self.spend(left);
                        proof = self.evidence(statement, proofs)?;
                        scope = self.first_scope(&assigned);
                    }
                    // Where no proof is found, the goal can still be false for any proof.
                    match proof {
                        Some(proof) => proof,
                        None => self.constant(sym::WILD),
                    }
                }
            };
            let value = self.k.delay(scope, term);
            scope = self.k.heap.bind(scope, value);
            assigned.push(term);
        }
        let answer = self.truth_in(scope, goal);
        self.spend(left);
        let Ok((value, Some(false))) = answer else { return Ok(None) };
        self.k.new_judgment();
        let Ok(text) = self.k.quote(0, value).map(|t| self.show(t, EMPTY)) else { return Ok(None) };
        let Ok(clause) = self.failed_clause(value) else { return Ok(None) };

        let mut bindings = vec![];
        let mut scope = self.first_scope(&[]);
        self.k.new_judgment();
        for (v, &term) in all.iter().zip(&assigned) {
            let value = self.k.delay(scope, term);
            if v.kind == Kind::Tried {
                let Ok(normal) = self.k.quote(0, value) else { return Ok(None) };
                bindings.push((self.text(v.name).to_owned(), self.show(normal, EMPTY)));
            }
            scope = self.k.heap.bind(scope, value);
        }
        Ok(Some(Counterexample { bindings, goal: text, clause }))
    }

    /// Start an attempt, with a scope for `assigned`.
    fn first_scope(&mut self, assigned: &[Term]) -> u32 {
        self.k.ask(&[]);
        self.k.heap.steps = STEPS;
        assigned.iter().fold(0, |scope, &t| {
            let value = self.k.delay(scope, t);
            self.k.heap.bind(scope, value)
        })
    }

    /// Take the steps since [`Elab::start`] from those that are left.
    fn spend(&mut self, left: &mut u32) {
        *left = left.saturating_sub(STEPS.saturating_sub(self.k.heap.steps));
    }

    fn truth_in(&mut self, scope: u32, t: Term) -> Answer<(Val, Option<bool>)> {
        let v = self.k.eval(scope, t)?;
        Ok((v, self.truth_value(v, &mut Elab::equal_data)?))
    }

    /// Whether the proposition or `Bool` `v` holds, if that can be seen. `equal` compares two sides of an equation.
    pub(crate) fn truth_value(&mut self, v: Val, equal: &mut impl FnMut(&mut Elab, Cell) -> Answer<Option<bool>>) -> Answer<Option<bool>> {
        self.k.step()?;
        let (_, c) = self.k.force(v)?;
        Ok(match (c.tag, c.a, c.len) {
            (V::Ctor, sym::BOOL, 0) => Some(c.b == sym::TRUE),
            (V::Ind, sym::TRUE, _) => Some(true),
            (V::Ind, sym::FALSE, _) => Some(false),
            (V::Ind, sym::EQ, 3) => equal(self, c)?,
            (V::Ind, sym::AND | sym::OR, 2) => {
                // One side can decide it alone.
                let deciding = Some(c.a == sym::OR);
                let left = self.truth_value(self.k.heap.arg(c, 0), equal)?;
                if left == deciding {
                    return Ok(left);
                }
                let right = self.truth_value(self.k.heap.arg(c, 1), equal)?;
                if right == deciding || left == right { right } else { None }
            }
            (V::Pi, ..) if matches!(self.view(self.k.body(c)), View::Ind(sym::FALSE)) => {
                self.truth_value(Val(c.a), equal)?.map(|holds| !holds)
            }
            _ => None,
        })
    }

    /// Whether the sides of the equation `c` are the same data. Nothing is known if one of them has variables.
    pub(crate) fn equal_data(&mut self, c: Cell) -> Answer<Option<bool>> {
        let (l, r) = (self.k.heap.arg(c, 1), self.k.heap.arg(c, 2));
        if !self.k.is_ground(l)? || !self.k.is_ground(r)? {
            return Ok(None);
        }
        let (l, r) = (self.k.quote(0, l)?, self.k.quote(0, r)?);
        Ok(Some(self.k.terms.same(l, r)))
    }

    /// The innermost part of the conjunction `v` that is false.
    fn failed_clause(&mut self, v: Val) -> Answer<Option<String>> {
        let (_, c) = self.k.force(v)?;
        if (c.tag, c.a, c.len) != (V::Ind, sym::AND, 2) {
            return Ok(None);
        }
        for i in 0..2 {
            let part = self.k.heap.arg(c, i);
            if self.truth_value(part, &mut Elab::equal_data)? == Some(false) {
                let inner = self.failed_clause(part)?;
                if inner.is_some() {
                    return Ok(inner);
                }
                let part = self.k.quote(0, part)?;
                return Ok(Some(self.compact(part, EMPTY, 180)));
            }
        }
        Ok(None)
    }

    // Values.

    /// Some values of the type `ty` in `ctx`, the simplest first.
    fn values(&mut self, ctx: Ctx, ty: Term, numbers: &[BigInt], depth: u32, proofs: &mut Proofs) -> Res<Vec<Term>> {
        let ty = self.normalize(ctx, ty).unwrap_or(ty);
        let (head, args) = self.split(ty);
        Ok(match self.view(head) {
            View::IntType => numbers.iter().map(|n| self.int(n)).collect(),
            View::StrType => ["", "a", "0", "-1", "/api/x"]
                .map(|s| {
                    let s = self.name(s);
                    self.k.terms.str(s)
                })
                .to_vec(),
            View::Ind(sym::BIG_UINT) if args.is_empty() => {
                let succ = self.ctor(sym::BIG_UINT, sym::SUCC);
                let zero = self.ctor(sym::BIG_UINT, sym::ZERO);
                std::iter::successors(Some(zero), |&n| Some(self.app(succ, n))).take(4).collect()
            }
            View::Ind(sym::BOOL) if args.is_empty() => [sym::TRUE, sym::FALSE].map(|c| self.ctor(sym::BOOL, c)).to_vec(),
            View::Ind(name) => self.data_values(ctx, name, &args, numbers, depth, proofs)?,
            _ => vec![],
        })
    }

    fn data_values(&mut self, ctx: Ctx, name: Name, args: &[Term], numbers: &[BigInt], depth: u32, proofs: &mut Proofs) -> Res<Vec<Term>> {
        let Some(d) = self.inductive(name).filter(|d| d.indices.is_empty() && d.sort != 0 && d.params.len() == args.len()).cloned() else {
            return Ok(vec![]);
        };
        let mut found = vec![];
        // Definitions of this type, such as the first state of a machine, are good examples.
        if args.is_empty() {
            let ty = self.ind(name);
            let is_value = |e: &Elab, n: Name| e.def(n).is_some_and(|d| !d.property && !d.partial && e.k.terms.same(d.ty, ty));
            let mut names: Vec<Name> = self.env.order.iter().copied().filter(|&n| is_value(self, n)).collect();
            names.sort_by(|a, b| self.text(*a).cmp(self.text(*b)));
            names.dedup();
            found.extend(names.into_iter().map(|n| self.constant(n)));
        }
        let mut order: Vec<usize> = (0..d.ctors.len()).collect();
        order.sort_by_key(|&i| d.ctors[i].fields.len());
        for i in order {
            let c = &d.ctors[i];
            let ctor = self.ctor(name, c.name);
            let ctor = self.apps(ctor, args);
            if c.fields.is_empty() {
                found.push(ctor);
                continue;
            }
            if depth == 2 {
                continue;
            }
            let mut axes = vec![];
            for (at, &field) in c.fields.iter().enumerate().filter(|(at, _)| !c.proofs[*at]) {
                let at = at as u32;
                let field = self.k.terms.instantiate(field, args, at);
                // A type that depends on the fields before it would need a value for each of their values.
                let depends = (0..at).any(|v| self.mentions_var(field, v));
                let mut values = vec![];
                if !depends {
                    let field = self.shift(field, -(at as i32));
                    values = self.values(ctx, field, numbers, depth + 1, proofs)?;
                    values.truncate(FIELD_VALUES);
                }
                axes.push(values);
            }
            if axes.is_empty() || axes.iter().any(|a| a.is_empty()) {
                continue;
            }
            for values in combinations(&axes, FIELD_TESTS) {
                let mut values = values.into_iter();
                let mut fields = vec![];
                for (at, &field) in c.fields.iter().enumerate() {
                    let next = if c.proofs[at] {
                        let field = self.k.terms.instantiate(field, args, at as u32);
                        let statement = self.instantiate(field, &fields);
                        self.evidence(statement, proofs)?
                    } else {
                        values.next()
                    };
                    let Some(next) = next else { break };
                    fields.push(next);
                }
                if fields.len() == c.fields.len() {
                    found.push(self.apps(ctor, &fields));
                }
            }
        }
        found.truncate(VALUES);
        Ok(found)
    }

    // Proofs of closed propositions.

    /// A proof of `statement`, if it is easy to find.
    fn evidence(&mut self, statement: Term, proofs: &mut Proofs) -> Res<Option<Term>> {
        if let Some(&known) = proofs.get(&statement) {
            return Ok(known);
        }
        let scope = self.first_scope(&[]);
        let truth = self.truth_in(scope, statement).ok();
        let proof = match truth {
            Some((_, Some(false))) => None,
            Some((v, Some(true))) => match self.direct_proof(v).ok().flatten() {
                Some(proof) => Some(proof),
                None => self.searched_proof(statement)?,
            },
            _ => self.searched_proof(statement)?,
        };
        proofs.insert(statement, proof);
        Ok(proof)
    }

    fn searched_proof(&mut self, statement: Term) -> Res<Option<Term>> {
        let proof = self.attempt(|e| e.auto_prove(EMPTY, statement, Span::default()));
        let proof = proof.ok().and_then(Result::ok);
        // `sorry` says nothing.
        Ok(proof.filter(|&p| self.head_const(p) != Some(sym::SORRY_PROP)))
    }

    /// The proof of the true proposition `v`, read off its form.
    fn direct_proof(&mut self, v: Val) -> Answer<Option<Term>> {
        let (_, c) = self.k.force(v)?;
        let args: Vec<Val> = self.k.heap.args(c).collect();
        let mut terms = vec![];
        for &a in &args {
            terms.push(self.k.quote(0, a)?);
        }
        Ok(match (c.tag, c.a, &terms[..]) {
            (V::Ind, sym::TRUE, []) => {
                let ctor = self.inductive(sym::TRUE).and_then(|d| d.ctors.first()).filter(|c| c.fields.is_empty()).map(|c| c.name);
                ctor.map(|c| self.ctor(sym::TRUE, c))
            }
            (V::Ind, sym::EQ, &[ty, value, _]) => {
                let refl = self.ctor(sym::EQ, sym::REFL_CTOR);
                Some(self.apps(refl, &[ty, value]))
            }
            (V::Ind, sym::AND, &[p, q]) => {
                let (Some(left), Some(right)) = (self.direct_proof(args[0])?, self.direct_proof(args[1])?) else { return Ok(None) };
                let intro = self.ctor(sym::AND, sym::INTRO);
                Some(self.apps(intro, &[p, q, left, right]))
            }
            (V::Ind, sym::OR, &[p, q]) => {
                let at = if self.truth_value(args[0], &mut Elab::equal_data)? == Some(true) { 0 } else { 1 };
                let Some(proof) = self.direct_proof(args[at])? else { return Ok(None) };
                let ctor = self.ctor(sym::OR, if at == 0 { sym::INL } else { sym::INR });
                Some(self.apps(ctor, &[p, q, proof]))
            }
            _ => None,
        })
    }
}

/// The integers to try. A claim is most often wrong next to a number that it names.
fn candidates(written: Vec<BigInt>) -> Vec<BigInt> {
    let near = |n: BigInt| [n.clone(), &n - 1, n + 1];
    let usual = distinct([0, 1, -1, 2, -2, 5, 10].into_iter().flat_map(|n| near(n.into())));
    let named = written.into_iter().filter(|n| !usual[..8].contains(n)).take(3).flat_map(near);
    let mut all = distinct(usual[..3].iter().cloned().chain(named).chain(usual.iter().cloned()));
    all.truncate(18);
    all
}

pub(crate) fn distinct(all: impl IntoIterator<Item = BigInt>) -> Vec<BigInt> {
    let mut found = vec![];
    for n in all {
        if !found.contains(&n) {
            found.push(n);
        }
    }
    found
}

/// At most `limit` choices of one value for each axis: first the simplest values, then changes on one axis, then a mix.
fn combinations(axes: &[Vec<Term>], limit: usize) -> Vec<Vec<Term>> {
    let first: Vec<Term> = axes.iter().map(|a| a[0]).collect();
    let mut all = vec![first.clone()];
    for (i, axis) in axes.iter().enumerate() {
        for &value in &axis[1..] {
            if all.len() < limit {
                let mut next = first.clone();
                next[i] = value;
                all.push(next);
            }
        }
    }
    if axes.iter().any(|a| a.len() > 1) {
        let mut random = Random::new(42);
        for _ in 0..limit * 3 {
            if all.len() == limit {
                break;
            }
            all.push(axes.iter().map(|a| a[random.below(a.len() as i32) as usize]).collect());
        }
    }
    let mut seen: Fast<Vec<Term>, ()> = Fast::default();
    all.retain(|v| seen.insert(v.clone(), ()).is_none());
    all
}

/// The generator of `java.util.Random`, so that both compilers try the same values.
struct Random(u64);

impl Random {
    const MASK: u64 = (1 << 48) - 1;

    fn new(seed: u64) -> Random {
        Random((seed ^ 0x5_DEEC_E66D) & Self::MASK)
    }

    fn next(&mut self) -> i32 {
        self.0 = self.0.wrapping_mul(0x5_DEEC_E66D).wrapping_add(0xB) & Self::MASK;
        (self.0 >> 17) as i32
    }

    /// A number from 0 to `bound - 1`.
    fn below(&mut self, bound: i32) -> i32 {
        if bound & (bound - 1) == 0 {
            return ((bound as i64 * self.next() as i64) >> 31) as i32;
        }
        loop {
            let bits = self.next();
            let value = bits % bound;
            // Leave out the last numbers, which would make some results more frequent.
            if bits.checked_sub(value).and_then(|n| n.checked_add(bound - 1)).is_some() {
                return value;
            }
        }
    }
}

/// The integers in `t` in the order in which they are written, each once, behind those in `out`. `enter` tells for which
/// kinds of terms to look inside. The proofs in a certificate do not count.
pub(crate) fn integers(e: &Elab, t: Term, enter: &impl Fn(Tag) -> bool, out: &mut Vec<BigInt>) {
    fn go(e: &Elab, t: Term, enter: &impl Fn(Tag) -> bool, seen: &mut Fast<Term, ()>, out: &mut Vec<BigInt>) {
        if seen.insert(t, ()).is_some() {
            return;
        }
        let n = e.k.terms.node(t);
        if matches!(n.tag, Tag::Int | Tag::BigInt) {
            let value = e.k.terms.int_value(t);
            if !out.contains(&value) {
                out.push(value);
            }
        } else if enter(n.tag) {
            let parts = e.parts(t);
            let count = if n.tag == Tag::Farkas { 1 } else { parts.len() };
            parts[..count].iter().for_each(|p| go(e, p.0, enter, seen, out));
        }
    }
    go(e, t, enter, &mut Fast::default(), out);
}

#[cfg(test)]
mod tests {
    use super::Random;

    #[test]
    fn random_numbers_are_those_of_java() {
        let mut r = Random::new(42);
        let found: Vec<i32> = [10, 10, 10, 8, 8, 1, 12, 12].map(|n| r.below(n)).to_vec();
        assert_eq!(found, [0, 3, 8, 0, 2, 0, 5, 2]);
    }
}
