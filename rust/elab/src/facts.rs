//! Statements that hold for any values, and matching them with parts of a goal.

use crate::terms::{Binder, View};
use crate::{Elab, Name, Tag, Term, sym};
use std::cell::OnceCell;
use tautic_kernel::term::op;

/// What a pattern and a term must share before it is worth comparing them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    /// A function with the number of its arguments.
    Call(Name, u32),
    Match(Name, u32),
    Op(u32),
    Ctor(Name, Name, u32),
    Type(Name),
    Var,
    Other,
}

/// Values for the variables of a fact, the outermost first.
pub type Values = Vec<Option<Term>>;

/// A statement `forall (x0: T0, …) => conclusion`. Everything is in normal form, and `proof` applied to the arguments
/// proves the instance. If the statement ends in a conjunction, there is a fact for each side, and `sides` leads to it.
#[derive(Clone)]
pub struct Fact {
    pub name: Name,
    pub proof: Term,
    /// Each type is under the variables before.
    pub binders: Vec<Binder>,
    pub conclusion: Term,
    /// Both sides at each step, and whether it is the left one.
    sides: Vec<(Term, Term, bool)>,
    /// What the conclusion, or the left side of an equation, is about.
    pub key: Key,
    /// The variables that a match has to give. The others are conditions, which are proved, or follow from types.
    pub open: u64,
    /// For each variable the ones that its type mentions.
    pub types: Vec<u64>,
    functions: OnceCell<Vec<Key>>,
    orientation: OnceCell<Option<bool>>,
    patterns: OnceCell<Vec<Term>>,
}

/// Functions that the arithmetic tactics know. A fact about them alone would match almost everything.
pub const ARITHMETIC: [Name; 9] =
    [sym::ADD, sym::MUL, sym::SUB, sym::BLE, sym::BLT, sym::BEQ, sym::NOT_BOOL, sym::AND_BOOL, sym::OR_BOOL];

impl Fact {
    pub fn arity(&self) -> u32 {
        self.binders.len() as u32
    }

    /// The variables that `known` gives, together with those that follow from their types.
    pub fn with_types(&self, known: u64) -> u64 {
        self.types.iter().enumerate().filter(|(i, _)| known >> i & 1 == 1).fold(known, |all, (_, t)| all | t)
    }

    pub fn is_conjunction(&self) -> bool {
        self.key == Key::Type(sym::AND)
    }
}

/// The variables that have a value.
pub fn known(values: &Values) -> u64 {
    values.iter().enumerate().filter(|(_, v)| v.is_some()).fold(0, |all, (i, _)| all | 1 << i)
}

impl Elab {
    pub(crate) fn telescope(&self, mut t: Term) -> (Vec<Binder>, Term) {
        let mut binders = vec![];
        while let View::Pi(ty, result) = self.view(t) {
            binders.push(Binder { name: self.binder(t), ty });
            t = result;
        }
        (binders, t)
    }

    /// The parts of an equation that is written as one.
    pub(crate) fn plain_equation(&self, t: Term) -> Option<(Name, Term, Term, Term)> {
        let (head, args) = self.split(t);
        match (self.view(head), &args[..]) {
            (View::Ind(eq), &[ty, a, b]) if self.base(eq) == sym::EQ => Some((eq, ty, a, b)),
            _ => None,
        }
    }

    /// The fact that `proof` proves. A statement with too many variables is of no use to a search.
    pub(crate) fn fact(&self, name: Name, proof: Term, statement: Term) -> Option<Fact> {
        let (binders, conclusion) = self.telescope(statement);
        if binders.len() > 64 {
            return None;
        }
        let types: Vec<u64> = binders.iter().enumerate().map(|(i, b)| self.free(b.ty, i as u32)).collect();
        Some(self.fact_about(name, proof, binders, types, conclusion, vec![]))
    }

    fn fact_about(&self, name: Name, proof: Term, binders: Vec<Binder>, types: Vec<u64>, conclusion: Term, sides: Vec<(Term, Term, bool)>) -> Fact {
        let key = self.key_of(self.plain_equation(conclusion).map_or(conclusion, |e| e.2));
        let open = types.iter().fold(self.free(conclusion, binders.len() as u32), |all, t| all | t);
        let (functions, orientation, patterns) = Default::default();
        Fact { name, proof, binders, conclusion, sides, key, open, types, functions, orientation, patterns }
    }

    /// A fact for each part of a conjunction.
    pub(crate) fn split_fact(&self, f: Fact) -> Vec<Fact> {
        let (head, args) = self.split(f.conclusion);
        let (View::Ind(sym::AND), &[p, q]) = (self.view(head), &args[..]) else { return vec![f] };
        [(p, true), (q, false)]
            .into_iter()
            .flat_map(|(part, left)| {
                let sides = [&f.sides[..], &[(p, q, left)]].concat();
                self.split_fact(self.fact_about(f.name, f.proof, f.binders.clone(), f.types.clone(), part, sides))
            })
            .collect()
    }

    /// The proof of the instance of `f` for `args`.
    pub(crate) fn proof_for(&mut self, f: &Fact, args: &[Term]) -> Term {
        let mut proof = self.apps(f.proof, args);
        for &(p, q, left) in &f.sides {
            let (a, b) = (self.instantiate(p, args), self.instantiate(q, args));
            proof = if left { self.and_left(a, b, proof) } else { self.and_right(a, b, proof) };
        }
        proof
    }

    /// The functions in the conclusion, without those that the arithmetic tactics know.
    pub(crate) fn functions<'a>(&self, f: &'a Fact) -> &'a [Key] {
        f.functions.get_or_init(|| {
            let mut keys = vec![];
            for call in self.calls(f.conclusion) {
                let key = self.key_of(call);
                let known = match key {
                    Key::Call(n, _) => ARITHMETIC.contains(&n),
                    Key::Op(o) => o < op::STR,
                    _ => false,
                };
                if !known && !keys.contains(&key) {
                    keys.push(key);
                }
            }
            keys
        })
    }

    /// Whether to use an equation from right to left, or nothing if rewriting with it might not end.
    pub(crate) fn orientation(&mut self, f: &Fact) -> Option<bool> {
        if let Some(&known) = f.orientation.get() {
            return known;
        }
        let found = self.plain_equation(f.conclusion).and_then(|(_, _, a, b)| {
            if self.can_rewrite(f, a, b) {
                Some(false)
            } else {
                (self.is_value(a) && self.can_rewrite(f, b, a)).then_some(true)
            }
        });
        *f.orientation.get_or_init(|| found)
    }

    /// Whether `t` is a constructor with its fields, or a literal.
    fn is_value(&self, t: Term) -> bool {
        matches!(self.k.terms.head(t).tag, Tag::Ctor | Tag::Int | Tag::BigInt | Tag::Str)
    }

    fn can_rewrite(&mut self, f: &Fact, from: Term, to: Term) -> bool {
        let count = f.arity();
        if matches!(self.view(from), View::Var(_)) || self.is_value(from) || !self.gives_all(f, from) {
            return false;
        }
        // In `to`, the variables of the fact are ordinary ones, so the pattern has to be about terms that mention them.
        let pattern = self.shift_from(from, count as i32, count);
        self.calls(to).into_iter().all(|c| self.match_fact(pattern, c, count).is_none())
    }

    /// Whether a match with `t` tells the values of all variables of `f`.
    fn gives_all(&self, f: &Fact, t: Term) -> bool {
        f.open & !f.with_types(self.free(t, f.arity())) == 0
    }

    /// The calls that a goal must have for the fact to be of use. A match with one of them gives all open variables.
    pub(crate) fn patterns<'a>(&self, f: &'a Fact) -> &'a [Term] {
        f.patterns.get_or_init(|| {
            if f.open == 0 {
                return vec![];
            }
            let useful = |&t: &Term| self.is_pattern(t) && self.gives_all(f, t);
            if let Some((_, _, a, b)) = self.plain_equation(f.conclusion)
                && !self.is_comparison(a)
            {
                return [a, b].into_iter().filter(useful).take(1).collect();
            }
            let all: Vec<Term> = self.calls(f.conclusion).into_iter().filter(useful).collect();
            let has_smaller = |t: Term| {
                let inside = self.calls(t);
                all.iter().any(|&s| s != t && inside.iter().skip(1).any(|&c| self.k.terms.same(c, s)))
            };
            all.iter().copied().filter(|&t| !has_smaller(t)).take(2).collect()
        })
    }

    /// The variables of a fact that occur in `t`, which is under `count` of them.
    fn free(&self, t: Term, count: u32) -> u64 {
        (0..count).filter(|x| self.mentions_var(t, count - 1 - x)).fold(0, |all, x| all | 1 << x)
    }

    /// The values for which `pattern`, under the `count` variables of a fact, becomes `t`.
    pub(crate) fn match_fact(&mut self, pattern: Term, t: Term, count: u32) -> Option<Values> {
        let mut values = vec![None; count as usize];
        self.match_with(pattern, t, 0, &mut values).then_some(values)
    }

    /// `under` counts the variables that both sides bind around these parts.
    pub(crate) fn match_with(&mut self, pattern: Term, t: Term, under: u32, values: &mut Values) -> bool {
        let count = values.len() as u32;
        if self.k.terms.loose(pattern) <= under {
            return self.k.terms.same(pattern, t);
        }
        match self.view(pattern) {
            View::Var(i) if i >= under + count => matches!(self.view(t), View::Var(j) if j == i - count),
            View::Var(i) => {
                if self.k.terms.mentions_vars(t, under) {
                    return false;
                }
                let value = self.shift(t, -(under as i32));
                let slot = &mut values[(count - 1 - (i - under)) as usize];
                match *slot {
                    Some(known) => self.k.terms.same(known, value),
                    None => {
                        *slot = Some(value);
                        true
                    }
                }
            }
            _ => {
                self.shape(pattern) == self.shape(t) && {
                    let (ps, ts) = (self.parts(pattern), self.parts(t));
                    ps.len() == ts.len() && ps.into_iter().zip(ts).all(|((p, k), (t, _))| self.match_with(p, t, under + k, values))
                }
            }
        }
    }

    pub(crate) fn key_of(&self, t: Term) -> Key {
        let (head, args) = self.split(t);
        let count = args.len() as u32;
        match self.view(head) {
            View::Const(_) | View::Fix(..) | View::Mutual(..) => Key::Call(self.function_name(head).unwrap_or(sym::WILD), count),
            View::Match(m) => Key::Match(m.ind, count),
            View::Op(o) => Key::Op(o),
            View::Ctor(i, c) => Key::Ctor(i, c, count),
            View::Ind(i) => Key::Type(i),
            View::Var(_) => Key::Var,
            _ => Key::Other,
        }
    }

    /// The calls in `t` that are not under a variable, outermost first. Code of functions and of branches is left out.
    pub(crate) fn calls(&self, t: Term) -> Vec<Term> {
        let (mut found, mut seen) = (vec![], Default::default());
        self.add_calls(t, &mut seen, &mut found);
        found
    }

    pub(crate) fn add_calls(&self, t: Term, seen: &mut crate::Fast<Term, ()>, found: &mut Vec<Term>) {
        let view = self.view(t);
        if !matches!(view, View::App(..) | View::Op(_) | View::Match(_)) || seen.insert(self.k.terms.plain(t), ()).is_some() {
            return;
        }
        match view {
            View::App(..) => {
                let (head, args) = self.split(t);
                if !matches!(self.view(head), View::Ind(_) | View::Ctor(..)) {
                    found.push(t);
                }
                self.add_calls(head, seen, found);
                args.into_iter().for_each(|a| self.add_calls(a, seen, found));
            }
            View::Match(m) => {
                found.push(t);
                self.add_calls(m.scrutinee, seen, found);
            }
            _ => {
                found.push(t);
                self.parts(t).into_iter().for_each(|(p, _)| self.add_calls(p, seen, found));
            }
        }
    }

    fn is_pattern(&self, t: Term) -> bool {
        match (self.view(t), self.key_of(t)) {
            (View::Const(_), _) => false,
            (_, Key::Call(n, _)) => !ARITHMETIC.contains(&n),
            (_, Key::Op(o)) => o >= op::STR,
            (_, Key::Match(..)) => true,
            _ => false,
        }
    }

    pub(crate) fn is_comparison(&self, t: Term) -> bool {
        match self.key_of(t) {
            Key::Op(o) => matches!(o, op::EQ | op::LE | op::LT),
            Key::Call(n, 2) => [sym::BLE, sym::BLT, sym::BEQ].contains(&n),
            Key::Match(sym::BIG_UINT, 0) => true,
            _ => false,
        }
    }
}
