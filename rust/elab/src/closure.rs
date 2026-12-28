//! What follows from the equations among the hypotheses alone, and the tactic `cc`.
//!
//! Classes of equal terms are merged until nothing changes: for the hypotheses, for calls whose arguments are equal, and
//! for the fields of equal constructors. Two different constructors in a class are a contradiction. Each merge
//! remembers its reason, and a proof is only built at the end, from the reasons on the way between two terms.
//!
//! A term is known by its number without labels, so terms that differ only in the names of variables are one.

use crate::env::attempt;
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Fast, Name, Res, Span, Term, sym};
use std::collections::{HashSet, VecDeque};
use tautic_kernel::term::PROP;

impl Elab {
    /// The proof of `goal` from the equations among the hypotheses. The caller adds the text of the goal to the error.
    pub fn cc(&mut self, ctx: Ctx, goal: Term, at: Span) -> Res<Term> {
        let proof = self.congruence_proof(ctx, goal)?;
        proof.ok_or_else(|| Diag::new("T075", "'cc' could not close goal via congruence closure:", self.at(at)))
    }

    pub(crate) fn congruence_proof(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        let norm = self.normalize(ctx, target)?;
        if let Some(domain) = self.negated(norm) {
            let name = self.binder(norm);
            let (inner, no) = (self.push(ctx, name, domain), self.ind(sym::FALSE));
            let body = self.congruence_proof(inner, no)?;
            return Ok(body.map(|b| self.lam(name, domain, b)));
        }
        let mut proofs = vec![];
        for i in 0..self.depth(ctx) {
            let ty = self.type_of_var(ctx, i).expect("a variable");
            proofs.push((self.var(i), self.normalize(ctx, ty)?));
        }
        self.cc_proof(ctx, &proofs, norm)
    }

    /// The same from `proofs`, each with what it proves. All statements are in normal form.
    pub fn cc_proof(&mut self, ctx: Ctx, proofs: &[(Term, Term)], goal: Term) -> Res<Option<Term>> {
        let mut c = Classes {
            e: self,
            ctx,
            first: Default::default(),
            root: Default::default(),
            members: Default::default(),
            users: Default::default(),
            calls: Default::default(),
            constructors: Default::default(),
            next: Default::default(),
            waiting: VecDeque::new(),
            types: Default::default(),
            contradiction: None,
        };
        for &(proof, ty) in proofs {
            c.hypothesis(proof, ty)?;
        }
        let (head, args) = c.e.split(goal);
        let sides = match (c.e.view(head), &args[..]) {
            (View::Ind(sym::EQ), &[_, a, b]) => Some((c.add(a)?, c.add(b)?)),
            _ => None,
        };
        while c.contradiction.is_none()
            && let Some((a, b, reason)) = c.waiting.pop_front()
        {
            if c.root[&a] != c.root[&b] {
                c.merge(a, b, reason)?;
            }
        }
        if let Some(proof) = c.contradiction {
            return Ok(Some(self.absurd(proof, goal)));
        }
        if let Some((a, b)) = sides
            && c.root[&a] == c.root[&b]
        {
            return c.proof(a, b);
        }
        let is_true = matches!(self.view(head), View::Ind(sym::TRUE));
        Ok(is_true.then(|| self.ctor(sym::TRUE, sym::INTRO)))
    }
}

#[derive(Clone, Copy)]
enum Reason {
    Given(Term),
    SameParts,
    /// Field `index` of two equal values of constructor `ctor`.
    Field { left: Term, right: Term, ctor: usize, index: usize },
}

/// A term equals `to` for this reason. `forward` tells whether the reason gives the equation in this direction.
#[derive(Clone, Copy)]
struct Step {
    to: Term,
    reason: Reason,
    forward: bool,
}

/// All terms here are without labels, as numbers for those in `first`.
struct Classes<'e> {
    e: &'e mut Elab,
    ctx: Ctx,
    /// Each term as it was first seen, with its labels.
    first: Fast<Term, Term>,
    root: Fast<Term, Term>,
    members: Fast<Term, Vec<Term>>,
    /// For each class the terms with a part in it.
    users: Fast<Term, Vec<Term>>,
    /// Terms by what they are when each part is replaced by the root of its class.
    calls: Fast<Term, Term>,
    /// For each class a term in it that is a constructor with all arguments.
    constructors: Fast<Term, Term>,
    /// Why a term equals the next one on the way to the oldest term of its class.
    next: Fast<Term, Step>,
    waiting: VecDeque<(Term, Term, Reason)>,
    types: Fast<Term, Option<Term>>,
    contradiction: Option<Term>,
}

impl Classes<'_> {
    fn type_of(&mut self, n: Term) -> Res<Option<Term>> {
        if let Some(&known) = self.types.get(&n) {
            return Ok(known);
        }
        let ty = match attempt(self.e.infer(self.ctx, self.first[&n]))? {
            Ok(ty) => Some(self.e.normalize(self.ctx, ty)?),
            Err(_) => None,
        };
        self.types.insert(n, ty);
        Ok(ty)
    }

    /// The parts of a term, and which of them can be replaced by equal ones.
    fn parts(&self, t: Term) -> (Vec<Term>, std::ops::Range<usize>) {
        let parts: Vec<Term> = self.e.parts(t).into_iter().map(|p| p.0).collect();
        let open = match self.e.view(t) {
            View::App(..) | View::Op(_) => 0..parts.len(),
            View::Match(m) => m.num_params + 1..m.num_params + 2,
            _ => 0..0,
        };
        (parts, open)
    }

    /// `t` with `part` as part `i`.
    fn with_part(&mut self, t: Term, i: usize, part: Term) -> Term {
        let mut parts = self.parts(t).0;
        parts[i] = part;
        self.e.k.terms.rebuild(self.e.k.terms.node(t), &parts)
    }

    /// Add a term in normal form and the parts of it that matter.
    fn add(&mut self, t: Term) -> Res<Term> {
        let n = self.e.k.terms.plain(t);
        if self.first.contains_key(&n) {
            return Ok(n);
        }
        self.first.insert(n, t);
        self.root.insert(n, n);
        self.members.insert(n, vec![n]);
        let (parts, open) = self.parts(t);
        if !open.is_empty() {
            let mut classes = vec![];
            for &p in &parts[open] {
                let p = self.add(p)?;
                classes.push(self.root[&p]);
            }
            classes.sort_unstable();
            classes.dedup();
            for class in classes {
                self.users.entry(class).or_default().push(n);
            }
            self.register(n)?;
        }
        if self.constructor_of(t).is_some() {
            self.constructors.insert(n, n);
        }
        Ok(n)
    }

    fn register(&mut self, n: Term) -> Res<()> {
        let (mut parts, open) = self.parts(n);
        for p in &mut parts[open] {
            *p = self.root[p];
        }
        let key = self.e.k.terms.rebuild(self.e.k.terms.node(n), &parts);
        match self.calls.get(&key) {
            None => {
                self.calls.insert(key, n);
            }
            Some(&m) if self.root[&m] != self.root[&n] => {
                if self.can_replace(m, n)? {
                    self.waiting.push_back((m, n, Reason::SameParts));
                }
            }
            Some(_) => {}
        }
        Ok(())
    }

    /// Whether the type stays the same when the parts of `a` become those of `b`.
    fn can_replace(&mut self, a: Term, b: Term) -> Res<bool> {
        let fits = match (self.e.view(a), self.e.view(b)) {
            (View::App(f, x), View::App(_, y)) if x != y => match self.type_of(f)?.map(|ty| self.e.view(ty)) {
                Some(View::Pi(_, result)) => !self.e.mentions_var(result, 0),
                _ => false,
            },
            (View::Match(m), _) => match self.e.view(m.motive) {
                View::Lam(_, result) => !self.e.mentions_var(result, 0),
                _ => false,
            },
            _ => true,
        };
        Ok(fits && self.type_of(a)?.is_some_and(|ty| !matches!(self.e.view(ty), View::Sort(_))))
    }

    /// For a complete value its type, the number of its constructor and the fields.
    fn constructor_of(&self, t: Term) -> Option<(Name, usize, Vec<Term>)> {
        let (head, mut args) = self.e.split(t);
        let View::Ctor(ind, ctor) = self.e.view(head) else { return None };
        let d = self.e.inductive(ind).filter(|d| d.indices.is_empty() && d.sort != PROP)?;
        let i = d.ctor(ctor)?;
        (args.len() == d.params.len() + d.ctors[i].fields.len()).then(|| (ind, i, args.split_off(d.params.len())))
    }

    fn hypothesis(&mut self, proof: Term, ty: Term) -> Res<()> {
        let (head, args) = self.e.split(ty);
        match (self.e.view(head), &args[..]) {
            (View::Ind(sym::FALSE), []) => self.contradiction = Some(proof),
            (View::Ind(sym::AND), &[p, q]) => {
                let (left, right) = (self.e.and_left(p, q, proof), self.e.and_right(p, q, proof));
                self.hypothesis(left, p)?;
                self.hypothesis(right, q)?;
            }
            (View::Ind(sym::EQ), &[_, a, b]) => {
                let sides = (self.add(a)?, self.add(b)?);
                self.waiting.push_back((sides.0, sides.1, Reason::Given(proof)));
            }
            _ => {}
        }
        Ok(())
    }

    fn merge(&mut self, a: Term, b: Term, reason: Reason) -> Res<()> {
        let (x, y) = (self.root[&a], self.root[&b]);
        let forward = self.members[&x].len() <= self.members[&y].len();
        let (small, large, from, to) = if forward { (x, y, a, b) } else { (y, x, b, a) };
        // Make `from` the term that all ways in its class lead to.
        let (mut at, mut step) = (from, Step { to, reason, forward });
        while let Some(old) = self.next.insert(at, step) {
            (at, step) = (old.to, Step { to: at, forward: !old.forward, ..old });
        }
        let moved = self.members.remove(&small).unwrap();
        for m in &moved {
            self.root.insert(*m, large);
        }
        self.members.get_mut(&large).unwrap().extend(moved);
        let affected = self.users.remove(&small).unwrap_or_default();
        self.users.entry(large).or_default().extend(&affected);
        match (self.constructors.get(&small).copied(), self.constructors.get(&large).copied()) {
            (Some(c), Some(d)) => self.same_constructor(c, d)?,
            (Some(c), None) => {
                self.constructors.insert(large, c);
            }
            _ => {}
        }
        if self.contradiction.is_none() {
            for n in affected {
                self.register(n)?;
            }
        }
        Ok(())
    }

    fn same_constructor(&mut self, a: Term, b: Term) -> Res<()> {
        let (ind, c, xs) = self.constructor_of(a).expect("a constructor");
        let (_, d, ys) = self.constructor_of(b).expect("a constructor");
        if c != d {
            if let Some(equal) = self.proof(a, b)? {
                self.contradiction = self.disjoint(ind, c, a, equal)?;
            }
            return Ok(());
        }
        let types = self.e.inductive(ind).unwrap().ctors[c].fields.clone();
        for (index, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            // The type of the field must not depend on the fields before it.
            if !self.e.k.terms.mentions_vars(types[index], index as u32) {
                let sides = (self.add(x)?, self.add(y)?);
                self.waiting.push_back((sides.0, sides.1, Reason::Field { left: a, right: b, ctor: c, index }));
            }
        }
        Ok(())
    }

    // Proofs.

    /// The terms on the way from `n` to the oldest one of its class, with `n`.
    fn way(&self, n: Term) -> Vec<Term> {
        std::iter::successors(Some(n), |n| Some(self.next.get(n)?.to)).collect()
    }

    /// A proof of `a === b` for two terms of a class.
    fn proof(&mut self, a: Term, b: Term) -> Res<Option<Term>> {
        let Some(ty) = self.type_of(a)? else { return Ok(None) };
        let (up, mut down) = (self.way(a), self.way(b));
        let shared: HashSet<Term> = down.iter().copied().collect();
        let meet = up.iter().position(|n| shared.contains(n)).expect("terms of one class");
        down.truncate(down.iter().position(|&n| n == up[meet]).unwrap());
        // Each step is an equation `x === y` with the direction in which its reason gives it.
        let mut steps = vec![];
        for &n in &up[..meet] {
            let s = self.next[&n];
            steps.push((n, s.to, s.reason, s.forward));
        }
        for &n in down.iter().rev() {
            let s = self.next[&n];
            steps.push((s.to, n, s.reason, !s.forward));
        }
        let mut before = None;
        for (x, y, reason, forward) in steps {
            let (from, to) = if forward { (x, y) } else { (y, x) };
            let Some(mut proof) = self.step(ty, from, to, reason)? else { return Ok(None) };
            if !forward {
                proof = self.e.turned(ty, self.first[&y], proof);
            }
            before = Some(match before {
                None => proof,
                Some(before) => self.e.chain(sym::EQ, ty, [self.first[&a], self.first[&x]], before, proof),
            });
        }
        Ok(Some(before.unwrap_or_else(|| self.e.eq_refl(ty, self.first[&a]))))
    }

    /// The proof of `a === b` that `reason` gives.
    fn step(&mut self, ty: Term, a: Term, b: Term, reason: Reason) -> Res<Option<Term>> {
        match reason {
            Reason::Given(proof) => Ok(Some(proof)),
            Reason::SameParts => {
                let whole = self.first[&a];
                let ((own, open), (others, _)) = (self.parts(whole), self.parts(self.first[&b]));
                let (own_ty, own_whole) = (self.e.shift(ty, 1), self.e.shift(whole, 1));
                let (mut now, mut proof) = (whole, self.e.eq_refl(ty, whole));
                for i in open.rev() {
                    let (p, q) = (self.e.k.terms.plain(own[i]), self.e.k.terms.plain(others[i]));
                    if p == q {
                        continue;
                    }
                    let Some(part_ty) = self.type_of(p)? else { return Ok(None) };
                    let Some(equal) = self.proof(p, q)? else { return Ok(None) };
                    let (under, y) = (self.e.shift(now, 1), self.e.var(0));
                    let changed = self.with_part(under, i, y);
                    let goal = self.e.equal(own_ty, own_whole, changed);
                    proof = self.e.transport(sym::EQ, part_ty, self.first[&p], goal, equal, proof);
                    now = self.with_part(now, i, others[i]);
                }
                Ok(Some(proof))
            }
            Reason::Field { left, right, ctor, index } => {
                let Some(whole) = self.type_of(left)? else { return Ok(None) };
                let Some(equal) = self.proof(left, right)? else { return Ok(None) };
                let (head, params) = self.e.split(whole);
                let View::Ind(name) = self.e.view(head) else { return Ok(None) };
                // `y match { case C(…, field, …) => field; case _ => x }`
                let x = self.first[&a];
                let arities: Vec<(Name, u32)> = self.e.data(name).ctors.iter().map(|c| (c.name, c.fields.len() as u32)).collect();
                let mut branches = vec![];
                for (i, &(c, arity)) in arities.iter().enumerate() {
                    let body = if i == ctor { self.e.var(arity - 1 - index as u32) } else { self.e.shift(x, 1 + arity as i32) };
                    branches.push((c, arity, body));
                }
                let (params, domain, result) = (self.e.shift_all(&params, 1), self.e.shift(whole, 1), self.e.shift(ty, 2));
                let (motive, y) = (self.e.k.terms.lam(domain, result), self.e.var(0));
                let field = self.e.k.terms.match_(name, &params, motive, y, &branches);
                let (own_ty, own_x) = (self.e.shift(ty, 1), self.e.shift(x, 1));
                let (goal, refl) = (self.e.equal(own_ty, own_x, field), self.e.eq_refl(ty, x));
                Ok(Some(self.e.transport(sym::EQ, whole, self.first[&left], goal, equal, refl)))
            }
        }
    }

    /// The proof of `False` from an equation between `a`, a value of constructor `c`, and one of another constructor.
    fn disjoint(&mut self, ind: Name, c: usize, a: Term, equal: Term) -> Res<Option<Term>> {
        let Some(ty) = self.type_of(a)? else { return Ok(None) };
        let params = self.e.split(ty).1;
        let arities: Vec<(Name, u32)> = self.e.data(ind).ctors.iter().map(|c| (c.name, c.fields.len() as u32)).collect();
        let branches: Vec<(Name, u32, Term)> =
            arities.iter().enumerate().map(|(i, &(d, arity))| (d, arity, self.e.ind(if i == c { sym::TRUE } else { sym::FALSE }))).collect();
        let (params, domain, prop) = (self.e.shift_all(&params, 1), self.e.shift(ty, 1), self.e.sort(PROP));
        let (motive, y) = (self.e.k.terms.lam(domain, prop), self.e.var(0));
        let goal = self.e.k.terms.match_(ind, &params, motive, y, &branches);
        let yes = self.e.ctor(sym::TRUE, sym::INTRO);
        Ok(Some(self.e.transport(sym::EQ, ty, self.first[&a], goal, equal, yes)))
    }
}
