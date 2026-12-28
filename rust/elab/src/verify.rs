//! The search behind `verify`.
//!
//! It works on one goal at a time and only uses moves that other tactics have: introduce, take apart, split into cases,
//! rewrite, use a fact, choose a witness, induction. Moves that lose nothing are made at once. The others are tried in a
//! fixed order within `Limits` and a number of steps, so the same goal always has the same result on every computer.
//!
//! The context of a goal only grows. `spent` has the levels of the hypotheses that newer ones replace.

use crate::env::{Diag, attempt};
use crate::facts::{Fact, Key, Values, known};
use crate::goals::{Goal, State};

use crate::splits::Split;
use crate::terms::View;
use crate::{Ctx, Elab, Fast, Name, Res, Span, Term, sym};
use num_bigint::BigInt;
use std::rc::Rc;
use tautic_kernel::term::op;
use tautic_syntax::tree::ExprId;

type Found = Res<Option<State>>;

/// How often a branch of the search may still make each kind of move that might lead nowhere.
#[derive(Clone, Copy, PartialEq)]
struct Limits {
    inductions: u32,
    splits: u32,
    facts: u32,
    chain: u32,
}

const START: Limits = Limits { inductions: 2, splits: 12, facts: 2, chain: 3 };

/// The proved properties that the file can name, the newest first.
struct Library {
    all: Vec<Rc<Fact>>,
    simp: Vec<Rc<Fact>>,
}

#[derive(Clone, Copy)]
struct Hyp {
    index: u32,
    /// In normal form.
    ty: Term,
    is_proof: bool,
}

#[derive(Clone)]
struct Node {
    state: State,
    goal: Goal,
    /// In normal form.
    target: Term,
    /// The innermost first.
    hyps: Rc<Vec<Hyp>>,
    spent: Vec<u32>,
    left: Limits,
    depth: u32,
}

/// A hypothesis to add: its name, its type and its proof.
type Known = (Name, Term, Term);

impl Node {
    fn proofs(&self) -> impl Iterator<Item = Hyp> + '_ {
        self.hyps.iter().copied().filter(|h| h.is_proof)
    }

    fn after(&self, indices: &[u32]) -> Vec<u32> {
        let mut spent = self.spent.clone();
        spent.extend(indices.iter().map(|i| self.depth - 1 - i));
        spent
    }
}

struct Search<'e> {
    e: &'e mut Elab,
    at: Span,
    steps: i64,
    /// The first case that no move could prove, among the cases that every proof has to deal with.
    remaining: Option<Goal>,
    /// Replacing a term that the type of a proof inside the target mentions can give a term without a type.
    replaced_near_proof: bool,
    /// Whether no goal was looked at yet.
    first: bool,
    /// The type of the innermost variable of a context, in normal form, and whether it is a proposition.
    types: Fast<u32, (Term, bool)>,
    sizes: Fast<Term, u64>,
    library: Option<Rc<Library>>,
}

impl Elab {
    /// Prove the first goal without help, or say why that failed. `depth` sets how much is tried.
    pub(crate) fn verify(&mut self, state: State, lemmas: &[ExprId], depth: i32, at: Span) -> Res<State> {
        let goal = state.open[0];
        let prepared = self.with_known_facts(state.isolate(), lemmas)?;
        let mut search = Search {
            e: self,
            at,
            steps: 40 * depth as i64,
            remaining: None,
            replaced_near_proof: false,
            first: true,
            types: Fast::default(),
            sizes: Fast::default(),
            library: None,
        };
        let done = search.prove(goal, prepared)?;
        let remaining = search.remaining;
        if let Some(done) = done {
            return Ok(self.absorb(state, goal.hole, done));
        }
        // Only moves that lose nothing lead to `remaining`, so it is false only if the goal is.
        for g in std::iter::once(goal).chain(remaining) {
            if let Some(example) = self.refuted(g.ctx, g.target)? {
                let message = format!("Property refuted by concrete counterexample:\n{example}");
                let hint = "Counterexample violates specification; fix the logic or strengthen preconditions.";
                let mut error = Diag::new("E090", message, self.at(at)).hint(hint);
                error.ai = Some(example.json());
                return Err(error);
            }
        }
        let open = remaining.unwrap_or(goal);
        let normal = self.normalize(open.ctx, open.target)?;
        let message = format!("'auto_verify' could not discharge goal:\n{}", self.compact(normal, open.ctx, 360));
        let mut error = Diag::new("T030", message, self.at(at));
        if !self.quiet {
            error.ai = Some(self.diagnose(open, self.env.order.len(), true)?);
        }
        Err(error)
    }

    /// Whether a variable has this type.
    fn is_known(&mut self, ctx: Ctx, ty: Term) -> Res<bool> {
        for i in 0..self.depth(ctx) {
            let own = self.type_of_var(ctx, i).unwrap();
            if self.convertible(ctx, own, ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Give the goal the lemmas, and what `ensures` says about the calls in it.
    fn with_known_facts(&mut self, mut state: State, lemmas: &[ExprId]) -> Res<State> {
        for (i, &lemma) in lemmas.iter().enumerate() {
            let ctx = state.open[0].ctx;
            let depth = self.depth(ctx);
            let found = self.tried(|e| {
                let s = &mut e.store();
                let (term, ty) = e.infer_expr(s, ctx, lemma)?;
                let (term, ty) = (e.zonk(term, depth), e.zonk(ty, depth));
                if e.unsolved(s).is_empty() && attempt(e.check(ctx, term, ty))?.is_ok() { Ok(Some((term, ty))) } else { Ok(None) }
            })?;
            if let Some(Some((term, ty))) = found
                && !self.is_known(ctx, ty)?
            {
                let name = self.name(&format!("_use_{i}"));
                state = self.with_let(state, name, ty, term);
            }
        }
        if self.env.postconditions.iter().next().is_none() {
            return Ok(state);
        }
        let Goal { ctx, target, .. } = state.open[0];
        let (mut seen, mut calls) = Default::default();
        self.add_calls(target, &mut seen, &mut calls);
        for i in 0..self.depth(ctx) {
            let ty = self.type_of_var(ctx, i).unwrap();
            self.add_calls(ty, &mut seen, &mut calls);
        }
        let mut count = 0;
        for call in calls {
            let (head, args) = self.split(call);
            let View::Const(function) = self.view(head) else { continue };
            for fact in self.env.postconditions.get(function).cloned().unwrap_or_default() {
                if count == 8 {
                    return Ok(state);
                }
                let proof = self.const_apps(fact, &args);
                // Each fact that was added is one more variable around the arguments.
                let proof = self.shift(proof, count);
                let ctx = state.open[0].ctx;
                let Ok(ty) = attempt(self.infer(ctx, proof))? else { continue };
                let ty = self.normalize(ctx, ty)?;
                if !self.is_known(ctx, ty)? {
                    let name = self.name(&format!("_ens_{count}"));
                    state = self.with_let(state, name, ty, proof);
                    count += 1;
                }
            }
        }
        Ok(state)
    }
}

impl Search<'_> {
    fn prove(&mut self, whole: Goal, state: State) -> Found {
        let Some(done) = self.search(state, vec![], START)? else { return Ok(None) };
        if self.replaced_near_proof {
            let proof = self.e.partial_proof(&done);
            if attempt(self.e.check(whole.ctx, proof, whole.target))?.is_err() {
                return Ok(None);
            }
        }
        Ok(Some(done))
    }

    fn search(&mut self, state: State, spent: Vec<u32>, left: Limits) -> Found {
        self.steps -= 1;
        if self.steps <= 0 {
            return Ok(None);
        }
        match self.attempt(state, spent, left) {
            // A goal that takes too long to compute is not proved in this way.
            Err(e) if e.is_limit() => Ok(None),
            result => result,
        }
    }

    /// Try a move that often leads nowhere with a part of the steps that are left.
    fn within(&mut self, limit: i64, f: impl FnOnce(&mut Self) -> Found) -> Found {
        let kept = (self.steps - limit).max(0);
        self.steps -= kept;
        let result = f(self);
        self.steps = kept + self.steps.max(0);
        result
    }

    /// The result of a tactic if it works.
    fn tactic(&mut self, f: impl FnOnce(&mut Elab, Span) -> Res<State>) -> Found {
        let at = self.at;
        self.e.tried(|e| f(e, at))
    }

    /// Prove each open goal on its own.
    fn each(&mut self, mut state: State, mut prove: impl FnMut(&mut Self, State) -> Found) -> Found {
        for goal in state.open.clone() {
            let Some(done) = prove(self, state.focus(goal.hole).unwrap().isolate())? else { return Ok(None) };
            state = self.e.absorb(state, goal.hole, done);
        }
        Ok(Some(state))
    }

    fn solved(&mut self, n: &Node, proof: Option<Term>) -> Option<State> {
        proof.map(|p| self.e.solve_goal(n.state.clone(), &[], p))
    }

    fn attempt(&mut self, state: State, spent: Vec<u32>, left: Limits) -> Found {
        let goal = state.open[0];
        let target = self.e.normalize(goal.ctx, goal.target)?;
        let depth = self.e.depth(goal.ctx);
        if let View::Pi(..) = self.e.view(target) {
            let mut name = match self.e.binder(target) {
                sym::WILD | sym::EMPTY => sym::H,
                name => name,
            };
            if self.e.find_var(goal.ctx, name).is_some() {
                name = self.e.name(&format!("{}_{depth}", self.e.text(name)));
            }
            let next = self.e.intro(state, Some(name), self.at)?;
            return self.search(next, spent, left);
        }
        if std::mem::take(&mut self.first)
            && let Some(done) = self.by_ring_laws(&state, target)?
        {
            return Ok(Some(done));
        }
        let hyps = self.hypotheses(goal.ctx, &spent)?;
        let size: u64 = hyps.iter().map(|h| h.ty).chain([target]).map(|t| self.size(t)).sum();
        self.steps -= (size / 2000) as i64;
        let n = Node { state, goal, target, hyps: Rc::new(hyps), spent, left, depth };
        if let Some(result) = self.take_apart(&n)? {
            return Ok(result);
        }
        let mut found = self.close(&n)?;
        if found.is_none() {
            found = match self.simplify(&n)? {
                Some(simpler) => self.search(simpler, n.spent.clone(), left)?,
                None => match self.e.head_ind(target) {
                    Some(sym::IFF) => self.split_goal(&n)?,
                    Some(sym::AND) => self.conjunction(&n)?,
                    _ => self.decide(&n)?,
                },
            };
        }
        if found.is_none() && self.remaining.is_none() && (Limits { splits: START.splits, ..left }) == START {
            self.remaining = Some(goal);
        }
        Ok(found)
    }

    /// What the parts of a conjunction have in common is done once. An induction may need all of them.
    fn conjunction(&mut self, n: &Node) -> Found {
        if let Some(done) = self.split_cases(n, true)? {
            return Ok(Some(done));
        }
        if let Some(done) = self.apply_fact(n)? {
            return Ok(Some(done));
        }
        if self.stuck(n.target).into_iter().any(|(ind, t)| self.is_record_of_call(ind, t)) {
            if let Some(done) = self.within(80, |s| s.split_cases(n, false))? {
                return Ok(Some(done));
            }
            if let Some(done) = self.induct(n)? {
                return Ok(Some(done));
            }
        }
        if let Some(done) = self.split_goal(n)? {
            return Ok(Some(done));
        }
        self.induct(n)
    }

    fn decide(&mut self, n: &Node) -> Found {
        let moves = [
            |s: &mut Self, n: &Node| s.split_cases(n, false),
            Self::choose_side,
            Self::witness,
            Self::use_facts,
            Self::apply_fact,
            Self::induct,
            Self::split_recursive,
            Self::split_sign,
        ];
        for f in moves {
            if let Some(done) = f(self, n)? {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    /// An equation in a ring other than the integers is tried once, before any move hides the operations of the ring.
    fn by_ring_laws(&mut self, state: &State, target: Term) -> Found {
        let Some((_, ty, _, _)) = self.e.plain_equation(target) else { return Ok(None) };
        if matches!(self.e.view(ty), View::IntType | View::Ind(sym::BIG_UINT | sym::BOOL)) || !self.e.has_ring_laws() {
            return Ok(None);
        }
        self.by_arith(state)
    }

    fn by_arith(&mut self, state: &State) -> Found {
        self.tactic(|e, at| {
            let goal = state.open[0];
            let proof = e.arith(goal.ctx, goal.target, at)?;
            Ok(e.solve_goal(state.clone(), &[], proof))
        })
    }

    /// How many nodes `t` has when it is written out.
    fn size(&mut self, t: Term) -> u64 {
        if let Some(&n) = self.sizes.get(&t) {
            return n;
        }
        let parts = self.e.parts(t);
        let n = parts.into_iter().fold(1, |n: u64, (p, _)| n.saturating_add(self.size(p))).min(1 << 40);
        self.sizes.insert(t, n);
        n
    }

    // Contexts.

    fn is_proposition(&mut self, ctx: Ctx, ty: Term) -> Res<bool> {
        let (_, result) = self.e.telescope(ty);
        if let Some(ind) = self.e.head_ind(result) {
            return Ok(self.e.inductive(ind).is_some_and(|d| d.sort == 0));
        }
        match self.e.view(result) {
            View::IntType | View::StrType | View::Sort(_) => Ok(false),
            _ => self.e.is_prop(ctx, ty),
        }
    }

    fn hypotheses(&mut self, ctx: Ctx, spent: &[u32]) -> Res<Vec<Hyp>> {
        let mut hyps = vec![];
        let (mut at, mut index) = (ctx, 0);
        while let Some((entry, outer)) = self.e.contexts.last(at) {
            // The level of the variable is the number of the variables outside.
            if !spent.contains(&self.e.depth(outer)) {
                let (ty, is_proof) = match self.types.get(&at.0) {
                    Some(&known) => known,
                    None => {
                        let ty = self.e.normalize(outer, entry.ty)?;
                        let found = (ty, self.is_proposition(outer, ty)?);
                        self.types.insert(at.0, found);
                        found
                    }
                };
                hyps.push(Hyp { index, ty: self.e.shift(ty, index as i32 + 1), is_proof });
            }
            (at, index) = (outer, index + 1);
        }
        Ok(hyps)
    }

    /// Hypotheses to carry along when `x` changes: those about it, and the proofs in the target whose type mentions it.
    fn about(&mut self, n: &Node, x: u32) -> Vec<u32> {
        let mut found: Vec<u32> =
            n.proofs().filter(|h| h.index < x && self.e.mentions_var(h.ty, x)).map(|h| h.index).collect();
        for i in 0..x {
            if !found.contains(&i) && self.e.mentions_var(n.target, i) {
                let ty = self.e.type_of_var(n.goal.ctx, i).unwrap();
                if self.e.mentions_var(ty, x) {
                    found.push(i);
                }
            }
        }
        found
    }

    /// Put copies of hypotheses in front of the target, so that a split or a rewrite changes them as well.
    fn push(&mut self, state: State, indices: &[u32]) -> State {
        if indices.is_empty() {
            return state;
        }
        let goal = state.open[0];
        let mut indices = indices.to_vec();
        indices.sort_unstable();
        indices.dedup();
        let mut target = goal.target;
        for &i in &indices {
            let name = self.e.contexts.get(goal.ctx, i).unwrap().name;
            let ty = self.e.type_of_var(goal.ctx, i).unwrap();
            let body = self.e.shift(target, 1);
            let (old, new) = (self.e.var(i + 1), self.e.var(0));
            let body = self.e.replace(body, old, new);
            target = self.e.pi(name, ty, body);
        }
        self.e.one(state, goal.ctx, target, |e, hole| {
            let args: Vec<Term> = indices.iter().rev().map(|&i| e.var(i)).collect();
            e.apps(hole, &args)
        })
    }

    fn assume(&mut self, mut state: State, facts: &[Known]) -> State {
        for (i, &(name, ty, proof)) in facts.iter().enumerate() {
            let goal = state.open[0];
            let (ty, proof) = (self.e.shift(ty, i as i32), self.e.shift(proof, i as i32));
            let ctx = self.e.push(goal.ctx, name, ty);
            let target = self.e.shift(goal.target, 1);
            state = self.e.one(state, ctx, target, |e, hole| {
                let function = e.lam(name, ty, hole);
                e.app(function, proof)
            });
        }
        state
    }

    /// Whether the target has a proof inside.
    fn has_proof_inside(&self, n: &Node) -> bool {
        let proofs: Vec<u32> = n.proofs().map(|h| h.index).collect();
        self.proof_inside(n.target, 0, &proofs, &mut Fast::default())
    }

    fn proof_inside(&self, t: Term, under: u32, proofs: &[u32], seen: &mut Fast<(Term, u32), ()>) -> bool {
        if seen.insert((t, under), ()).is_some() {
            return false;
        }
        let found = match self.e.view(t) {
            View::Var(i) => i >= under && proofs.contains(&(i - under)),
            View::App(f, _) => matches!(self.e.view(f), View::Match(_) | View::Ctor(sym::EQ, _)),
            _ => false,
        };
        found || self.e.parts(t).into_iter().any(|(p, k)| self.proof_inside(p, under + k, proofs, seen))
    }

    fn rewrite(&mut self, state: State, proof: Term, ty: Term, reverse: bool) -> Found {
        self.tactic(|e, at| e.rewrite_core(state, proof, ty, reverse, None, at))
    }

    // Moves on hypotheses that lose nothing.

    /// The inner result is that of the whole goal.
    fn take_apart(&mut self, n: &Node) -> Res<Option<Found2>> {
        for h in n.proofs() {
            match self.e.head_ind(h.ty) {
                Some(sym::AND) => {
                    let name = self.e.contexts.get(n.goal.ctx, h.index).unwrap().name;
                    let proof = self.e.var(h.index);
                    let Some(fact) = self.e.fact(name, proof, h.ty) else { continue };
                    let mut parts = vec![];
                    for f in self.e.split_fact(fact) {
                        parts.push((f.name, f.conclusion, self.e.proof_for(&f, &[])));
                    }
                    let next = self.assume(n.state.clone(), &parts);
                    return Ok(Some(self.search(next, n.after(&[h.index]), n.left)?));
                }
                Some(sym::IFF | sym::EXISTS) => {
                    let value = self.e.var(h.index);
                    if let Some(next) = self.cases(n.state.clone(), value, h.ty, None)? {
                        let spent = n.after(&[h.index]);
                        return Ok(Some(self.each(next, |s, g| s.search(g, spent.clone(), n.left))?));
                    }
                }
                _ => {
                    if let Some((_, _, a, b)) = self.e.plain_equation(h.ty)
                        && let Some(result) = self.equality(n, h, a, b)?
                    {
                        return Ok(Some(result));
                    }
                }
            }
        }
        Ok(None)
    }

    fn equality(&mut self, n: &Node, h: Hyp, a: Term, b: Term) -> Res<Option<Found2>> {
        if self.e.k.terms.same(a, b) {
            return Ok(None);
        }
        let ctor = |e: &Elab, t| if let View::Ctor(i, c) = e.view(e.split(t).0) { Some((i, c)) } else { None };
        let proof = self.e.var(h.index);
        if let (Some(c), Some(d)) = (ctor(self.e, a), ctor(self.e, b)) {
            if c != d {
                return Ok(None); // `close` finds the contradiction
            }
            let state = n.state.clone();
            // The parts become ordinary hypotheses, so that their proofs are never computed.
            return match self.tactic(|e, at| e.injection(state, proof, h.ty, &[], at))? {
                Some(next) => Ok(Some(self.search(next, n.after(&[h.index]), n.left)?)),
                None => Ok(None),
            };
        }
        for (side, other, reverse) in [(a, b, false), (b, a, true)] {
            let View::Var(x) = self.e.view(side) else { continue };
            // The arithmetic tactics know such an equation, and a sum in place of `x` is harder to recognize.
            if self.is_sum(other) || self.e.mentions_var(other, x) || self.e.contexts.get(n.goal.ctx, x).unwrap().value.is_some() {
                continue;
            }
            let mut carried = self.about(n, x);
            carried.retain(|&i| i != h.index);
            if carried.is_empty() && !self.e.mentions_var(n.target, x) {
                continue;
            }
            let pushed = self.push(n.state.clone(), &carried);
            self.replaced_near_proof = self.replaced_near_proof || self.has_proof_inside(n);
            if let Some(next) = self.rewrite(pushed, proof, h.ty, reverse)? {
                carried.push(h.index);
                return Ok(Some(self.search(next, n.after(&carried), n.left)?));
            }
        }
        Ok(None)
    }

    /// A sum without products.
    fn is_sum(&self, t: Term) -> bool {
        let e = &*self.e;
        let (head, args) = e.split(t);
        match e.view(head) {
            View::Op(op::ADD | op::SUB) => e.parts(head).into_iter().all(|(p, _)| self.is_linear(p)),
            _ => {
                args.len() == 2
                    && (e.is_add(head) || e.key_of(t) == Key::Call(sym::SUB, 2))
                    && args.into_iter().all(|p| self.is_linear(p))
            }
        }
    }

    fn is_linear(&self, t: Term) -> bool {
        !self.e.calls(t).into_iter().any(|c| {
            let head = self.e.split(c).0;
            matches!(self.e.view(head), View::Op(op::MUL)) || self.e.is_mul(head)
        })
    }

    fn split_goal(&mut self, n: &Node) -> Found {
        let state = n.state.clone();
        match self.tactic(|e, at| e.split_goal(state, at))? {
            Some(next) => self.each(next, |s, g| s.search(g, n.spent.clone(), n.left)),
            None => Ok(None),
        }
    }

    // Closing a goal.

    fn close(&mut self, n: &Node) -> Found {
        let ctx = n.goal.ctx;
        if self.e.head_ind(n.target) == Some(sym::AND) {
            let proof = self.condition(n.target, n)?;
            return Ok(self.solved(n, proof));
        }
        let state = n.state.clone();
        if let Some(done) = self.tactic(|e, at| e.trivial(state, at))? {
            return Ok(Some(done));
        }
        if self.is_about_numbers(n.target) {
            if let Some(proof) = self.arithmetic_proof(n, n.target)? {
                return Ok(self.solved(n, Some(proof)));
            }
        } else if n.proofs().any(|h| self.is_about_numbers(h.ty)) {
            let never = self.e.ind(sym::FALSE);
            if let Some(proof) = self.arithmetic_proof(n, never)? {
                let proof = self.e.absurd(proof, n.target);
                return Ok(self.solved(n, Some(proof)));
            }
        }
        if let Some((_, ty, _, _)) = self.e.plain_equation(n.target)
            && matches!(self.e.view(ty), View::Ind(sym::BIG_UINT))
            && let Some(done) = self.by_arith(&n.state)?
        {
            return Ok(Some(done));
        }
        if n.proofs().any(|h| self.e.plain_equation(h.ty).is_some()) {
            let known: Vec<(Term, Term)> = n.proofs().map(|h| (self.e.var(h.index), h.ty)).collect();
            let proof = self.e.cc_proof(ctx, &known, n.target)?;
            return Ok(self.solved(n, proof));
        }
        Ok(None)
    }

    fn arithmetic_proof(&mut self, n: &Node, target: Term) -> Res<Option<Term>> {
        if let Some(proof) = self.e.omega_proof(n.goal.ctx, target)? {
            return Ok(Some(proof));
        }
        // Subtraction of numbers without a sign stops at zero, which only the slower translation to integers knows.
        let subtracts = |t| self.e.calls(t).into_iter().any(|c| self.e.key_of(c) == Key::Call(sym::SUB, 2));
        if subtracts(target) || n.proofs().any(|h| subtracts(h.ty)) { self.e.int_proof(n.goal.ctx, target) } else { Ok(None) }
    }

    fn is_about_numbers(&self, t: Term) -> bool {
        let e = &*self.e;
        if let View::Pi(claim, result) = e.view(t) {
            return matches!(e.view(result), View::Ind(sym::FALSE)) && self.is_about_numbers(claim);
        }
        let (head, args) = e.split(t);
        match (e.view(head), &args[..]) {
            (View::Ind(sym::LE), _) => true,
            (View::Ind(sym::OR | sym::AND), parts) => parts.iter().any(|&p| self.is_about_numbers(p)),
            (View::Ind(sym::EQ), &[ty, a, b]) => match e.view(ty) {
                View::IntType | View::Ind(sym::BIG_UINT) => true,
                View::Ind(sym::BOOL) => e.is_comparison(a) || e.is_comparison(b),
                _ => false,
            },
            _ => false,
        }
    }

    // Rewriting.

    /// Rewrite the target with `simp` rules and with equations among the hypotheses, as long as that is possible.
    fn simplify(&mut self, n: &Node) -> Found {
        let mut rules = vec![];
        for h in n.proofs() {
            for f in self.facts(h, n) {
                if self.e.orientation(&f).is_some() {
                    rules.push(Rc::new(f));
                }
            }
        }
        let own = rules.len();
        rules.extend(self.library()?.simp.iter().cloned());
        let (mut state, mut target, mut changed) = (n.state.clone(), n.target, false);
        for _ in 0..24 {
            let Some(next) = self.simplify_once(n, &state, target, &rules, own)? else { break };
            target = next.open[0].target;
            state = next;
            changed = !self.e.k.terms.same(target, n.target);
            if !changed {
                break;
            }
        }
        if changed {
            self.replaced_near_proof = self.replaced_near_proof || self.has_proof_inside(n);
        }
        Ok(changed.then_some(state))
    }

    /// The first `own` rules come from hypotheses.
    fn simplify_once(&mut self, n: &Node, state: &State, target: Term, rules: &[Rc<Fact>], own: usize) -> Found {
        let calls: Vec<(Key, Term)> = self.e.calls(target).into_iter().map(|c| (self.e.key_of(c), c)).collect();
        for (i, f) in rules.iter().enumerate() {
            if i >= own && !calls.iter().any(|c| c.0 == f.key) {
                continue;
            }
            let Some(reverse) = self.e.orientation(f) else { continue };
            let (_, _, a, b) = self.e.plain_equation(f.conclusion).unwrap();
            let pattern = if reverse { b } else { a };
            let key = self.e.key_of(pattern);
            for &(_, call) in calls.iter().filter(|c| c.0 == key) {
                if let Some(values) = self.e.match_fact(pattern, call, f.arity())
                    && let Some((proof, ty)) = self.instance(f, values, n)?
                    && let Some(next) = self.rewrite(state.clone(), proof, ty, reverse)?
                {
                    return Ok(Some(next));
                }
            }
        }
        Ok(None)
    }

    // Facts.

    fn fact(&mut self, h: Hyp, n: &Node) -> Option<Fact> {
        let name = self.e.contexts.get(n.goal.ctx, h.index).unwrap().name;
        let proof = self.e.var(h.index);
        self.e.fact(name, proof, h.ty)
    }

    fn facts(&mut self, h: Hyp, n: &Node) -> Vec<Fact> {
        self.fact(h, n).map_or(vec![], |f| self.e.split_fact(f))
    }

    /// Only properties that the file can name. So a proof does not depend on what other files keep to themselves.
    fn library(&mut self) -> Res<Rc<Library>> {
        if let Some(library) = &self.library {
            return Ok(library.clone());
        }
        let e = &mut *self.e;
        let mut contracts: Fast<Name, Name> = Fast::default();
        for (function, facts) in e.env.postconditions.iter() {
            contracts.extend(facts.iter().map(|f| (*f, function)));
        }
        let (mut all, mut simp) = (vec![], vec![]);
        for i in (0..e.env.order.len()).rev() {
            let name = e.env.order[i];
            let Some(d) = e.def(name) else { continue };
            let ty = d.ty;
            if !d.property || !e.k.env.axioms(name).is_empty() || !e.can_name(contracts.get(&name).copied().unwrap_or(name)) {
                continue;
            }
            let facts = e.statement(name, ty)?;
            if e.env.simp.contains(&name) {
                simp.extend(facts.iter().filter(|f| !f.is_conjunction()).cloned());
            }
            all.extend(facts.iter().cloned());
        }
        let library = Rc::new(Library { all, simp });
        self.library = Some(library.clone());
        Ok(library)
    }

    /// The proof and the statement of `f` for a match. Conditions that are not hypotheses or simple arithmetic make it fail.
    fn instance(&mut self, f: &Fact, values: Values, n: &Node) -> Res<Option<(Term, Term)>> {
        let Some(args) = self.arguments(f, values, n.goal.ctx, &mut |s, ty| s.condition(ty, n))? else { return Ok(None) };
        let ty = self.e.instantiate(f.conclusion, &args);
        Ok(Some((self.e.proof_for(f, &args), self.e.normalize(n.goal.ctx, ty)?)))
    }

    fn condition(&mut self, ty: Term, n: &Node) -> Res<Option<Term>> {
        let goal = self.e.normalize(n.goal.ctx, ty)?;
        if let Some(h) = n.proofs().find(|h| self.e.k.terms.same(h.ty, goal)) {
            return Ok(Some(self.e.var(h.index)));
        }
        if let Some((eq, ty, a, b)) = self.e.plain_equation(goal)
            && self.e.k.terms.same(a, b)
        {
            return Ok(Some(self.e.refl_of(eq, ty, a)));
        }
        let (head, args) = self.e.split(goal);
        if let (View::Ind(sym::AND), &[p, q]) = (self.e.view(head), &args[..]) {
            let Some(left) = self.condition(p, n)? else { return Ok(None) };
            let Some(right) = self.condition(q, n)? else { return Ok(None) };
            return Ok(Some(self.e.ctor_apps(sym::AND, sym::INTRO, &[p, q, left, right])));
        }
        if self.is_about_numbers(goal) { self.e.omega_proof(n.goal.ctx, goal) } else { Ok(None) }
    }

    /// The arguments of `f`, the outermost first. `prove` is asked for each condition.
    fn arguments(
        &mut self,
        f: &Fact,
        mut values: Values,
        ctx: Ctx,
        prove: &mut dyn FnMut(&mut Self, Term) -> Res<Option<Term>>,
    ) -> Res<Option<Vec<Term>>> {
        // A type that no pattern mentions follows from the value of that type.
        for i in (0..values.len()).rev() {
            if let Some(value) = values[i]
                && f.types[i] & !known(&values) != 0
                && let Ok(ty) = attempt(self.e.infer(ctx, value))?
            {
                let ty = self.e.normalize(ctx, ty)?;
                let mut outer = values[..i].to_vec();
                if self.e.match_with(f.binders[i].ty, ty, 0, &mut outer) {
                    values[..i].copy_from_slice(&outer);
                }
            }
        }
        let mut args = vec![];
        for (value, binder) in values.into_iter().zip(&f.binders) {
            let arg = match value {
                Some(value) => value,
                None => {
                    let ty = self.e.instantiate(binder.ty, &args);
                    let normal = self.e.normalize(ctx, ty)?;
                    if !self.is_proposition(ctx, normal)? {
                        return Ok(None);
                    }
                    let Some(proof) = prove(self, ty)? else { return Ok(None) };
                    proof
                }
            };
            args.push(arg);
        }
        Ok(Some(args))
    }

    /// The calls in the target and in the hypotheses.
    fn all_calls(&self, n: &Node) -> Vec<(Key, Term)> {
        let (mut seen, mut calls) = Default::default();
        self.e.add_calls(n.target, &mut seen, &mut calls);
        n.proofs().for_each(|h| self.e.add_calls(h.ty, &mut seen, &mut calls));
        calls.into_iter().map(|c| (self.e.key_of(c), c)).collect()
    }

    /// Instances of `facts` whose pattern occurs in the goal, as new hypotheses.
    fn instances<'a>(&mut self, n: &Node, facts: impl Iterator<Item = &'a Fact>, limit: usize, from_conditions: bool) -> Res<Vec<Known>> {
        let calls = self.all_calls(n);
        let mut seen: Vec<Term> = n.proofs().map(|h| h.ty).collect();
        let mut out: Vec<Known> = vec![];
        for f in facts {
            let patterns = self.e.patterns(f).to_vec();
            let mut matches = vec![];
            if patterns.is_empty() && from_conditions {
                self.by_conditions(f, n, 0, vec![None; f.binders.len()], &mut matches);
            }
            for p in patterns {
                let key = self.e.key_of(p);
                matches.extend(calls.iter().filter(|c| c.0 == key).filter_map(|c| self.e.match_fact(p, c.1, f.arity())));
            }
            for values in matches {
                if out.len() == limit {
                    return Ok(out);
                }
                let Some((proof, ty)) = self.instance(f, values, n)? else { continue };
                let same = |a, b| self.e.k.terms.same(a, b);
                if self.e.plain_equation(ty).is_some_and(|(_, _, a, b)| same(a, b)) || seen.iter().any(|&t| same(t, ty)) {
                    continue;
                }
                seen.push(ty);
                let name: String = self.e.text(f.name).chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                out.push((self.e.name(&format!("fact_{name}")), ty, proof));
            }
        }
        Ok(out)
    }

    /// The values for which the hypotheses meet the conditions of `f`, from the variable `i` on.
    fn by_conditions(&mut self, f: &Fact, n: &Node, i: usize, values: Values, found: &mut Vec<Values>) {
        if found.len() == 8 {
            return;
        }
        if i == f.binders.len() {
            if f.open & !f.with_types(known(&values)) == 0 {
                found.push(values);
            }
            return;
        }
        if f.open >> i & 1 == 1 {
            return self.by_conditions(f, n, i + 1, values, found);
        }
        for h in n.proofs() {
            let mut more = values[..i].to_vec();
            if self.e.match_with(f.binders[i].ty, h.ty, 0, &mut more) && (i == 0 || known(&more) != 0) {
                more.resize(values.len(), None);
                self.by_conditions(f, n, i + 1, more, found);
            }
        }
    }

    fn use_facts(&mut self, n: &Node) -> Found {
        if n.left.facts == 0 {
            return Ok(None);
        }
        let left = Limits { facts: n.left.facts - 1, ..n.left };
        let mut local = vec![];
        for h in n.proofs() {
            local.extend(self.facts(h, n).into_iter().filter(|f| f.arity() > 0));
        }
        let mut added = self.instances(n, local.iter(), 8, true)?;
        if !added.is_empty() {
            let next = self.assume(n.state.clone(), &added);
            if let Some(done) = self.search(next, n.spent.clone(), left)? {
                return Ok(Some(done));
            }
        }
        let library = self.library()?;
        let keys: Vec<Key> = self.all_calls(n).into_iter().map(|c| c.0).collect();
        // All functions in the conclusion of a fact must occur in the goal, or all on its left side.
        let useful = |e: &Elab, f: &Fact| {
            f.arity() > 0 && !f.is_conjunction() && {
                let functions = e.functions(f);
                !functions.is_empty()
                    && (functions.iter().all(|k| keys.contains(k)) || keys.contains(&f.key) && e.plain_equation(f.conclusion).is_some())
            }
        };
        let facts: Vec<Rc<Fact>> = library.all.iter().filter(|f| useful(self.e, f)).cloned().collect();
        let found = self.instances(n, facts.iter().map(|f| &**f), 10, false)?;
        if found.is_empty() {
            return Ok(None);
        }
        added.extend(found);
        let next = self.assume(n.state.clone(), &added);
        self.search(next, n.spent.clone(), left)
    }

    // Cases.

    fn cases(&mut self, state: State, value: Term, ty: Term, eq: Option<Name>) -> Found {
        self.tactic(|e, at| e.split_value(state, Split::cases(value, ty, eq), at, at))
    }

    fn is_recursive(&self, ind: Name) -> bool {
        self.e.inductive(ind).is_some_and(|d| d.ctors.iter().any(|c| c.fields.iter().any(|&f| self.e.k.terms.mentions(f, &[ind]))))
    }

    /// The tests that hold up a computation in `t`, with their types.
    fn stuck(&mut self, t: Term) -> Vec<(Name, Term)> {
        match self.e.view(t) {
            View::Match(m) => {
                let inner = self.stuck(m.scrutinee);
                if inner.is_empty() && self.e.inductive(m.ind).is_some_and(|d| d.indices.is_empty()) {
                    vec![(m.ind, m.scrutinee)]
                } else {
                    inner
                }
            }
            View::App(..) | View::Op(_) => self.e.parts(t).into_iter().flat_map(|(p, _)| self.stuck(p)).collect(),
            View::Lam(_, body) => {
                let mut inner = self.stuck(body);
                inner.retain(|s| !self.e.mentions_var(s.1, 0));
                inner.into_iter().map(|(ind, s)| (ind, self.e.shift(s, -1))).collect()
            }
            _ => vec![],
        }
    }

    fn stuck_anywhere(&mut self, n: &Node) -> Vec<(Name, Term)> {
        let mut tests = self.stuck(n.target);
        for h in n.proofs() {
            tests.extend(self.stuck(h.ty));
        }
        tests
    }

    /// The proofs about `part` that the target does not mention. A proof inside the target belongs to a value whose type
    /// names the test, so it has to stay as it is.
    fn proofs_about(&mut self, n: &Node, part: Term) -> Vec<u32> {
        n.proofs().filter(|h| self.e.occurs(h.ty, part) && !self.e.mentions_var(n.target, h.index)).map(|h| h.index).collect()
    }

    /// The result of a comparison that follows from the hypotheses, put in place of it.
    fn known_test(&mut self, n: &Node, test: Term) -> Found {
        if !self.e.is_comparison(test) {
            return Ok(None);
        }
        for answer in [sym::TRUE, sym::FALSE] {
            let args = [self.e.ind(sym::BOOL), test, self.e.ctor(sym::BOOL, answer)];
            let claim = self.e.ind_apps(sym::EQ, &args);
            let Some(proof) = self.e.omega_proof(n.goal.ctx, claim)? else { continue };
            let carried = self.proofs_about(n, test);
            let pushed = self.push(n.state.clone(), &carried);
            self.replaced_near_proof = self.replaced_near_proof || self.has_proof_inside(n);
            return match self.rewrite(pushed, proof, claim, false)? {
                Some(next) => self.search(next, n.after(&carried), n.left),
                None => Ok(None),
            };
        }
        Ok(None)
    }

    fn split_on(&mut self, n: &Node, value: Term, left: Limits) -> Found {
        if let Some(done) = self.known_test(n, value)? {
            return Ok(Some(done));
        }
        let Ok(ty) = attempt(self.e.infer(n.goal.ctx, value))? else { return Ok(None) };
        let (carried, eq) = match self.e.view(value) {
            View::Var(x) => (self.about(n, x), None),
            _ => (self.proofs_about(n, value), Some(self.e.name("test"))),
        };
        self.replaced_near_proof = self.replaced_near_proof || self.has_proof_inside(n);
        let pushed = self.push(n.state.clone(), &carried);
        let Some(next) = self.cases(pushed, value, ty, eq)? else { return Ok(None) };
        let (spent, left) = (n.after(&carried), Limits { splits: left.splits - 1, ..left });
        self.each(next, |s, g| s.search(g, spent.clone(), left))
    }

    /// Split where a test holds up the computation, in the goal or in a hypothesis, or where a hypothesis has two cases.
    fn split_cases(&mut self, n: &Node, keep_records: bool) -> Found {
        if n.left.splits == 0 {
            return Ok(None);
        }
        let test = self.stuck_anywhere(n).into_iter().find(|&(ind, t)| match self.e.view(t) {
            View::Var(_) => !self.is_recursive(ind),
            _ => !keep_records || !self.is_record_of_call(ind, t),
        });
        if let Some((_, value)) = test {
            return self.split_on(n, value, n.left);
        }
        let Some(h) = n.proofs().find(|h| self.e.head_ind(h.ty) == Some(sym::OR)) else { return Ok(None) };
        let value = self.e.var(h.index);
        let Some(next) = self.cases(n.state.clone(), value, h.ty, None)? else { return Ok(None) };
        let (spent, left) = (n.after(&[h.index]), Limits { splits: n.left.splits - 1, ..n.left });
        self.each(next, |s, g| s.search(g, spent.clone(), left))
    }

    /// Whether `t` is a record that a recursive function returns. Taking it apart hides what an induction is about.
    fn is_record_of_call(&self, ind: Name, t: Term) -> bool {
        let (head, args) = self.e.split(t);
        self.e.inductive(ind).is_some_and(|d| d.ctors.len() == 1)
            && matches!(self.e.view(head), View::Fix(i, ..)
                if args.get(i as usize).is_some_and(|&a| matches!(self.e.view(a), View::Var(_))))
    }

    /// Split on a list, number or tree without an induction hypothesis.
    fn split_recursive(&mut self, n: &Node) -> Found {
        if n.left.splits == 0 {
            return Ok(None);
        }
        let var = self.stuck_anywhere(n).into_iter().find(|s| matches!(self.e.view(s.1), View::Var(_)));
        match var {
            Some((_, value)) => self.split_on(n, value, Limits { splits: n.left.splits.min(4), ..n.left }),
            None => Ok(None),
        }
    }

    /// The sign of `x` matters for a claim about `x * x`.
    fn split_sign(&mut self, n: &Node) -> Found {
        if n.left.splits == 0 {
            return Ok(None);
        }
        let square = self.e.calls(n.target).into_iter().find_map(|c| {
            let View::Op(op::MUL) = self.e.view(c) else { return None };
            let parts = self.e.parts(c);
            self.e.k.terms.same(parts[0].0, parts[1].0).then_some(parts[0].0)
        });
        let Some(x) = square else { return Ok(None) };
        let zero = self.e.int(&BigInt::ZERO);
        let test = self.e.k.terms.op(op::LE, &[zero, x]);
        if n.proofs().any(|h| self.e.plain_equation(h.ty).is_some_and(|q| self.e.k.terms.same(q.2, test))) {
            return Ok(None);
        }
        self.split_on(n, test, n.left)
    }

    fn choose_side(&mut self, n: &Node) -> Found {
        if self.e.head_ind(n.target) != Some(sym::OR) {
            return Ok(None);
        }
        for left in [true, false] {
            let state = n.state.clone();
            if let Some(next) = self.tactic(|e, at| e.choose(state, left, at))?
                && let Some(done) = self.search(next, n.spent.clone(), Limits { inductions: 0, ..n.left })?
            {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    // Witnesses.

    fn witness(&mut self, n: &Node) -> Found {
        let (head, args) = self.e.split(n.target);
        let (View::Ind(sym::EXISTS), &[ty, claim]) = (self.e.view(head), &args[..]) else { return Ok(None) };
        let (View::Lam(_, body), true) = (self.e.view(claim), n.left.chain > 0) else { return Ok(None) };
        let left = Limits { inductions: 0, chain: n.left.chain - 1, ..n.left };
        let claims = self.conjuncts(body);
        let mut values = vec![];
        for &c in &claims {
            if let Some((_, _, a, b)) = self.e.plain_equation(c) {
                values.extend(self.solve_for(a, b));
                values.extend(self.solve_for(b, a));
            }
        }
        for &c in &claims {
            for h in n.proofs() {
                values.extend(self.e.match_fact(c, h.ty, 1).and_then(|v| v[0]));
            }
        }
        for &c in &claims {
            for p in self.e.calls(c).into_iter().filter(|&p| self.e.mentions_var(p, 0)).collect::<Vec<_>>() {
                let key = self.e.key_of(p);
                for h in n.proofs() {
                    for t in self.e.calls(h.ty) {
                        if self.e.key_of(t) == key {
                            values.extend(self.e.match_fact(p, t, 1).and_then(|v| v[0]));
                        }
                    }
                }
            }
        }
        for h in n.hyps.iter().filter(|h| !h.is_proof && self.e.k.terms.same(h.ty, ty)).collect::<Vec<_>>() {
            values.push(self.e.var(h.index));
        }
        let mut tried: Vec<Term> = vec![];
        for value in values {
            if tried.iter().any(|&t| self.e.k.terms.same(t, value)) {
                continue;
            }
            if tried.len() == 8 {
                break;
            }
            tried.push(value);
            let goal = self.e.instantiate(body, &[value]);
            let goal = self.e.normalize(n.goal.ctx, goal)?;
            let next = self.e.one(n.state.clone(), n.goal.ctx, goal, |e, hole| {
                e.ctor_apps(sym::EXISTS, sym::INTRO, &[ty, claim, value, hole])
            });
            if let Some(done) = self.search(next, n.spent.clone(), left)? {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    fn conjuncts(&self, t: Term) -> Vec<Term> {
        let (head, args) = self.e.split(t);
        match (self.e.view(head), &args[..]) {
            (View::Ind(sym::AND), &[p, q]) => [self.conjuncts(p), self.conjuncts(q)].concat(),
            _ => vec![t],
        }
    }

    /// Values of the variable 0 in `side` for which `side === other` can hold, without that variable.
    fn solve_for(&mut self, side: Term, other: Term) -> Vec<Term> {
        if !self.e.mentions_var(side, 0) || self.e.mentions_var(other, 0) {
            return vec![];
        }
        let mut found = self.solutions(side, other);
        found.retain(|&t| !self.e.mentions_var(t, 0));
        found.into_iter().map(|t| self.e.shift(t, -1)).collect()
    }

    fn solutions(&mut self, side: Term, other: Term) -> Vec<Term> {
        let e = &mut *self.e;
        let (head, args) = e.split(side);
        let has = |e: &Elab, t| e.mentions_var(t, 0);
        let minus = |e: &mut Elab, b| e.declared(sym::SUB).then(|| e.const_apps(sym::SUB, &[other, b]));
        let (part, rest) = match (e.view(head), &args[..]) {
            (View::Var(0), []) => return vec![other],
            (View::Ctor(sym::BIG_UINT, sym::SUCC), &[p]) => {
                let (succ, zero) = (e.ctor(sym::BIG_UINT, sym::SUCC), e.ctor(sym::BIG_UINT, sym::ZERO));
                let one = e.app(succ, zero);
                (p, minus(e, one))
            }
            (_, &[a, b]) if e.is_add(head) => {
                let (part, known) = if has(e, a) { (a, b) } else { (b, a) };
                (part, minus(e, known))
            }
            (_, [_, _]) if e.is_mul(head) => return self.quotient(side, other).into_iter().collect(),
            (View::Op(o @ (op::ADD | op::SUB)), []) => {
                let parts = e.parts(head);
                let (a, b) = (parts[0].0, parts[1].0);
                let (part, back, args) = match (has(e, a), o) {
                    (true, op::ADD) => (a, op::SUB, [other, b]),
                    (true, _) => (a, op::ADD, [other, b]),
                    (false, op::ADD) => (b, op::SUB, [other, a]),
                    (false, _) => (b, op::SUB, [a, other]),
                };
                (part, Some(e.k.terms.op(back, &args)))
            }
            (View::Ctor(i, c), _) => {
                let (head, others) = e.split(other);
                if !matches!(e.view(head), View::Ctor(j, d) if (i, c) == (j, d)) {
                    return vec![];
                }
                let pairs: Vec<_> = args.into_iter().zip(others).filter(|p| has(e, p.0)).collect();
                return pairs.into_iter().flat_map(|(a, b)| self.solutions(a, b)).collect();
            }
            _ => return vec![],
        };
        rest.map_or(vec![], |rest| self.solutions(part, rest))
    }

    /// `other / d` if `product` is `d * x` for the variable 0 and `d` divides every part of `other`.
    fn quotient(&mut self, product: Term, other: Term) -> Option<Term> {
        let (p, q) = (self.e.polynomial(product), self.e.polynomial(other));
        let [factors] = &p.monos[..] else { return None };
        let x = self.e.var(0);
        let is_x = |t: &Term| self.e.k.terms.same(*t, x);
        if p.constant != 0 || factors.iter().filter(|t| is_x(t)).count() != 1 {
            return None;
        }
        let divisor: Vec<Term> = factors.iter().copied().filter(|t| !is_x(t)).collect();
        if q.constant > 0 && !divisor.is_empty() {
            return None;
        }
        let mut constant = q.constant;
        let mut monos = vec![];
        for mut mono in q.monos {
            for &d in &divisor {
                let at = mono.iter().position(|&f| self.e.k.terms.same(f, d))?;
                mono.remove(at);
            }
            if mono.is_empty() { constant += 1 } else { monos.push(mono) }
        }
        Some(self.e.poly_term(&crate::arith::Poly::sorted(constant, monos)))
    }

    // Using a fact backwards.

    fn apply_fact(&mut self, n: &Node) -> Found {
        if n.left.chain == 0 {
            return Ok(None);
        }
        let whole = self.e.head_ind(n.target) == Some(sym::AND);
        let is_false = |e: &Elab, t| matches!(e.view(t), View::Ind(sym::FALSE));
        let never = is_false(self.e, n.target);
        for h in n.proofs() {
            let facts = if whole { self.fact(h, n).into_iter().collect() } else { self.facts(h, n) };
            for f in facts.iter().filter(|f| f.arity() > 0) {
                let contradicts = !never && is_false(self.e, f.conclusion);
                if let Some(done) = self.apply(n, f, contradicts)? {
                    return Ok(Some(done));
                }
            }
        }
        // The part of the statement that tells which facts can prove it.
        let key = self.e.key_of(self.e.plain_equation(n.target).map_or(n.target, |q| q.2));
        if never || matches!(key, Key::Var | Key::Other) {
            return Ok(None);
        }
        let library = self.library()?;
        for f in library.all.iter().filter(|f| f.key == key && f.arity() > 0) {
            // A conjunction of variables, as in `andComm`, would match every conjunction.
            let is_var = |t: &Term| matches!(self.e.view(*t), View::Var(_));
            if f.is_conjunction() && self.e.split(f.conclusion).1.iter().all(is_var) {
                continue;
            }
            if let Some(done) = self.apply(n, f, false)? {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    fn apply(&mut self, n: &Node, f: &Fact, contradicts: bool) -> Found {
        let values = if contradicts {
            vec![None; f.binders.len()]
        } else {
            match self.e.match_fact(f.conclusion, n.target, f.arity()) {
                Some(values) => values,
                None => return Ok(None),
            }
        };
        let (mut state, mut goals) = (n.state.clone(), vec![]);
        let ctx = n.goal.ctx;
        let args = self.arguments(f, values, ctx, &mut |s, ty| {
            let goal = s.e.goal(&mut state, ctx, ty, sym::CONDITION);
            goals.push(goal);
            Ok(Some(s.e.hole_term(goal.hole)))
        })?;
        let Some(args) = args else { return Ok(None) };
        if goals.iter().any(|&g| !self.e.named_goals(g).is_empty()) {
            return Ok(None);
        }
        let mut proof = self.e.proof_for(f, &args);
        if contradicts {
            proof = self.e.absurd(proof, n.target);
        }
        let next = self.e.solve_goal(state, &goals, proof);
        let left = Limits { chain: n.left.chain - 1, inductions: 0, ..n.left };
        self.each(next, |s, g| s.search(g, n.spent.clone(), left))
    }

    // Induction.

    fn induct(&mut self, n: &Node) -> Found {
        if n.left.inductions == 0 {
            return Ok(None);
        }
        let left = Limits { inductions: n.left.inductions - 1, ..n.left };
        for (x, others) in self.candidates(n).into_iter().take(3) {
            let ty = self.e.type_of_var(n.goal.ctx, x).unwrap();
            let mut carried: Vec<u32> = others.into_iter().filter(|&y| y != x && !self.e.mentions_var(ty, y)).collect();
            let changing = [&[x], &carried[..]].concat();
            for h in n.proofs() {
                let ty = self.e.type_of_var(n.goal.ctx, h.index).unwrap();
                if changing.iter().any(|&v| h.index < v && self.e.mentions_var(ty, v)) {
                    carried.push(h.index);
                }
            }
            for v in changing {
                carried.extend(self.about(n, v));
            }
            carried.retain(|&i| i != x);
            let pushed = self.push(n.state.clone(), &carried);
            let value = self.e.var(x);
            let Some(next) = self.tactic(|e, at| e.split_value(pushed, Split::induction(value, ty), at, at))? else { continue };
            // A type with many constructors has many small cases.
            self.steps += 10 * (next.open.len() as i64 - 3).max(0);
            carried.push(x);
            let spent = n.after(&carried);
            if let Some(done) = self.each(next, |s, g| s.search(g, spent.clone(), left))? {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    /// Variables that a recursive function waits for, the most frequent first, with the other variables that such functions
    /// get.
    fn candidates(&mut self, n: &Node) -> Vec<(u32, Vec<u32>)> {
        let mut found: Vec<(u32, u32)> = vec![];
        let mut others: Vec<u32> = vec![];
        let statements = std::iter::once((n.target, 2)).chain(n.proofs().map(|h| (h.ty, 1)));
        for (t, weight) in statements.collect::<Vec<_>>() {
            for call in self.e.calls(t) {
                let (head, args) = self.e.split(call);
                let at = match self.e.view(head) {
                    View::Fix(i, ..) => i,
                    View::Mutual(group, i) => self.e.k.terms.member(group, i).0,
                    _ => continue,
                };
                if let Some(&arg) = args.get(at as usize)
                    && let View::Var(x) = self.e.view(arg)
                    && self.is_recursive_var(n, x)
                {
                    match found.iter_mut().find(|f| f.0 == x) {
                        Some(f) => f.1 += weight,
                        None => found.push((x, weight)),
                    }
                }
                if weight > 1 {
                    args.into_iter().for_each(|a| self.add_moving(n, a, &mut others));
                }
            }
        }
        for (_, t) in self.stuck(n.target) {
            if let View::Var(x) = self.e.view(t)
                && self.is_recursive_var(n, x)
                && !found.iter().any(|f| f.0 == x)
            {
                found.push((x, 1));
            }
        }
        found.sort_by_key(|f| std::cmp::Reverse(f.1));
        others.sort_unstable();
        found.into_iter().map(|(x, _)| (x, others.iter().copied().filter(|&y| y != x).collect())).collect()
    }

    fn is_recursive_var(&self, n: &Node, x: u32) -> bool {
        let ind = n.hyps.iter().find(|h| h.index == x).and_then(|h| self.e.head_ind(h.ty));
        ind.is_some_and(|ind| self.e.data(ind).indices.is_empty() && self.is_recursive(ind))
    }

    /// Add the variables in `t` that are data, directly or as fields.
    fn add_moving(&self, n: &Node, t: Term, others: &mut Vec<u32>) {
        let (head, args) = self.e.split(t);
        match self.e.view(head) {
            View::Var(y) if args.is_empty() => {
                let data = |h: &Hyp| h.index == y && !h.is_proof && !matches!(self.e.view(h.ty), View::Sort(_) | View::Pi(..));
                if n.hyps.iter().any(data) && !others.contains(&y) {
                    others.push(y);
                }
            }
            View::Ctor(..) => args.into_iter().for_each(|a| self.add_moving(n, a, others)),
            _ => {}
        }
    }
}

/// The result of the search for a whole goal, inside the answer whether there was a move.
type Found2 = Option<State>;

impl Elab {
    /// Whether the file can write the name.
    fn can_name(&mut self, name: Name) -> bool {
        let Elab { k, now, .. } = self;
        now.scope.sees(&k.names, name) && !now.scope.unopened.contains_key(&name)
    }

    /// The facts that a declared property states. They are kept as long as the declaration has the same type.
    fn statement(&mut self, name: Name, ty: Term) -> Res<Rc<Vec<Rc<Fact>>>> {
        if let Some((known, facts)) = self.facts.get(&name)
            && *known == ty
        {
            return Ok(facts.clone());
        }
        let mut found = vec![];
        if let Ok(normal) = self.normalize(crate::context::EMPTY, ty) {
            let proof = self.constant(name);
            if let Some(fact) = self.fact(name, proof, normal) {
                if fact.is_conjunction() {
                    found.push(Rc::new(fact.clone()));
                }
                found.extend(self.split_fact(fact).into_iter().map(Rc::new));
            }
        }
        let facts = Rc::new(found);
        self.facts.insert(name, (ty, facts.clone()));
        Ok(facts)
    }
}
