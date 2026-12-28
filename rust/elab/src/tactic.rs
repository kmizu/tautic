//! Proofs by tactics: which tactic runs next, on which goal, and what happens when one fails.
//!
//! A tactic takes a [`State`] and gives the next one, by solving the first goal with a term that may have new holes. The
//! kernel checks the finished term, so nothing here has to be trusted.

use crate::env::{Diag, Hole};
use crate::goals::{Goal, State};
use crate::records::Head;
use crate::terms::View;
use crate::{Ctx, Elab, Name, Res, Span, Term, sym};
use tautic_syntax::tree::{Range, Spanned, TacId, Tactic, TacticCaseBranch};

impl Elab {
    /// The proof of `target` that a tactic block gives. `label` names the first goal in messages.
    pub fn prove_by(&mut self, ctx: Ctx, target: Term, label: &str, tactics: Range<TacId>, at: Span) -> Res<Term> {
        self.without_places(ctx, target, |e, ctx, target| e.prove_with(ctx, target, label, tactics, at))
    }

    fn prove_with(&mut self, ctx: Ctx, target: Term, label: &str, tactics: Range<TacId>, at: Span) -> Res<Term> {
        let state = self.start(ctx, target, label);
        let state = self.run_block(state, tactics, at)?;
        if let Some(proof) = self.proof(&state) {
            return Ok(proof);
        }
        let goals = self.show_goals(&state.open)?;
        let message = match label {
            "by" => format!("Incomplete tactic proof:\n{goals}"),
            _ => format!("Incomplete proof for '{label}': {} unsolved goal(s)\n{goals}", state.open.len()),
        };
        self.fail("E020", message, at)
    }

    /// The result of `f` if it works. A limit still ends the whole declaration.
    pub(crate) fn tried<T>(&mut self, f: impl FnOnce(&mut Elab) -> Res<T>) -> Res<Option<T>> {
        let outer = std::mem::replace(&mut self.quiet, true);
        let result = self.attempt(f);
        self.quiet = outer;
        Ok(result?.ok())
    }

    pub(crate) fn run_all(&mut self, mut state: State, tactics: Range<TacId>) -> Res<State> {
        for t in self.tree.get(tactics).to_vec() {
            state = self.run_tactic(state, t)?;
        }
        Ok(state)
    }

    /// Run `f` on a goal, which is then the only one that it can see.
    pub(crate) fn on_goal(&mut self, state: State, hole: Name, f: impl FnOnce(&mut Elab, State) -> Res<State>) -> Res<State> {
        let Some(focused) = state.focus(hole) else { return Ok(state) };
        let proof = f(self, focused.isolate())?;
        if let Some(trace) = &mut self.trace {
            trace.left(hole, &proof);
        }
        Ok(self.absorb(state, hole, proof))
    }

    /// Run `f` on each goal that is not in `known`.
    fn on_new(&mut self, mut state: State, known: &[Name], f: impl Fn(&mut Elab, State) -> Res<State>) -> Res<State> {
        let goals: Vec<Name> = state.open.iter().map(|g| g.hole).filter(|h| !known.contains(h)).collect();
        for hole in goals {
            state = self.on_goal(state, hole, &f)?;
        }
        Ok(state)
    }

    pub(crate) fn run_tactic(&mut self, state: State, t: TacId) -> Res<State> {
        let at = t.span(&self.tree);
        let tactic = self.tree[t];
        let Some(&goal) = state.open.first() else {
            return match tactic {
                Tactic::Try { .. } | Tactic::Repeat { .. } | Tactic::AllGoals { .. } => Ok(state),
                _ => Err(Diag::new("T001", "No open goals remaining for tactic", self.at(at))
                    .hint("The proof is complete before this tactic. Remove it")),
            };
        };
        match tactic {
            Tactic::Block { stmts } => self.run_block(state, stmts, at),
            Tactic::Try { body } => {
                let kept = state.clone();
                Ok(self.tried(|e| e.on_goal(state, goal.hole, |e, s| e.run_all(s, body)))?.unwrap_or(kept))
            }
            Tactic::Repeat { body, steps } => self.repeat(state, body, steps.unwrap_or(32)),
            Tactic::AllGoals { body } => self.on_new(state, &[], |e, s| e.run_all(s, body)),
            Tactic::First { branches } => {
                for body in self.tree.get(branches).to_vec() {
                    let start = state.clone();
                    if let Some(done) = self.tried(|e| e.on_goal(start, goal.hole, |e, s| e.run_all(s, body)))? {
                        return Ok(done);
                    }
                }
                self.fail("T074", "All branches of 'first { ... }' failed", at)
            }
            Tactic::SeqAll { first, after } => {
                let known: Vec<Name> = state.open[1..].iter().map(|g| g.hole).collect();
                let state = self.run_tactic(state, first)?;
                self.on_new(state, &known, |e, s| e.run_tactic(s, after))
            }
            Tactic::Induction { target, cases } => {
                let others = state.open.len() - 1;
                let state = self.split_expr(state, target, None, cases, true, at)?;
                self.run_cases(state, others, cases)
            }
            Tactic::Cases { target, eq, cases } => {
                let others = state.open.len() - 1;
                let state = self.split_expr(state, target, eq, cases, false, at)?;
                self.run_cases(state, others, cases)
            }
            Tactic::ByCases { cond, eq, cases } => {
                let others = state.open.len() - 1;
                let eq = eq.unwrap_or_else(|| self.name("hCase"));
                let state = self.split_expr(state, cond, Some(eq), cases, false, at)?;
                self.run_cases(state, others, cases)
            }
            Tactic::Have { name, ty, proof } => {
                let state = self.have(state, name, ty)?;
                let hole = state.open[0].hole;
                self.on_goal(state, hole, |e, s| {
                    let s = e.run_block(s, proof, at)?;
                    if s.is_solved() {
                        return Ok(s);
                    }
                    let goals = e.show_goals(&s.open)?;
                    e.fail("T037", format!("'have({})' proof incomplete:\n{goals}", e.text(name)), at)
                })
            }
            _ => self.step(state, goal, tactic, at),
        }
    }

    fn repeat(&mut self, mut state: State, body: Range<TacId>, limit: i32) -> Res<State> {
        for _ in 0..limit {
            let Some(&goal) = state.open.first() else { break };
            let before = state.clone();
            let next = self.tried(|e| e.on_goal(before, goal.hole, |e, s| e.run_all(s, body)))?;
            let Some(next) = next else { break };
            let same = next.open.len() == state.open.len()
                && next.open.first().is_some_and(|g| self.k.terms.same(g.target, goal.target) && self.same_ctx(g.ctx, goal.ctx));
            if same {
                break;
            }
            state = next;
        }
        Ok(state)
    }

    fn same_ctx(&self, a: Ctx, b: Ctx) -> bool {
        let same = |a: &Term, b: &Term| self.k.terms.same(*a, *b);
        a == b
            || self.depth(a) == self.depth(b)
                && self.contexts.iter(a).zip(self.contexts.iter(b)).all(|(x, y)| {
                    x.name == y.name
                        && same(&x.ty, &y.ty)
                        && x.value.is_some() == y.value.is_some()
                        && x.value.iter().zip(&y.value).all(|(a, b)| same(a, b))
                })
    }

    /// Run the written cases on the goals that a split has made in front of the `others` last ones.
    fn run_cases(&mut self, mut state: State, others: usize, cases: Range<TacticCaseBranch>) -> Res<State> {
        let cases = self.tree.get(cases).to_vec();
        if cases.is_empty() {
            return Ok(state);
        }
        let created = state.open[..state.open.len() - others].to_vec();
        for goal in created {
            let label = self.goals.label(goal.hole);
            let Some(case) = cases.iter().rev().find(|c| self.text(label).strip_prefix("case ") == Some(self.text(c.ctor))) else {
                continue;
            };
            state = self.on_goal(state, goal.hole, |e, s| {
                let s = e.run_block(s, case.body, case.span)?;
                if s.is_solved() {
                    return Ok(s);
                }
                let goals = e.show_goals(&s.open)?;
                e.fail("T023", format!("Case '{}' left unsolved goal(s):\n{goals}", e.text(case.ctor)), case.span)
            })?;
        }
        Ok(state)
    }

    /// A tactic that works on the first goal.
    pub(crate) fn step(&mut self, state: State, goal: Goal, tactic: Tactic, at: Span) -> Res<State> {
        let names = |e: &Elab, r| e.tree.get(r).to_vec();
        match tactic {
            Tactic::Intro { names: r } => {
                let names: Vec<Name> = names(self, r);
                if names.is_empty() {
                    return self.intro(state, None, at);
                }
                names.into_iter().try_fold(state, |s, n| {
                    if s.is_solved() { Ok(s) } else { self.intro(s, Some(n), at) }
                })
            }
            Tactic::Exact { term } => self.exact(state, term, at),
            Tactic::Apply { term } => {
                let s = &mut self.store();
                let (term, ty) = self.infer_expr(s, goal.ctx, term)?;
                self.apply(state, s, term, ty, at)
            }
            Tactic::Refine { term } => self.refine_goal(state, term, at),
            Tactic::Refl => self.by_refl(state, at),
            Tactic::Symmetry => self.swap_sides(state, at),
            Tactic::Trans { middle } => self.through(state, middle, at),
            Tactic::Rewrite { rules, reverse, target } => self.rewrite_with(state, rules, reverse, target, at),
            Tactic::Congr => self.congr(state, at),
            Tactic::Obtain { binders, source } => {
                let binders: Vec<Name> = names(self, binders);
                let s = &mut self.store();
                let (term, ty) = self.infer_expr(s, goal.ctx, source)?;
                let depth = self.depth(goal.ctx);
                let (term, ty) = (self.zonk(term, depth), self.zonk(ty, depth));
                self.obtain(state, &binders, term, ty, at)
            }
            Tactic::Revert { names: r } => names(self, r).into_iter().try_fold(state, |s, n| self.revert(s, n, at)),
            Tactic::Rename { from, to } => self.rename(state, from, to, at),
            Tactic::Exfalso => self.exfalso(state, at),
            Tactic::Subst { hypothesis } => {
                let start = state.clone();
                match self.tried(|e| e.rewrite_rule(start, hypothesis, false, None, at))? {
                    Some(done) => Ok(done),
                    None => self.rewrite_rule(state, hypothesis, true, None, at),
                }
            }
            Tactic::Specialize { hypothesis, args } => self.specialize(state, hypothesis, args, at),
            Tactic::Split => self.split_goal(state, at),
            Tactic::LeftBranch => self.choose(state, true, at),
            Tactic::RightBranch => self.choose(state, false, at),
            Tactic::ExistsWitness { witness } => self.give_witness(state, witness, at),
            Tactic::Contradiction => self.contradiction(state, at),
            Tactic::Discriminate { hypothesis } => self.discriminate(state, hypothesis, at),
            Tactic::Injection { hypothesis, names: r } => {
                let names: Vec<Name> = names(self, r);
                let s = &mut self.store();
                let (term, ty) = self.infer_expr(s, goal.ctx, hypothesis)?;
                let depth = self.depth(goal.ctx);
                let (term, ty) = (self.zonk(term, depth), self.zonk(ty, depth));
                self.injection(state, term, ty, &names, at)
            }
            Tactic::Unfold { name } => {
                if self.def(name).is_none() {
                    return self.fail("T040", format!("Cannot unfold unknown definition '{}'", self.text(name)), at);
                }
                let target = self.normalize(goal.ctx, goal.target)?;
                Ok(self.restate(state, goal.ctx, target))
            }
            Tactic::Simp { rules, hypotheses, target } => self.simp(state, rules, hypotheses, target, at),
            Tactic::Arith => {
                let proof = self.arith(goal.ctx, goal.target, at)?;
                Ok(self.solve_goal(state, &[], proof))
            }
            Tactic::Omega { written } => {
                let proof = self.omega(goal.ctx, goal.target, written, at);
                let proof = self.with_goal(proof, goal)?;
                Ok(self.solve_goal(state, &[], proof))
            }
            Tactic::CongruenceClosure => {
                let proof = self.cc(goal.ctx, goal.target, at);
                let proof = self.with_goal(proof, goal)?;
                Ok(self.solve_goal(state, &[], proof))
            }
            Tactic::Tauto => self.tauto(state, at),
            Tactic::Trivial => self.trivial(state, at),
            Tactic::Auto { depth } => self.auto(state, depth.unwrap_or(5), at),
            Tactic::AutoCases { depth } => self.auto_cases(state, depth.unwrap_or(8), at),
            Tactic::AutoVerify { lemmas, depth } => {
                let lemmas = self.exprs(lemmas);
                self.verify(state, &lemmas, depth.unwrap_or(10), at)
            }
            Tactic::SmartInduction { target } => self.smart_induction(state, target, at),
            Tactic::Decide => self.decide(state, at),
            Tactic::Assumption => self.assumption(state, at),
            Tactic::Sorry => {
                let proof = self.sorry(goal.ctx, goal.target)?;
                Ok(self.solve_goal(state, &[], proof))
            }
            Tactic::Hole { name } => {
                let known = self.env.order.len();
                self.env.holes.push(Hole { name, at: self.at(at), ctx: goal.ctx, ty: goal.target, known });
                if self.now.holes_are_sorry {
                    let proof = self.sorry(goal.ctx, goal.target)?;
                    return Ok(self.solve_goal(state, &[], proof));
                }
                let shown = self.show_goal(goal)?;
                self.fail("H001", format!("Proof hole ?{}:\n{shown}", name.map_or("", |n| self.text(n))), at)
            }
            _ => unreachable!("`run_tactic` handles the others"),
        }
    }

    // `prove`, `verify` and `decreasing_by`

    /// Tactics that solve a goal at once or not at all, cheap ones first.
    fn direct(&mut self, state: &State, at: Span) -> Res<Option<Term>> {
        const DIRECT: [Tactic; 10] = [
            Tactic::Refl,
            Tactic::Assumption,
            Tactic::Contradiction,
            Tactic::Discriminate { hypothesis: None },
            Tactic::Trivial,
            Tactic::Arith,
            Tactic::Omega { written: false },
            Tactic::CongruenceClosure,
            Tactic::Tauto,
            Tactic::Decide,
        ];
        for tactic in DIRECT {
            let done = self.tried(|e| e.step(state.clone(), state.open[0], tactic, at))?;
            if let Some(proof) = done.and_then(|s| self.proof(&s)) {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// The proof that `prove` finds.
    pub fn auto_prove(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        self.without_places(ctx, target, |e, ctx, target| e.prove_alone(ctx, target, at))
    }

    fn prove_alone(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        if let Some(proof) = self.effect_evidence(ctx, target)? {
            return Ok(proof);
        }
        let state = self.start(ctx, target, "prove");
        if let Some(proof) = self.direct(&state, at)? {
            return Ok(proof);
        }
        // Normalize, and rewrite with equations among the hypotheses.
        if let Some(simpler) = self.tried(|e| e.simp(state.clone(), Range::default(), true, None, at))? {
            let proof = if simpler.is_solved() { self.proof(&simpler) } else { self.direct(&simpler, at)? };
            if let Some(proof) = proof {
                return Ok(proof);
            }
        }
        if let Some(done) = self.tried(|e| e.auto(state.clone(), 5, at))? {
            return Ok(self.partial_proof(&done));
        }
        let goal = self.show_goal(state.open[0])?;
        self.fail("E057", format!("'prove' could not automatically prove goal:\n{goal}"), at)
    }

    /// The proof that `verify` finds.
    pub fn auto_verify(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        self.without_places(ctx, target, |e, ctx, target| e.verify_alone(ctx, target, at))
    }

    fn verify_alone(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        if let Some(proof) = self.effect_evidence(ctx, target)? {
            return Ok(proof);
        }
        let state = self.start(ctx, target, "verify");
        let state = self.verify(state, &[], 10, at)?;
        match self.proof(&state) {
            Some(proof) => Ok(proof),
            None => self.fail("T030", "'verify' left open goals", at),
        }
    }

    /// The proof that a row of effects has an effect, or has all effects of another row.
    fn effect_evidence(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        let Head::Ind(claim @ (sym::HAS_EFF | sym::SUB_ROW)) = self.head(ctx, target)? else { return Ok(None) };
        let args = self.args_of(ctx, target)?;
        let &[sub, row] = &args[..] else { return Ok(None) };
        let hyps: Vec<Term> =
            if claim == sym::HAS_EFF { (0..self.depth(ctx)).filter_map(|i| self.type_of_var(ctx, i)).collect() } else { vec![] };
        let Some(proof) = self.in_row(ctx, claim, sub, row, &hyps)? else { return Ok(None) };
        Ok(crate::env::attempt(self.check(ctx, proof, target))?.is_ok().then_some(proof))
    }

    /// `sub` and `row` are in normal form.
    fn in_row(&mut self, ctx: Ctx, claim: Name, sub: Term, row: Term, hyps: &[Term]) -> Res<Option<Term>> {
        let wanted = self.ind_apps(claim, &[sub, row]);
        for (i, &ty) in hyps.iter().enumerate() {
            if self.head(ctx, ty)? == Head::Ind(claim) && self.convertible(ctx, ty, wanted)? {
                return Ok(Some(self.var(i as u32)));
            }
        }
        if self.k.terms.same(sub, row) {
            let ctor = if claim == sym::HAS_EFF { sym::HERE } else { sym::REFL_CTOR };
            return Ok(Some(self.ctor_apps(claim, ctor, &[sub])));
        }
        let (head, args) = self.split(row);
        if let (View::Ind(sym::EFF_ADD), &[left, right]) = (self.view(head), &args[..]) {
            for (ctor, part) in [(sym::IN_LEFT, left), (sym::IN_RIGHT, right)] {
                if let Some(proof) = self.in_row(ctx, claim, sub, part, hyps)? {
                    return Ok(Some(self.ctor_apps(claim, ctor, &[sub, left, right, proof])));
                }
            }
        }
        Ok(None)
    }

    /// The proof that a measure gets smaller, by `decreasing_by` or by a search.
    pub fn prove_decrease(&mut self, ctx: Ctx, goal: Term, tactics: Option<Range<TacId>>, at: Span) -> Res<Term> {
        // The measured function is not special inside the proof.
        let measured = self.now.measured.take();
        let result = self.without_places(ctx, goal, |e, ctx, goal| e.decrease(ctx, goal, tactics, at));
        self.now.measured = measured;
        result
    }

    fn decrease(&mut self, ctx: Ctx, target: Term, tactics: Option<Range<TacId>>, at: Span) -> Res<Term> {
        let start = self.start(ctx, target, "termination_by");
        if let Some(tactics) = tactics {
            let done = self.run_all(start, tactics)?;
            if let Some(proof) = self.proof(&done) {
                return Ok(proof);
            }
            let goals = self.show_goals(&done.open)?;
            return self.fail("K020", format!("Well-founded termination proof incomplete in 'decreasing_by':\n{goals}"), at);
        }
        // What the branches around the call know about the values that they take apart.
        let mut rewritten = start.clone();
        for (i, entry) in self.contexts.iter(ctx).collect::<Vec<_>>().into_iter().enumerate() {
            if self.text(entry.name).starts_with("_wf_eq_") {
                let (rule, ty) = (self.var(i as u32), self.type_of_var(ctx, i as u32).unwrap());
                let before = rewritten.clone();
                if let Some(next) = self.tried(|e| e.rewrite_core(before, rule, ty, false, None, at))? {
                    rewritten = next;
                }
            }
        }
        // `Lt` stays as it is first, so that the statements of the `wf` rules match.
        let mut states = vec![start.clone(), rewritten.clone()];
        for state in [&rewritten, &start] {
            states.push(self.compute_sides(state.clone())?);
        }
        for state in states {
            if let Some(proof) = self.prove_smaller(ctx, target, state, at)? {
                return Ok(proof);
            }
        }
        for state in [rewritten, start] {
            if let Some(simpler) = self.tried(|e| e.simp(state, Range::default(), true, None, at))?
                && let Some(proof) = self.prove_smaller(ctx, target, simpler, at)?
            {
                return Ok(proof);
            }
        }
        let normal = self.normalize(ctx, target)?;
        let message = format!("Could not automatically prove well-founded measure decrease:\n  ⊢ {}", self.show(normal, ctx));
        Err(Diag::new("K020", message, self.at(at)).hint("Add a 'decreasing_by { ... }' tactic block or annotate a helper spec with '@wf'"))
    }

    fn prove_smaller(&mut self, ctx: Ctx, target: Term, state: State, at: Span) -> Res<Option<Term>> {
        let Some(done) = self.search_smaller(state, 4, at)? else { return Ok(None) };
        let proof = self.partial_proof(&done);
        Ok(crate::env::attempt(self.check(ctx, proof, target))?.is_ok().then_some(proof))
    }

    /// Normalize both sides of `Lt(a, b)`, but not `Lt` itself.
    fn compute_sides(&mut self, state: State) -> Res<State> {
        let Some(&goal) = state.open.first() else { return Ok(state) };
        let (head, args) = self.split(goal.target);
        let (View::Const(sym::LT), &[a, b]) = (self.view(head), &args[..]) else { return Ok(state) };
        let sides = [self.normalize(goal.ctx, a)?, self.normalize(goal.ctx, b)?];
        let target = self.apps(head, &sides);
        Ok(self.restate(state, goal.ctx, target))
    }

    fn search_smaller(&mut self, state: State, depth: u32, at: Span) -> Res<Option<State>> {
        if state.is_solved() {
            return Ok(Some(state));
        }
        if depth == 0 {
            return Ok(None);
        }
        let quick = [
            Tactic::Assumption,
            Tactic::Refl,
            Tactic::Decide,
            Tactic::Omega { written: false },
            Tactic::Auto { depth: Some(6) },
        ];
        for tactic in quick {
            if let Some(next) = self.tried(|e| e.step(state.clone(), state.open[0], tactic, at))?
                && next.open.len() < state.open.len()
                && let Some(done) = self.search_smaller(next, depth - 1, at)?
            {
                return Ok(Some(done));
            }
        }
        let mut rules = self.env.wf.clone();
        for rule in ["ltSelfSucc", "ltOfLeSucc", "leSuccMono", "subLtSelf", "modLtDivisor", "halfLtSelf", "lengthFilterLe"] {
            let rule = self.name(rule);
            if !rules.contains(&rule) {
                rules.push(rule);
            }
        }
        for rule in rules {
            let Some(ty) = self.def(rule).map(|d| d.ty) else { continue };
            let term = self.constant(rule);
            if let Some(next) = self.tried(|e| {
                let s = &mut e.store();
                e.apply(state.clone(), s, term, ty, at)
            })? && let Some(done) = self.search_smaller(next, depth - 1, at)?
            {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    /// An error of a decision procedure that ends where the goal belongs shows it.
    fn with_goal(&mut self, proof: Res<Term>, goal: Goal) -> Res<Term> {
        match proof {
            Err(mut e) if e.problem.message.ends_with("goal:") || e.problem.message.ends_with("closure:") => {
                let shown = self.show_goal(goal)?;
                e.problem.message += &format!("\n{shown}");
                Err(e)
            }
            other => other,
        }
    }
}
