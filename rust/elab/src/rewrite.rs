//! Rewriting with equations, in the goal or in a hypothesis.

use crate::env::attempt;
use crate::goals::State;
use crate::metas::Store;
use crate::terms::View;
use crate::{Ctx, Elab, Fast, Name, Res, Span, Term, sym};
use tautic_syntax::tree::{Expr, ExprId, Range};

/// What has been done with a part under a number of variables. Terms share most of their parts.
type Seen<T> = Fast<(Term, u32), T>;

impl Elab {
    /// `t` with `new` in place of each `part`.
    pub(crate) fn replace(&mut self, t: Term, part: Term, new: Term) -> Term {
        self.replace_under(t, 0, &mut vec![(part, new)], &mut Seen::default())
    }

    fn replace_under(&mut self, t: Term, under: u32, forms: &mut Vec<(Term, Term)>, seen: &mut Seen<Term>) -> Term {
        if let Some(&done) = seen.get(&(t, under)) {
            return done;
        }
        while forms.len() <= under as usize {
            let &(part, new) = forms.last().unwrap();
            forms.push((self.shift(part, 1), self.shift(new, 1)));
        }
        let (part, new) = forms[under as usize];
        let terms = &self.k.terms;
        let result = if terms.same(t, part) {
            new
        } else if terms.loose(t) < terms.loose(part) {
            t
        } else {
            let parts = self.parts(t);
            let mapped: Vec<Term> = parts.iter().map(|&(p, k)| self.replace_under(p, under + k, forms, seen)).collect();
            if parts.iter().zip(&mapped).all(|(a, b)| a.0 == *b) {
                t
            } else {
                self.k.terms.rebuild(self.k.terms.node(t), &mapped)
            }
        };
        seen.insert((t, under), result);
        result
    }

    /// Whether `part` occurs in `t`.
    pub(crate) fn occurs(&mut self, t: Term, part: Term) -> bool {
        self.occurs_under(t, 0, &mut vec![part], &mut Seen::default())
    }

    fn occurs_under(&mut self, t: Term, under: u32, forms: &mut Vec<Term>, seen: &mut Seen<()>) -> bool {
        if seen.insert((t, under), ()).is_some() {
            return false;
        }
        while forms.len() <= under as usize {
            let last = *forms.last().unwrap();
            forms.push(self.shift(last, 1));
        }
        let (terms, part) = (&self.k.terms, forms[under as usize]);
        terms.same(t, part)
            || terms.loose(t) >= terms.loose(part)
                && self.parts(t).into_iter().any(|(p, k)| self.occurs_under(p, under + k, forms, seen))
    }

    /// `t` with a new variable 0 in place of each `part`, or nothing if there is none.
    pub(crate) fn without(&mut self, t: Term, part: Term) -> Option<Term> {
        let (t, part) = (self.shift(t, 1), self.shift(part, 1));
        let var = self.var(0);
        let new = self.replace(t, part, var);
        (new != t).then_some(new)
    }

    pub(crate) fn rewrite_with(&mut self, mut state: State, rules: Range<ExprId>, reverse: bool, target: Option<Name>, at: Span) -> Res<State> {
        for rule in self.exprs(rules) {
            state = self.rewrite_rule(state, rule, reverse, target, at)?;
        }
        Ok(state)
    }

    pub(crate) fn rewrite_rule(&mut self, state: State, rule: ExprId, reverse: bool, target: Option<Name>, at: Span) -> Res<State> {
        if target != Some(sym::STAR) {
            let s = &mut self.store();
            let (proof, ty) = self.infer_expr(s, state.open[0].ctx, rule)?;
            return self.rewrite_by(state, s, proof, ty, reverse, target, at);
        }
        let itself = if let Expr::Var { name } = self.tree[rule] { Some(name) } else { None };
        let mut places: Vec<Option<Name>> = self.known_names(state.open[0].ctx).into_iter().map(Some).filter(|n| *n != itself).collect();
        places.push(None);
        let (mut state, mut changed) = (state, false);
        for place in places {
            let before = state.clone();
            if let Some(next) = self.tried(|e| e.rewrite_rule(before, rule, reverse, place, at))? {
                (state, changed) = (next, true);
            }
        }
        if changed { Ok(state) } else { self.fail("T015", "'rewrite(...) in *' did not match any hypothesis or the goal", at) }
    }

    /// The names of the variables, each once, the innermost first.
    fn known_names(&self, ctx: Ctx) -> Vec<Name> {
        let mut names = vec![];
        for entry in self.contexts.iter(ctx) {
            if !names.contains(&entry.name) {
                names.push(entry.name);
            }
        }
        names
    }

    /// Rewrite with a proof whose type is known.
    pub(crate) fn rewrite_core(&mut self, state: State, proof: Term, ty: Term, reverse: bool, target: Option<Name>, at: Span) -> Res<State> {
        let s = &mut self.store();
        self.rewrite_by(state, s, proof, ty, reverse, target, at)
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite_by(&mut self, state: State, s: &mut Store, proof: Term, ty: Term, reverse: bool, target: Option<Name>, at: Span) -> Res<State> {
        let goal = state.open[0];
        let (ctx, depth) = (goal.ctx, self.depth(goal.ctx));
        let place = match target {
            None => None,
            Some(name) => match self.find_var(ctx, name) {
                Some(i) => Some((name, i)),
                None => {
                    let name = self.text(name);
                    return self.fail("T039", format!("Unknown hypothesis '{name}' in 'rewrite ... in {name}'"), at);
                }
            },
        };
        // The arguments of the rule are found by matching.
        let (mut proof, mut ty) = (proof, self.zonk(ty, depth));
        for _ in 0..16 {
            let Some((binder, result)) = self.as_pi(ctx, ty)? else { break };
            let arg = self.fresh(s, depth, binder.ty, Some(binder.name));
            proof = self.app(proof, arg);
            ty = self.instantiate(result, &[arg]);
        }
        let Some((eq, sides)) = self.as_equation(ctx, ty)? else {
            let message = format!("Rewrite spec must have an equality type ('==='), found '{}'", self.show(ty, ctx));
            return self.fail("T014", message, at);
        };
        let pattern = sides[if reverse { 2 } else { 1 }];
        let zonked = self.zonk(pattern, depth);
        let normal = self.normalize(ctx, zonked)?;
        if matches!(self.view(normal), View::Const(m) if Elab::is_meta(m)) {
            return self.fail("T015", "Rewrite pattern reduces to a bare metavariable", at);
        }
        let whole = match place {
            None => goal.target,
            Some((_, i)) => self.type_of_var(ctx, i).unwrap(),
        };
        let whole = self.normalize(ctx, whole)?;
        if !self.unsolved(s).is_empty() && !self.match_part(s, ctx, pattern, sides[0], whole, &mut Fast::default())? {
            let pattern = self.zonk(pattern, depth);
            let (pattern, whole) = (self.show(pattern, ctx), self.show(whole, ctx));
            let message = match place {
                None => format!("Rewrite pattern '{pattern}' did not match any subterm of goal '{whole}'"),
                Some((n, _)) => {
                    format!("Rewrite pattern '{pattern}' did not match any subterm of hypothesis '{} : {whole}'", self.text(n))
                }
            };
            return self.fail("T015", message, at);
        }
        let [own, left, right] = sides.map(|t| self.zonk(t, depth));
        let proof = self.zonk(proof, depth);
        if !self.unsolved(s).is_empty() {
            return self.fail("T015", "Could not instantiate all arguments of rewrite spec", at);
        }
        let (from, to) = if reverse { (right, left) } else { (left, right) };
        let part = self.normalize(ctx, from)?;
        let Some(body) = self.without(whole, part) else {
            let from = self.show(from, ctx);
            let message = match place {
                None => format!("Rewrite target '{from}' does not occur in goal '{}'", self.show(whole, ctx)),
                Some((n, _)) => format!("Rewrite target '{from}' does not occur in hypothesis '{}'", self.text(n)),
            };
            return self.fail("T015", message, at);
        };
        let new = self.instantiate(body, &[to]);
        let new = self.normalize(ctx, new)?;
        Ok(match place {
            // The goal goes from the new statement back to the old one.
            None => {
                let back = if reverse { proof } else { self.flipped(eq, own, left, proof) };
                self.one(state, ctx, new, |e, hole| e.transport(eq, own, to, body, back, hole))
            }
            Some((name, i)) => {
                let there = if reverse { self.flipped(eq, own, left, proof) } else { proof };
                let old = self.var(i);
                let known = self.transport(eq, own, from, body, there, old);
                self.with_let(state, name, new, known)
            }
        })
    }

    /// Solve the unknown parts of `pattern` so that it becomes a part of `t` that is not under a variable.
    fn match_part(&mut self, s: &mut Store, ctx: Ctx, pattern: Term, ty: Term, t: Term, seen: &mut Fast<Term, ()>) -> Res<bool> {
        if seen.insert(t, ()).is_some() {
            return Ok(false);
        }
        if let Ok(own) = attempt(self.infer(ctx, t))? {
            let saved = self.save(s);
            if self.unifies(s, ctx, own, ty, false)? && self.unifies(s, ctx, pattern, t, false)? && self.unsolved(s).is_empty() {
                return Ok(true);
            }
            self.restore(s, &saved);
        }
        let parts = match self.view(t) {
            View::App(f, a) => vec![f, a],
            View::Match(m) => (0..m.num_params).map(|i| self.k.terms.term_at(m.params + i)).chain([m.scrutinee]).collect(),
            _ => vec![],
        };
        for p in parts {
            if self.match_part(s, ctx, pattern, ty, p, seen)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // `simp`

    pub(crate) fn simp(&mut self, state: State, rules: Range<ExprId>, hypotheses: bool, target: Option<Name>, at: Span) -> Res<State> {
        match target {
            None => self.simp_goal(state, rules, hypotheses, at),
            Some(sym::STAR) => {
                let mut state = state;
                for name in self.known_names(state.open[0].ctx) {
                    let before = state.clone();
                    if let Some(next) = self.tried(|e| e.simp_known(before, rules, hypotheses, name, at))? {
                        state = next;
                    }
                }
                self.simp_goal(state, rules, hypotheses, at)
            }
            Some(name) => self.simp_known(state, rules, hypotheses, name, at),
        }
    }

    fn simp_known(&mut self, state: State, rules: Range<ExprId>, hypotheses: bool, name: Name, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let Some(i) = self.find_var(ctx, name) else {
            let name = self.text(name);
            return self.fail("T039", format!("Unknown hypothesis '{name}' in 'simp in {name}'"), at);
        };
        let ty = self.type_of_var(ctx, i).unwrap();
        let normal = self.normalize(ctx, ty)?;
        let state = if self.k.terms.same(ty, normal) {
            state
        } else {
            let old = self.var(i);
            self.with_let(state, name, normal, old)
        };
        self.simp_rounds(state, rules, hypotheses, Some(name), at)
    }

    fn simp_goal(&mut self, state: State, rules: Range<ExprId>, hypotheses: bool, at: Span) -> Res<State> {
        let goal = state.open[0];
        let normal = self.normalize(goal.ctx, goal.target)?;
        let state = self.restate(state, goal.ctx, normal);
        let state = self.simp_rounds(state, rules, hypotheses, None, at)?;
        if let Ok(done) = attempt(self.by_refl(state.clone(), at))? {
            return Ok(done);
        }
        Ok(self.by_truth(&state)?.unwrap_or(state))
    }

    fn simp_rounds(&mut self, mut state: State, rules: Range<ExprId>, hypotheses: bool, target: Option<Name>, at: Span) -> Res<State> {
        for _ in 0..12 {
            match self.simp_once(&state, rules, hypotheses, target, at)? {
                Some(next) => state = next,
                None => break,
            }
        }
        Ok(state)
    }

    /// The first rewrite that works: with a rule of the tactic, an equation among the hypotheses, or a `simp` rule.
    fn simp_once(&mut self, state: &State, rules: Range<ExprId>, hypotheses: bool, target: Option<Name>, at: Span) -> Res<Option<State>> {
        for rule in self.exprs(rules) {
            if let Some(next) = self.tried(|e| e.rewrite_rule(state.clone(), rule, false, target, at))? {
                return Ok(Some(next));
            }
        }
        let ctx = state.open[0].ctx;
        let own = target.and_then(|n| self.find_var(ctx, n));
        for i in 0..if hypotheses { self.depth(ctx) } else { 0 } {
            let ty = self.type_of_var(ctx, i).unwrap();
            if own == Some(i) {
                continue;
            }
            let Some((_, [_, left, right])) = self.as_equation(ctx, ty)? else { continue };
            // `x === f(x)` would go on forever.
            if self.occurs(right, left) {
                continue;
            }
            let rule = self.var(i);
            if let Some(next) = self.tried(|e| e.rewrite_core(state.clone(), rule, ty, false, target, at))? {
                return Ok(Some(next));
            }
        }
        for rule in self.env.simp.clone() {
            let rule = self.constant(rule);
            let Some(ty) = self.type_of_head(rule) else { continue };
            if let Some(next) = self.tried(|e| e.rewrite_core(state.clone(), rule, ty, false, target, at))? {
                return Ok(Some(next));
            }
        }
        Ok(None)
    }
}
