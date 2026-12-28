//! `tauto` and `auto`: searches that try the other tactics.

use crate::env::{Diag, attempt};
use crate::goals::State;
use crate::splits::Split;
use crate::terms::View;
use crate::{Elab, Name, Res, Span, Term, sym};
use tautic_syntax::tree::Range;

type Found = Res<Option<State>>;

impl Elab {
    /// The types of all variables in normal form, the innermost first.
    fn normal_types(&mut self, state: &State) -> Res<Vec<Term>> {
        let ctx = state.open[0].ctx;
        (0..self.depth(ctx))
            .map(|i| {
                let ty = self.type_of_var(ctx, i).unwrap();
                Ok(self.normalize(ctx, ty)?)
            })
            .collect()
    }

    /// Whether the variable `i` is the one that its name means.
    fn is_visible(&self, state: &State, i: u32) -> bool {
        let ctx = state.open[0].ctx;
        let name = self.contexts.get(ctx, i).unwrap().name;
        self.find_var(ctx, name) == Some(i)
    }

    fn take_apart(&mut self, state: &State, i: u32, ty: Term, at: Span) -> Found {
        let value = self.var(i);
        self.tried(|e| e.split_value(state.clone(), Split::cases(value, ty, None), at, at))
    }

    /// Use the variable `i` to prove the first goal.
    fn apply_known(&mut self, state: &State, i: u32, ty: Term, at: Span) -> Found {
        let value = self.var(i);
        self.tried(|e| {
            let s = &mut e.store();
            e.apply(state.clone(), s, value, ty, at)
        })
    }

    pub(crate) fn tauto(&mut self, state: State, at: Span) -> Res<State> {
        let goal = state.open[0];
        match self.tauto_goal(state.isolate(), 10, &[], at)? {
            Some(done) => Ok(self.absorb(state, goal.hole, done)),
            None => {
                let goal = self.show_goal(goal)?;
                self.fail("T076", format!("'tauto' could not prove propositional goal:\n{goal}"), at)
            }
        }
    }

    /// `apart` has the levels of the hypotheses that were taken apart.
    fn tauto_goals(&mut self, mut state: State, depth: u32, apart: &[u32], at: Span) -> Found {
        for goal in state.open.clone() {
            let Some(done) = self.tauto_goal(state.focus(goal.hole).unwrap().isolate(), depth, apart, at)? else { return Ok(None) };
            state = self.absorb(state, goal.hole, done);
        }
        Ok(Some(state))
    }

    fn tauto_goal(&mut self, state: State, depth: u32, apart: &[u32], at: Span) -> Found {
        if depth == 0 {
            return Ok(None);
        }
        if let Some(done) = self.tried(|e| e.trivial(state.clone(), at))? {
            return Ok(Some(done));
        }
        let goal = state.open[0];
        let target = self.normalize(goal.ctx, goal.target)?;
        if let View::Pi(..) = self.view(target) {
            let state = self.intro(state, None, at)?;
            return self.tauto_goals(state, depth, apart, at);
        }
        let size = self.depth(goal.ctx);
        let types = self.normal_types(&state)?;
        for i in 0..size {
            let (ty, level) = (types[i as usize], size - 1 - i);
            if !apart.contains(&level)
                && matches!(self.head_ind(ty), Some(sym::FALSE | sym::AND | sym::IFF | sym::OR | sym::EXISTS))
                && self.is_visible(&state, i)
                && let Some(next) = self.take_apart(&state, i, ty, at)?
            {
                let apart = [apart, &[level]].concat();
                return self.tauto_goals(next, depth - 1, &apart, at);
            }
        }
        let head = self.head_ind(target);
        if let Some(sym::AND | sym::IFF) = head
            && let Some(next) = self.tried(|e| e.split_goal(state.clone(), at))?
        {
            return self.tauto_goals(next, depth - 1, apart, at);
        }
        // From `A => B` and `A` follows `B`.
        for i in 0..types.len() {
            let View::Pi(claim, result) = self.view(types[i]) else { continue };
            if self.mentions_var(result, 0) {
                continue;
            }
            let result = self.shift(result, -1);
            let find = |e: &Elab, t| types.iter().position(|&u| e.k.terms.same(t, u));
            if find(self, result).is_none()
                && let Some(j) = find(self, claim)
            {
                let (function, argument) = (self.var(i as u32), self.var(j as u32));
                let proof = self.app(function, argument);
                let name = self.name(&format!("_mp_{}", state.next()));
                let next = self.with_let(state.clone(), name, result, proof);
                if let Some(done) = self.tauto_goals(next, depth - 1, apart, at)? {
                    return Ok(Some(done));
                }
            }
        }
        if head == Some(sym::OR) {
            for left in [true, false] {
                if let Some(next) = self.tried(|e| e.choose(state.clone(), left, at))?
                    && let Some(done) = self.tauto_goals(next, depth - 1, apart, at)?
                {
                    return Ok(Some(done));
                }
            }
        }
        for (i, &ty) in types.iter().enumerate() {
            if let View::Pi(..) = self.view(ty)
                && let Some(next) = self.apply_known(&state, i as u32, ty, at)?
                && let Some(done) = self.tauto_goals(next, depth - 1, apart, at)?
            {
                return Ok(Some(done));
            }
        }
        let denies = |&t: &Term| matches!(self.view(t), View::Pi(_, r) if matches!(self.view(r), View::Ind(sym::FALSE)));
        if head != Some(sym::FALSE)
            && types.iter().any(denies)
            && let Some(next) = self.tried(|e| e.exfalso(state.clone(), at))?
        {
            return self.tauto_goals(next, depth - 1, apart, at);
        }
        Ok(None)
    }

    pub(crate) fn auto(&mut self, state: State, depth: i32, at: Span) -> Res<State> {
        let goal = state.open[0];
        if let Some(done) = self.auto_search(state.isolate(), depth, at)? {
            return Ok(self.absorb(state, goal.hole, done));
        }
        let goal = self.show_goal(goal)?;
        let message = format!("'auto({depth})' could not prove goal:\n{goal}");
        Err(Diag::new("T050", message, self.at(at)).hint("Try 'induction(...)', 'rewrite(...)', or inspect suggestions via AI protocol"))
    }

    fn auto_search(&mut self, state: State, depth: i32, at: Span) -> Found {
        if state.is_solved() {
            return Ok(Some(state));
        }
        if depth <= 0 {
            return Ok(None);
        }
        let goal = state.open[0];
        // A goal that is closed at once needs no other proof.
        for f in [Elab::trivial, Elab::decide] {
            if let Some(next) = self.tried(|e| f(e, state.clone(), at))? {
                return self.auto_search(next, depth, at);
            }
        }
        for f in [|e: &mut Elab, c, t, at| e.omega(c, t, false, at), Elab::cc] {
            if let Some(proof) = self.tried(|e| f(e, goal.ctx, goal.target, at))? {
                let next = self.solve_goal(state, &[], proof);
                return self.auto_search(next, depth, at);
            }
        }
        let target = self.normalize(goal.ctx, goal.target)?;
        if let View::Pi(..) = self.view(target) {
            let next = self.intro(state, None, at)?;
            return self.auto_search(next, depth, at);
        }
        let types = self.normal_types(&state)?;
        for (i, &ty) in types.iter().enumerate() {
            if matches!(self.head_ind(ty), Some(sym::AND | sym::OR | sym::FALSE | sym::EXISTS))
                && self.is_visible(&state, i as u32)
                && let Some(next) = self.take_apart(&state, i as u32, ty, at)?
                && let Some(done) = self.auto_search(next, depth - 1, at)?
            {
                return Ok(Some(done));
            }
        }
        let mut next = vec![];
        match self.head_ind(target) {
            Some(sym::AND | sym::IFF) => next.push(self.tried(|e| e.split_goal(state.clone(), at))?),
            Some(sym::OR) => {
                for left in [true, false] {
                    if let Some(s) = self.tried(|e| e.choose(state.clone(), left, at))?
                        && let Some(done) = self.auto_search(s, depth - 1, at)?
                    {
                        return Ok(Some(done));
                    }
                }
            }
            Some(sym::EQ) => {
                if let Some(proof) = self.tried(|e| e.arith(goal.ctx, goal.target, at))? {
                    let next = self.solve_goal(state, &[], proof);
                    return self.auto_search(next, depth, at);
                }
                if let Some(simpler) = self.tried(|e| e.simp(state.clone(), Range::default(), true, None, at))? {
                    if simpler.open.len() < state.open.len() {
                        return self.auto_search(simpler, depth, at);
                    }
                    let g = simpler.open[0];
                    let normal = self.normalize(g.ctx, g.target)?;
                    if !self.k.terms.same(normal, target) {
                        next.push(Some(simpler));
                    }
                }
                next.push(self.tried(|e| e.congr(state.clone(), at))?);
            }
            _ => {}
        }
        for s in next.into_iter().flatten() {
            if let Some(done) = self.auto_search(s, depth - 1, at)? {
                return Ok(Some(done));
            }
        }
        for i in 0..types.len() as u32 {
            let ty = self.type_of_var(goal.ctx, i).unwrap();
            if let Some(next) = self.apply_known(&state, i, ty, at)?
                && let Some(done) = self.auto_search(next, depth - 1, at)?
            {
                return Ok(Some(done));
            }
        }
        for rule in self.env.hints.clone() {
            if let Some(next) = self.apply_rule(&state, rule, at)?
                && let Some(done) = self.auto_search(next, depth - 1, at)?
            {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }

    /// Use the declaration `rule`, if there is one, to prove the first goal.
    pub(crate) fn apply_rule(&mut self, state: &State, rule: Name, at: Span) -> Found {
        let rule = self.constant(rule);
        let Some(ty) = self.type_of_head(rule) else { return Ok(None) };
        let mark = self.mark();
        let s = &mut self.store();
        let found = attempt(self.apply(state.clone(), s, rule, ty, at))?;
        if found.is_err() {
            self.undo(mark);
        }
        Ok(found.ok())
    }
}
