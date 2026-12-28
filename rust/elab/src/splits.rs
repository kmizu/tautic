//! Taking a value apart: `cases`, `induction`, `auto_cases` and `smart_induction`.

use crate::env::attempt;
use crate::goals::State;
use crate::terms::{Binder, View};
use crate::{Ctx, Elab, Name, Res, Span, Term, sym};
use tautic_syntax::tree::{ExprId, Range, Spanned, TacticCaseBranch};

/// How to take a value apart.
pub(crate) struct Split<'a> {
    pub value: Term,
    pub ty: Term,
    /// The name for the equation between the value and each constructor.
    pub eq: Option<Name>,
    pub induction: bool,
    /// For a constructor, names for its fields and then for the induction hypotheses. The rest have names of their own.
    pub names: &'a dyn Fn(Name) -> Vec<Name>,
}

impl<'a> Split<'a> {
    pub fn cases(value: Term, ty: Term, eq: Option<Name>) -> Split<'a> {
        Split { value, ty, eq, induction: false, names: &|_| vec![] }
    }

    pub fn induction(value: Term, ty: Term) -> Split<'a> {
        Split { value, ty, eq: None, induction: true, names: &|_| vec![] }
    }
}

/// What `auto_cases` keeps between its goals.
struct Auto {
    names: u32,
    steps: u32,
    changed: bool,
    depth: u32,
    at: Span,
}

impl Auto {
    fn next(&mut self) -> u32 {
        self.names += 1;
        self.names
    }
}

impl Elab {
    pub(crate) fn split_expr(
        &mut self,
        state: State,
        value: ExprId,
        eq: Option<Name>,
        cases: Range<TacticCaseBranch>,
        induction: bool,
        at: Span,
    ) -> Res<State> {
        let ctx = state.open[0].ctx;
        let s = &mut self.store();
        let (term, ty) = self.infer_expr(s, ctx, value)?;
        let depth = self.depth(ctx);
        let (term, ty) = (self.zonk(term, depth), self.zonk(ty, depth));
        let given: Vec<(Name, Vec<Name>)> =
            self.tree.get(cases).iter().map(|c| (c.ctor, self.tree.get(c.binders).to_vec())).collect();
        let names = |ctor| given.iter().rev().find(|g| g.0 == ctor).map_or(vec![], |g| g.1.clone());
        self.split_value(state, Split { value: term, ty, eq, induction, names: &names }, value.span(&self.tree), at)
    }

    /// Open a goal for each constructor of a value.
    pub(crate) fn split_value(&mut self, state: State, split: Split, value_at: Span, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let ty = self.normalize(ctx, split.ty)?;
        let (head, args) = self.split(ty);
        let View::Ind(ind) = self.view(head) else {
            let what = if split.induction { "induction" } else { "cases" };
            let message = format!("Target of {what} must have an inductive type, found '{}'", self.show(ty, ctx));
            return self.fail("T020", message, value_at);
        };
        let (params, indices) = args.split_at(self.data(ind).params.len());
        if split.induction {
            if !indices.is_empty() {
                let message =
                    format!("Induction on indexed family '{}' requires non-indexed target or use 'cases'", self.text(ind));
                return self.fail("T021", message, at);
            }
            let View::Var(x) = self.view(split.value) else {
                return self.fail("T022", "Target of 'induction' must be a variable in scope", value_at);
            };
            return Ok(self.by_induction(state, ind, params, x, split.names)?);
        }
        if let (Some(eq), false) = (split.eq, indices.is_empty()) {
            let message = format!("'cases(expr, {})' currently requires a non-indexed inductive type", self.text(eq));
            return self.fail("T024", message, at);
        }
        self.by_cases(state, ind, params, indices, &split)
    }

    fn given_names(&self, mut names: Vec<Name>, given: &[Name]) -> Vec<Name> {
        names.iter_mut().zip(given).for_each(|(n, g)| *n = *g);
        names
    }

    fn case_label(&mut self, ctor: Name) -> Name {
        let label = format!("case {}", self.text(ctor));
        self.name(&label)
    }

    fn by_cases(&mut self, mut state: State, ind: Name, params: &[Term], indices: &[Term], split: &Split) -> Res<State> {
        let (goal, value) = (state.open[0], split.value);
        let motive = if let View::Var(_) = self.view(value) {
            self.motive(ind, params, indices, value, goal.target)
        } else {
            let normal = self.normalize(goal.ctx, goal.target)?;
            let part = self.normalize(goal.ctx, value)?;
            let extra = indices.len() as i32;
            // The value is the innermost variable of the motive, inside the indices.
            let body = match self.without(normal, part) {
                Some(body) => self.shift_from(body, extra, 1),
                None => self.shift(normal, extra + 1),
            };
            self.motive_with(ind, params, body)
        };
        let own = self.ind_apps(ind, params);
        let eq = match split.eq {
            Some(name) => Some((name, self.equality(goal.ctx, own)?)),
            None => None,
        };
        let (mut goals, mut branches) = (vec![], vec![]);
        for i in 0..self.data(ind).ctors.len() {
            let ctor = self.data(ind).ctors[i].name;
            let names = self.given_names(self.field_names(ind, i), &(split.names)(ctor));
            let arity = names.len() as i32;
            let fields = self.fields_of(ind, i, params);
            let mut ctx = fields.iter().zip(&names).fold(goal.ctx, |ctx, (f, &n)| self.push(ctx, n, f.ty));
            let mut target = self.branch_type(ind, i, params, motive);
            let mut known = None;
            if let Some((name, eq)) = eq {
                let args = [self.shift(own, arity), self.shift(value, arity), self.ctor_of_vars(ind, i, params)];
                let ty = self.ind_apps(eq, &args);
                ctx = self.push(ctx, name, ty);
                target = self.shift(target, 1);
                known = Some((name, ty));
            }
            let target = self.normalize(ctx, target)?;
            let label = self.case_label(ctor);
            let new = self.goal(&mut state, ctx, target, label);
            let hole = self.hole_term(new.hole);
            let body = known.map_or(hole, |(name, ty)| self.lam(name, ty, hole));
            branches.push((ctor, names, body));
            goals.push(new);
        }
        let term = match eq {
            None => self.match_(ind, params, motive, value, &branches),
            Some((name, eq)) => {
                let View::Lam(_, body) = self.view(motive) else { unreachable!("a motive is a function") };
                let args = [self.shift(own, 1), self.shift(value, 1), self.var(0)];
                let known = self.ind_apps(eq, &args);
                let body = self.shift(body, 1);
                let result = self.pi(name, known, body);
                let motive = self.lam(sym::SCRUT, own, result);
                let matched = self.match_(ind, params, motive, value, &branches);
                let refl = self.refl_of(eq, own, value);
                self.app(matched, refl)
            }
        };
        Ok(self.solve_goal(state, &goals, term))
    }

    /// Whether a field holds values of the type `ind`, directly or as results of a function.
    fn is_recursive_field(&self, mut ty: Term, ind: Name) -> bool {
        while let View::Pi(_, result) = self.view(ty) {
            ty = result;
        }
        self.head_ind(ty) == Some(ind)
    }

    fn by_induction(&mut self, mut state: State, ind: Name, params: &[Term], x: u32, given: &dyn Fn(Name) -> Vec<Name>) -> Res<State> {
        let goal = state.open[0];
        let own = self.ind_apps(ind, params);
        let name = self.contexts.get(goal.ctx, x).unwrap().name;
        // The statement for any value, which is the new variable 0.
        let (value, any) = (self.var(x + 1), self.var(0));
        let statement = self.shift(goal.target, 1);
        let statement = self.replace(statement, value, any);
        let [fix_name, value_name] = ["_ih_", "_ind_"].map(|p| format!("{p}{}", self.text(name))).map(|n| self.name(&n));
        let whole = self.pi(name, own, statement);

        // The goals are under the value, but do not see the recursive function: its type claims the statement for every
        // value, and the kernel accepts only calls on smaller ones.
        let base = self.push(goal.ctx, value_name, own);
        let inner = self.shift_all(params, 1);
        let (own1, statement1) = (self.shift(own, 1), self.shift_from(statement, 1, 1));
        let motive = self.lam(sym::MOTIVE_S, own1, statement1);
        let (mut goals, mut branches) = (vec![], vec![]);
        for i in 0..self.data(ind).ctors.len() {
            let c = &self.data(ind).ctors[i];
            let ctor = c.name;
            let recursive: Vec<usize> = (0..c.fields.len()).filter(|&f| self.is_recursive_field(c.fields[f], ind)).collect();
            let mut names = self.field_names(ind, i);
            let arity = names.len();
            for k in 0..recursive.len() {
                let ih = if recursive.len() == 1 { sym::IH } else { self.name(&format!("ih{}", k + 1)) };
                names.push(ih);
            }
            let mut names = self.given_names(names, &given(ctor));
            let fields = self.fields_of(ind, i, &inner);
            let mut ctx = fields.iter().zip(&names).fold(base, |ctx, (f, &n)| self.push(ctx, n, f.ty));
            let mut known = vec![];
            for (k, &f) in recursive.iter().enumerate() {
                let under = (arity + k) as i32;
                let field_ty = self.shift(fields[f].ty, (arity - f + k) as i32);
                let args = self.arguments_of(field_ty, ind);
                let count = args.len() as i32;
                let field = self.var((arity - 1 - f + k) as u32 + args.len() as u32);
                let vars = self.vars(args.len());
                let smaller = self.apps(field, &vars);
                let claim = self.shift_from(statement, 1 + under + count, 1);
                let claim = self.instantiate(claim, &[smaller]);
                let ty = self.pis(&args, claim);
                ctx = self.push(ctx, names[arity + k], ty);
                // In the proof the function is a variable around the value.
                let function = self.var((1 + under + count) as u32);
                let call = self.app(function, smaller);
                let args: Vec<Binder> =
                    args.iter().enumerate().map(|(j, b)| Binder { name: b.name, ty: self.shift_from(b.ty, 1, (1 + under) as u32 + j as u32) }).collect();
                known.push((names[arity + k], self.shift_from(ty, 1, (1 + under) as u32), self.lams(&args, call)));
            }
            let target = self.branch_type(ind, i, &inner, motive);
            let target = self.shift(target, known.len() as i32);
            let target = self.normalize(ctx, target)?;
            let label = self.case_label(ctor);
            let new = self.goal(&mut state, ctx, target, label);
            let hole = self.hole_term(new.hole);
            let hole = self.shift_from(hole, 1, (1 + arity + known.len()) as u32);
            let body = known.into_iter().rev().fold(hole, |t, (n, ty, v)| self.let_(n, ty, v, t));
            names.truncate(arity);
            branches.push((ctor, names, body));
            goals.push(new);
        }
        let motive = self.shift_from(motive, 1, 1);
        let outer = self.shift_all(params, 2);
        let matched = self.match_(ind, &outer, motive, any, &branches);
        let body = self.lam(value_name, own1, matched);
        let function = self.fix(fix_name, 0, whole, body);
        let value = self.var(x);
        let term = self.app(function, value);
        Ok(self.solve_goal(state, &goals, term))
    }

    /// The parameters of a field that is a function to `ind`.
    fn arguments_of(&self, mut ty: Term, ind: Name) -> Vec<Binder> {
        let mut args = vec![];
        while let View::Pi(domain, result) = self.view(ty)
            && self.is_recursive_field(result, ind)
        {
            args.push(Binder { name: Elab::or_x(self.binder(ty)), ty: domain });
            ty = result;
        }
        args
    }

    // `smart_induction`

    pub(crate) fn smart_induction(&mut self, state: State, value: ExprId, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let s = &mut self.store();
        let (term, _) = self.infer_expr(s, ctx, value)?;
        let term = self.zonk(term, self.depth(ctx));
        let View::Var(x) = self.view(term) else {
            return self.split_expr(state, value, None, Range::default(), true, at);
        };
        let entries: Vec<_> = self.contexts.iter(ctx).take(x as usize).collect();
        let depends = |(i, e): (usize, &crate::Entry)| {
            let index = x - 1 - i as u32;
            self.mentions_var(e.ty, index) || e.value.is_some_and(|v| self.mentions_var(v, index))
        };
        let moved = if entries.iter().enumerate().any(depends) { x } else { 0 };
        let others: Vec<Name> = state.open[1..].iter().map(|g| g.hole).collect();
        let state = if moved > 0 { self.revert_to(state, moved - 1) } else { state };
        let x = x - moved;
        let (value, ty) = (self.var(x), self.type_of_var(state.open[0].ctx, x).unwrap());
        let mut state = self.split_value(state, Split::induction(value, ty), at, at)?;
        // What was moved into the statement comes back with its names.
        for goal in state.open.clone().into_iter().filter(|g| !others.contains(&g.hole)) {
            state = self.on_goal(state, goal.hole, |e, mut s| {
                for left in (1..=moved).rev() {
                    let g = s.open[0];
                    let Some((binder, _)) = e.as_pi(g.ctx, g.target)? else { break };
                    let name = if binder.name == sym::WILD || e.find_var(g.ctx, binder.name).is_some() {
                        let name = format!("{}_{left}", e.text(binder.name));
                        e.name(&name)
                    } else {
                        binder.name
                    };
                    s = e.intro(s, Some(name), at)?;
                }
                Ok(s)
            })?;
        }
        Ok(state)
    }

    // `auto_cases`

    pub(crate) fn auto_cases(&mut self, state: State, depth: i32, at: Span) -> Res<State> {
        let mut auto = Auto { names: 0, steps: 256, changed: false, depth: depth.max(0) as u32, at };
        let hole = state.open[0].hole;
        let state = self.on_goal(state, hole, |e, s| e.auto_goal(s, 0, &mut auto))?;
        if auto.changed { Ok(state) } else { self.fail("T029", "'auto_cases' could not close or split the current goal", at) }
    }

    fn auto_goals(&mut self, mut state: State, depth: u32, auto: &mut Auto) -> Res<State> {
        auto.changed = true;
        for goal in state.open.clone() {
            state = self.on_goal(state, goal.hole, |e, s| e.auto_goal(s, depth, auto))?;
        }
        Ok(state)
    }

    /// `state` has one goal. What cannot be closed stays open.
    fn auto_goal(&mut self, state: State, depth: u32, auto: &mut Auto) -> Res<State> {
        if auto.steps == 0 {
            return Ok(state);
        }
        auto.steps -= 1;
        let goal = state.open[0];
        if let Some(done) = self.close_directly(&state, auto.at)? {
            auto.changed = true;
            return Ok(done);
        }
        let normal = self.normalize(goal.ctx, goal.target)?;
        if let View::Pi(..) = self.view(normal) {
            let name = match self.binder(normal) {
                sym::WILD | sym::EMPTY => {
                    let name = format!("_h{}", auto.next());
                    self.name(&name)
                }
                name => name,
            };
            let name = self.unused(goal.ctx, name, auto);
            let state = self.intro(state, Some(name), auto.at)?;
            return self.auto_goals(state, depth, auto);
        }
        if self.head_ind(normal) == Some(sym::AND) {
            let state = self.split_goal(state, auto.at)?;
            return self.auto_goals(state, depth, auto);
        }
        if depth < auto.depth
            && let Some((ind, value)) = self.first_stuck(normal)
        {
            let before = state.clone();
            if let Some(state) = self.tried(|e| e.auto_split(before, ind, value, auto))? {
                return self.auto_goals(state, depth + 1, auto);
            }
        }
        Ok(state)
    }

    fn close_directly(&mut self, state: &State, at: Span) -> Res<Option<State>> {
        for f in [Elab::by_refl, Elab::assumption, Elab::contradiction, |e: &mut Elab, s, at| e.discriminate(s, None, at), Elab::trivial] {
            if let Some(done) = self.tried(|e| f(e, state.clone(), at))? {
                return Ok(Some(done));
            }
        }
        let goal = state.open[0];
        for f in [|e: &mut Elab, c, t, at| e.omega(c, t, false, at), Elab::arith] {
            if let Some(proof) = self.tried(|e| f(e, goal.ctx, goal.target, at))? {
                return Ok(Some(self.solve_goal(state.clone(), &[], proof)));
            }
        }
        self.tried(|e| e.tauto(state.clone(), at))
    }

    fn unused(&mut self, ctx: Ctx, name: Name, auto: &mut Auto) -> Name {
        if self.find_var(ctx, name).is_none() {
            return name;
        }
        let name = format!("{}_{}", self.text(name), auto.next());
        self.name(&name)
    }

    /// The innermost value whose constructor holds up the computation, and its type.
    fn first_stuck(&self, t: Term) -> Option<(Name, Term)> {
        match self.view(t) {
            View::Match(m) => self
                .first_stuck(m.scrutinee)
                .or_else(|| self.inductive(m.ind).is_some_and(|d| d.indices.is_empty()).then_some((m.ind, m.scrutinee))),
            View::App(..) | View::Op(_) => self.parts(t).into_iter().find_map(|(p, _)| self.first_stuck(p)),
            _ => None,
        }
    }

    fn auto_split(&mut self, mut state: State, ind: Name, mut value: Term, auto: &mut Auto) -> Res<State> {
        let mut eq = None;
        if self.data(ind).ctors.len() != 1 {
            let name = format!("_ac_{}", auto.next());
            eq = Some(self.name(&name));
        } else if let View::Var(x) = self.view(value)
            && x > 0
        {
            // What is known about a record changes with it.
            state = self.revert_to(state, x - 1);
            value = self.var(0);
        }
        let ctx = state.open[0].ctx;
        let ty = match attempt(self.infer(ctx, value))? {
            Ok(ty) => ty,
            Err(e) => return self.fail(e.problem.code, e.problem.message, auto.at),
        };
        let mut names = vec![];
        for i in 0..self.data(ind).ctors.len() {
            let fields = self.field_names(ind, i);
            let fields = fields.into_iter().map(|n| {
                if n == sym::WILD {
                    let name = format!("__{}", auto.next());
                    self.name(&name)
                } else {
                    self.unused(ctx, n, auto)
                }
            });
            let fields: Vec<Name> = fields.collect();
            names.push((self.data(ind).ctors[i].name, fields));
        }
        let names = |ctor| names.iter().find(|n| n.0 == ctor).map_or(vec![], |n| n.1.clone());
        self.split_value(state, Split { value, ty, eq, induction: false, names: &names }, auto.at, auto.at)
    }
}
