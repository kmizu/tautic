//! The tactics that solve the first goal with one term.

use crate::env::{Diag, attempt};
use crate::goals::{Goal, State};
use crate::metas::Store;
use crate::records::Head;
use crate::terms::{Binder, View};
use crate::{Ctx, Elab, Name, Res, Span, Term, sym};
use tautic_syntax::tree::{Expr, ExprId, Range};

impl Elab {
    /// Solve the first goal with a term made from the hole of one new goal, which has the same label.
    pub(crate) fn one(&mut self, mut state: State, ctx: Ctx, target: Term, f: impl FnOnce(&mut Elab, Term) -> Term) -> State {
        let label = self.goals.label(state.open[0].hole);
        let goal = self.goal(&mut state, ctx, target, label);
        let hole = self.hole_term(goal.hole);
        let term = f(self, hole);
        self.solve_goal(state, &[goal], term)
    }

    /// Another statement of the first goal that means the same.
    pub(crate) fn restate(&mut self, state: State, ctx: Ctx, target: Term) -> State {
        self.one(state, ctx, target, |_, hole| hole)
    }

    /// Give the first goal a new hypothesis with a proof that is known.
    pub(crate) fn with_let(&mut self, state: State, name: Name, ty: Term, proof: Term) -> State {
        let goal = state.open[0];
        let ctx = self.push_value(goal.ctx, name, ty, proof);
        let target = self.shift(goal.target, 1);
        self.one(state, ctx, target, |e, hole| e.let_(name, ty, proof, hole))
    }

    pub(crate) fn intro(&mut self, state: State, name: Option<Name>, at: Span) -> Res<State> {
        let goal = state.open[0];
        let Some((binder, result)) = self.as_pi(goal.ctx, goal.target)? else {
            let target = self.show(goal.target, goal.ctx);
            return self.fail("T002", format!("Cannot apply 'intro': goal '{target}' is not a function or forall type"), at);
        };
        let name = name.unwrap_or_else(|| match binder.name {
            sym::WILD | sym::EMPTY => {
                let text = format!("h{}", self.depth(goal.ctx));
                self.name(&text)
            }
            name => name,
        });
        let ctx = self.push(goal.ctx, name, binder.ty);
        Ok(self.one(state, ctx, result, |e, hole| e.lam(name, binder.ty, hole)))
    }

    pub(crate) fn exact(&mut self, state: State, e: ExprId, at: Span) -> Res<State> {
        let goal = state.open[0];
        let s = &mut self.store();
        let term = self.check_expr(s, goal.ctx, e, goal.target)?;
        let term = self.zonk(term, self.depth(goal.ctx));
        if !self.unsolved(s).is_empty() {
            return self.fail("T003", "Unsolved metavariables in 'exact' argument", at);
        }
        Ok(self.solve_goal(state, &[], term))
    }

    pub(crate) fn assumption(&mut self, state: State, at: Span) -> Res<State> {
        let goal = state.open[0];
        for i in 0..self.depth(goal.ctx) {
            let ty = self.type_of_var(goal.ctx, i).unwrap();
            if self.is_subtype(goal.ctx, ty, goal.target)? {
                let proof = self.var(i);
                return Ok(self.solve_goal(state, &[], proof));
            }
        }
        self.fail("T004", "No hypothesis in context matches the current goal", at)
    }

    /// Solve the first goal with `term`, whose arguments become goals where the target does not give them.
    pub(crate) fn apply(&mut self, state: State, s: &mut Store, term: Term, ty: Term, at: Span) -> Res<State> {
        let goal = state.open[0];
        let depth = self.depth(goal.ctx);
        let (mut applied, mut own) = (term, self.zonk(ty, depth));
        let mut args = vec![];
        loop {
            let why = match self.unify(s, goal.ctx, own, goal.target, true)? {
                Ok(()) => break,
                Err(why) => why,
            };
            if args.len() == 32 {
                return self.fail("T005", "Failed to unify conclusion in 'apply'", at);
            }
            // Definitions in the type stay folded as long as possible.
            own = self.zonk(own, depth);
            let next = match self.view(own) {
                View::Pi(ty, result) => Some((Binder { name: self.binder(own), ty }, result)),
                _ => self.as_pi(goal.ctx, own)?,
            };
            let Some((binder, result)) = next else {
                let ty = self.zonk(ty, depth);
                let message = format!(
                    "Cannot apply term of type '{}' to goal '{}' ({})",
                    self.show(ty, goal.ctx),
                    self.show(goal.target, goal.ctx),
                    self.why(&why)
                );
                return self.fail("T005", message, at);
            };
            let meta = self.fresh_name(s, depth, binder.ty, Some(binder.name));
            args.push((meta, binder));
            let arg = self.constant(meta);
            applied = self.app(applied, arg);
            own = self.instantiate(result, &[arg]);
        }
        // An argument that is still open becomes a goal, and the statements of later goals may name it.
        let mut open = vec![];
        for (meta, binder) in args {
            if !self.is_solved(meta) {
                let label = format!("arg:{}", self.text(binder.name));
                open.push((meta, self.name(&label), goal.ctx, binder.ty));
            }
        }
        if self.unsolved(s).iter().any(|m| !open.iter().any(|o| o.0 == *m)) {
            return self.fail("T005", "Could not infer implicit argument(s) during 'apply'", at);
        }
        Ok(self.with_open(state, s, applied, open))
    }

    /// Solve the first goal with `term`, in which each unknown part of `open` stands for a new goal.
    fn with_open(&mut self, mut state: State, s: &mut Store, term: Term, open: Vec<(Name, Name, Ctx, Term)>) -> State {
        let mut goals = vec![];
        for &(meta, label, ctx, ty) in &open {
            let ctx = self.zonk_ctx(ctx);
            let ty = self.zonk(ty, self.depth(ctx));
            let target = self.beta_head(ty);
            goals.push(self.goal(&mut state, ctx, target, label));
            let _ = meta;
        }
        for (g, o) in goals.iter().zip(&open) {
            let hole = self.hole_term(g.hole);
            self.solve(s, o.0, hole);
        }
        for g in &mut goals {
            let ctx = self.zonk_ctx(g.ctx);
            *g = Goal { ctx, target: self.zonk(g.target, self.depth(ctx)), ..*g };
        }
        let term = self.zonk(term, self.depth(state.open[0].ctx));
        self.solve_goal(state, &goals, term)
    }

    /// Reduce `(x => body)(argument)` at the head, as in the type of the proof in `Exists.Intro`.
    fn beta_head(&mut self, t: Term) -> Term {
        let (head, args) = self.split(t);
        match (self.view(head), &args[..]) {
            (View::Lam(_, body), [first, rest @ ..]) => {
                let body = self.instantiate(body, &[*first]);
                let t = self.apps(body, rest);
                self.beta_head(t)
            }
            _ => t,
        }
    }

    pub(crate) fn refine_goal(&mut self, state: State, e: ExprId, at: Span) -> Res<State> {
        let goal = state.open[0];
        let s = &mut self.store();
        s.holes_are_goals = true;
        let term = self.check_expr(s, goal.ctx, e, goal.target)?;
        let mut open = vec![];
        for (meta, ctx) in s.goals.clone() {
            if !self.is_solved(meta) {
                let known = self.metas.get(meta);
                let (label, ty) = (known.name, known.ty);
                open.push((meta, label.unwrap_or_else(|| self.name("hole")), ctx, ty));
            }
        }
        if self.unsolved(s).iter().any(|m| !open.iter().any(|o| o.0 == *m)) {
            return self.fail("T003", "Unsolved metavariables in 'refine' argument", at);
        }
        Ok(self.with_open(state, s, term, open))
    }

    // Equations.

    fn equation_goal(&mut self, state: &State, code: &'static str, tactic: &str, at: Span) -> Res<(Name, [Term; 3])> {
        match self.as_equation(state.open[0].ctx, state.open[0].target)? {
            Some(found) => Ok(found),
            None => self.fail(code, format!("Goal is not an equality ('===') for '{tactic}'"), at),
        }
    }

    pub(crate) fn refl_of(&mut self, eq: Name, ty: Term, t: Term) -> Term {
        self.ctor_apps(eq, sym::REFL_CTOR, &[ty, t])
    }

    pub(crate) fn by_refl(&mut self, state: State, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let (eq, [ty, left, right]) = self.equation_goal(&state, "T011", "refl", at)?;
        if self.convertible(ctx, left, right)? {
            let proof = self.refl_of(eq, ty, left);
            return Ok(self.solve_goal(state, &[], proof));
        }
        let (left, right) = (self.show(left, ctx), self.show(right, ctx));
        self.fail("T010", format!("Reflexivity failed: '{left}' is not definitionally equal to '{right}'"), at)
    }

    /// The proof of `b === a` from that of `a === b`.
    pub(crate) fn flipped(&mut self, eq: Name, ty: Term, a: Term, proof: Term) -> Term {
        let args = [self.shift(ty, 1), self.var(0), self.shift(a, 1)];
        let goal = self.ind_apps(eq, &args);
        let refl = self.refl_of(eq, ty, a);
        self.transport(eq, ty, a, goal, proof, refl)
    }

    pub(crate) fn swap_sides(&mut self, state: State, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let (eq, [ty, left, right]) = self.equation_goal(&state, "T012", "symmetry", at)?;
        let target = self.ind_apps(eq, &[ty, right, left]);
        Ok(self.one(state, ctx, target, |e, hole| e.flipped(eq, ty, right, hole)))
    }

    pub(crate) fn through(&mut self, mut state: State, middle: ExprId, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let (eq, [ty, left, right]) = self.equation_goal(&state, "T013", "trans", at)?;
        let s = &mut self.store();
        let middle = self.check_expr(s, ctx, middle, ty)?;
        let middle = self.zonk(middle, self.depth(ctx));
        let mut goals = vec![];
        for (label, a, b) in [("trans:left", left, middle), ("trans:right", middle, right)] {
            let (label, target) = (self.name(label), self.ind_apps(eq, &[ty, a, b]));
            goals.push(self.goal(&mut state, ctx, target, label));
        }
        let (first, second) = (self.hole_term(goals[0].hole), self.hole_term(goals[1].hole));
        let term = self.chain(eq, ty, [left, middle], first, second);
        Ok(self.solve_goal(state, &goals, term))
    }

    /// From `f(a, …) === f(b, …)` to equations between the first arguments that differ and between the rest.
    pub(crate) fn congr(&mut self, mut state: State, at: Span) -> Res<State> {
        let ctx = state.open[0].ctx;
        let (eq, [ty, left, right]) = self.equation_goal(&state, "T016", "congr", at)?;
        let ((f, xs), (g, ys)) = (self.split(left), self.split(right));
        if !self.k.terms.same(f, g) || xs.len() != ys.len() || xs.is_empty() {
            return self.fail("T016", "Congruence requires both sides to apply the same head function", at);
        }
        let differ: Vec<usize> = (0..xs.len()).filter(|&i| !self.k.terms.same(xs[i], ys[i])).collect();
        let refl = self.refl_of(eq, ty, left);
        let Some(&first) = differ.first() else { return Ok(self.solve_goal(state, &[], refl)) };
        let (a, b) = (xs[first], ys[first]);
        let arg_ty = match attempt(self.infer(ctx, a))? {
            Ok(ty) => ty,
            Err(e) => return self.fail("T016", format!("Cannot infer argument type for congr: {}", e.problem.message), at),
        };
        let arg_eq = self.equality(ctx, arg_ty)?;
        let (label, target) = (self.name("congr:arg"), self.ind_apps(arg_eq, &[arg_ty, a, b]));
        let mut goals = vec![self.goal(&mut state, ctx, target, label)];
        // `left === f(y, …)` for the variable `y`.
        let mut args = self.shift_all(&xs, 1);
        args[first] = self.var(0);
        let f1 = self.shift(f, 1);
        let with_y = self.apps(f1, &args);
        let sides = [self.shift(ty, 1), self.shift(left, 1), with_y];
        let changed = self.ind_apps(eq, &sides);
        let hole = self.hole_term(goals[0].hole);
        let mut term = self.transport(arg_eq, arg_ty, a, changed, hole, refl);
        if differ.len() > 1 {
            let mut args = xs;
            args[first] = b;
            let middle = self.apps(f, &args);
            let (label, target) = (self.name("congr:rest"), self.ind_apps(eq, &[ty, middle, right]));
            goals.push(self.goal(&mut state, ctx, target, label));
            let rest = self.hole_term(goals[1].hole);
            term = self.chain(eq, ty, [left, middle], term, rest);
        }
        Ok(self.solve_goal(state, &goals, term))
    }

    // The context.

    /// The innermost variable with this name.
    pub(crate) fn find_var(&self, ctx: Ctx, name: Name) -> Option<u32> {
        self.contexts.iter(ctx).position(|e| e.name == name).map(|i| i as u32)
    }

    pub(crate) fn revert(&mut self, state: State, name: Name, at: Span) -> Res<State> {
        let goal = state.open[0];
        let Some(i) = self.find_var(goal.ctx, name) else {
            return self.fail("T025", format!("Cannot revert unknown variable '{}'", self.text(name)), at);
        };
        Ok(self.revert_to(state, i))
    }

    /// Move the variables from the innermost one to `i` into the statement.
    pub(crate) fn revert_to(&mut self, state: State, i: u32) -> State {
        let goal = state.open[0];
        // What is inside may depend on the variable, so it moves as well.
        let moved: Vec<_> = self.contexts.iter(goal.ctx).take(i as usize + 1).collect();
        let target = moved.iter().fold(goal.target, |t, e| self.pi(e.name, e.ty, t));
        let ctx = self.contexts.outer(goal.ctx, i + 1);
        self.one(state, ctx, target, |e, hole| {
            // The hole has only the outer variables.
            let hole = e.shift(hole, i as i32 + 1);
            let vars = e.vars(i as usize + 1);
            e.apps(hole, &vars)
        })
    }

    pub(crate) fn rename(&mut self, state: State, from: Name, to: Name, at: Span) -> Res<State> {
        let goal = state.open[0];
        let Some(i) = self.find_var(goal.ctx, from) else {
            return self.fail("T073", format!("Cannot rename unknown hypothesis '{}'", self.text(from)), at);
        };
        let mut entries = self.contexts.entries(goal.ctx);
        let place = entries.len() - 1 - i as usize;
        entries[place].name = to;
        let ctx = entries.into_iter().fold(crate::context::EMPTY, |ctx, e| self.contexts.push(ctx, e));
        Ok(self.restate(state, ctx, goal.target))
    }

    pub(crate) fn specialize(&mut self, state: State, name: Name, args: Range<ExprId>, at: Span) -> Res<State> {
        let goal = state.open[0];
        if self.find_var(goal.ctx, name).is_none() {
            return self.fail("T027", format!("Cannot specialize unknown hypothesis '{}'", self.text(name)), at);
        }
        let mut call = self.var_expr(name, at);
        if !args.is_empty() {
            call = self.tree.expr(Expr::Call { callee: call, args }, at);
        }
        let s = &mut self.store();
        let (term, ty) = self.infer_expr(s, goal.ctx, call)?;
        let depth = self.depth(goal.ctx);
        let (term, ty) = (self.zonk(term, depth), self.zonk(ty, depth));
        let ty = self.normalize(goal.ctx, ty)?;
        Ok(self.with_let(state, name, ty, term))
    }

    pub(crate) fn have(&mut self, mut state: State, name: Name, ty: ExprId) -> Res<State> {
        let goal = state.open[0];
        let s = &mut self.store();
        let ty = self.elaborate_type(s, goal.ctx, ty)?;
        let ty = self.zonk(ty, self.depth(goal.ctx));
        let label = format!("have:{}", self.text(name));
        let label = self.name(&label);
        let proof = self.goal(&mut state, goal.ctx, ty, label);
        let known = self.hole_term(proof.hole);
        let ctx = self.push_value(goal.ctx, name, ty, known);
        let target = self.shift(goal.target, 1);
        let rest = self.goal(&mut state, ctx, target, self.goals.label(goal.hole));
        let hole = self.hole_term(rest.hole);
        let term = self.let_(name, ty, known, hole);
        Ok(self.solve_goal(state, &[proof, rest], term))
    }

    // Logic.

    /// Anything follows from a proof of `False`.
    pub(crate) fn absurd(&mut self, proof: Term, target: Term) -> Term {
        let (never, result) = (self.ind(sym::FALSE), self.shift(target, 1));
        let motive = self.lam(sym::MOTIVE_F, never, result);
        self.match_(sym::FALSE, &[], motive, proof, &[])
    }

    pub(crate) fn exfalso(&mut self, mut state: State, at: Span) -> Res<State> {
        if self.inductive(sym::FALSE).is_none() {
            return self.fail("T026", "'exfalso' requires 'False' to be in scope", at);
        }
        let goal = state.open[0];
        let (label, never) = (self.name("exfalso"), self.ind(sym::FALSE));
        let new = self.goal(&mut state, goal.ctx, never, label);
        let hole = self.hole_term(new.hole);
        let term = self.absurd(hole, goal.target);
        Ok(self.solve_goal(state, &[new], term))
    }

    /// Solve the first goal with constructor `i` of its type, with a new goal for each field.
    fn by_ctor(&mut self, mut state: State, ind: Name, i: usize, label: Option<&str>, at: Span) -> Res<State> {
        let goal = state.open[0];
        let count = self.data(ind).params.len();
        let mut args = self.args_of(goal.ctx, goal.target)?;
        args.truncate(count);
        let fields = self.fields_of(ind, i, &args);
        if label.is_none() && fields.iter().enumerate().any(|(i, f)| (0..i).any(|j| self.mentions_var(f.ty, j as u32))) {
            let message = format!("'{}' is dependent; use 'exists(witness)' to provide the first field", self.text(ind));
            return self.fail("T031", message, at);
        }
        let mut goals = vec![];
        for (i, f) in fields.iter().enumerate() {
            let ty = self.shift_from(f.ty, -(i as i32), i as u32);
            let label = label.map_or_else(|| format!("split:{}", self.text(f.name)), |l| l.to_owned());
            let label = self.name(&label);
            let new = self.goal(&mut state, goal.ctx, ty, label);
            args.push(self.hole_term(new.hole));
            goals.push(new);
        }
        let ctor = self.data(ind).ctors[i].name;
        let term = self.ctor_apps(ind, ctor, &args);
        Ok(self.solve_goal(state, &goals, term))
    }

    pub(crate) fn split_goal(&mut self, state: State, at: Span) -> Res<State> {
        let Head::Ind(ind) = self.head(state.open[0].ctx, state.open[0].target)? else {
            return self.fail("T038", "Goal is not an inductive type for 'split'", at);
        };
        let count = self.data(ind).ctors.len();
        if count != 1 {
            let message = format!("'split' requires a single-constructor type, '{}' has {count}", self.text(ind));
            return self.fail("T038", message, at);
        }
        self.by_ctor(state, ind, 0, None, at)
    }

    pub(crate) fn choose(&mut self, state: State, left: bool, at: Span) -> Res<State> {
        let side = if left { "left" } else { "right" };
        let Head::Ind(ind) = self.head(state.open[0].ctx, state.open[0].target)? else {
            return self.fail("T032", "Goal is not a disjunction type", at);
        };
        if self.data(ind).ctors.len() != 2 {
            return self.fail("T032", format!("'{side}' requires a 2-constructor type (like Or)"), at);
        }
        self.by_ctor(state, ind, !left as usize, Some(side), at)
    }

    pub(crate) fn give_witness(&mut self, mut state: State, witness: ExprId, at: Span) -> Res<State> {
        let goal = state.open[0];
        let Head::Ind(ind) = self.head(goal.ctx, goal.target)? else {
            return self.fail("T033", "Goal is not an existential type for 'exists'", at);
        };
        let d = self.data(ind);
        if d.ctors.len() != 1 || d.ctors[0].fields.len() != 2 {
            let message = format!("'exists' requires a 1-constructor, 2-field existential/sigma type, got '{}'", self.text(ind));
            return self.fail("T033", message, at);
        }
        let (count, ctor) = (d.params.len(), d.ctors[0].name);
        let mut args = self.args_of(goal.ctx, goal.target)?;
        args.truncate(count);
        let fields = self.fields_of(ind, 0, &args);
        let s = &mut self.store();
        let witness = self.check_expr(s, goal.ctx, witness, fields[0].ty)?;
        let witness = self.zonk(witness, self.depth(goal.ctx));
        let claim = self.instantiate(fields[1].ty, &[witness]);
        let claim = self.normalize(goal.ctx, claim)?;
        let label = self.name("exists:proof");
        let new = self.goal(&mut state, goal.ctx, claim, label);
        args.extend([witness, self.hole_term(new.hole)]);
        let term = self.ctor_apps(ind, ctor, &args);
        Ok(self.solve_goal(state, &[new], term))
    }

    /// Bind the parts of a value with one constructor. More names than fields take the last field apart.
    pub(crate) fn obtain(&mut self, state: State, names: &[Name], term: Term, ty: Term, at: Span) -> Res<State> {
        let goal = state.open[0];
        let ty = self.normalize(goal.ctx, ty)?;
        let (head, args) = self.split(ty);
        let View::Ind(ind) = self.view(head) else {
            return self.fail("T072", format!("'obtain' expected an inductive type, found '{}'", self.show(ty, goal.ctx)), at);
        };
        let d = self.data(ind);
        if d.ctors.len() != 1 || !d.indices.is_empty() {
            let kinds = "(And, Exists, Iff, Pair, Subset)";
            let message = format!("'obtain' requires a single-constructor type {kinds}, found '{}'", self.text(ind));
            return self.fail("T072", message, at);
        }
        let (count, ctor, arity) = (d.params.len(), d.ctors[0].name, d.ctors[0].fields.len());
        if names.len() < arity {
            let message = format!("'obtain' on '{}' requires at least {arity} binder(s), got {}", self.text(ind), names.len());
            return self.fail("T072", message, at);
        }
        let (mut own, mut rest) = (names[..arity].to_vec(), &names[..0]);
        if names.len() > arity && arity > 0 {
            let last = format!("_obt_{}", state.next());
            own[arity - 1] = self.name(&last);
            rest = &names[arity - 1..];
        }
        let params = &args[..count];
        let fields = self.fields_of(ind, 0, params);
        let ctx = fields.iter().zip(&own).fold(goal.ctx, |ctx, (f, &n)| self.push(ctx, n, f.ty));
        let target = self.shift(goal.target, arity as i32);
        let state = self.one(state, ctx, target, |e, hole| {
            let (bound, result) = (e.name("_obt"), e.shift(goal.target, 1));
            let motive = e.lam(bound, ty, result);
            e.match_(ind, params, motive, term, &[(ctor, own, hole)])
        });
        if rest.is_empty() {
            return Ok(state);
        }
        let (last, ty) = (self.var(0), self.type_of_var(ctx, 0).unwrap());
        self.obtain(state, rest, last, ty, at)
    }

    pub(crate) fn contradiction(&mut self, state: State, at: Span) -> Res<State> {
        let goal = state.open[0];
        let types: Vec<Term> = (0..self.depth(goal.ctx)).map(|i| self.type_of_var(goal.ctx, i).unwrap()).collect();
        let mut functions = vec![];
        for (i, &ty) in types.iter().enumerate() {
            match self.head(goal.ctx, ty)? {
                Head::Ind(sym::FALSE) => {
                    let known = self.var(i as u32);
                    let proof = self.absurd(known, goal.target);
                    return Ok(self.solve_goal(state, &[], proof));
                }
                Head::Pi => functions.push(i),
                _ => {}
            }
        }
        for i in functions {
            let Some((binder, result)) = self.as_pi(goal.ctx, types[i])? else { continue };
            if !matches!(self.view(result), View::Ind(sym::FALSE)) {
                continue;
            }
            for (j, &ty) in types.iter().enumerate() {
                if self.is_subtype(goal.ctx, ty, binder.ty)? {
                    let (no, yes) = (self.var(i as u32), self.var(j as u32));
                    let known = self.app(no, yes);
                    let proof = self.absurd(known, goal.target);
                    return Ok(self.solve_goal(state, &[], proof));
                }
            }
        }
        match attempt(self.discriminate(state, None, at))? {
            Ok(done) => Ok(done),
            Err(_) => self.fail("T034", "Could not find a contradiction in the current context", at),
        }
    }

    pub(crate) fn discriminate(&mut self, state: State, hypothesis: Option<ExprId>, at: Span) -> Res<State> {
        let goal = state.open[0];
        let candidates: Vec<(Term, Term)> = match hypothesis {
            Some(e) => {
                let s = &mut self.store();
                let (term, ty) = self.infer_expr(s, goal.ctx, e)?;
                let depth = self.depth(goal.ctx);
                vec![(self.zonk(term, depth), self.zonk(ty, depth))]
            }
            None => (0..self.depth(goal.ctx)).map(|i| (self.var(i), self.type_of_var(goal.ctx, i).unwrap())).collect(),
        };
        for (term, ty) in candidates {
            if let Some(proof) = self.apart(goal.ctx, term, ty, goal.target)? {
                return Ok(self.solve_goal(state, &[], proof));
            }
        }
        self.fail("T035", "No conflicting constructor equality found for 'discriminate'", at)
    }

    /// The proof of `target` from an equation between values with different constructors.
    pub(crate) fn apart(&mut self, ctx: Ctx, proof: Term, equation: Term, target: Term) -> Res<Option<Term>> {
        let Some((eq, [ty, left, right])) = self.as_equation(ctx, equation)? else { return Ok(None) };
        let (own, x) = (self.shift(ty, 1), self.var(0));
        let Some(test) = self.discriminator(own, x, left, right, 64) else { return Ok(None) };
        let yes = self.ctor(sym::TRUE, sym::INTRO);
        let never = self.transport(eq, ty, left, test, proof, yes);
        Ok(Some(self.absurd(never, target)))
    }

    /// A proposition about `x` of the type `ty` that is `True` for `left` and `False` for `right`. It exists if the two have
    /// different constructors at some place that the same constructors lead to.
    fn discriminator(&mut self, ty: Term, x: Term, left: Term, right: Term, fuel: u32) -> Option<Term> {
        let ((l, xs), (r, ys), (t, args)) = (self.split(left), self.split(right), self.split(ty));
        let (View::Ctor(ind, c), View::Ctor(other, d), View::Ind(own)) = (self.view(l), self.view(r), self.view(t)) else {
            return None;
        };
        let data = self.inductive(ind)?;
        if ind != other || ind != own || fuel == 0 || !data.indices.is_empty() {
            return None;
        }
        let count = data.params.len();
        let params = &args[..count];
        let at = data.ctor(c)?;
        let inside = if c != d {
            self.ind(sym::TRUE)
        } else {
            let fields = self.fields_of(ind, at, params);
            let arity = fields.len();
            (0..arity).find_map(|i| {
                let ty = self.shift(fields[i].ty, (arity - i) as i32);
                let x = self.var((arity - 1 - i) as u32);
                self.discriminator(ty, x, xs[count + i], ys[count + i], fuel - 1)
            })?
        };
        let (never, prop) = (self.ind(sym::FALSE), self.sort(0));
        let motive = self.lam(sym::MOTIVE_D, ty, prop);
        let ctors: Vec<Name> = self.data(ind).ctors.iter().map(|c| c.name).collect();
        let branches: Vec<_> = ctors
            .into_iter()
            .enumerate()
            .map(|(i, name)| (name, self.field_names(ind, i), if i == at { inside } else { never }))
            .collect();
        Some(self.match_(ind, params, motive, x, &branches))
    }

    /// From an equation between two values of the same constructor, an equation for each field.
    pub(crate) fn injection(&mut self, mut state: State, proof: Term, equation: Term, names: &[Name], at: Span) -> Res<State> {
        let goal = state.open[0];
        let Some((eq, [ty, left, right])) = self.as_equation(goal.ctx, equation)? else {
            return self.fail("T036", "'injection' requires an equality hypothesis", at);
        };
        let ((l, xs), (r, ys)) = (self.split(left), self.split(right));
        let (ind, ctor) = match (self.view(l), self.view(r)) {
            (View::Ctor(i, c), View::Ctor(j, d)) if i == j && c == d => (i, c),
            _ => return self.fail("T036", "'injection' requires equality between identical constructors", at),
        };
        let count = self.data(ind).params.len();
        let i = self.data(ind).ctor(ctor).unwrap();
        let params = &xs[..count];
        let fields = self.fields_of(ind, i, params);
        let ctors: Vec<(Name, usize)> = self.data(ind).ctors.iter().map(|c| (c.name, c.fields.len())).collect();
        let mut added = vec![];
        let mut ctx = goal.ctx;
        for (pos, field) in fields.iter().enumerate() {
            // The type of a dependent field differs between the sides.
            if (0..pos).any(|j| self.mentions_var(field.ty, j as u32)) {
                continue;
            }
            let field_ty = self.shift_from(field.ty, -(pos as i32), pos as u32);
            let field_eq = self.equality(goal.ctx, field_ty)?;
            let (a, b) = (xs[count + pos], ys[count + pos]);
            let name = names.get(pos).copied().unwrap_or_else(|| self.name(&format!("inj_{pos}")));
            // A function that reads the field, and gives `a` for other constructors.
            let (own, result) = (self.shift(ty, 1), self.shift(field_ty, 2));
            let motive = self.lam(sym::MOTIVE_P, own, result);
            let mut branches = vec![];
            for (j, &(c, arity)) in ctors.iter().enumerate() {
                let body = if j == i { self.var((arity - 1 - pos) as u32) } else { self.shift(a, 1 + arity as i32) };
                branches.push((c, self.field_names(ind, j), body));
            }
            let (own, x) = (self.shift_all(params, 1), self.var(0));
            let read = self.match_(ind, &own, motive, x, &branches);
            let sides = [self.shift(field_ty, 1), self.shift(a, 1), read];
            let claim = self.ind_apps(field_eq, &sides);
            let refl = self.refl_of(field_eq, field_ty, a);
            let found = self.transport(eq, ty, left, claim, proof, refl);
            let claim = self.ind_apps(field_eq, &[field_ty, a, b]);
            let by = added.len() as i32;
            let (claim, found) = (self.shift(claim, by), self.shift(found, by));
            added.push((name, claim, found));
            ctx = self.push_value(ctx, name, claim, found);
        }
        let target = self.shift(goal.target, added.len() as i32);
        state = self.one(state, ctx, target, |e, hole| added.iter().rev().fold(hole, |t, &(n, ty, p)| e.let_(n, ty, p, t)));
        Ok(state)
    }

    // Deciding.

    fn is_true(&mut self, goal: Goal) -> Res<bool> {
        Ok(self.inductive(sym::TRUE).is_some() && self.head(goal.ctx, goal.target)? == Head::Ind(sym::TRUE))
    }

    /// Solve `True`.
    pub(crate) fn by_truth(&mut self, state: &State) -> Res<Option<State>> {
        if !self.is_true(state.open[0])? {
            return Ok(None);
        }
        let proof = self.ctor(sym::TRUE, sym::INTRO);
        Ok(Some(self.solve_goal(state.clone(), &[], proof)))
    }

    pub(crate) fn trivial(&mut self, state: State, at: Span) -> Res<State> {
        if let Some(done) = self.by_truth(&state)? {
            return Ok(done);
        }
        for f in [Elab::by_refl, Elab::assumption, Elab::contradiction] {
            if let Ok(done) = attempt(f(self, state.clone(), at))? {
                return Ok(done);
            }
        }
        self.fail("T041", "Goal could not be solved by 'trivial'", at)
    }

    pub(crate) fn decide(&mut self, state: State, at: Span) -> Res<State> {
        let goal = state.open[0];
        let normal = self.normalize(goal.ctx, goal.target)?;
        if let Some(proof) = self.decided(goal.ctx, normal)? {
            return Ok(self.solve_goal(state, &[], proof));
        }
        match attempt(self.trivial(state, at))? {
            Ok(done) => Ok(done),
            Err(_) => {
                Err(Diag::new("T042", format!("'decide' could not computationally decide '{}'", self.show(normal, goal.ctx)), self.at(at)))
            }
        }
    }

    /// The proof of a statement in normal form that follows by computing.
    fn decided(&mut self, ctx: Ctx, target: Term) -> Res<Option<Term>> {
        let (head, args) = self.split(target);
        let normal = |e: &mut Elab, t| e.normalize(ctx, t);
        match (self.view(head), &args[..]) {
            (View::Ind(sym::TRUE), _) => Ok(Some(self.ctor(sym::TRUE, sym::INTRO))),
            (View::Ind(eq), &[ty, a, b]) if self.base(eq) == sym::EQ => {
                Ok(if self.convertible(ctx, a, b)? { Some(self.refl_of(eq, ty, a)) } else { None })
            }
            (View::Ind(sym::AND), &[a, b]) => {
                let Some(p) = self.decided(ctx, a)? else { return Ok(None) };
                let Some(q) = self.decided(ctx, b)? else { return Ok(None) };
                Ok(Some(self.ctor_apps(sym::AND, sym::INTRO, &[a, b, p, q])))
            }
            (View::Ind(sym::OR), &[a, b]) => {
                for (ctor, part) in [(sym::INL, a), (sym::INR, b)] {
                    if let Some(p) = self.decided(ctx, part)? {
                        return Ok(Some(self.ctor_apps(sym::OR, ctor, &[a, b, p])));
                    }
                }
                Ok(None)
            }
            (View::Ind(sym::LE), &[a, b]) => {
                let (Some(m), Some(n)) = (self.big_uint_value(a), self.big_uint_value(b)) else { return Ok(None) };
                if m > n {
                    return Ok(None);
                }
                let mut proof = self.ctor_apps(sym::LE, sym::REFL_CTOR, &[a]);
                let (mut at, mut m) = (a, m);
                let succ = self.ctor(sym::BIG_UINT, sym::SUCC);
                while m < n {
                    proof = self.ctor_apps(sym::LE, sym::STEP, &[a, at, proof]);
                    at = self.app(succ, at);
                    m += 1;
                }
                Ok(Some(proof))
            }
            (View::Ind(sym::IFF), &[a, b]) => {
                let mut parts = vec![a, b];
                for (from, to) in [(a, b), (b, a)] {
                    let to = self.shift(to, 1);
                    let claim = self.pi(sym::WILD, from, to);
                    let claim = normal(self, claim)?;
                    let Some(p) = self.decided(ctx, claim)? else { return Ok(None) };
                    parts.push(p);
                }
                Ok(Some(self.ctor_apps(sym::IFF, sym::INTRO, &parts)))
            }
            (View::Pi(claim, result), &[]) if matches!(self.view(result), View::Ind(sym::FALSE)) => {
                let name = self.binder(target);
                let inner = self.push(ctx, name, claim);
                for i in 0..self.depth(inner) {
                    let (hyp, ty) = (self.var(i), self.type_of_var(inner, i).unwrap());
                    if let Some(proof) = self.apart(inner, hyp, ty, result)? {
                        return Ok(Some(self.lam(name, claim, proof)));
                    }
                }
                self.omega_proof(ctx, target)
            }
            _ => Ok(None),
        }
    }
}
