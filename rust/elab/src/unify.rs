//! Finding values for the unknown parts of two terms that make them equal.
//!
//! A solution must make both sides equal. The search follows these rules, in this order:
//!
//!  1. Two applications of the same name first unify their arguments, without unfolding the name.
//!     This finds `?a + ?b` for `x + y`, although other solutions may exist.
//!  2. Otherwise both sides are computed and compared from the outside in, left to right.
//!  3. `?m` is solved with the other side, unless that mentions `?m` or a variable out of its scope.
//!  4. `?m(x1, ..., xn)` with distinct variables is solved with a function that abstracts every
//!     occurrence of the variables in the other side.
//!  5. Any other equation whose head is unknown waits until the rest is solved, and is then
//!     tried again. In rule 1 the rest is the other arguments, and otherwise the whole unification.
//!     If equations still wait when no solution was added, the guess of rule 1 is undone and rule 2
//!     follows, or the unification fails.
//!
//! A failed unification leaves every unknown part as it was.

use crate::metas::{Postponed, Store};
use crate::terms::{Binder, View};
use crate::{Ctx, Elab, Name, Res, Tag, Term, context::EMPTY};
use tautic_kernel::check::Ctx as Scoped;
use tautic_kernel::eval::{Cell, V, Val};

/// Why two terms do not unify. The message is made only if someone needs it.
#[derive(Clone, Debug)]
pub enum Why {
    Text(String),
    Sorts(u32, u32),
    Differ(Term, Term),
    Function(Term, Term),
    Occurs(Name, Term),
    Escape(Name, Term),
    Scope(Name),
    Earlier(Name),
    Spine(Box<Why>),
}

type Found = Res<Result<(), Why>>;

const YES: Found = Ok(Ok(()));

fn no(why: Why) -> Found {
    Ok(Err(why))
}

macro_rules! want {
    ($e:expr) => {
        match $e? {
            Ok(()) => {}
            Err(why) => return Ok(Err(why)),
        }
    };
}

impl Elab {
    pub fn why(&self, why: &Why) -> String {
        let id = |m: &Name| m - tautic_kernel::term::META;
        match why {
            Why::Text(s) => s.clone(),
            Why::Sorts(a, b) => format!("Sort mismatch: {} vs {}", crate::pretty::sort(*a), crate::pretty::sort(*b)),
            Why::Differ(a, b) => format!("Cannot unify '{}' with '{}'", self.show(*a, EMPTY), self.show(*b, EMPTY)),
            Why::Function(a, b) => {
                format!("Cannot determine a function for '{}' from '{}'", self.show(*a, EMPTY), self.show(*b, EMPTY))
            }
            Why::Occurs(m, t) => format!("Occurs check failed for metavariable ?{} in '{}'", id(m), self.show(*t, EMPTY)),
            Why::Escape(m, t) => {
                format!("Scope escape: cannot solve ?{} with term '{}' referencing inner binders", id(m), self.show(*t, EMPTY))
            }
            Why::Scope(m) => format!("Metavariable ?{} escaped its scope", id(m)),
            Why::Earlier(m) => format!("Metavariable ?{} belongs to an earlier step", id(m)),
            Why::Spine(why) => format!("Neutral spine mismatch: {}", self.why(why)),
        }
    }

    /// Make `left` and `right` equal, or `left` a subtype of `right`.
    pub fn unify(&mut self, s: &mut Store, ctx: Ctx, left: Term, right: Term, subtyping: bool) -> Found {
        let saved = self.save(s);
        let result = if s.unifying {
            self.unify_terms(s, ctx, left, right, subtyping)
        } else {
            s.unifying = true;
            let result = match self.unify_terms(s, ctx, left, right, subtyping) {
                Ok(Ok(())) => self.solve_postponed(s),
                other => other,
            };
            s.unifying = false;
            result
        };
        if !matches!(result, Ok(Ok(()))) {
            self.restore(s, &saved);
        }
        result
    }

    /// Whether `left` and `right` can be made equal.
    pub fn unifies(&mut self, s: &mut Store, ctx: Ctx, left: Term, right: Term, subtyping: bool) -> Res<bool> {
        Ok(self.unify(s, ctx, left, right, subtyping)?.is_ok())
    }

    fn solve_postponed(&mut self, s: &mut Store) -> Found {
        while !s.postponed.is_empty() {
            let before = self.solved_count(s);
            let waiting = std::mem::take(&mut s.postponed);
            for eq in &waiting {
                let (left, right) = (self.zonk(eq.left, eq.depth), self.zonk(eq.right, eq.depth));
                self.k.new_judgment();
                want!(self.unify_quoted(s, eq.depth, left, right, eq.subtyping));
            }
            if let Some(first) = s.postponed.first().filter(|_| self.solved_count(s) == before) {
                return no(Why::Function(first.applied, first.other));
            }
        }
        YES
    }

    fn unify_terms(&mut self, s: &mut Store, ctx: Ctx, left: Term, right: Term, subtyping: bool) -> Found {
        let depth = self.depth(ctx);
        let (left, right) = (self.zonk(left, depth), self.zonk(right, depth));
        if self.k.terms.same(left, right) {
            return YES;
        }
        let ((f, xs), (g, ys)) = (self.split(left), self.split(right));
        if !xs.is_empty() && xs.len() == ys.len() && self.same_folded_head(ctx, f, g)? {
            let saved = self.save(s);
            let mut matched = true;
            for (&x, &y) in xs.iter().zip(&ys) {
                if self.unify(s, ctx, x, y, false)?.is_err() {
                    matched = false;
                    break;
                }
            }
            // An argument that waits may be solved by a later one, as the type of an equality is by its sides.
            // Prefer unfolding to a guess that is not settled yet.
            let before = saved.postponed();
            if matched && s.postponed.len() > before {
                let mut new = s.postponed.split_off(before);
                std::mem::swap(&mut s.postponed, &mut new);
                matched = self.solve_postponed(s)?.is_ok();
                s.postponed = new;
            }
            if matched {
                return YES;
            }
            self.restore(s, &saved);
        }
        let at = self.ask(ctx);
        let (l, r) = (self.k.delay(at.scope, left), self.k.delay(at.scope, right));
        self.unify_values(s, depth, l, r, subtyping)
    }

    /// Whether two heads are the same, where a name may also be written as the function that it stands for.
    fn same_folded_head(&mut self, ctx: Ctx, f: Term, g: Term) -> Res<bool> {
        if self.k.terms.same(f, g) {
            return Ok(true);
        }
        let folded = |e: &Elab, name: Term, function: Term| {
            let View::Const(n) = e.view(name) else { return false };
            let own = match e.view(function) {
                View::Fix(..) => Some(e.binder(function)),
                View::Mutual(_, selected) => e.k.terms.name_list(function).get(selected as usize).copied(),
                _ => None,
            };
            own == Some(n) && e.def(n).is_some_and(|d| d.transparent)
        };
        if folded(self, f, g) || folded(self, g, f) { Ok(self.convertible(ctx, f, g)?) } else { Ok(false) }
    }

    fn meta_head(&self, c: Cell) -> Option<Name> {
        (c.tag == V::Const && Elab::is_meta(c.a)).then_some(c.a)
    }

    fn unify_quoted(&mut self, s: &mut Store, depth: u32, left: Term, right: Term, subtyping: bool) -> Found {
        let mut at = tautic_kernel::check::EMPTY;
        let ty = self.k.heap.sort(0);
        for _ in 0..depth {
            at = self.k.assume(at, ty).0;
        }
        self.unify_in(s, at, left, right, subtyping)
    }

    fn unify_in(&mut self, s: &mut Store, at: Scoped, left: Term, right: Term, subtyping: bool) -> Found {
        let (l, r) = (self.k.delay(at.scope, left), self.k.delay(at.scope, right));
        self.unify_values(s, at.depth, l, r, subtyping)
    }

    fn unify_values(&mut self, s: &mut Store, depth: u32, left: Val, right: Val, subtyping: bool) -> Found {
        self.k.step()?;
        let ((left, l), (right, r)) = (self.k.force(left)?, self.k.force(right)?);
        if left == right {
            return YES;
        }
        let (lm, rm) = (self.meta_head(l), self.meta_head(r));
        let solved = |e: &Elab, m: Option<Name>| m.is_some_and(|m| e.is_solved(m));
        if solved(self, lm) || solved(self, rm) {
            // It was solved in the meantime.
            let (a, b) = (self.k.quote(depth, left)?, self.k.quote(depth, right)?);
            let (a, b) = (self.zonk(a, depth), self.zonk(b, depth));
            return self.unify_quoted(s, depth, a, b, subtyping);
        }
        if let Some(m) = lm.filter(|_| l.len == 0) {
            let other = self.k.quote(depth, right)?;
            return self.solve_meta(s, m, depth, other);
        }
        if let Some(m) = rm.filter(|_| r.len == 0) {
            let other = self.k.quote(depth, left)?;
            return self.solve_meta(s, m, depth, other);
        }
        if let Some(m) = lm.filter(|&m| self.is_own_open(s, m) && rm != Some(m)) {
            return self.solve_applied(s, depth, m, (left, l), right, (left, right), subtyping);
        }
        if let Some(m) = rm.filter(|&m| self.is_own_open(s, m) && lm != Some(m)) {
            return self.solve_applied(s, depth, m, (right, r), left, (left, right), subtyping);
        }
        let can_apply = |t| matches!(t, V::Ind | V::Ctor | V::Var | V::Const | V::Fix | V::Mutual | V::Farkas | V::Op);
        match (l.tag, r.tag) {
            (V::Sort, V::Sort) => {
                if l.a == r.a || subtyping && l.a != 0 && r.a != 0 && l.a <= r.a { YES } else { no(Why::Sorts(l.a, r.a)) }
            }
            (V::Pi, V::Pi) => {
                want!(self.unify_values(s, depth, Val(l.a), Val(r.a), false));
                let v = self.k.heap.var(depth);
                let (a, b) = (self.k.open(l, v)?, self.k.open(r, v)?);
                self.unify_values(s, depth + 1, a, b, subtyping)
            }
            (V::Lam, V::Lam) => {
                let v = self.k.heap.var(depth);
                let (a, b) = (self.k.open(l, v)?, self.k.open(r, v)?);
                self.unify_values(s, depth + 1, a, b, false)
            }
            (V::Lam, tag) if can_apply(tag) => {
                let v = self.k.heap.var(depth);
                let (a, b) = (self.k.open(l, v)?, self.k.apply(right, &[v])?);
                self.unify_values(s, depth + 1, a, b, false)
            }
            (tag, V::Lam) if can_apply(tag) => {
                let v = self.k.heap.var(depth);
                let (a, b) = (self.k.apply(left, &[v])?, self.k.open(r, v)?);
                self.unify_values(s, depth + 1, a, b, false)
            }
            (V::Ind, V::Ind) | (V::Ctor, V::Ctor) if l.a == r.a && l.b == r.b && l.len == r.len => {
                if l.tag == V::Ctor && self.inductive(l.a).is_some_and(|d| d.sort == 0) {
                    return YES;
                }
                for i in 0..l.len as usize {
                    want!(self.unify_values(s, depth, self.k.heap.arg(l, i), self.k.heap.arg(r, i), false));
                }
                YES
            }
            (a, b) if a == b && can_apply(a) && l.len == r.len && self.same_head(depth, l, r)? => {
                let mut why = None;
                for i in 0..l.len as usize {
                    let (x, y) = (self.k.heap.arg(l, i), self.k.heap.arg(r, i));
                    if self.k.heap.cell(x).tag == V::Match || self.k.heap.cell(y).tag == V::Match {
                        why = Some(Why::Text("Cannot unify match eliminators".into()));
                    } else if let Err(e) = self.unify_values(s, depth, x, y, false)? {
                        why = Some(e);
                    }
                    if why.is_some() {
                        break;
                    }
                }
                match why {
                    None => YES,
                    Some(_) if self.k.convertible(depth, left, right)? => YES,
                    Some(why) => no(Why::Spine(why.into())),
                }
            }
            _ => {
                let equal =
                    if subtyping { self.k.is_subtype(depth, left, right)? } else { self.k.convertible(depth, left, right)? };
                if equal {
                    return YES;
                }
                no(Why::Differ(self.k.quote(depth, left)?, self.k.quote(depth, right)?))
            }
        }
    }

    fn same_head(&mut self, depth: u32, l: Cell, r: Cell) -> Res<bool> {
        Ok(match l.tag {
            V::Var | V::Const => l.a == r.a,
            V::Fix | V::Mutual => self.k.heads_equal(depth, l, r)?,
            _ => false,
        })
    }

    /// Unify `?m(arguments)`, the first of the two values in `sides` or the second, with `other`.
    #[allow(clippy::too_many_arguments)]
    fn solve_applied(
        &mut self,
        s: &mut Store,
        depth: u32,
        m: Name,
        (applied, c): (Val, Cell),
        other: Val,
        sides: (Val, Val),
        subtyping: bool,
    ) -> Found {
        let mut levels = vec![];
        for i in 0..c.len as usize {
            let arg = self.k.heap.arg(c, i);
            if self.k.heap.cell(arg).tag == V::Match {
                break;
            }
            match self.k.force(arg)?.1 {
                Cell { tag: V::Var, len: 0, a, .. } if !levels.contains(&a) => levels.push(a),
                _ => break,
            }
        }
        let rhs = self.k.quote(depth, other)?;
        let rhs = self.zonk(rhs, depth);
        if levels.len() == c.len as usize {
            if let Some(solution) = self.abstract_variables(m, &levels, rhs, depth)? {
                self.solve(s, m, solution);
                return YES;
            }
        }
        let applied = self.k.quote(depth, applied)?;
        let applied = self.zonk(applied, depth);
        let (left, right) = (self.k.quote(depth, sides.0)?, self.k.quote(depth, sides.1)?);
        s.postponed.push(Postponed { depth, left, right, subtyping, applied, other: rhs });
        YES
    }

    /// The function that gives `rhs` when it is applied to the variables at `levels`, in the scope of `m`.
    fn abstract_variables(&mut self, m: Name, levels: &[u32], rhs: Term, depth: u32) -> Res<Option<Term>> {
        let scope = self.metas.get(m).depth;
        let count = levels.len() as u32;
        if self.open_metas(rhs).iter().any(|&o| o == m || self.metas.get(o).depth > scope) {
            return Ok(None);
        }
        let mut in_scope = true;
        let mut result = self.k.terms.map_vars(rhs, 0, &mut |terms, i, inner| {
            let level = depth - 1 - i;
            match levels.iter().position(|&l| l == level) {
                Some(at) => terms.var(inner + count - 1 - at as u32),
                None => {
                    in_scope &= level < scope;
                    terms.var((inner + count + scope).wrapping_sub(1 + level))
                }
            }
        });
        if !in_scope {
            return Ok(None);
        }
        // The type of the unknown function gives the types of the parameters.
        let mut ty = self.metas.get(m).ty;
        let mut params = vec![];
        for at in scope..scope + count {
            let zonked = self.zonk(ty, at);
            let mut ctx = tautic_kernel::check::EMPTY;
            let sort = self.k.heap.sort(0);
            for _ in 0..at {
                ctx = self.k.assume(ctx, sort).0;
            }
            let v = self.k.delay(ctx.scope, zonked);
            let normal = self.k.quote(at, v)?;
            let View::Pi(domain, codomain) = self.view(normal) else { return Ok(None) };
            params.push(Binder { name: Elab::or_x(self.binder(normal)), ty: domain });
            ty = codomain;
        }
        for p in params.into_iter().rev() {
            result = match self.view(result) {
                View::App(f, x) if matches!(self.view(x), View::Var(0)) && !self.mentions_var(f, 0) => self.shift(f, -1),
                _ => self.lam(p.name, p.ty, result),
            };
        }
        Ok(Some(result))
    }

    fn solve_meta(&mut self, s: &mut Store, m: Name, depth: u32, rhs: Term) -> Found {
        let rhs = self.zonk(rhs, depth);
        if matches!(self.view(rhs), View::Const(n) if n == m) {
            return YES;
        }
        if self.k.terms.has_meta(rhs) && self.open_metas(rhs).contains(&m) {
            return no(Why::Occurs(m, rhs));
        }
        // A term can still name a part of an earlier step, which this store cannot solve.
        if !self.is_own_open(s, m) {
            return no(Why::Earlier(m));
        }
        let own = self.metas.get(m).depth;
        let Some(inner) = depth.checked_sub(own) else { return no(Why::Scope(m)) };
        if self.k.terms.mentions_vars(rhs, inner) {
            return no(Why::Escape(m, rhs));
        }
        let rhs = self.shift(rhs, -(inner as i32));
        let solution = self.lift(s, rhs, own);
        self.solve(s, m, solution);
        YES
    }

    /// Whether `t` is a function type at its outermost level.
    pub fn is_pi(&self, t: Term) -> bool {
        self.k.terms.node(t).tag == Tag::Pi
    }
}
