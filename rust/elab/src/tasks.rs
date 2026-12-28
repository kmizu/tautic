//! `parallel` and the other forms for tasks.
//!
//! The kernel sees ordinary terms of the types `Job` and `Group`. The claims of a job come from its type, also when it
//! comes from another module.

use crate::metas::Store;
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, sym};
use tautic_syntax::tree::{Expr, ExprId, Spanned};

struct Task {
    name: Name,
    at: Span,
    term: Term,
    uses: Term,
}

/// Why two tasks cannot run at the same time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict {
    pub kind: &'static str,
    pub task: String,
    pub other: Option<(String, crate::env::Place)>,
    pub claims: Vec<String>,
}

impl Elab {
    pub(crate) fn tasks(&mut self, s: &mut Store, ctx: Ctx, form: Name, args: &[ExprId], span: Span) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let checked = matches!(form, sym::TASKS_CHECKED | sym::TASKS_ADD);
        if checked && self.def(sym::RUN_CHECKED).is_none() {
            return self.fail("E096", "Use import CheckedTasks.* for runtime checks", span);
        }
        if self.inductive(sym::JOB_TYPE).is_none() || self.def(sym::RUN_GROUP).is_none() {
            return self.fail("E096", "Task syntax requires import Resources.*", span);
        }
        if form == sym::TASKS_JOB {
            return self.infer_expr(s, ctx, args[0]);
        }
        let mut read = |e: &mut Elab, arg, ty| {
            let t = e.check_expr(s, ctx, arg, ty)?;
            Ok::<_, crate::Fail>(e.zonk(t, depth))
        };
        let (text, int, plan) = (self.k.terms.str_type(), self.k.terms.int_type(), self.ind(sym::PLAN));
        if form == sym::TASKS_ADD {
            let task = self.task(s, ctx, &args[..2], span)?;
            let tail = self.check_expr(s, ctx, args[2], plan)?;
            let (name, tail) = (self.k.terms.str(task.name), self.zonk(tail, depth));
            let term = self.ctor_apps(sym::PLAN, sym::ADD_TASK, &[name, task.uses, task.term, tail]);
            return self.checked_by_kernel(ctx, term, span);
        }
        let root = read(self, args[0], text)?;
        let width = read(self, args[1], int)?;
        let limit = self.normalize(ctx, width)?;
        if matches!(self.view(limit), View::Int) && !(1.into()..=64.into()).contains(&self.k.terms.int_value(limit)) {
            return self.fail("E097", "Parallel limit must be between 1 and 64", self.span(args[1]));
        }
        let strings = self.ind_apps(sym::LIST, &[text]);
        let reply = self.ind_apps(sym::EITHER, &[text, strings]);
        let row = [self.constant(sym::RESOURCE_ROW), self.ind(sym::UNIT)];
        let effect = self.ind_apps(sym::EFF, &row);
        let finish = self.pi(sym::WILD, reply, effect);
        let finish = read(self, args[2], finish)?;
        if form == sym::TASKS_CHECKED {
            let plan = read(self, args[3], plan)?;
            let term = self.const_apps(sym::RUN_CHECKED, &[root, width, plan, finish]);
            return self.checked_by_kernel(ctx, term, span);
        }
        let mut tasks = vec![];
        for pair in args[3..].chunks(2) {
            tasks.push(self.task(s, ctx, pair, span)?);
        }
        let (check, clear) = (self.ind(sym::ACCESS_CHECK), self.ctor(sym::ACCESS_CHECK, sym::CLEAR));
        let proof = self.ctor_apps(sym::EQ, sym::REFL_CTOR, &[check, clear]);
        let claim = self.ind(sym::CLAIM_TYPE);
        let mut uses = self.ctor_apps(sym::LIST, sym::NIL, &[claim]);
        let mut group = self.ctor(sym::GROUP_TYPE, sym::EMPTY_PLAN);
        for i in (0..tasks.len()).rev() {
            let task = &tasks[i];
            let found = self.compare(ctx, task.uses, uses)?;
            if !self.k.terms.same(found, clear) {
                return Err(self.conflict(ctx, task, &tasks[i + 1..], found)?);
            }
            group = self.ctor_apps(sym::GROUP_TYPE, sym::ADD_TASK, &[task.uses, uses, task.term, group, proof]);
            let joined = self.const_apps(sym::APPEND, &[claim, task.uses, uses]);
            uses = self.normalize(ctx, joined)?;
        }
        let term = self.const_apps(sym::RUN_GROUP, &[root, width, uses, group, finish]);
        self.checked_by_kernel(ctx, term, span)
    }

    fn checked_by_kernel(&mut self, ctx: Ctx, term: Term, span: Span) -> Res<(Term, Term)> {
        match self.infer(ctx, term) {
            Ok(ty) => Ok((term, ty)),
            Err(e) => self.fail(e.code, e.message, span),
        }
    }

    /// A name and an expression that makes a job.
    fn task(&mut self, s: &mut Store, ctx: Ctx, pair: &[ExprId], span: Span) -> Res<Task> {
        let depth = self.depth(ctx);
        let (&[name, job], Expr::StrLit { value }) = (pair, self.tree[pair[0]]) else {
            return self.fail("E098", "Invalid named task", span);
        };
        let (term, ty) = self.infer_expr(s, ctx, job)?;
        let ty = self.zonk(ty, depth);
        let ty = self.normalize(ctx, ty)?;
        if let View::App(head, uses) = self.view(ty)
            && matches!(self.view(head), View::Ind(sym::JOB_TYPE))
        {
            return Ok(Task { name: value, at: name.span(&self.tree), term: self.zonk(term, depth), uses });
        }
        let message = format!("Task '{}' must produce a Job, found {}", self.text(value), self.show(ty, ctx));
        Err(Diag::new("E098", message, self.at(self.span(job))).hint("Use do { ... yield text } or a function returning Job."))
    }

    fn compare(&mut self, ctx: Ctx, a: Term, b: Term) -> Res<Term> {
        let t = self.const_apps(sym::CHECK_CLAIMS, &[a, b]);
        Ok(self.normalize(ctx, t)?)
    }

    fn conflict(&mut self, ctx: Ctx, task: &Task, later: &[Task], found: Term) -> Res<crate::Fail> {
        let (head, fields) = self.split(found);
        let name = self.text(task.name).to_owned();
        let mut other = None;
        let (kind, message, hint) = match self.view(head) {
            View::Ctor(sym::ACCESS_CHECK, sym::INVALID) => (
                "invalidKey",
                format!("Invalid resource in task '{name}'"),
                "Use a lowercase file name without directories or reserved device names.",
            ),
            View::Ctor(sym::ACCESS_CHECK, sym::CONFLICT) => {
                for t in later {
                    let own = self.compare(ctx, task.uses, t.uses)?;
                    if self.k.terms.same(own, found) {
                        other = Some((self.text(t.name).to_owned(), self.at(t.at)));
                        break;
                    }
                }
                let peer = other.as_ref().map(|o| format!(" and '{}'", o.0)).unwrap_or_default();
                (
                    "resourceConflict",
                    format!("Resource conflict between tasks '{name}'{peer}"),
                    "Use distinct destinations or sequence both operations in one task.",
                )
            }
            _ => (
                "unresolvedClaims",
                format!("Cannot prove that task '{name}' has disjoint resources"),
                "Supply statically known resource keys, or construct Group.Add with an explicit proof.",
            ),
        };
        let mut error = Diag::new("E099", message, self.at(task.at)).hint(hint);
        error.found = Some(self.show(found, ctx));
        let claims = fields.into_iter().map(|t| self.show(t, ctx)).collect();
        error.conflict = Some(Conflict { kind, task: name, other, claims });
        Ok(error)
    }
}
