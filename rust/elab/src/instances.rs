//! Finds the arguments that `using` parameters leave out.
//!
//! Only a value in scope counts: a parameter or a `val` of the wanted type, the innermost one first, or a field of
//! one, so that a `Group` provides its `Monoid`. A `given` of a file is never searched for, so what a call means
//! does not depend on the imports. The result is an ordinary term, which the kernel checks like one that is written.

use crate::metas::Store;
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term};
use tautic_syntax::names::readable;

const MAX_DEPTH: u32 = 12;

impl Elab {
    /// The trait that a type is an instance of.
    pub fn trait_of(&self, ty: Term) -> Option<Name> {
        self.head_ind(ty).filter(|&n| self.env.traits.has(n))
    }

    /// The value of type `goal` for a tactic: one in scope, or else the only `given` of exactly this type.
    pub fn summon(&mut self, ctx: Ctx, goal: Term) -> Res<Option<Term>> {
        let s = &mut self.store();
        if let Some(found) = self.local_instance(s, ctx, goal)? {
            return Ok(Some(found));
        }
        Ok(match self.named_instances(s, ctx, goal)?[..] {
            [one] => Some(self.constant(one)),
            _ => None,
        })
    }

    /// Remember that the expression at `span`, which has just been read, left arguments out.
    pub(crate) fn locate_wanted(&self, s: &mut Store, span: Span) {
        for &(id, _) in s.wanted.iter().rev() {
            if s.wanted_at.contains_key(&id) {
                break;
            }
            s.wanted_at.insert(id, self.at(span));
        }
    }

    /// Solve each omitted argument whose type is known by now.
    pub(crate) fn solve_known(&mut self, s: &mut Store) -> Res<()> {
        if s.wanted.is_empty() {
            return Ok(());
        }
        // The newest first.
        let mut kept = vec![];
        for (id, ctx) in s.wanted.clone().into_iter().rev() {
            let mut done = self.is_solved(id);
            if !done
                && let Some(goal) = self.wanted_type(id, ctx)
                && let Some(term) = self.local_instance(s, ctx, goal)?
            {
                let meta = self.constant(id);
                done = self.unifies(s, ctx, meta, term, false)?;
            }
            if !done {
                kept.push((id, ctx));
            }
        }
        kept.reverse();
        s.wanted = kept;
        Ok(())
    }

    /// Solve the rest at the end of a declaration, or say which argument is missing.
    pub(crate) fn solve_wanted(&mut self, s: &mut Store, span: Span) -> Res<()> {
        let mut before = usize::MAX;
        while !s.wanted.is_empty() && s.wanted.len() != before {
            before = s.wanted.len();
            self.solve_known(s)?;
        }
        for (id, ctx) in s.wanted.clone() {
            let at = s.wanted_at.get(&id).copied().unwrap_or(self.at(span));
            let Some(goal) = self.wanted_type(id, ctx) else { continue };
            let goal_text = self.show_applied(goal, ctx);
            let mut names = self.named_instances(s, ctx, goal)?;
            names.sort_by(|a, b| self.text(*a).cmp(self.text(*b)));
            let advice = if names.is_empty() {
                format!("Pass one as in f(using value)(x), or add a parameter '(using name: {goal_text})'")
            } else {
                let mut quoted: Vec<String> = names.iter().map(|n| format!("'{}'", readable(self.text(*n)))).collect();
                quoted.sort();
                format!("Write 'f(using {})(x)' to choose {}", readable(self.text(names[0])), quoted.join(" or "))
            };
            return Err(Diag::new("E122", format!("No value of type '{goal_text}' is in scope"), at).hint(advice));
        }
        Ok(())
    }

    /// `Monoid[A]`, also where the printer would write it in another way.
    fn show_applied(&self, t: Term, ctx: Ctx) -> String {
        let (head, args) = self.split(t);
        let args: Vec<String> = args.into_iter().map(|a| self.show(a, ctx)).collect();
        let head = self.show(head, ctx);
        if args.is_empty() { head } else { format!("{head}[{}]", args.join(", ")) }
    }

    /// The type of an omitted argument. An unsolved type argument could match any value, so it has to wait.
    fn wanted_type(&mut self, id: Name, ctx: Ctx) -> Option<Term> {
        let ty = self.metas.get(id).ty;
        let ty = self.zonk(ty, self.depth(ctx));
        (!self.k.terms.has_meta(ty)).then_some(ty)
    }

    /// The `given`s without parameters that have the type `goal`.
    fn named_instances(&mut self, s: &mut Store, ctx: Ctx, goal: Term) -> Res<Vec<Name>> {
        let mut found = vec![];
        for g in self.env.givens.clone() {
            let ty = self.def(g).expect("a given is a definition").ty;
            if self.trait_of(ty).is_some() && self.trait_of(ty) == self.trait_of(goal) {
                let saved = self.save(s);
                if self.unifies(s, ctx, ty, goal, false)? {
                    found.push(g);
                }
                self.forget(s, &saved);
            }
        }
        Ok(found)
    }

    fn local_instance(&mut self, s: &mut Store, ctx: Ctx, goal: Term) -> Res<Option<Term>> {
        for (i, entry) in self.contexts.iter(ctx).collect::<Vec<_>>().into_iter().enumerate() {
            // Solving a part of a type does not change its head, unless that is unknown.
            if self.trait_of(entry.ty).is_none() && !self.k.terms.has_meta(entry.ty) {
                continue;
            }
            let ty = self.shift(entry.ty, i as i32 + 1);
            let ty = self.zonk(ty, self.depth(ctx));
            if self.trait_of(ty).is_some() {
                let value = self.var(i as u32);
                if let Some(found) = self.instance_in(s, ctx, value, ty, goal, 0)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// `value` if it has the type `goal`, or else the first part that has it.
    fn instance_in(&mut self, s: &mut Store, ctx: Ctx, value: Term, ty: Term, goal: Term, depth: u32) -> Res<Option<Term>> {
        if !self.k.terms.has_meta(ty) && self.unifies(s, ctx, ty, goal, false)? {
            return Ok(Some(value));
        }
        let Some(name) = self.trait_of(ty).filter(|_| depth < MAX_DEPTH) else { return Ok(None) };
        let params = self.split(ty).1;
        for f in self.env.records.get(name).cloned().unwrap_or_default() {
            if let Some((part, ty)) = self.project(value, name, &params, f)
                && self.trait_of(ty).is_some()
                && let Some(found) = self.instance_in(s, ctx, part, ty, goal, depth + 1)?
            {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }
}
