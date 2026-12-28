//! The parts of an expression that are not known yet.
//!
//! Such a part is a constant with a number from `META` on. Solutions are written into one array, and what an attempt
//! has solved is on a trail, so that it can be taken back.

use crate::{Ctx, Elab, Fast, Name, Term, env::Place, sym, terms::View};
use tautic_kernel::term::META;

pub struct Meta {
    /// The store to which it belongs. Only this one can solve it.
    pub store: u32,
    /// The number of variables that a solution may use.
    pub depth: u32,
    pub ty: Term,
    pub name: Option<Name>,
    pub solution: Option<Term>,
    /// The part that took its place in an outer scope.
    lifted: Option<Name>,
}

#[derive(Default)]
pub struct Metas {
    all: Vec<Meta>,
    stores: u32,
}

/// An equation that cannot be solved yet, because it depends on a part that is not known.
#[derive(Clone, Copy)]
pub struct Postponed {
    pub depth: u32,
    pub left: Term,
    pub right: Term,
    pub subtyping: bool,
    /// The two sides as the first attempt saw them.
    pub applied: Term,
    pub other: Term,
}

/// The unknown parts of one expression or declaration.
#[derive(Default)]
pub struct Store {
    id: u32,
    own: Vec<Name>,
    trail: Vec<Name>,
    pub postponed: Vec<Postponed>,
    pub unifying: bool,
    /// Whether `refine` turns holes into goals.
    pub holes_are_goals: bool,
    /// The holes for goals, in source order, with their contexts.
    pub goals: Vec<(Name, Ctx)>,
    /// Omitted `using` arguments that have no value yet, the newest last, with their contexts.
    pub wanted: Vec<(Name, Ctx)>,
    /// The innermost expression that left each of them out.
    pub wanted_at: Fast<Name, Place>,
}

/// A state of a store to which it can return.
pub struct Saved {
    trail: usize,
    own: usize,
    postponed: Vec<Postponed>,
    wanted: Vec<(Name, Ctx)>,
}

impl Saved {
    /// How many equations were waiting.
    pub fn postponed(&self) -> usize {
        self.postponed.len()
    }
}

impl Metas {
    pub fn get(&self, meta: Name) -> &Meta {
        &self.all[(meta - META) as usize]
    }
}

impl Elab {
    pub fn store(&mut self) -> Store {
        self.metas.stores += 1;
        Store { id: self.metas.stores, ..Default::default() }
    }

    pub fn fresh_name(&mut self, s: &mut Store, depth: u32, ty: Term, name: Option<Name>) -> Name {
        let id = META + self.metas.all.len() as u32;
        self.metas.all.push(Meta { store: s.id, depth, ty, name, solution: None, lifted: None });
        s.own.push(id);
        id
    }

    pub fn fresh(&mut self, s: &mut Store, depth: u32, ty: Term, name: Option<Name>) -> Term {
        let id = self.fresh_name(s, depth, ty, name);
        self.constant(id)
    }

    /// A new part whose value is a type.
    pub fn fresh_type(&mut self, s: &mut Store, depth: u32, name: &str) -> Term {
        let ty = self.sort(1);
        let name = self.name(name);
        self.fresh(s, depth, ty, Some(name))
    }

    pub fn fresh_goal(&mut self, s: &mut Store, ctx: Ctx, ty: Term, name: Option<Name>) -> Term {
        let depth = self.depth(ctx);
        let id = self.fresh_name(s, depth, ty, name);
        s.goals.push((id, ctx));
        self.constant(id)
    }

    pub fn is_solved(&self, meta: Name) -> bool {
        self.metas.get(meta).solution.is_some()
    }

    /// Whether `name` is an open part of `s`.
    pub fn is_own_open(&self, s: &Store, name: Name) -> bool {
        Elab::is_meta(name) && {
            let m = self.metas.get(name);
            m.store == s.id && m.solution.is_none()
        }
    }

    pub fn unsolved(&self, s: &Store) -> Vec<Name> {
        s.own.iter().copied().filter(|&m| !self.is_solved(m)).collect()
    }

    pub(crate) fn solve(&mut self, s: &mut Store, meta: Name, solution: Term) {
        self.metas.all[(meta - META) as usize].solution = Some(solution);
        s.trail.push(meta);
    }

    pub fn save(&self, s: &Store) -> Saved {
        Saved { trail: s.trail.len(), own: s.own.len(), postponed: s.postponed.clone(), wanted: s.wanted.clone() }
    }

    /// Undo every solution since `saved`.
    pub fn restore(&mut self, s: &mut Store, saved: &Saved) {
        while s.trail.len() > saved.trail {
            let meta = &mut self.metas.all[(s.trail.pop().unwrap() - META) as usize];
            meta.solution = None;
            if let Some(outer) = meta.lifted.take() {
                s.own.retain(|&m| m != outer);
            }
        }
        s.postponed = saved.postponed.clone();
    }

    /// Like `restore`, and also forget the parts that were added since.
    pub fn forget(&mut self, s: &mut Store, saved: &Saved) {
        self.restore(s, saved);
        s.own.truncate(saved.own);
        s.wanted = saved.wanted.clone();
    }

    pub(crate) fn solved_count(&self, s: &Store) -> usize {
        s.trail.len()
    }

    /// `t` with the solutions of the parts that are known.
    pub fn zonk(&mut self, t: Term, depth: u32) -> Term {
        if !self.k.terms.has_meta(t) {
            return t;
        }
        self.rewrite(t, depth, &|e, t, _| !e.k.terms.has_meta(t), &mut |e, t, depth| match e.view(t) {
            View::Const(name) => {
                let meta = e.metas.get(name);
                let by = depth as i32 - meta.depth as i32;
                let solution = meta.solution?;
                let shifted = if by > 0 { e.shift(solution, by) } else { solution };
                Some(e.zonk(shifted, depth))
            }
            _ => None,
        })
    }

    /// The context with the solutions of the parts that are known.
    pub fn zonk_ctx(&mut self, ctx: Ctx) -> Ctx {
        let mut out = crate::context::EMPTY;
        for (depth, entry) in self.contexts.entries(ctx).into_iter().enumerate() {
            let ty = self.zonk(entry.ty, depth as u32);
            let value = entry.value.map(|v| self.zonk(v, depth as u32));
            out = self.contexts.push(out, crate::Entry { ty, value, ..entry });
        }
        out
    }

    /// The parts in `t` that are not solved.
    pub fn open_metas(&self, t: Term) -> Vec<Name> {
        let mut found = vec![];
        if self.k.terms.has_meta(t) {
            self.constants(t, |n| {
                if Elab::is_meta(n) && !self.is_solved(n) {
                    found.push(n);
                }
            });
            found.sort_unstable();
        }
        found
    }

    /// Replace the open parts in `t` that belong to an inner scope by new ones that belong to `depth`.
    /// A term for an outer scope cannot mention them otherwise, and nothing could solve them from there.
    pub(crate) fn lift(&mut self, s: &mut Store, t: Term, depth: u32) -> Term {
        let inner: Vec<Name> =
            self.open_metas(t).into_iter().filter(|&m| self.is_own_open(s, m) && self.metas.get(m).depth > depth).collect();
        if inner.is_empty() {
            return t;
        }
        let kept = |s: &Store, m| s.wanted.iter().chain(&s.goals).any(|w| w.0 == m);
        for m in inner {
            // One before may have been solved with the others.
            if kept(s, m) || self.is_solved(m) {
                continue;
            }
            let Meta { depth: at, ty, name, .. } = *self.metas.get(m);
            let left = at - depth;
            let ty = self.zonk(ty, at);
            if !self.k.terms.mentions_vars(ty, left) {
                let ty = self.shift(ty, -(left as i32));
                let outer = self.fresh_name(s, depth, ty, name);
                self.metas.all[(m - META) as usize].lifted = Some(outer);
                let outer = self.constant(outer);
                self.solve(s, m, outer);
            }
        }
        self.zonk(t, depth)
    }

    /// The name for a variable that a part stands for.
    pub(crate) fn or_x(name: Name) -> Name {
        if name == sym::WILD { sym::X } else { name }
    }
}
