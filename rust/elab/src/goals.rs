//! Holes for open goals: the data behind a partial proof.
//!
//! A hole is a constant with a number from `OPEN` on, applied to every variable of the goal's context, outermost first.
//! So shifting and substitution on the surrounding term also reach the context in which the hole will be filled.
//! The kernel refuses these constants, and a finished proof has none.

use crate::{Ctx, Elab, Name, Term, terms::View};
use tautic_kernel::term::{META, OPEN};

struct Goal {
    name: String,
    /// How many variables its context has.
    depth: u32,
}

/// All goals of the declaration, by the number of their constant.
#[derive(Default)]
pub struct Goals(Vec<Goal>);

impl Goals {
    fn get(&self, hole: Name) -> &Goal {
        &self.0[(hole - OPEN) as usize]
    }
    pub fn name(&self, hole: Name) -> &str {
        &self.get(hole).name
    }
    pub fn depth(&self, hole: Name) -> u32 {
        self.get(hole).depth
    }
}

impl Elab {
    pub fn is_goal(name: Name) -> bool {
        (OPEN..META).contains(&name)
    }

    /// A new hole for a goal in `ctx`.
    pub fn hole(&mut self, ctx: Ctx, name: String) -> (Name, Term) {
        let depth = self.depth(ctx);
        let id = OPEN + self.goals.0.len() as u32;
        self.goals.0.push(Goal { name, depth });
        (id, self.hole_term(id))
    }

    /// The hole `id`, for use where the context has the variables of the goal.
    pub fn hole_term(&mut self, id: Name) -> Term {
        let head = self.constant(id);
        (0..self.goals.depth(id)).rev().fold(head, |f, i| {
            let v = self.var(i);
            self.app(f, v)
        })
    }

    /// The goals whose holes occur in `t`.
    pub fn holes_in(&self, t: Term) -> Vec<Name> {
        let mut found = vec![];
        if self.k.terms.has_open(t) {
            self.constants(t, |n| {
                if Elab::is_goal(n) {
                    found.push(n);
                }
            });
            found.sort_unstable();
        }
        found
    }

    /// Replace every hole that `solution` answers. An answer is a term in the context of its goal, and may have holes.
    pub fn fill(&mut self, t: Term, solution: &impl Fn(Name) -> Option<Term>) -> Term {
        self.rewrite(t, 0, &|e, t, _| !e.k.terms.has_open(t), &mut |e, t, _| {
            let (head, args) = e.split(t);
            let View::Const(n) = e.view(head) else { return None };
            if !Elab::is_goal(n) {
                return None;
            }
            let answer = solution(n)?;
            let depth = e.goals.depth(n) as usize;
            // The arguments may have holes as well.
            let args: Vec<Term> = args.into_iter().map(|a| e.fill(a, solution)).collect();
            let answer = e.fill(answer, solution);
            let filled = e.instantiate(answer, &args[..depth]);
            Some(e.apps(filled, &args[depth..]))
        })
    }
}
