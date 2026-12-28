//! What is known about a goal that is still open, for tools.

use crate::goals::Goal;
use crate::json::Json;
use crate::suggest::Suggestion;
use crate::terms::View;
use crate::{Elab, Name, Res, Term, obj};

/// How many places are told where a computation cannot go on.
const PLACES: usize = 6;

fn add(found: &mut Vec<String>, text: String) {
    if !found.contains(&text) {
        found.push(text);
    }
}

impl Elab {
    /// What a goal in normal form looks like, for choosing a tactic.
    pub fn goal_shape(&self, goal: Term) -> &'static str {
        if let View::Pi(_, result) = self.view(goal) {
            return if self.mentions_var(result, 0) { "forall" } else { "implication" };
        }
        match self.head_ind(goal).map(|n| self.text(n)) {
            Some("Eq") => "equality",
            Some("And") => "conjunction",
            Some("Or") => "disjunction",
            Some("Iff") => "iff",
            Some("Exists") => "existential",
            Some("False") => "contradiction",
            Some("True") => "trivial",
            Some(_) => "inductive",
            None => "proposition",
        }
    }

    /// The values that a `match` waits for and the calls that do not unfold, from the inside.
    fn waits_for(&self, t: Term, names: &mut Vec<Name>, found: &mut Vec<String>) {
        if found.len() >= PLACES {
            return;
        }
        match self.view(t) {
            View::Match(m) => {
                self.waits_for(m.scrutinee, names, found);
                add(found, self.compact_with(m.scrutinee, names, 100));
            }
            View::App(f, x) => match self.head_const(t).map(|c| (c, self.def(c))) {
                Some((c, Some(d))) if d.ground_only || !d.transparent => add(found, format!("contract:{}(...)", self.text(c))),
                _ => {
                    self.waits_for(f, names, found);
                    self.waits_for(x, names, found);
                }
            },
            View::Pi(..) | View::Lam(..) | View::Let(..) | View::Op(_) => {
                for (part, binders) in self.parts(t) {
                    if binders > 0 {
                        names.push(self.binder(t));
                    }
                    self.waits_for(part, names, found);
                    names.truncate(names.len() - binders as usize);
                }
            }
            _ => {}
        }
    }

    /// A goal with a counterexample or with tactics to try. Only the first `known` declarations can help. `searched` says that
    /// `verify` has failed on the goal and that no counterexample was found.
    pub fn diagnose(&mut self, goal: Goal, known: usize, searched: bool) -> Res<Json> {
        let target = self.normalize(goal.ctx, goal.target).unwrap_or(goal.target);
        let example = if searched { None } else { self.refuted(goal.ctx, goal.target)? };
        let mut waiting = vec![];
        self.waits_for(target, &mut self.contexts.names(goal.ctx), &mut waiting);
        let suggestions = self.suggest(goal.ctx, goal.target, known, searched);
        Ok(obj! {
            "status": if example.is_some() { "REFUTED" } else { "UNPROVED" },
            "goalId": self.goals.number(goal.hole),
            "label": self.text(self.goals.label(goal.hole)),
            "goalShape": self.goal_shape(target),
            "target": self.compact(target, goal.ctx, 360),
            "stuckOn": waiting,
            "counterexample": example.map(|e| e.json()),
            "suggestions": suggestions.iter().map(Suggestion::json).collect::<Json>(),
        })
    }
}
