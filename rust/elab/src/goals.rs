//! Holes for open goals: the data behind a partial proof.
//!
//! A hole is a constant with a number from `OPEN` on, applied to every variable of the goal's context, outermost first.
//! So shifting and substitution on the surrounding term also reach the context in which the hole will be filled.
//! The kernel refuses these constants, and a finished proof has none.

use crate::{Ctx, Elab, Name, Res, Term, terms::View};
use std::rc::Rc;
use tautic_kernel::term::{Fast, META, OPEN};
use tautic_syntax::names::readable;

struct Known {
    label: Name,
    ctx: Ctx,
    /// How many variables its context has.
    depth: u32,
    /// Its number in the proof, for messages.
    number: u32,
}

/// Something to prove.
#[derive(Clone, Copy, Debug)]
pub struct Goal {
    pub hole: Name,
    pub ctx: Ctx,
    pub target: Term,
}

/// A goal that was solved with a term, and the moves before.
struct Move {
    hole: Name,
    term: Term,
    before: Option<Rc<Move>>,
}

/// A proof with a hole for each open goal. Copies are cheap, so a search can return to an earlier one.
#[derive(Clone)]
pub struct State {
    root: Name,
    /// The goals that are left. Tactics work on the first one.
    pub open: Vec<Goal>,
    moves: Option<Rc<Move>>,
    /// Goals whose holes occur in the statement of another goal.
    shared: Vec<Name>,
    next: u32,
}

impl State {
    pub fn is_solved(&self) -> bool {
        self.open.is_empty()
    }

    /// The same proof with the goal `hole` first.
    pub fn focus(&self, hole: Name) -> Option<State> {
        let at = self.open.iter().position(|g| g.hole == hole)?;
        let mut state = self.clone();
        let goal = state.open.remove(at);
        state.open.insert(0, goal);
        Some(state)
    }

    /// A separate proof of the first goal. `absorb` puts its result back.
    pub fn isolate(&self) -> State {
        let goal = self.open[0];
        State { root: goal.hole, open: vec![goal], moves: self.moves.clone(), shared: vec![], next: self.next }
    }

    /// The goals that were solved since `before`, with their terms, the latest last.
    pub fn moves_since(&self, before: &State) -> Vec<(Name, Term)> {
        let mut found = vec![];
        let mut at = self.moves.as_ref();
        while let Some(m) = at {
            if before.moves.as_ref().is_some_and(|b| Rc::ptr_eq(b, m)) {
                break;
            }
            found.push((m.hole, m.term));
            at = m.before.as_ref();
        }
        found.reverse();
        found
    }

    /// The number of the next goal.
    pub fn next(&self) -> u32 {
        self.next
    }
}

/// All goals of the declaration, by the number of their constant.
#[derive(Default)]
pub struct Goals(Vec<Known>);

impl Goals {
    fn get(&self, hole: Name) -> &Known {
        &self.0[(hole - OPEN) as usize]
    }
    pub fn label(&self, hole: Name) -> Name {
        self.get(hole).label
    }
    pub fn depth(&self, hole: Name) -> u32 {
        self.get(hole).depth
    }
    pub fn ctx(&self, hole: Name) -> Ctx {
        self.get(hole).ctx
    }
    /// The number of a goal in its proof.
    pub fn number(&self, hole: Name) -> u32 {
        self.get(hole).number
    }
}

impl Elab {
    pub fn is_goal(name: Name) -> bool {
        (OPEN..META).contains(&name)
    }

    /// The start of a proof.
    pub fn start(&mut self, ctx: Ctx, target: Term, label: &str) -> State {
        let mut state = State { root: OPEN, open: vec![], moves: None, shared: vec![], next: 0 };
        let label = self.name(label);
        let goal = self.goal(&mut state, ctx, target, label);
        State { root: goal.hole, open: vec![goal], ..state }
    }

    /// A new goal for the proof `state`. It is not open there before `solve` gets it.
    pub fn goal(&mut self, state: &mut State, ctx: Ctx, target: Term, label: Name) -> Goal {
        let depth = self.depth(ctx);
        let hole = OPEN + self.goals.0.len() as u32;
        self.goals.0.push(Known { label, ctx, depth, number: state.next });
        state.next += 1;
        Goal { hole, ctx, target }
    }

    /// Solve the first goal with a term that has the holes of `goals`. Where other goals name the solved one, the term takes
    /// the place of its hole.
    pub fn solve_goal(&mut self, mut state: State, goals: &[Goal], term: Term) -> State {
        let solved = state.open.remove(0).hole;
        self.fill_shared(&mut state, solved, term, goals);
        state.open.splice(0..0, goals.iter().copied());
        state.moves = Some(Rc::new(Move { hole: solved, term, before: state.moves.take() }));
        for g in goals {
            for hole in self.named_goals(*g) {
                if goals.iter().any(|g| g.hole == hole) && !state.shared.contains(&hole) {
                    state.shared.push(hole);
                }
            }
        }
        state
    }

    fn fill_shared(&mut self, state: &mut State, solved: Name, term: Term, goals: &[Goal]) {
        if let Some(at) = state.shared.iter().position(|&h| h == solved) {
            state.shared.swap_remove(at);
            state.shared.extend(goals.iter().map(|g| g.hole));
            for g in &mut state.open {
                *g = self.fill_goal(*g, solved, term);
            }
        }
    }

    fn fill_goal(&mut self, g: Goal, hole: Name, term: Term) -> Goal {
        let solution = |h| (h == hole).then_some(term);
        let mut ctx = crate::context::EMPTY;
        for entry in self.contexts.entries(g.ctx) {
            let ty = self.fill(entry.ty, &solution);
            let value = entry.value.map(|v| self.fill(v, &solution));
            ctx = self.contexts.push(ctx, crate::Entry { ty, value, ..entry });
        }
        Goal { ctx, target: self.fill(g.target, &solution), ..g }
    }

    /// The goals whose holes occur in the statement of `g`.
    pub fn named_goals(&self, g: Goal) -> Vec<Name> {
        let mut all = self.holes_in(g.target);
        for entry in self.contexts.iter(g.ctx) {
            all.extend(self.holes_in(entry.ty));
            all.extend(entry.value.map_or(vec![], |v| self.holes_in(v)));
        }
        all
    }

    /// Put back a proof that began with `isolate`. Goals that are open there take the place of the goal `hole`.
    pub fn absorb(&mut self, mut state: State, hole: Name, proof: State) -> State {
        if state.shared.contains(&hole) {
            let term = self.partial_proof(&proof);
            self.fill_shared(&mut state, hole, term, &proof.open);
        }
        let at = state.open.iter().position(|g| g.hole == hole).expect("the goal is open");
        state.open.splice(at..=at, proof.open);
        state.shared.extend(proof.shared);
        State { moves: proof.moves, next: proof.next, ..state }
    }

    /// The proof so far, with a hole for each open goal.
    pub fn partial_proof(&mut self, state: &State) -> Term {
        let mut solutions: Fast<Name, Term> = Fast::default();
        let mut at = state.moves.as_ref();
        while let Some(m) = at {
            let term = self.fill(m.term, &|h| solutions.get(&h).copied());
            if m.hole == state.root {
                return term;
            }
            solutions.insert(m.hole, term);
            at = m.before.as_ref();
        }
        self.hole_term(state.root)
    }

    /// The finished proof.
    pub fn proof(&mut self, state: &State) -> Option<Term> {
        state.is_solved().then(|| self.partial_proof(state))
    }

    /// The goal for people: the hypotheses, a line, and what is to be shown.
    pub fn show_goal(&mut self, g: Goal) -> Res<String> {
        if self.quiet {
            return Ok(String::new());
        }
        let entries = self.contexts.entries(g.ctx);
        let names = self.contexts.names(g.ctx);
        let mut shown = vec![];
        for (i, entry) in entries.iter().enumerate() {
            let name = self.text(entry.name);
            if !name.starts_with("_ih_") && !name.starts_with("_ind_") {
                shown.push((name.to_owned(), readable(&self.show_with(entry.ty, &names[..i])).into_owned()));
            }
        }
        let width = shown.iter().map(|(n, _)| n.encode_utf16().count()).max().unwrap_or(0);
        let known = self.goals.get(g.hole);
        let mut out = format!("Goal #{} ({}):\n", known.number, self.text(known.label));
        for (name, ty) in shown {
            let pad = " ".repeat(width - name.encode_utf16().count());
            out += &format!("  {name}{pad} : {ty}\n");
        }
        let target = self.normalize(g.ctx, g.target)?;
        out += &format!("  {}\n  ⊢ {}\n", "-".repeat(40), readable(&self.show(target, g.ctx)));
        Ok(out)
    }

    pub fn show_goals(&mut self, goals: &[Goal]) -> Res<String> {
        Ok(goals.iter().map(|&g| self.show_goal(g)).collect::<Res<Vec<_>>>()?.join("\n"))
    }

    /// The label of a goal without its kind, as the name of its hole.
    pub fn hole_name(&self, hole: Name) -> String {
        let label = self.text(self.goals.label(hole));
        label.rsplit(':').next().unwrap_or("").chars().filter(|c| c.is_alphanumeric() || *c == '_').collect()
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
