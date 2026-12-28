//! Statements and proofs that are not part of a file, for tools that try out what a checked file allows.

use crate::context::EMPTY;
use crate::env::{Diag, attempt};
use crate::goals::{Goal, State};
use crate::terms::View;
use crate::{Elab, Fail, Name, Res, Term};
use tautic_kernel::check::Flags;
use tautic_syntax::lexer::{Token, tokenize};
use tautic_syntax::names::Scope;
use tautic_syntax::parser::{parse_expr, parse_tactics};
use tautic_syntax::source::{Problem, Session};
use tautic_syntax::tree::{Range, Spanned, Tactic, Tree};
use tautic_syntax::{FileId, Span};

/// Why a proof is none.
pub enum Stuck {
    Syntax(Fail),
    /// The first line of the step, its error and the goal in front of it.
    Step(String, Fail, Option<Goal>),
    /// How many goals are left, with the first one.
    Open(usize, Goal),
    /// By the kernel.
    Rejected(String),
    Sorry,
}

const NOWHERE: Span = Span { start: 0, end: 0 };

type Parse<T> = fn(&mut Session, FileId, &[Token], Vec<num_bigint::BigInt>, &Scope) -> Result<(Tree, T), Box<Problem>>;

impl Elab {
    /// Reads a text with the names of the main file. Its tree and its file are then the present ones.
    fn enter<T>(&mut self, name: &str, text: &str, parse: Parse<T>) -> Res<T> {
        let scope = std::mem::take(&mut self.now.scope);
        let (file, parsed) = self.reading(|session| {
            let file = session.add(name.into(), text.into());
            let mut bigs = vec![];
            let tokens = tokenize(&mut session.names, &mut bigs, file, text, Span::new(0, text.len()));
            (file, tokens.and_then(|tokens| parse(session, file, &tokens, bigs, &scope)))
        });
        self.now.scope = scope;
        self.now.looked.clear();
        self.now.read.clear();
        self.file = file;
        match parsed {
            Ok((tree, found)) => {
                self.tree = tree;
                Ok(found)
            }
            Err(problem) => {
                let mut d = Diag::new(problem.code, "", crate::env::Place::NONE);
                d.problem = *problem;
                Err(d)
            }
        }
    }

    /// The proposition that a text states.
    pub fn proposition(&mut self, text: &str) -> Res<Term> {
        let e = self.enter("<statement>", text, parse_expr)?;
        let term = self.with_levels(|elab| {
            let s = &mut elab.store();
            let term = elab.elaborate_type(s, EMPTY, e)?;
            elab.solve_wanted(s, e.span(&elab.tree))?;
            Ok(elab.zonk(term, 0))
        })?;
        self.sort_of(EMPTY, term)?;
        Ok(term)
    }

    /// The value of an expression and its type, or why it has none.
    pub fn value_of(&mut self, text: &str) -> Res<Result<(Term, Term), String>> {
        let e = self.enter("<expression>", text, parse_expr)?;
        let (term, ty) = self.with_levels(|elab| elab.inferred(e, e.span(&elab.tree)))?;
        let ty = self.normalize(EMPTY, ty)?;
        Ok(self.evaluate(term).map(|value| (value, ty)))
    }

    /// The proof after more steps. An error leaves nothing behind.
    pub fn run_script(&mut self, state: State, script: &str) -> Res<State> {
        let mark = self.mark();
        let steps = self.enter("<step>", script, parse_tactics)?;
        steps.into_iter().try_fold(state, |state, step| self.run_tactic(state, step)).inspect_err(|_| self.undo(mark))
    }

    /// Declares the property `name` with a finished proof, which the kernel checks.
    pub fn declare_proof(&mut self, name: &str, goal: Term, proof: Term) -> Result<Name, tautic_kernel::Error> {
        let name = self.name(name);
        self.k.check_def(name, goal, proof, Flags { property: true, ..Default::default() })?;
        self.added(name, NOWHERE);
        Ok(name)
    }

    /// Runs a proof step by step, so that a failure can show the goal in front of it. Gives the axioms that the proof uses.
    /// What the steps declare stays, so `undo` comes after the answer is shown.
    pub fn try_proof(&mut self, goal: Term, script: &str) -> Result<Vec<Name>, Stuck> {
        let steps = self.enter("<attempt>", script, parse_tactics).map_err(Stuck::Syntax)?;
        let mut state = self.start(EMPTY, goal, "goal");
        for step in steps {
            let before = state.open.first().copied();
            state = attempt(self.run_tactic(state, step)).and_then(|r| r).map_err(|e| {
                let at = step.span(&self.tree);
                let written = script[at.start as usize..at.end as usize].lines().next().unwrap_or("").to_owned();
                Stuck::Step(written, e, before)
            })?;
        }
        if let Some(&open) = state.open.first() {
            return Err(Stuck::Open(state.open.len(), open));
        }
        let proof = self.partial_proof(&state);
        let name = self.name("$attempt");
        let flags = Flags { property: true, ..Default::default() };
        self.k.check_def(name, goal, proof, flags).map_err(|e| Stuck::Rejected(e.message))?;
        let axioms = self.k.env.axioms(name).to_vec();
        if axioms.iter().any(|n| self.text(*n).starts_with("$sorry")) { Err(Stuck::Sorry) } else { Ok(axioms) }
    }

    /// The goal of a hole.
    pub fn goal_of(&mut self, hole: &crate::env::Hole) -> Goal {
        self.start(hole.ctx, hole.ty, "").open[0]
    }

    /// The goal with every leading variable and premise in its context.
    pub fn introduced(&mut self, goal: Term) -> Goal {
        let mut state: State = self.start(EMPTY, goal, "goal");
        while matches!(self.view(state.open[0].target), View::Pi(..)) {
            match self.step(state.clone(), state.open[0], Tactic::Intro { names: Range::default() }, NOWHERE) {
                Ok(next) if !next.open.is_empty() => state = next,
                _ => break,
            }
        }
        state.open[0]
    }
}
