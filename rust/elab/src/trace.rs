//! What the tactics and holes in the source of one file did, for editors. It costs nothing while nobody asks.

use crate::env::{Fail, Hole};
use crate::goals::State;
use crate::{Elab, FileId, Name, Res, Span};
use tautic_syntax::tree::{Expr, ExprId, Range, Spanned, TacId, Tactic};

/// A proof between two steps.
#[derive(Clone)]
pub struct Snapshot {
    pub state: State,
    /// How many holes were left open before, and where the last one is.
    pub holes: usize,
    pub last_hole: Option<Span>,
    /// How many declarations came before.
    pub known: usize,
}

pub struct Step {
    pub tactic: TacId,
    /// The tactic with the name that matters most, such as `apply plusZero`.
    pub rule: String,
    pub at: Span,
    pub before: Snapshot,
    pub after: Result<Snapshot, Fail>,
    /// The blocks inside.
    pub blocks: Vec<usize>,
    /// For goals that the tactic worked on alone, what was left of them.
    pub left: Vec<(Name, Vec<Name>)>,
}

/// Tactics that run one after the other.
pub struct Block {
    pub at: Span,
    pub start: Snapshot,
    pub parent: Option<usize>,
    pub steps: Vec<Step>,
    blocks: Vec<usize>,
    left: Vec<(Name, Vec<Name>)>,
}

pub struct Trace {
    file: FileId,
    pub blocks: Vec<Block>,
    /// Holes in terms, each with a goal of its own.
    pub holes: Vec<(Hole, Snapshot)>,
    /// The blocks that run now, the innermost last.
    running: Vec<usize>,
}

#[derive(Clone, Copy)]
pub struct Mark(usize, usize);

impl Trace {
    pub fn new(file: FileId) -> Trace {
        Trace { file, blocks: vec![], holes: vec![], running: vec![] }
    }

    pub fn mark(&self) -> Mark {
        Mark(self.blocks.len(), self.holes.len())
    }

    /// Forget what came after `mark`.
    pub fn undo(&mut self, mark: Mark) {
        self.blocks.truncate(mark.0);
        self.holes.truncate(mark.1);
        self.running.retain(|b| *b < mark.0);
        for b in &mut self.blocks {
            b.blocks.retain(|b| *b < mark.0);
        }
    }

    /// The goal `hole` was worked on alone.
    pub(crate) fn left(&mut self, hole: Name, proof: &State) {
        if let Some(&b) = self.running.last() {
            let left = proof.open.iter().map(|g| g.hole).collect();
            self.blocks[b].left.push((hole, left));
        }
    }
}

impl Elab {
    fn snapshot(&self, state: &State) -> Snapshot {
        let holes = &self.env.holes;
        let last_hole = holes.last().filter(|h| h.at.file == self.file).map(|h| h.at.span);
        Snapshot { state: state.clone(), holes: holes.len(), last_hole, known: self.env.order.len() }
    }

    pub(crate) fn trace_hole(&mut self, hole: &Hole) {
        if self.trace.as_ref().is_some_and(|t| t.file == hole.at.file) {
            let label = format!("?{}", hole.name.map_or("_", |n| self.text(n)));
            let state = self.start(hole.ctx, hole.ty, &label);
            let snapshot = self.snapshot(&state);
            self.trace.as_mut().unwrap().holes.push((hole.clone(), snapshot));
        }
    }

    /// Run the tactics of a block in the source.
    pub(crate) fn run_block(&mut self, mut state: State, tactics: Range<TacId>, at: Span) -> Res<State> {
        if self.trace.as_ref().is_none_or(|t| t.file != self.file) {
            return self.run_all(state, tactics);
        }
        let start = self.snapshot(&state);
        let trace = self.trace.as_mut().unwrap();
        let (id, parent) = (trace.blocks.len(), trace.running.last().copied());
        if let Some(p) = parent {
            trace.blocks[p].blocks.push(id);
        }
        let running = trace.running.len();
        trace.blocks.push(Block { at, start: start.clone(), parent, steps: vec![], blocks: vec![], left: vec![] });
        trace.running.push(id);
        let mut before = start;
        let mut result = Ok(());
        for tactic in self.tree.get(tactics).to_vec() {
            let done = self.run_tactic(state.clone(), tactic);
            let after = done.as_ref().map(|s| self.snapshot(s)).map_err(Clone::clone);
            let (rule, at) = (self.rule(tactic), tactic.span(&self.tree));
            let block = &mut self.trace.as_mut().unwrap().blocks[id];
            let (blocks, left) = (std::mem::take(&mut block.blocks), std::mem::take(&mut block.left));
            let next = after.clone();
            block.steps.push(Step { tactic, rule, at, before, after, blocks, left });
            match (done, next) {
                (Ok(s), Ok(snapshot)) => (state, before) = (s, snapshot),
                (Err(e), _) | (_, Err(e)) => {
                    result = Err(e);
                    break;
                }
            }
        }
        self.trace.as_mut().unwrap().running.truncate(running);
        result.map(|()| state)
    }

    fn rule(&self, tactic: TacId) -> String {
        let head = |mut e: ExprId| loop {
            match self.tree[e] {
                Expr::Var { name } => break format!(" {}", self.text(name)),
                Expr::Call { callee, .. } | Expr::TypeApp { callee, .. } | Expr::Using { callee, .. } => e = callee,
                _ => break String::new(),
            }
        };
        let tactic = self.tree[tactic];
        match tactic {
            Tactic::Intro { names } => {
                let names: Vec<&str> = self.tree.get(names).iter().map(|n| self.text(*n)).collect();
                format!("intro {}", names.join(", "))
            }
            Tactic::Exact { term } => "exact".to_owned() + &head(term),
            Tactic::Apply { term } => "apply".to_owned() + &head(term),
            Tactic::Refine { term } => "refine".to_owned() + &head(term),
            Tactic::Rewrite { rules, .. } => "rewrite".to_owned() + &self.tree.get(rules).iter().map(|r| head(*r)).collect::<String>(),
            Tactic::LeftBranch => "left".into(),
            Tactic::RightBranch => "right".into(),
            Tactic::ExistsWitness { .. } => "exists".into(),
            Tactic::Hole { .. } => "?".into(),
            _ => {
                let kind = tactic.kind();
                kind[..1].to_lowercase() + &kind[1..]
            }
        }
    }
}
