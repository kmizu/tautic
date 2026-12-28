//! Proofs by tactics and by search.

use crate::{Ctx, Diag, Elab, Res, Span, Term};
use tautic_syntax::tree::{Range, TacId};

impl Elab {
    /// The proof of `target` that a tactic block gives. `label` names the first goal in messages.
    pub fn prove_by(&mut self, ctx: Ctx, target: Term, label: &str, tactics: Range<TacId>, at: Span) -> Res<Term> {
        let _ = (ctx, target, label, tactics);
        Err(Diag::new("T000", "Not ported yet", self.at(at)))
    }

    /// The proof that `prove` finds.
    pub fn auto_prove(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        let _ = (ctx, target);
        Err(Diag::new("T000", "Not ported yet", self.at(at)))
    }

    /// The proof that `verify` finds.
    pub fn auto_verify(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        let _ = (ctx, target);
        Err(Diag::new("T000", "Not ported yet", self.at(at)))
    }

    /// The proof that a measure gets smaller, by `decreasing_by` or by a search.
    pub fn prove_decrease(&mut self, ctx: Ctx, goal: Term, tactics: Option<Range<TacId>>, at: Span) -> Res<Term> {
        let _ = (ctx, goal, tactics);
        Err(Diag::new("T000", "Not ported yet", self.at(at)))
    }

    /// Values for which `goal` is false, as text.
    pub fn refuted(&mut self, ctx: Ctx, goal: Term) -> Res<Option<String>> {
        let _ = (ctx, goal);
        Ok(None)
    }
}
