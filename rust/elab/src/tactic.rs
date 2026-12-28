//! Proofs by tactics and by search. Not ported yet: every proof is `sorry`, which the kernel knows as an axiom.

use crate::{Ctx, Elab, Res, Span, Term};
use tautic_syntax::tree::{Range, TacId};

impl Elab {
    /// The proof of `target` that a tactic block gives. `label` names the first goal in messages.
    pub fn prove_by(&mut self, ctx: Ctx, target: Term, label: &str, tactics: Range<TacId>, at: Span) -> Res<Term> {
        let _ = (label, tactics, at);
        self.sorry(ctx, target)
    }

    /// The proof that `prove` finds.
    pub fn auto_prove(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        let _ = at;
        self.sorry(ctx, target)
    }

    /// The proof that `verify` finds.
    pub fn auto_verify(&mut self, ctx: Ctx, target: Term, at: Span) -> Res<Term> {
        let _ = at;
        self.sorry(ctx, target)
    }

    /// The proof that a measure gets smaller, by `decreasing_by` or by a search.
    pub fn prove_decrease(&mut self, ctx: Ctx, goal: Term, tactics: Option<Range<TacId>>, at: Span) -> Res<Term> {
        let _ = (tactics, at);
        self.sorry(ctx, goal)
    }

    /// Values for which `goal` is false, as text.
    pub fn refuted(&mut self, ctx: Ctx, goal: Term) -> Res<Option<String>> {
        let _ = (ctx, goal);
        Ok(None)
    }
}
