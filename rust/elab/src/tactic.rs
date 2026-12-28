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
}
