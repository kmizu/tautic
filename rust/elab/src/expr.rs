//! Expressions to terms.

use crate::metas::Store;
use crate::{Ctx, Elab, Res, Term};
use tautic_syntax::tree::ExprId;

impl Elab {
    /// The term for `e`, which must have the type `expected`.
    pub fn check_expr(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Term) -> Res<Term> {
        let _ = (s, ctx, expected);
        self.unported(e)
    }

    /// The term for `e` and its type.
    pub fn infer_expr(&mut self, s: &mut Store, ctx: Ctx, e: ExprId) -> Res<(Term, Term)> {
        let _ = (s, ctx);
        self.unported(e)
    }

    /// The type or proposition that `e` stands for.
    pub fn elaborate_type(&mut self, s: &mut Store, ctx: Ctx, e: ExprId) -> Res<Term> {
        let _ = (s, ctx);
        self.unported(e)
    }

    fn unported<T>(&self, e: ExprId) -> Res<T> {
        use tautic_syntax::tree::Spanned;
        Err(crate::Diag::new("E000", "Not ported yet", self.at(e.span(&self.tree))))
    }
}
