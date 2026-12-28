//! The scopes in which bodies are evaluated, and when a recursive function is unfolded.

// Generated from verification/lean/Tautic/RustControl.lean by Generate.lean. Do not change it by hand.

use crate::eval::{Cell, Scope, V, Val};
use crate::{Kernel, Res};

impl Kernel {
    /// For the body of a function.
    #[inline]
    pub(crate) fn enter_argument(&mut self, captured: Scope, argument: Val) -> Scope {
        self.heap.bind(captured, argument)
    }

    /// For a body under `count` new variables.
    #[inline]
    pub(crate) fn enter_fresh(&mut self, captured: Scope, depth: u32, count: u32) -> Scope {
        let mut scope = captured;
        for i in 0..count {
            let value = self.heap.var(depth + i);
            scope = self.heap.bind(scope, value);
        }
        scope
    }

    /// For the branch that takes the arguments of a constructor after its parameters.
    #[inline]
    pub(crate) fn enter_fields(&mut self, captured: Scope, arguments: Cell, parameters: usize) -> Scope {
        let mut scope = captured;
        for i in parameters..arguments.len as usize {
            let value = self.heap.arg(arguments, i);
            scope = self.heap.bind(scope, value);
        }
        scope
    }

    /// For the body of a function of the group at the head of `head`.
    #[inline]
    pub(crate) fn enter_selves(&mut self, captured: Scope, head: Cell, count: u32) -> Scope {
        let mut scope = captured;
        for i in 0..count {
            let value = self.member(head, i);
            scope = self.heap.bind(scope, value);
        }
        scope
    }

    /// Whether the arguments from `next` on the stack are enough to unfold `head`, which was not unfolded before.
    #[inline]
    pub(crate) fn unfolds(&mut self, head: Cell, decreasing: usize, next: usize) -> Res<bool> {
        let old = head.len as usize;
        Ok((old..old + self.heap.stack.len() - next).contains(&decreasing)
            && self.force(self.heap.stack[next + decreasing - old])?.1.tag == V::Ctor
            && self.heap.args(head).all(|e| self.heap.cell(e).tag != V::Match))
    }
}
