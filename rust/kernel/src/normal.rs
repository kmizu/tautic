//! Normal forms for the elaborator, which asks for many that differ little from what it had before. A part that is
//! plainly in normal form already stays as it is, without being computed. The checks of the kernel do not use this.

use crate::eval::{Scope, V, Val, stack_position};
use crate::term::{Name, Node, Tag, Term, op};
use crate::{Kernel, Res};

#[derive(Default)]
pub struct Memory {
    /// Whether this is in use.
    active: bool,
    /// For each term twice the round in which it was looked at, and one more if it is certainly in normal form.
    terms: Vec<u32>,
    /// A number for the version of the environment, from 1. What was found in earlier rounds does not count.
    round: u32,
    version: u64,
    /// For each scope one more than its length if it has only variables that stand for themselves, `NOT` if it has
    /// others, and 0 if that is not known. For one question.
    scopes: Vec<u32>,
    question: u32,
}

const NOT: u32 = u32::MAX;

impl Kernel {
    /// The normal form of `t` in `scope`, which has `depth` variables.
    pub fn normal_form(&mut self, scope: Scope, depth: u32, t: Term) -> Res<Term> {
        if self.memory.round == 0 || self.memory.version != self.env.version() {
            self.memory.version = self.env.version();
            self.memory.round += 1;
        }
        if self.memory.question != self.heap.question() {
            self.memory.question = self.heap.question();
            self.memory.scopes.clear();
        }
        let v = self.delay(scope, t);
        self.memory.active = true;
        let result = self.quote(depth, v);
        self.memory.active = false;
        result
    }

    /// The normal form of `v` under `depth` variables if it can be told from the term that `v` comes from.
    #[inline]
    pub(crate) fn already_normal(&mut self, depth: u32, v: Val) -> Option<Term> {
        if !self.memory.active {
            return None;
        }
        let c = self.heap.cell(v);
        let t = match c.tag {
            V::Delayed => Term(c.a),
            V::Done => Term(c.c),
            _ => return None,
        };
        let own = if self.terms.loose(t) == 0 { depth } else { self.length_of_identity(c.b)? };
        self.is_normal(t).then(|| self.terms.shift(t, (depth - own) as i32))
    }

    /// The length of `scope` if each variable in it stands for itself.
    fn length_of_identity(&mut self, scope: Scope) -> Option<u32> {
        let mut waiting = vec![];
        let mut at = scope;
        let mut length = loop {
            if at == 0 {
                break Some(0);
            }
            match self.memory.scopes.get(at as usize) {
                None | Some(0) => {
                    waiting.push(at);
                    at = self.heap.outer(at);
                }
                Some(&NOT) => break None,
                Some(&n) => break Some(n - 1),
            }
        };
        for s in waiting.into_iter().rev() {
            let c = self.heap.cell(self.heap.innermost(s));
            length = length.filter(|&n| c.tag == V::Var && c.len == 0 && c.a == n).map(|n| n + 1);
            if self.memory.scopes.len() <= s as usize {
                self.memory.scopes.resize(s as usize + 1, 0);
            }
            self.memory.scopes[s as usize] = length.map_or(NOT, |n| n + 1);
        }
        length
    }

    /// Whether `t` is certainly in normal form, where its variables have no values.
    fn is_normal(&mut self, t: Term) -> bool {
        let round = self.memory.round;
        if let Some(&known) = self.memory.terms.get(t.0 as usize)
            && known >> 1 == round
        {
            return known & 1 == 1;
        }
        if stack_position() < self.heap.stack_end() {
            return false;
        }
        let normal = self.find_out(t);
        if self.memory.terms.len() <= t.0 as usize {
            self.memory.terms.resize(self.terms.len(), 0);
        }
        self.memory.terms[t.0 as usize] = round << 1 | normal as u32;
        normal
    }

    fn find_out(&mut self, t: Term) -> bool {
        let n = self.terms.node(t);
        match n.tag {
            Tag::Let | Tag::Farkas => false,
            Tag::Const => self.stays(n.a),
            Tag::App => {
                let (head, args) = self.terms.split_apps(t);
                args.iter().all(|&a| self.is_normal(a)) && self.is_normal(head) && self.is_stuck(self.terms.node(head), &args)
            }
            Tag::Match => {
                let scrutinee = self.terms.match_parts(n).scrutinee;
                self.is_neutral_head(scrutinee) && self.children_are_normal(n)
            }
            Tag::Op => {
                let args: Vec<Term> = (0..n.c as usize).map(|i| self.terms.term_at(n.a as usize + i)).collect();
                let literal = |t: &Term| matches!(self.terms.node(*t).tag, Tag::Int | Tag::BigInt | Tag::Str);
                let computes = args.iter().all(literal) || n.b == op::STR_EQ && self.terms.same(args[0], args[1]);
                !computes && self.children_are_normal(n)
            }
            _ => self.children_are_normal(n),
        }
    }

    fn children_are_normal(&mut self, n: Node) -> bool {
        let mut parts = vec![];
        self.terms.for_children(n, |t, _| parts.push(t));
        parts.into_iter().all(|t| self.is_normal(t))
    }

    /// Whether the constant alone is not replaced by its definition.
    fn stays(&self, name: Name) -> bool {
        self.env.def(name).is_none_or(|d| !d.transparent || d.ground_only && d.arity > 0)
    }

    /// Whether `t`, which is in normal form, is no constructor with its fields and no function.
    fn is_neutral_head(&self, t: Term) -> bool {
        !matches!(self.terms.head(t).tag, Tag::Ctor | Tag::Lam)
    }

    /// Whether `head`, which is in normal form, does nothing with these arguments.
    fn is_stuck(&self, head: Node, args: &[Term]) -> bool {
        let waits = |at: u32| args.get(at as usize).is_none_or(|&a| self.is_neutral_head(a));
        match head.tag {
            Tag::Var | Tag::Ind | Tag::Ctor | Tag::Match | Tag::Op => true,
            Tag::Const => match self.env.def(head.a).filter(|d| d.transparent) {
                None => true,
                // It is computed when all of them are data.
                Some(d) => {
                    let variable = |t: &Term| matches!(self.terms.head(*t).tag, Tag::Var | Tag::Match | Tag::Op);
                    args.len() < d.arity as usize || args[..d.arity as usize].iter().any(variable)
                }
            },
            Tag::Fix => waits(head.a),
            Tag::Mutual => waits(self.terms.member(head, head.b).0),
            _ => false,
        }
    }
}
