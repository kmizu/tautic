//! Finds the expressions that only compute numbers and words. They allocate and move nothing, so that native code can
//! abandon them when a number does not fit into 64 bits.

use crate::code::*;
use crate::library::{Library, Special};
use std::rc::Rc;
use tautic_extracted::{Node, Seq, TextOp, Ty};
use tautic_kernel::term::{Fast, Name};

/// An answer for each piece of code: 0 if it is not known yet, 1 for no and 2 for yes.
type Known = Vec<u8>;

pub struct Pure<'a> {
    lib: Rc<Library<'a>>,
    p: &'a Program,
    numbers: Known,
    words: Known,
    computing: Known,
    without_effects: Fast<Name, bool>,
}

macro_rules! remember {
    ($self:ident . $table:ident, $c:ident, $compute:expr) => {{
        let known = $self.$table[$c.0 as usize];
        if known != 0 {
            return known == 2;
        }
        let r = $compute;
        $self.$table[$c.0 as usize] = 1 + r as u8;
        r
    }};
}

impl<'a> Pure<'a> {
    pub fn new(lib: Rc<Library<'a>>) -> Pure<'a> {
        let p = lib.p;
        let empty = || vec![0; p.len()];
        Pure { lib, p, numbers: empty(), words: empty(), computing: empty(), without_effects: Fast::default() }
    }

    fn all(&mut self, args: Seq<Arg>, test: fn(&mut Self, Id) -> bool) -> bool {
        self.p.args.get(args).iter().all(|a| test(self, a.code))
    }
    fn each(&mut self, cases: Seq<Case>, test: fn(&mut Self, Id) -> bool) -> bool {
        self.p.cases.get(cases).iter().all(|b| test(self, b.body))
    }

    /// A `BigInt` that can be computed as a plain number.
    pub fn number(&mut self, c: Id) -> bool {
        remember!(self.numbers, c, match self.p.get(c) {
            Code::Literal(_) => self.lib.small_literal(c).is_some(),
            Code::Use(v, _) => self.lib.ty(v) == Ty::INT,
            Code::Int(op, args) => !op.returns_bool() && self.all(args, Self::number),
            Code::Text(TextOp::Len | TextOp::IndexOf, args) => self.all(args, Self::borrowed),
            Code::Let { var, value, alias, body } => self.binding(var, value, alias) && self.number(body),
            Code::Match { ind, value, cases } => self.matched(ind, value, cases) && self.each(cases, Self::number),
            Code::Call(name, args) => self.lib.def(name).result == Ty::INT && self.call(name, args),
            _ => false,
        })
    }

    /// A value that is always a word, such as a `Bool`.
    pub fn word(&mut self, c: Id) -> bool {
        remember!(self.words, c, match self.p.get(c) {
            Code::Use(v, _) => self.lib.is_word(self.lib.ty(v)),
            Code::Construct { args, .. } => args.is_empty(),
            Code::Int(op, args) => op.returns_bool() && self.all(args, Self::number),
            Code::Text(TextOp::Eq | TextOp::Contains | TextOp::StartsWith | TextOp::IsInt, args) => self.all(args, Self::borrowed),
            Code::Let { var, value, alias, body } => self.binding(var, value, alias) && self.word(body),
            Code::Match { ind, value, cases } => self.matched(ind, value, cases) && self.each(cases, Self::word),
            Code::Call(name, args) => self.lib.is_word(self.lib.def(name).result) && self.call(name, args),
            _ => false,
        })
    }

    /// A value that exists already and is only read.
    fn borrowed(&mut self, c: Id) -> bool {
        match self.p.get(c) {
            Code::Literal(e) => matches!(self.lib.m.get(e), Node::Text(_)),
            // Plain numbers are not.
            Code::Use(v, How::Borrow | How::Copy) => {
                let ty = self.lib.ty(v);
                ty != Ty::INT && !self.lib.is_named_float(ty)
            }
            Code::Match { ind, value, cases } => match self.p.cases.get(cases) {
                [b] if matches!(self.p.get(b.body), Code::Use(..)) => self.matched(ind, value, cases) && self.borrowed(b.body),
                _ => false,
            },
            _ => false,
        }
    }
    fn binding(&mut self, v: Var, value: Id, alias: bool) -> bool {
        let ty = self.lib.ty(v);
        if ty == Ty::INT {
            self.number(value)
        } else if self.lib.is_word(ty) {
            self.word(value)
        } else {
            alias && self.borrowed(value)
        }
    }

    fn matched(&mut self, ind: Name, s: Id, cases: Seq<Case>) -> bool {
        if Some(ind) == self.lib.rc {
            return false;
        }
        let p = self.p;
        let lib = self.lib.clone();
        let simple = |v: Var| lib.ty(v) == Ty::INT || lib.is_word(lib.ty(v));
        let mut fields = p.cases.get(cases).iter().flat_map(|b| p.fields.get(b.fields)).flatten();
        match p.get(s) {
            Code::Call(name, args) if lib.about(name).lookup => fields.all(|v| simple(*v)) && self.arguments(name, args),
            _ => (self.word(s) || self.borrowed(s)) && fields.all(|v| simple(*v) || !p.var(*v).detached),
        }
    }

    fn arguments(&mut self, name: Name, args: Seq<Arg>) -> bool {
        let d = self.lib.def(name);
        args.len() == d.params.len()
            && self.p.args.get(args).iter().all(|a| {
                let ty = self.lib.ty(d.params[a.index as usize].0);
                if ty == Ty::INT {
                    self.number(a.code)
                } else if self.lib.is_word(ty) {
                    self.word(a.code)
                } else {
                    !a.flag && self.borrowed(a.code)
                }
            })
    }
    fn call(&mut self, name: Name, args: Seq<Arg>) -> bool {
        let about = self.lib.about(name);
        let free = if about.version.is_some() { about.special == Some(Special::Size) } else { self.free(name) };
        free && self.arguments(name, args)
    }

    /// Whether a definition does nothing but compute its result. It is not recursive, because a long computation should
    /// not be repeated.
    fn free(&mut self, name: Name) -> bool {
        if let Some(known) = self.without_effects.get(&name) {
            return *known;
        }
        self.without_effects.insert(name, false);
        let d = self.lib.def(name);
        let lib = self.lib.clone();
        let simple = d.params.iter().all(|(v, own)| lib.ty(*v) == Ty::INT || lib.is_word(lib.ty(*v)) || !own);
        let r = simple && if d.result == Ty::INT { self.number(d.body) } else { lib.is_word(d.result) && self.word(d.body) };
        self.without_effects.insert(name, r);
        r
    }

    /// Whether a definition without effects is short enough to be copied to every call.
    pub fn small(&self, name: Name) -> bool {
        /// What is left of `limit` after counting the nodes of `c`.
        fn size(p: &Program, c: Id, limit: i32) -> i32 {
            if limit <= 0 {
                return 0;
            }
            let mut left = limit - 1;
            p.each(c, |a| left = size(p, a, left));
            left
        }
        size(self.p, self.lib.def(name).body, 40) > 0
    }

    /// Whether `c` contains an operation that is faster on plain numbers.
    pub fn computes(&mut self, c: Id) -> bool {
        remember!(self.computing, c, match self.p.get(c) {
            Code::Int(..) => true,
            Code::Call(name, _) if self.lib.about(name).lookup || self.lib.def(name).params.iter().any(|v| self.lib.ty(v.0) == Ty::INT) => true,
            _ => {
                let (p, mut any) = (self.p, false);
                p.each(c, |a| any = any || self.computes(a));
                any
            }
        })
    }
}
