//! Taking terms apart and putting them together, with the names of their variables.

use crate::{Elab, Name, Tag, Term, sym};
use num_bigint::BigInt;
use tautic_kernel::env::{Decl, Def, Inductive};
use tautic_kernel::term::{Level, MatchParts, META, Node, OPEN};

/// The outermost part of a term.
#[derive(Clone, Copy)]
pub enum View {
    Sort(Level),
    Var(u32),
    Const(Name),
    Ind(Name),
    Ctor(Name, Name),
    Pi(Term, Term),
    Lam(Term, Term),
    App(Term, Term),
    Let(Term, Term, Term),
    Match(MatchParts),
    /// Decreasing argument, type and body.
    Fix(u32, Term, Term),
    /// The group and the selected function.
    Mutual(Node, u32),
    IntType,
    Int,
    StrType,
    Str(Name),
    /// Operation and its arguments, for [`Elab::parts`].
    Op(u32),
    Farkas(Node),
}

/// The names of the parameters and fields of a type, which the kernel does not need.
#[derive(Clone, Debug, Default)]
pub struct TypeNames {
    pub params: Vec<Name>,
    pub indices: Vec<Name>,
    /// For each constructor the names of its fields.
    pub fields: Vec<Vec<Name>>,
}

/// A variable of a telescope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Binder {
    pub name: Name,
    pub ty: Term,
}

/// What a term says apart from its parts.
#[derive(Clone, PartialEq, Eq)]
pub enum Shape {
    Of(Tag, u32, u32),
    Match(Name, usize, Vec<(Name, u32)>),
    Mutual(u32, Vec<u32>),
}

impl Elab {
    /// Two terms with equal shapes and equal parts are the same.
    pub(crate) fn shape(&self, t: Term) -> Shape {
        let n = self.k.terms.node(t);
        match n.tag {
            Tag::Pi | Tag::Lam | Tag::App | Tag::Let => Shape::Of(n.tag, 0, 0),
            Tag::Fix => Shape::Of(n.tag, n.a, 0),
            Tag::Op => Shape::Of(n.tag, n.b, 0),
            Tag::Match => {
                let m = self.k.terms.match_parts(n);
                let branches = (0..m.num_branches).map(|i| self.k.terms.branch(m, i)).map(|b| (b.ctor, b.arity)).collect();
                Shape::Match(m.ind, m.num_params, branches)
            }
            Tag::Mutual => {
                let count = self.parts(t).len() as u32 / 2;
                Shape::Mutual(n.b, (0..count).map(|i| self.k.terms.member(n, i).0).collect())
            }
            // The numbers of both lists of a certificate matter, and no pattern has one.
            Tag::Farkas => Shape::Of(n.tag, t.0, 0),
            _ => Shape::Of(n.tag, n.a, n.b),
        }
    }

    #[inline]
    pub fn view(&self, t: Term) -> View {
        let n = self.k.terms.node(t);
        match n.tag {
            Tag::Sort => View::Sort(n.a),
            Tag::Var => View::Var(n.a),
            Tag::Const => View::Const(n.a),
            Tag::Ind => View::Ind(n.a),
            Tag::Ctor => View::Ctor(n.a, n.b),
            Tag::Pi => View::Pi(Term(n.a), Term(n.b)),
            Tag::Lam => View::Lam(Term(n.a), Term(n.b)),
            Tag::App => View::App(Term(n.a), Term(n.b)),
            Tag::Let => View::Let(Term(n.a), Term(n.b), Term(n.c)),
            Tag::Match => View::Match(self.k.terms.match_parts(n)),
            Tag::Fix => View::Fix(n.a, Term(n.b), Term(n.c)),
            Tag::Mutual => View::Mutual(n, n.b),
            Tag::IntType => View::IntType,
            Tag::Int | Tag::BigInt => View::Int,
            Tag::StrType => View::StrType,
            Tag::Str => View::Str(n.a),
            Tag::Op => View::Op(n.b),
            Tag::Farkas => View::Farkas(n),
        }
    }

    /// The direct parts of `t`, each with the number of variables that `t` binds in it.
    pub fn parts(&self, t: Term) -> Vec<(Term, u32)> {
        let mut parts = vec![];
        self.k.terms.for_children(self.k.terms.node(t), |t, binders| parts.push((t, binders)));
        parts
    }

    /// The name that `t` gives to its variable, or `_`.
    pub fn binder(&self, t: Term) -> Name {
        self.k.terms.name(t).unwrap_or(sym::WILD)
    }

    pub fn var(&mut self, index: u32) -> Term {
        self.k.terms.var(index)
    }
    pub fn constant(&mut self, name: Name) -> Term {
        self.k.terms.constant(name)
    }
    pub fn ind(&mut self, name: Name) -> Term {
        self.k.terms.ind(name)
    }
    pub fn ctor(&mut self, ind: Name, ctor: Name) -> Term {
        self.k.terms.ctor(ind, ctor)
    }
    pub fn sort(&mut self, level: Level) -> Term {
        self.k.terms.sort(level)
    }
    pub fn app(&mut self, f: Term, arg: Term) -> Term {
        self.k.terms.app(f, arg)
    }
    pub fn apps(&mut self, f: Term, args: &[Term]) -> Term {
        self.k.terms.apps(f, args.iter().copied())
    }
    pub fn pi(&mut self, name: Name, domain: Term, result: Term) -> Term {
        let t = self.k.terms.pi(domain, result);
        self.k.terms.named(t, name)
    }
    pub fn lam(&mut self, name: Name, domain: Term, body: Term) -> Term {
        let t = self.k.terms.lam(domain, body);
        self.k.terms.named(t, name)
    }
    pub fn let_(&mut self, name: Name, ty: Term, value: Term, body: Term) -> Term {
        let t = self.k.terms.let_(ty, value, body);
        self.k.terms.named(t, name)
    }
    pub fn fix(&mut self, name: Name, decreasing: u32, ty: Term, body: Term) -> Term {
        let t = self.k.terms.fix(decreasing, ty, body);
        self.k.terms.named(t, name)
    }
    pub fn pis(&mut self, binders: &[Binder], result: Term) -> Term {
        binders.iter().rev().fold(result, |t, b| self.pi(b.name, b.ty, t))
    }
    pub fn lams(&mut self, binders: &[Binder], body: Term) -> Term {
        binders.iter().rev().fold(body, |t, b| self.lam(b.name, b.ty, t))
    }
    pub fn int(&mut self, n: &BigInt) -> Term {
        self.k.terms.int(n)
    }

    /// `t` for use under `by` more variables, or under fewer if `by` is negative.
    pub fn shift(&mut self, t: Term, by: i32) -> Term {
        self.k.terms.shift(t, by)
    }

    /// Like `shift`, but the `from` innermost variables stay.
    pub fn shift_from(&mut self, t: Term, by: i32, from: u32) -> Term {
        if by == 0 {
            return t;
        }
        self.k.terms.map_vars(t, from, &mut |terms, i, under| terms.var((i + under).wrapping_add_signed(by)))
    }

    /// Put `args` for the `args.len()` innermost variables of `t`. The last one is for variable 0.
    pub fn instantiate(&mut self, t: Term, args: &[Term]) -> Term {
        self.k.terms.instantiate(t, args, 0)
    }

    pub fn mentions_var(&self, t: Term, index: u32) -> bool {
        self.k.terms.has_var(t, index)
    }

    pub fn split(&self, t: Term) -> (Term, Vec<Term>) {
        self.k.terms.split_apps(t)
    }

    /// The head of an application if it is a constant.
    pub fn head_const(&self, t: Term) -> Option<Name> {
        let n = self.k.terms.head(t);
        (n.tag == Tag::Const).then_some(n.a)
    }

    /// The head of an application if it is a type.
    pub fn head_ind(&self, t: Term) -> Option<Name> {
        let n = self.k.terms.head(t);
        (n.tag == Tag::Ind).then_some(n.a)
    }

    /// The declared type of a constant, type or constructor.
    pub fn type_of_head(&self, t: Term) -> Option<Term> {
        let decl = |n| self.k.env.get(n).map(|d| &**d);
        Some(match self.view(t) {
            View::Const(n) => match decl(n)? {
                Decl::Def(d) => d.ty,
                Decl::Axiom(ty) => *ty,
                _ => return None,
            },
            View::Ind(n) => match decl(n)? {
                Decl::Inductive(_, ty, _) | Decl::Family(ty) => *ty,
                _ => return None,
            },
            View::Ctor(n, c) => match decl(n)? {
                Decl::Inductive(d, _, types) => types[d.ctor(c)?],
                _ => return None,
            },
            _ => return None,
        })
    }

    pub fn def(&self, name: Name) -> Option<&Def> {
        self.k.env.def(name)
    }

    pub fn inductive(&self, name: Name) -> Option<&Inductive> {
        match &**self.k.env.get(name)? {
            Decl::Inductive(d, ..) => Some(d),
            _ => None,
        }
    }

    pub fn is_axiom(&self, name: Name) -> bool {
        matches!(self.k.env.get(name).map(|d| &**d), Some(Decl::Axiom(_)))
    }

    pub fn declared(&self, name: Name) -> bool {
        self.k.env.get(name).is_some()
    }

    /// Replace the outermost parts of `t` that `f` answers. It gets the number of variables bound around the part.
    /// `skip` tells for which parts there is nothing to do.
    pub fn rewrite(
        &mut self,
        t: Term,
        under: u32,
        skip: &impl Fn(&Elab, Term, u32) -> bool,
        f: &mut impl FnMut(&mut Elab, Term, u32) -> Option<Term>,
    ) -> Term {
        if skip(self, t, under) {
            return t;
        }
        if let Some(new) = f(self, t, under) {
            return new;
        }
        let parts = self.parts(t);
        if parts.is_empty() {
            return t;
        }
        let mut same = true;
        let new: Vec<Term> = parts
            .iter()
            .map(|&(p, binders)| {
                let q = self.rewrite(p, under + binders, skip, f);
                same &= p == q;
                q
            })
            .collect();
        if same { t } else { self.k.terms.rebuild(self.k.terms.node(t), &new) }
    }

    /// Call `f` once with each different constant in `t`.
    pub fn constants(&self, t: Term, mut f: impl FnMut(Name)) {
        self.k.terms.visit(t, &mut Default::default(), &mut |n| {
            if n.tag == Tag::Const {
                f(n.a);
            }
        });
    }

    pub fn is_unknown(name: Name) -> bool {
        name >= OPEN
    }

    pub fn is_meta(name: Name) -> bool {
        name >= META
    }

    pub fn name(&mut self, text: &str) -> Name {
        self.k.names.id(text)
    }

    pub fn text(&self, name: Name) -> &str {
        self.k.names.get(name)
    }
}
