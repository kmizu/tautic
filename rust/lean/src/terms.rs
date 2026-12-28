//! Terms for the comparisons, written as values. The kernel gets them with [`T::build`].

use num_bigint::BigInt;
use tautic_kernel::Kernel;
use tautic_kernel::env::{Constructor, Inductive};
use tautic_kernel::term::{Level, Name, PROP, Term};

#[derive(Clone, Debug)]
pub enum T {
    Sort(Level),
    Var(u32),
    Const(String),
    Ind(String),
    Ctor(String, String),
    Pi(Box<T>, Box<T>),
    Lam(Box<T>, Box<T>),
    App(Box<T>, Box<T>),
    Let(Box<T>, Box<T>, Box<T>),
    /// The type, its parameters, the motive, the scrutinee and the branches.
    Match(String, Vec<T>, Box<T>, Box<T>, Vec<Case>),
    Fix(u32, Box<T>, Box<T>),
    Mutual(Vec<(u32, T, T)>, u32),
    IntType,
    Int(BigInt),
    StrType,
    Op(u32, Vec<T>),
    Farkas(Box<T>, Vec<(T, BigInt)>, Vec<(T, BigInt)>),
    /// With names for the variables that it binds.
    Named(Vec<&'static str>, Box<T>),
}

/// The constructor, the number of fields and the body of a branch.
pub type Case = (String, u32, T);

pub const fn level(n: u32) -> Level {
    PROP + 1 + n
}
pub fn prop() -> T {
    T::Sort(PROP)
}
/// `Type(n)`.
pub fn universe(n: u32) -> T {
    T::Sort(level(n))
}
pub fn var(i: u32) -> T {
    T::Var(i)
}
pub fn constant(n: &str) -> T {
    T::Const(n.into())
}
pub fn ind(n: &str) -> T {
    T::Ind(n.into())
}
pub fn ctor(ind: &str, n: &str) -> T {
    T::Ctor(ind.into(), n.into())
}
pub fn pi(a: T, b: T) -> T {
    T::Pi(a.into(), b.into())
}
pub fn lam(a: T, b: T) -> T {
    T::Lam(a.into(), b.into())
}
pub fn app<const N: usize>(f: T, args: [T; N]) -> T {
    args.into_iter().fold(f, |f, a| T::App(f.into(), a.into()))
}
pub fn let_(ty: T, value: T, body: T) -> T {
    T::Let(ty.into(), value.into(), body.into())
}
pub fn case(ctor: &str, arity: u32, body: T) -> Case {
    (ctor.into(), arity, body)
}
pub fn cases(
    ind: &str,
    params: &[T],
    motive: T,
    scrutinee: T,
    branches: impl IntoIterator<Item = Case>,
) -> T {
    T::Match(
        ind.into(),
        params.to_vec(),
        motive.into(),
        scrutinee.into(),
        branches.into_iter().collect(),
    )
}
pub fn fix(decreasing: u32, ty: T, body: T) -> T {
    T::Fix(decreasing, ty.into(), body.into())
}
pub fn int(n: impl Into<BigInt>) -> T {
    T::Int(n.into())
}
pub fn op<const N: usize>(op: u32, args: [T; N]) -> T {
    T::Op(op, args.into())
}
pub fn farkas(goal: T, first: Vec<(T, BigInt)>) -> T {
    T::Farkas(goal.into(), first, vec![])
}

impl T {
    pub fn named<const N: usize>(self, names: [&'static str; N]) -> T {
        T::Named(names.into(), self.into())
    }

    pub fn build(&self, k: &mut Kernel) -> Term {
        let all = |k: &mut Kernel, ts: &[T]| ts.iter().map(|t| t.build(k)).collect::<Vec<Term>>();
        let weighted = |k: &mut Kernel, ws: &[(T, BigInt)]| {
            ws.iter()
                .map(|(t, w)| (t.build(k), k.terms.int(w)))
                .collect::<Vec<(Term, Term)>>()
        };
        match self {
            T::Sort(l) => k.terms.sort(*l),
            T::Var(i) => k.terms.var(*i),
            T::Const(n) => {
                let n = k.names.id(n);
                k.terms.constant(n)
            }
            T::Ind(n) => {
                let n = k.names.id(n);
                k.terms.ind(n)
            }
            T::Ctor(i, n) => {
                let (i, n) = (k.names.id(i), k.names.id(n));
                k.terms.ctor(i, n)
            }
            T::Pi(a, b) => {
                let (a, b) = (a.build(k), b.build(k));
                k.terms.pi(a, b)
            }
            T::Lam(a, b) => {
                let (a, b) = (a.build(k), b.build(k));
                k.terms.lam(a, b)
            }
            T::App(f, a) => {
                let (f, a) = (f.build(k), a.build(k));
                k.terms.app(f, a)
            }
            T::Let(a, x, b) => {
                let (a, x, b) = (a.build(k), x.build(k), b.build(k));
                k.terms.let_(a, x, b)
            }
            T::Match(i, params, motive, scrutinee, branches) => {
                let (i, params) = (k.names.id(i), all(k, params));
                let (motive, scrutinee) = (motive.build(k), scrutinee.build(k));
                let mut built: Vec<(Name, u32, Term)> = vec![];
                for (c, arity, body) in branches {
                    built.push((k.names.id(c), *arity, body.build(k)));
                }
                k.terms.match_(i, &params, motive, scrutinee, &built)
            }
            T::Fix(at, ty, body) => {
                let (ty, body) = (ty.build(k), body.build(k));
                k.terms.fix(*at, ty, body)
            }
            T::Mutual(functions, selected) => {
                let functions: Vec<_> = functions
                    .iter()
                    .map(|(at, ty, body)| (*at, ty.build(k), body.build(k)))
                    .collect();
                k.terms.mutual(&functions, *selected)
            }
            T::IntType => k.terms.int_type(),
            T::Int(n) => k.terms.int(n),
            T::StrType => k.terms.str_type(),
            T::Op(op, args) => {
                let args = all(k, args);
                k.terms.op(*op, &args)
            }
            T::Farkas(goal, first, second) => {
                let (goal, first, second) =
                    (goal.build(k), weighted(k, first), weighted(k, second));
                k.terms.farkas(goal, &first, &second)
            }
            T::Named(names, t) => {
                let t = t.build(k);
                let names: Vec<Name> = names.iter().map(|n| k.names.id(n)).collect();
                match (&names[..], self.binds_one()) {
                    ([n], true) => k.terms.named(t, *n),
                    _ => k.terms.named_list(t, &names),
                }
            }
        }
    }

    fn binds_one(&self) -> bool {
        match self {
            T::Named(_, t) => t.binds_one(),
            t => matches!(t, T::Pi(..) | T::Lam(..) | T::Let(..) | T::Fix(..)),
        }
    }
}

/// An inductive type. Each constructor has its name, the types of its fields and the indices of its result.
#[derive(Clone, Default)]
pub struct Data {
    pub name: &'static str,
    pub params: Vec<T>,
    pub indices: Vec<T>,
    pub sort: Level,
    pub ctors: Vec<(String, Vec<T>, Vec<T>)>,
}

/// A constructor of a type without indices.
pub fn maker<const N: usize>(name: &str, fields: [T; N]) -> (String, Vec<T>, Vec<T>) {
    (name.into(), fields.into(), vec![])
}

impl Data {
    pub fn new<const N: usize>(
        name: &'static str,
        sort: Level,
        ctors: [(String, Vec<T>, Vec<T>); N],
    ) -> Data {
        Data {
            name,
            sort,
            ctors: ctors.into(),
            ..Data::default()
        }
    }
    pub fn params<const N: usize>(self, params: [T; N]) -> Data {
        Data {
            params: params.into(),
            ..self
        }
    }
    pub fn indices<const N: usize>(self, indices: [T; N]) -> Data {
        Data {
            indices: indices.into(),
            ..self
        }
    }
    pub fn build(&self, k: &mut Kernel) -> Inductive {
        let all = |k: &mut Kernel, ts: &[T]| ts.iter().map(|t| t.build(k)).collect::<Vec<Term>>();
        let mut ctors = vec![];
        for (name, fields, indices) in &self.ctors {
            ctors.push(Constructor {
                name: k.names.id(name),
                fields: all(k, fields),
                indices: all(k, indices),
                proofs: vec![],
            });
        }
        let (name, params, indices) = (
            k.names.id(self.name),
            all(k, &self.params),
            all(k, &self.indices),
        );
        Inductive {
            name,
            params,
            indices,
            sort: self.sort,
            ctors,
            ..Inductive::default()
        }
    }
    /// Adds the type to the kernel.
    pub fn declare(&self, k: &mut Kernel) -> Result<(), String> {
        let d = self.build(k);
        k.check_inductives(&[d])
            .map_err(|e| format!("{}: {} {}", self.name, e.code, e.message))
    }
}
