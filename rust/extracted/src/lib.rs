//! A program without proofs and types, as erasure leaves it: `ExtractedModule` of the Scala compiler.
//!
//! Nodes are small records in arrays and refer to each other by 32-bit numbers. A pass adds nodes to the same module
//! and never changes one, except that it can give it a place, so that a number means the same node in every pass. A node may have more than one parent.

pub mod facts;
mod seq;

use num_bigint::BigInt;
pub use facts::{Facts, Param, Passing};
pub use seq::{Pool, Seq};
use tautic_kernel::term::{Fast, Name};
use tautic_syntax::{FileId, Session, Span};

/// A type. Equal types have the same number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Ty(pub u32);

impl Ty {
    pub const UNIT: Ty = Ty(0);
    pub const INT: Ty = Ty(1);
    pub const STRING: Ty = Ty(2);
    /// A type that erasure does not know.
    pub const ANY: Ty = Ty(3);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Type {
    Unit,
    /// `BigInt`.
    Int,
    String,
    Any,
    Var(Name),
    Data(Name, Seq<Ty>),
    Fun(Ty, Ty),
}

#[derive(Clone)]
pub struct Types {
    all: Vec<Type>,
    args: Pool<Ty>,
    ids: Fast<Box<[u32]>, Ty>,
}

impl Default for Types {
    fn default() -> Types {
        let all = vec![Type::Unit, Type::Int, Type::String, Type::Any];
        Types { all, args: Pool::default(), ids: Fast::default() }
    }
}

impl Types {
    pub fn get(&self, t: Ty) -> Type {
        self.all[t.0 as usize]
    }
    pub fn args(&self, args: Seq<Ty>) -> &[Ty] {
        self.args.get(args)
    }
    pub fn len(&self) -> usize {
        self.all.len()
    }
    pub fn is_empty(&self) -> bool {
        false
    }
    fn add(&mut self, key: &[u32], make: impl FnOnce(&mut Pool<Ty>) -> Type) -> Ty {
        if let Some(&t) = self.ids.get(key) {
            return t;
        }
        let t = Ty(self.all.len() as u32);
        self.all.push(make(&mut self.args));
        self.ids.insert(key.into(), t);
        t
    }
    pub fn var(&mut self, name: Name) -> Ty {
        self.add(&[0, name], |_| Type::Var(name))
    }
    pub fn fun(&mut self, from: Ty, to: Ty) -> Ty {
        self.add(&[1, from.0, to.0], |_| Type::Fun(from, to))
    }
    pub fn data(&mut self, name: Name, args: &[Ty]) -> Ty {
        let key: Vec<u32> = [2, name].into_iter().chain(args.iter().map(|t| t.0)).collect();
        self.add(&key, |pool| Type::Data(name, pool.add(args.iter().copied())))
    }
    /// The type with `leaf` applied to its variables and `name` to the names of data types.
    pub fn map(&mut self, t: Ty, leaf: &mut impl FnMut(&mut Types, Ty) -> Option<Ty>) -> Ty {
        if let Some(new) = leaf(self, t) {
            return new;
        }
        match self.get(t) {
            Type::Fun(a, b) => {
                let (a, b) = (self.map(a, leaf), self.map(b, leaf));
                self.fun(a, b)
            }
            Type::Data(name, args) if !args.is_empty() => {
                let new: Vec<Ty> = args.iter().map(|i| self.map(self.args.at(i), leaf)).collect();
                self.data(name, &new)
            }
            _ => t,
        }
    }
    /// Replaces type variables.
    pub fn substitute(&mut self, t: Ty, by: &[(Name, Ty)]) -> Ty {
        if by.is_empty() {
            return t;
        }
        // The last one counts if two variables have the same name.
        self.map(t, &mut |types, t| match types.get(t) {
            Type::Var(n) => by.iter().rev().find(|(m, _)| *m == n).map(|(_, new)| *new),
            _ => None,
        })
    }
}

/// An operation on integers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum IntOp {
    Neg,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Mod,
    Eq,
    Le,
    Lt,
}

impl IntOp {
    pub const ALL: [IntOp; 10] = {
        use IntOp::*;
        [Neg, Add, Sub, Mul, Div, Rem, Mod, Eq, Le, Lt]
    };
    pub fn returns_bool(self) -> bool {
        matches!(self, IntOp::Eq | IntOp::Le | IntOp::Lt)
    }
}

/// An operation on strings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum TextOp {
    Concat,
    Len,
    Eq,
    Contains,
    Slice,
    FromInt,
    IsInt,
    ToInt,
    IndexOf,
    Replace,
    Trim,
    StartsWith,
    CodeAt,
    FromCode,
}

impl TextOp {
    pub const ALL: [TextOp; 14] = {
        use TextOp::*;
        [Concat, Len, Eq, Contains, Slice, FromInt, IsInt, ToInt, IndexOf, Replace, Trim, StartsWith, CodeAt, FromCode]
    };
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Expr(pub u32);

/// The contents of strings and messages are names, too.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Node {
    Unit,
    Int(i64),
    /// The position among the numbers that need more than 64 bits. See [`Module::number`].
    BigInt(u32),
    IntOp(IntOp, Seq<Expr>),
    Text(Name),
    TextOp(TextOp, Seq<Expr>),
    /// The reason why nothing gets here.
    Unreachable(Name),
    Var(Name),
    /// A definition with its type arguments.
    Const(Name, Seq<Ty>),
    Ctor { ind: Name, ctor: Name, types: Seq<Ty>, args: Seq<Expr> },
    Lam(Name, Ty, Expr),
    App(Expr, Expr),
    Let(Name, Expr, Expr),
    Match(Name, Expr, Seq<Branch>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Branch {
    pub ctor: Name,
    /// The names of the fields. `_` is not used.
    pub fields: Seq<Name>,
    pub body: Expr,
}

/// A place in a source. The default stands for no place.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct At {
    pub file: FileId,
    pub span: Span,
}

impl At {
    pub fn is_some(self) -> bool {
        self.file != tautic_syntax::source::NO_FILE
    }
    pub fn or(self, other: At) -> At {
        if self.is_some() { self } else { other }
    }
    /// Line and column, both from 1.
    pub fn start(self, session: &Session) -> (u32, u32) {
        if self.is_some() { session.sources[self.file as usize].place(self.span.start) } else { (0, 0) }
    }
}

#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: Name,
    pub fields: Vec<(Name, Ty)>,
}

#[derive(Clone, Debug)]
pub struct Data {
    pub name: Name,
    pub params: Vec<Name>,
    pub is_record: bool,
    pub constructors: Vec<Constructor>,
}

#[derive(Clone, Debug)]
pub struct Def {
    pub name: Name,
    pub type_params: Vec<Name>,
    pub params: Vec<(Name, Ty)>,
    pub result: Ty,
    pub body: Expr,
}

#[derive(Clone, Default)]
pub struct Module {
    pub name: String,
    pub types: Types,
    pub data: Vec<Data>,
    pub defs: Vec<Def>,
    nodes: Vec<Node>,
    places: Vec<At>,
    pub exprs: Pool<Expr>,
    pub type_args: Pool<Ty>,
    pub names: Pool<Name>,
    pub branches: Pool<Branch>,
    numbers: Vec<BigInt>,
}

impl Module {
    pub fn get(&self, e: Expr) -> Node {
        self.nodes[e.0 as usize]
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
    /// The place of a node. A node without one belongs to the closest node around it that has one.
    pub fn at(&self, e: Expr) -> At {
        self.places[e.0 as usize]
    }
    pub fn add(&mut self, node: Node, at: At) -> Expr {
        self.nodes.push(node);
        self.places.push(at);
        Expr(self.nodes.len() as u32 - 1)
    }
    /// Gives a place to a node that has none.
    pub fn locate(&mut self, e: Expr, at: At) {
        let old = &mut self.places[e.0 as usize];
        *old = old.or(at);
    }
    /// The node for a number.
    pub fn int(&mut self, n: BigInt) -> Node {
        match i64::try_from(&n) {
            Ok(n) => Node::Int(n),
            Err(_) => {
                self.numbers.push(n);
                Node::BigInt(self.numbers.len() as u32 - 1)
            }
        }
    }
    /// The number of a node made by [`Module::int`].
    pub fn number(&self, node: Node) -> Option<BigInt> {
        match node {
            Node::Int(n) => Some(n.into()),
            Node::BigInt(i) => Some(self.numbers[i as usize].clone()),
            _ => None,
        }
    }
    /// The children of a node, in the order of the source.
    pub fn each(&self, e: Expr, mut visit: impl FnMut(Expr)) {
        match self.get(e) {
            Node::IntOp(_, args) | Node::TextOp(_, args) | Node::Ctor { args, .. } => self.exprs.get(args).iter().copied().for_each(visit),
            Node::Lam(_, _, body) => visit(body),
            Node::App(a, b) | Node::Let(_, a, b) => {
                visit(a);
                visit(b);
            }
            Node::Match(_, value, branches) => {
                visit(value);
                self.branches.get(branches).iter().for_each(|b| visit(b.body));
            }
            Node::Unit | Node::Int(_) | Node::BigInt(_) | Node::Text(_) | Node::Unreachable(_) | Node::Var(_) | Node::Const(..) => (),
        }
    }
    /// Whether `e` uses the variable `name` from outside of it.
    pub fn mentions(&self, e: Expr, name: Name) -> bool {
        let mut e = e;
        loop {
            e = match self.get(e) {
                Node::Var(n) => return n == name,
                Node::Lam(n, _, _) if n == name => return false,
                Node::Lam(_, _, body) => body,
                Node::Let(n, value, body) => {
                    if self.mentions(value, name) {
                        return true;
                    }
                    if n == name {
                        return false;
                    }
                    body
                }
                Node::Match(_, value, branches) => {
                    let inside = |b: &Branch| !self.names.get(b.fields).contains(&name) && self.mentions(b.body, name);
                    return self.mentions(value, name) || self.branches.get(branches).iter().any(inside);
                }
                Node::App(f, a) => {
                    if self.mentions(a, name) {
                        return true;
                    }
                    f
                }
                Node::IntOp(_, args) | Node::TextOp(_, args) | Node::Ctor { args, .. } => {
                    // The loop follows the last argument, because a number is a long chain of `Succ`.
                    let Some((last, rest)) = self.exprs.get(args).split_last() else { return false };
                    if rest.iter().any(|a| self.mentions(*a, name)) {
                        return true;
                    }
                    *last
                }
                _ => return false,
            }
        }
    }
}
