//! Code with explicit moves and borrows, which [`crate::own`] makes in the same pass that accepts the program.
//! The output decides nothing about ownership on its own.

use tautic_extracted::{At, Expr, IntOp, Module, Pool, Seq, TextOp, Ty};
use tautic_kernel::term::{Fast, Name};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Var(pub u32);

pub struct Variable {
    pub name: Name,
    pub ty: Ty,
    /// A copyable field that is used after the value around it was moved, so that it has to be copied when it is bound.
    pub detached: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    Move,
    Borrow,
    /// A copyable value. Whoever needs to own it takes a copy.
    Copy,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Id(pub u32);

/// An argument. A list of them is in the order of evaluation, and `index` is the position of each.
#[derive(Clone, Copy, Debug)]
pub struct Arg {
    pub code: Id,
    pub index: u32,
    /// In a call of a definition, whether it owns the argument. In a call of a value, whether the argument is lent.
    pub flag: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Case {
    pub ctor: Name,
    pub fields: Seq<Option<Var>>,
    pub body: Id,
}

#[derive(Clone, Copy, Debug)]
pub struct Closure {
    /// The flags say whether the argument is lent.
    pub params: Seq<(Var, bool)>,
    pub captures: Seq<(Var, How)>,
    pub body: Id,
    /// A closure that does not can live on the stack.
    pub escapes: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Code {
    Literal(Expr),
    /// The reason, as a name.
    Fail(Name),
    Use(Var, How),
    Construct { ind: Name, ctor: Name, args: Seq<Arg> },
    Int(IntOp, Seq<Arg>),
    Text(TextOp, Seq<Arg>),
    /// An `alias` names a borrowed value. Otherwise the variable owns the value.
    Let { var: Var, value: Id, alias: bool, body: Id },
    Match { ind: Name, value: Id, cases: Seq<Case> },
    Closure(Closure),
    Call(Name, Seq<Arg>),
    /// A definition with missing arguments. The function owns the arguments given.
    Partial(Name, Seq<Arg>),
    Apply(Id, Seq<Arg>),
    Clone(Id),
}

pub struct OwnedDef {
    pub name: Name,
    /// The flags say whether the definition owns the argument.
    pub params: Vec<(Var, bool)>,
    pub result: Ty,
    pub body: Id,
}

/// Marks the place of code that belongs to unrelated places.
const NOWHERE: u32 = u32::MAX;

#[derive(Default)]
pub struct Program {
    pub module: Module,
    pub defs: Vec<OwnedDef>,
    pub vars: Vec<Variable>,
    codes: Vec<Code>,
    places: Vec<At>,
    pub args: Pool<Arg>,
    pub cases: Pool<Case>,
    pub fields: Pool<Option<Var>>,
    pub params: Pool<(Var, bool)>,
    pub captures: Pool<(Var, How)>,
    /// The functions whose one call is where they are used. The check outside this compiler needs them.
    pub spends: Fast<Id, ()>,
}

impl Program {
    pub fn clear(&mut self) {
        self.defs.clear();
        self.vars.clear();
        self.codes.clear();
        self.places.clear();
        self.args.clear();
        self.cases.clear();
        self.fields.clear();
        self.params.clear();
        self.captures.clear();
        self.spends.clear();
    }
    pub fn get(&self, c: Id) -> Code {
        self.codes[c.0 as usize]
    }
    pub fn len(&self) -> usize {
        self.codes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.codes.is_empty()
    }
    pub fn add(&mut self, code: Code) -> Id {
        self.codes.push(code);
        self.places.push(At::default());
        Id(self.codes.len() as u32 - 1)
    }
    pub fn var(&self, v: Var) -> &Variable {
        &self.vars[v.0 as usize]
    }
    pub fn at(&self, c: Id) -> At {
        let at = self.places[c.0 as usize];
        if at.file == NOWHERE { At::default() } else { at }
    }
    /// The first, innermost place wins.
    pub fn locate(&mut self, c: Id, at: At) {
        if !at.is_some() {
            return;
        }
        let old = &mut self.places[c.0 as usize];
        if !old.is_some() {
            *old = at;
        } else if !(old.file == at.file && at.span.start <= old.span.start && old.span.end <= at.span.end) {
            *old = At { file: NOWHERE, ..At::default() };
        }
    }
    /// The parts of `c`, except for the body of a closure.
    pub fn each(&self, c: Id, mut visit: impl FnMut(Id)) {
        match self.get(c) {
            Code::Literal(_) | Code::Fail(_) | Code::Use(..) | Code::Closure(_) => (),
            Code::Construct { args, .. } | Code::Int(_, args) | Code::Text(_, args) | Code::Partial(_, args) | Code::Call(_, args) => {
                self.args.get(args).iter().for_each(|a| visit(a.code))
            }
            Code::Apply(f, args) => {
                visit(f);
                self.args.get(args).iter().for_each(|a| visit(a.code));
            }
            Code::Let { value, body, .. } => {
                visit(value);
                visit(body);
            }
            Code::Match { value, cases, .. } => {
                visit(value);
                self.cases.get(cases).iter().for_each(|b| visit(b.body));
            }
            Code::Clone(value) => visit(value),
        }
    }
}
