//! From the output of [`tautic_backend::own`] to the language of [`crate::recheck`].
//!
//! Function values become constructors that hold what the function keeps, and a call of an unknown function goes to a
//! definition with one branch for each function in the program:
//!
//!   - A function that can run many times is lent to its call, and its code reads what the function keeps.
//!   - A function that moves what it keeps runs once. The call owns it, as the last call in `Program::spends`. The model
//!     frees the rest of the function in the call, where LLVM output leaves that to the caller.
//!
//! If the call lends a function that runs once, the branch is `Lost`, and [`crate::recheck::Flow`] shows that it does not
//! happen.
//!
//! A constructor cannot hold a borrowed value. So a function that does is no value here: whoever would get the function
//! gets what it keeps instead, in a copy of the definition that calls the code of the function directly.

use crate::recheck::{Arg, Checked, Exp, Program, own};
use std::collections::HashMap;
use std::rc::Rc;
use tautic_backend::code::{self, Case, Closure, Code, How, Id, Var, Variable};
use tautic_backend::own;
use tautic_extracted::{Node, Passing, TextOp, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};

/// Reference counts have no counterpart, nor do some uses of functions that hold borrowed values.
struct Outside;
type Res = Result<Exp, Outside>;

/// The operations on strings are functions that only read. One follows the definitions for each number of arguments.
const READERS: usize = 5;

/// A function that holds borrowed values: its code, and what it keeps, which can be another such function.
#[derive(Clone)]
struct Known {
    code: Id,
    kept: Vec<Kept>,
    /// The code of values that are computed only to be kept.
    made: Vec<(Var, Id)>,
}

#[derive(Clone)]
enum Kept {
    /// Whether the last call of the function may move the value.
    Value(Var, bool),
    Function(Known),
}

impl Known {
    /// The variables with the values that it keeps.
    fn values(&self) -> Vec<(Var, bool)> {
        let of = |k: &Kept| match k {
            Kept::Value(v, moves) => vec![(*v, *moves)],
            Kept::Function(f) => f.values(),
        };
        self.kept.iter().flat_map(of).collect()
    }
    fn lent(&self) -> Known {
        let of = |k: &Kept| match k {
            Kept::Value(v, _) => Kept::Value(*v, false),
            Kept::Function(f) => Kept::Function(f.lent()),
        };
        Known {
            kept: self.kept.iter().map(of).collect(),
            ..self.clone()
        }
    }
    fn inner(&self) -> impl Iterator<Item = &Known> {
        self.kept.iter().filter_map(|k| {
            if let Kept::Function(f) = k {
                Some(f)
            } else {
                None
            }
        })
    }
    /// Tells apart functions that need different definitions.
    fn shape(&self, out: &mut Vec<u32>) {
        out.extend([self.code.0, self.inner().count() as u32]);
        self.inner().for_each(|f| f.shape(out));
    }
    fn nesting(&self) -> usize {
        1 + self.inner().map(Known::nesting).max().unwrap_or(0)
    }
}

/// The levels of the variables, and the variables that stand for a known function.
#[derive(Clone, Default)]
struct Env(Option<Rc<(Var, Bound, Env)>>);

#[derive(Clone)]
enum Bound {
    Level(u32),
    Known(Known),
}

impl Env {
    fn with(&self, v: Var, b: Bound) -> Env {
        Env(Some(Rc::new((v, b, self.clone()))))
    }
    fn find(&self, v: Var) -> Option<&Bound> {
        let mut at = self;
        while let Some(b) = &at.0 {
            if b.0 == v {
                return Some(&b.1);
            }
            at = &b.2;
        }
        None
    }
    fn level(&self, v: Var) -> Result<u32, Outside> {
        if let Some(Bound::Level(l)) = self.find(v) {
            Ok(*l)
        } else {
            Err(Outside)
        }
    }
    fn known(&self, v: Var) -> Option<&Known> {
        if let Some(Bound::Known(f)) = self.find(v) {
            Some(f)
        } else {
            None
        }
    }
    fn parameters(vs: &[Var]) -> Env {
        (0..)
            .zip(vs.iter().rev())
            .fold(Env::default(), |e, (level, v)| {
                e.with(*v, Bound::Level(level))
            })
    }
    fn knowing(self, known: impl IntoIterator<Item = (Var, Known)>) -> Env {
        known
            .into_iter()
            .fold(self, |e, (v, f)| e.with(v, Bound::Known(f)))
    }
}

/// An argument with the level of its variable, which stays the same under more binders.
#[derive(Clone, Copy)]
enum Ready {
    Word,
    At(u32, fn(u32) -> Arg),
}

/// Code, the position of the argument, and whether it is given away.
type Passed = (Id, u32, bool);

/// The code of a function value.
#[derive(Clone, Copy)]
enum Source {
    Closure(Id),
    /// A definition with some of its arguments.
    Partial(usize, usize),
}

/// A function value. `lends` has a flag for each argument to come.
struct Function {
    keeps: usize,
    lends: Vec<bool>,
    source: Source,
    /// None for code that the language does not cover.
    definition: Option<Checked>,
}

impl Function {
    fn runs_once(&self) -> bool {
        self.definition
            .as_ref()
            .is_some_and(|d| d.owned[..self.keeps].contains(&true))
    }
}

struct Translation<'a> {
    p: &'a mut code::Program,
    names: &'a Names,
    by_name: Fast<Name, usize>,
    data: Fast<Name, usize>,
    /// The number of the first constructor of each type. Functions follow.
    first: Vec<u32>,
    first_function: u32,
    signatures: Vec<Vec<bool>>,
    once: Fast<(Name, u32), ()>,
    /// The definitions for known functions. A definition is declared before its body is translated, as it can be
    /// recursive.
    direct: Vec<(String, Option<Checked>)>,
    direct_at: HashMap<Vec<u32>, u32>,
    functions: Vec<Function>,
    function_at: HashMap<(u32, usize), u32>,
    /// A call of an unknown function owns it if the first flag is set, and the others say which arguments it owns.
    dispatches: Vec<(bool, Vec<bool>, u32)>,
}

pub fn translate(checked: &mut own::Checked, names: &Names) -> Program {
    let mut once = Fast::default();
    for s in &checked.signatures {
        for (i, (_, way)) in s.params.iter().enumerate() {
            if *way == Passing::Once {
                once.insert((s.def, i as u32), ());
            }
        }
    }
    let p = &mut checked.program;
    let mut first = vec![0];
    first.extend(p.module.data.iter().scan(0, |n, d| {
        *n += d.constructors.len() as u32;
        Some(*n)
    }));
    let mut signatures: Vec<Vec<bool>> = vec![];
    for d in &p.defs {
        signatures.push(
            (0..)
                .zip(&d.params)
                .map(|(i, (_, own))| *own || once.contains_key(&(d.name, i)))
                .collect(),
        );
    }
    signatures.extend((0..READERS).map(|n| vec![false; n]));
    let mut t = Translation {
        by_name: p
            .defs
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i))
            .collect(),
        data: p
            .module
            .data
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i))
            .collect(),
        first_function: *first.last().expect("a number"),
        first,
        signatures,
        once,
        direct: vec![],
        direct_at: HashMap::new(),
        functions: vec![],
        function_at: HashMap::new(),
        dispatches: vec![],
        p,
        names,
    };
    t.run()
}

impl Translation<'_> {
    fn run(&mut self) -> Program {
        let (mut defs, mut outside) = (vec![], vec![]);
        for i in 0..self.p.defs.len() {
            let (name, body) = (
                self.names.get(self.p.defs[i].name).to_owned(),
                self.p.defs[i].body,
            );
            let vars: Vec<Var> = self.p.defs[i].params.iter().map(|p| p.0).collect();
            match self.value(body, &Env::parameters(&vars), vars.len() as u32) {
                Ok(body) => defs.push(Checked {
                    name,
                    at: i as u32,
                    owned: self.signatures[i].clone(),
                    body,
                }),
                Err(Outside) => outside.push(name),
            }
        }
        let generated = self.all_functions();
        for (name, d) in std::mem::take(&mut self.direct) {
            match d {
                Some(d) => defs.push(d),
                None => outside.push(name),
            }
        }
        defs.extend(generated);
        Program {
            defs,
            sig: std::mem::take(&mut self.signatures),
            outside,
            once: self.functions.iter().filter(|f| f.runs_once()).count(),
            unknown: self
                .functions
                .iter()
                .filter(|f| f.definition.is_none())
                .count(),
            first_function: self.first_function,
        }
    }

    fn declare(&mut self, owned: Vec<bool>) -> u32 {
        self.signatures.push(owned);
        self.signatures.len() as u32 - 1
    }

    fn directly(
        &mut self,
        key: Vec<u32>,
        name: &str,
        owned: Vec<bool>,
        body: impl FnOnce(&mut Self) -> Res,
    ) -> u32 {
        if let Some(&at) = self.direct_at.get(&key) {
            return at;
        }
        let name = format!("{name}, copy {}", self.direct.len());
        let at = self.declare(owned.clone());
        self.direct_at.insert(key, at);
        let i = self.direct.len();
        self.direct.push((name.clone(), None));
        self.direct[i].1 = body(self).ok().map(|body| Checked {
            name,
            at,
            owned,
            body,
        });
        at
    }

    // Functions that hold borrowed values

    fn known(&self, c: Id, env: &Env) -> Result<Option<Known>, Outside> {
        match self.p.get(c) {
            Code::Closure(f) => {
                let captures = self.p.captures.get(f.captures);
                if !captures
                    .iter()
                    .any(|(v, how)| env.known(*v).is_some() || self.borrows(*v, *how))
                {
                    return Ok(None);
                }
                let kept = captures.iter().map(|&(v, how)| match env.known(v) {
                    Some(inner) => Kept::Function(if how == How::Move {
                        inner.clone()
                    } else {
                        inner.lent()
                    }),
                    None => Kept::Value(v, how == How::Move),
                });
                let f = Known {
                    code: c,
                    kept: kept.collect(),
                    made: vec![],
                };
                // A recursive definition can wrap a function again in each call.
                if f.nesting() > 8 {
                    Err(Outside)
                } else {
                    Ok(Some(f))
                }
            }
            Code::Let {
                var,
                value,
                alias: false,
                body,
            } => Ok(self.known(body, env)?.map(|mut f| {
                f.made.push((var, value));
                f
            })),
            Code::Use(v, _) => Ok(env.known(v).cloned()),
            _ => Ok(None),
        }
    }

    fn borrows(&self, v: Var, how: How) -> bool {
        how == How::Borrow && !self.is_word(self.p.var(v).ty)
    }

    /// The same function in a definition that gets the values as parameters.
    fn fresh(&mut self, f: &Known) -> Known {
        let mut kept = vec![];
        for k in &f.kept {
            kept.push(match k {
                Kept::Value(v, moves) => {
                    let Variable { name, ty, .. } = *self.p.var(*v);
                    self.p.vars.push(Variable {
                        name,
                        ty,
                        detached: false,
                    });
                    Kept::Value(Var(self.p.vars.len() as u32 - 1), *moves)
                }
                Kept::Function(f) => Kept::Function(self.fresh(f)),
            });
        }
        Known {
            code: f.code,
            kept,
            made: vec![],
        }
    }

    /// What a call passes in place of the function. `owns` says whether the callee may call it for the last time.
    fn passes(&mut self, f: &Known, owns: bool) -> Vec<(Id, bool)> {
        let mut all = vec![];
        for (v, moves) in f.values() {
            let made = f.made.iter().find(|m| m.0 == v).map(|m| m.1);
            let code = made.unwrap_or_else(|| {
                self.p
                    .add(Code::Use(v, if moves { How::Move } else { How::Borrow }))
            });
            all.push((code, moves && owns));
        }
        all
    }

    /// Calls a definition that gets known functions.
    fn specialized(&mut self, callee: usize, args: &[Passed], env: &Env, depth: u32) -> Res {
        let flags = self.signatures[callee].clone();
        let mut functions: Vec<Option<(Known, Vec<(Id, bool)>)>> = vec![None; flags.len()];
        for &(a, i, owns) in args {
            if let Some(f) = self.known(a, env)? {
                let passed = self.passes(&f, owns);
                functions[i as usize] = Some((if owns { f } else { f.lent() }, passed));
            }
        }
        let (mut starts, mut owned, mut key) = (vec![], vec![], vec![0, callee as u32]);
        for (i, f) in functions.iter().enumerate() {
            starts.push(owned.len() as u32);
            match f {
                None => owned.push(flags[i]),
                Some((f, passed)) => {
                    owned.extend(passed.iter().map(|p| p.1));
                    key.push(i as u32);
                    f.shape(&mut key);
                }
            }
        }
        key.push(u32::MAX);
        key.extend(owned.iter().map(|o| *o as u32));
        let name = self.names.get(self.p.defs[callee].name);
        let known: Vec<Option<Known>> = functions
            .iter()
            .map(|f| f.as_ref().map(|f| f.0.clone()))
            .collect();
        let at = self.directly(key, name, owned, |t| {
            let params: Vec<Var> = t.p.defs[callee].params.iter().map(|p| p.0).collect();
            let body = t.p.defs[callee].body;
            t.with_known(params.into_iter().zip(known), vec![], body)
        });
        let mut passed = vec![];
        for &(a, i, owns) in args {
            let start = starts[i as usize];
            match &functions[i as usize] {
                None => passed.push((a, start, owns)),
                Some((_, all)) => {
                    passed.extend((start..).zip(all).map(|(j, (k, own))| (*k, j, *own)))
                }
            }
        }
        self.arguments(&passed, env, depth, &mut |_, args, _| {
            Ok(Exp::Call(at, args))
        })
    }

    /// Calls the code of a known function.
    fn enter(&mut self, f: Known, owns: bool, args: &[Passed], env: &Env, depth: u32) -> Res {
        let Code::Closure(Closure {
            params,
            captures,
            body,
            ..
        }) = self.p.get(f.code)
        else {
            return Err(Outside);
        };
        let params = self.p.params.get(params).to_vec();
        if args.len() != params.len() {
            return Err(Outside);
        }
        let kept = self.passes(&f, owns);
        let owned: Vec<bool> = kept
            .iter()
            .map(|k| k.1)
            .chain(params.iter().map(|p| !p.1))
            .collect();
        let mut key = vec![1];
        f.shape(&mut key);
        key.extend(owned.iter().map(|o| *o as u32));
        let at = self.directly(key, "function", owned, |t| {
            let captures: Vec<Var> = t.p.captures.get(captures).iter().map(|c| c.0).collect();
            let inner = f.kept.iter().map(|k| match k {
                Kept::Value(..) => None,
                Kept::Function(g) => Some(if owns { g.clone() } else { g.lent() }),
            });
            t.with_known(
                captures.into_iter().zip(inner),
                params.iter().map(|p| p.0).collect(),
                body,
            )
        });
        let count = kept.len() as u32;
        let mut passed: Vec<Passed> = (0..).zip(kept).map(|(i, (k, own))| (k, i, own)).collect();
        passed.extend(args.iter().map(|&(a, i, own)| (a, count + i, own)));
        self.arguments(&passed, env, depth, &mut |_, args, _| {
            Ok(Exp::Call(at, args))
        })
    }

    /// The value of `body`, where some of the variables stand for functions.
    fn with_known(
        &mut self,
        vars: impl Iterator<Item = (Var, Option<Known>)>,
        more: Vec<Var>,
        body: Id,
    ) -> Res {
        let (mut all, mut known) = (vec![], vec![]);
        for (v, f) in vars {
            match f {
                None => all.push(v),
                Some(f) => {
                    let f = self.fresh(&f);
                    all.extend(f.values().iter().map(|v| v.0));
                    known.push((v, f));
                }
            }
        }
        all.extend(more);
        self.value(
            body,
            &Env::parameters(&all).knowing(known),
            all.len() as u32,
        )
    }

    fn is_word(&self, t: Ty) -> bool {
        match self.p.module.types.get(t) {
            Type::Unit | Type::Int => true,
            Type::Data(n, _) => {
                self.names.get(n) == "BigUInt"
                    || self.data.get(&n).is_some_and(|d| {
                        self.p.module.data[*d]
                            .constructors
                            .iter()
                            .all(|c| c.fields.is_empty())
                    })
            }
            _ => false,
        }
    }

    // Other functions

    fn label(&mut self, key: (u32, usize), keeps: usize, lends: Vec<bool>, source: Source) -> u32 {
        let next = self.functions.len() as u32;
        let at = *self.function_at.entry(key).or_insert(next);
        if at == next {
            self.functions.push(Function {
                keeps,
                lends,
                source,
                definition: None,
            });
        }
        at
    }

    fn define(&mut self, l: usize) -> Option<Checked> {
        let (keeps, source) = (self.functions[l].keeps, self.functions[l].source);
        let lends = self.functions[l].lends.clone();
        let code = |t: &mut Self, once: bool| {
            let body = match source {
                Source::Closure(c) => {
                    let Code::Closure(f) = t.p.get(c) else {
                        unreachable!()
                    };
                    let mut vars: Vec<Var> =
                        t.p.captures.get(f.captures).iter().map(|c| c.0).collect();
                    vars.extend(t.p.params.get(f.params).iter().map(|p| p.0));
                    t.value(f.body, &Env::parameters(&vars), vars.len() as u32)
                        .ok()?
                }
                Source::Partial(callee, count) => {
                    let flags = &t.signatures[callee];
                    let n = flags.len() as u32;
                    let all: Vec<_> = (0..n)
                        .map(|i| (n - 1 - i, once || i as usize >= count))
                        .collect();
                    let (clones, args, _) = owning(&all, flags, n);
                    cloning(clones, Exp::Call(callee as u32, args))
                }
            };
            let owned = std::iter::repeat_n(once, keeps)
                .chain(lends.iter().map(|l| !l))
                .collect();
            Some(Checked {
                name: format!("function {l}"),
                at: 0,
                owned,
                body,
            })
        };
        let many = code(self, false)?;
        if many.accepted(&self.signatures) {
            Some(many)
        } else {
            code(self, true)
        }
    }

    fn dispatch(&mut self, once: bool, gives: &[bool]) -> u32 {
        if let Some(d) = self.dispatches.iter().find(|d| d.0 == once && d.1 == gives) {
            return d.2;
        }
        // A function can return another one that takes the rest of the arguments.
        for n in 1..gives.len() {
            self.dispatch(true, &gives[n..]);
        }
        let at = self.declare(std::iter::once(once).chain(gives.iter().copied()).collect());
        self.dispatches.push((once, gives.to_vec(), at));
        at
    }

    fn all_functions(&mut self) -> Vec<Checked> {
        // The code of a function can contain others.
        let mut i = 0;
        while i < self.functions.len() {
            if let Some(mut d) = self.define(i) {
                d.at = self.declare(d.owned.clone());
                self.functions[i].definition = Some(d);
            }
            i += 1;
        }
        // A function that has only some of its arguments: which one, and how many.
        let partial: Vec<(usize, usize)> = self
            .functions
            .iter()
            .enumerate()
            .flat_map(|(l, f)| (1..f.lends.len()).map(move |had| (l, had)))
            .collect();
        let mut all: Vec<Checked> = self
            .functions
            .iter()
            .filter_map(|f| f.definition.clone())
            .collect();
        for (once, gives, at) in self.dispatches.clone() {
            let n = gives.len() as u32;
            let depth = n + 1;
            let arguments: Vec<(u32, bool)> = (0..n).rev().zip(gives.iter().copied()).collect();
            let call = Dispatch {
                t: self,
                partial: &partial,
                once,
                arguments,
            };
            let fields = |count: usize, depth: u32| {
                (0..count as u32)
                    .rev()
                    .map(|i| depth + i)
                    .collect::<Vec<u32>>()
            };
            let mut branches = vec![];
            for (l, f) in self.functions.iter().enumerate() {
                branches.push((
                    f.keeps as u32,
                    call.go(l, &fields(f.keeps, depth), &[], depth + f.keeps as u32, n),
                ));
            }
            for &(l, had) in &partial {
                let kept = fields(had + 1, depth);
                let inner = depth + had as u32 + 1;
                let code = if self.functions[l].runs_once() && !once {
                    Exp::Lost
                } else {
                    let branch = |(m, f): (usize, &Function)| {
                        let k = f.keeps;
                        let own =
                            || call.go(l, &fields(k, inner), &kept[1..], inner + k as u32, kept[0]);
                        (k as u32, if m == l { own() } else { Exp::Fail })
                    };
                    Exp::Cases(
                        inner - 1 - kept[0],
                        self.first_function,
                        self.functions.iter().enumerate().map(branch).collect(),
                    )
                };
                branches.push((had as u32 + 1, code));
            }
            let words: Vec<&str> = gives
                .iter()
                .map(|g| if *g { "own" } else { "lend" })
                .collect();
            let name = format!(
                "call {} {}",
                if once { "once" } else { "many" },
                words.join(" ")
            );
            let owned = std::iter::once(once).chain(gives).collect();
            all.push(Checked {
                name,
                at,
                owned,
                body: Exp::Cases(depth - 1 - n, self.first_function, branches),
            });
        }
        all
    }

    // Code

    /// A function operand and whether the call owns it.
    fn operand(&mut self, c: Id) -> (Id, bool) {
        match self.p.get(c) {
            Code::Use(v, _) if self.p.spends.contains_key(&c) => {
                (self.p.add(Code::Use(v, How::Move)), true)
            }
            Code::Use(..) | Code::Let { .. } | Code::Match { .. } => (c, false),
            _ => (c, true),
        }
    }

    fn is_literal_word(&self, c: Id) -> bool {
        matches!(self.p.get(c), Code::Literal(e) if matches!(self.p.module.get(e), Node::Unit | Node::Int(_) | Node::BigInt(_)))
    }

    /// The arguments of `args` with `f` for the flags.
    fn passed(
        &self,
        args: tautic_extracted::Seq<code::Arg>,
        f: impl Fn(bool) -> bool,
    ) -> Vec<Passed> {
        self.p
            .args
            .get(args)
            .iter()
            .map(|a| (a.code, a.index, f(a.flag)))
            .collect()
    }

    /// `c` returns a value that whoever asked for it owns. `depth` counts the variables around it.
    fn value(&mut self, c: Id, env: &Env, depth: u32) -> Res {
        let at = |v: Var| env.level(v).map(|l| depth - 1 - l);
        Ok(match self.p.get(c) {
            // Only ownership matters, so every number is 0.
            Code::Literal(_) => {
                if self.is_literal_word(c) {
                    Exp::Word(0)
                } else {
                    Exp::Con(0, vec![])
                }
            }
            Code::Fail(_) => Exp::Fail,
            Code::Use(v, How::Move) => Exp::Move(at(v)?),
            Code::Use(v, How::Copy) => {
                if self.is_word(self.p.var(v).ty) {
                    Exp::Copy(at(v)?)
                } else {
                    Exp::Clone(at(v)?)
                }
            }
            Code::Use(_, How::Borrow) => return Err(Outside),
            Code::Clone(c) => {
                return self.place(c, env, depth, &mut |_, level, depth| {
                    Ok(Exp::Clone(depth - 1 - level))
                });
            }
            Code::Int(_, args) => {
                let args = self.passed(args, |_| false);
                return self.arguments(&args, env, depth, &mut |_, args, _| {
                    Ok(Exp::Op(
                        0,
                        args.iter()
                            .filter_map(|a| if let Arg::Lend(x) = a { Some(*x) } else { None })
                            .collect(),
                    ))
                });
            }
            Code::Text(op, args) => {
                use TextOp::*;
                let args = self.passed(args, |_| false);
                let read = (self.p.defs.len() + args.len()) as u32;
                let word = matches!(
                    op,
                    Len | ToInt | IndexOf | CodeAt | Eq | Contains | IsInt | StartsWith
                );
                return self.arguments(&args, env, depth, &mut |_, args, _| {
                    let read = Exp::Call(read, args);
                    Ok(if word {
                        own(read, Exp::Op(0, vec![]))
                    } else {
                        read
                    })
                });
            }
            Code::Construct { ind, ctor, args } => {
                if self.names.get(ind) == "Rc" {
                    return Err(Outside);
                }
                let d = self.data[&ind];
                let i = self.p.module.data[d]
                    .constructors
                    .iter()
                    .position(|c| c.name == ctor)
                    .expect("a constructor");
                let args = self.passed(args, |_| true);
                return self.construct(self.first[d] + i as u32, &args, env, depth);
            }
            Code::Call(name, args) => {
                // A function that is called once goes to the callee, and a copy stands in for one that the caller keeps.
                let mut passed = self.passed(args, |own| own);
                for a in &mut passed {
                    if !a.2 && self.once.contains_key(&(name, a.1)) {
                        let (f, owns) = self.operand(a.0);
                        *a = (if owns { f } else { self.p.add(Code::Clone(f)) }, a.1, true);
                    }
                }
                let callee = self.by_name[&name];
                for a in &passed {
                    if self.known(a.0, env)?.is_some() {
                        return self.specialized(callee, &passed, env, depth);
                    }
                }
                return self.arguments(&passed, env, depth, &mut |_, args, _| {
                    Ok(Exp::Call(callee as u32, args))
                });
            }
            Code::Let {
                var,
                value,
                alias,
                body,
            } => {
                return self.bind(var, value, alias, env, depth, &mut |t, env, depth| {
                    t.value(body, env, depth)
                });
            }
            Code::Match { ind, value, cases } => {
                return self.cases(ind, value, cases, env, depth, &mut |t, c, env, depth| {
                    t.value(c, env, depth)
                });
            }
            Code::Closure(f) => {
                let captures = self.p.captures.get(f.captures).to_vec();
                if captures.iter().any(|(v, how)| self.borrows(*v, *how)) {
                    return Err(Outside);
                }
                let lends = self.p.params.get(f.params).iter().map(|p| p.1).collect();
                let l = self.label((c.0, usize::MAX), captures.len(), lends, Source::Closure(c));
                let mut args = vec![];
                for (i, (v, how)) in (0..).zip(captures) {
                    let how = if how == How::Move { how } else { How::Copy };
                    args.push((self.p.add(Code::Use(v, how)), i, true));
                }
                return self.construct(self.first_function + l, &args, env, depth);
            }
            Code::Partial(name, args) => {
                let callee = self.by_name[&name];
                let args = self.passed(args, |_| true);
                let lends = self.signatures[callee][args.len()..]
                    .iter()
                    .map(|own| !own)
                    .collect();
                let l = self.label(
                    (name, args.len()),
                    args.len(),
                    lends,
                    Source::Partial(callee, args.len()),
                );
                return self.construct(self.first_function + l, &args, env, depth);
            }
            Code::Apply(f, args) => {
                let (function, owns) = self.operand(f);
                let args = self.passed(args, |lent| !lent);
                if let Some(f) = self.known(function, env)? {
                    return self.enter(f, owns, &args, env, depth);
                }
                let mut gives = vec![false; args.len()];
                args.iter().for_each(|a| gives[a.1 as usize] = a.2);
                let mut all = vec![(function, 0, owns)];
                all.extend(args.iter().map(|&(a, i, own)| (a, i + 1, own)));
                return self.arguments(&all, env, depth, &mut |t, args, _| {
                    Ok(Exp::Call(t.dispatch(owns, &gives), args))
                });
            }
        })
    }

    fn construct(&mut self, c: u32, args: &[Passed], env: &Env, depth: u32) -> Res {
        if args.is_empty() {
            return Ok(Exp::Word(c));
        }
        self.arguments(args, env, depth, &mut |_, args, _| Ok(Exp::Con(c, args)))
    }

    fn bind(
        &mut self,
        v: Var,
        x: Id,
        alias: bool,
        env: &Env,
        depth: u32,
        body: &mut dyn FnMut(&mut Self, &Env, u32) -> Res,
    ) -> Res {
        if !alias {
            let x = self.value(x, env, depth)?;
            return Ok(own(
                x,
                body(self, &env.with(v, Bound::Level(depth)), depth + 1)?,
            ));
        }
        self.place(x, env, depth, &mut |t, level, depth| {
            if t.p.var(v).detached {
                return Ok(own(
                    Exp::Clone(depth - 1 - level),
                    body(t, &env.with(v, Bound::Level(depth)), depth + 1)?,
                ));
            }
            body(t, &env.with(v, Bound::Level(level)), depth)
        })
    }

    fn cases(
        &mut self,
        ind: Name,
        s: Id,
        cases: tautic_extracted::Seq<Case>,
        env: &Env,
        depth: u32,
        body: &mut dyn FnMut(&mut Self, Id, &Env, u32) -> Res,
    ) -> Res {
        let name = self.names.get(ind);
        if name == "Rc" {
            return Err(Outside);
        }
        let cases = self.p.cases.get(cases).to_vec();
        let d = self.data[&ind];
        let first = self.first[d];
        let ctors: Vec<(Name, u32)> = self.p.module.data[d]
            .constructors
            .iter()
            .map(|c| (c.name, c.fields.len() as u32))
            .collect();
        let number = name == "BigUInt";
        self.place(s, env, depth, &mut |t, level, outer| {
            let mut branches = vec![];
            for &(ctor, count) in &ctors {
                let Some(case) = cases.iter().find(|c| c.ctor == ctor) else {
                    branches.push((if number { 0 } else { count }, Exp::Fail));
                    continue;
                };
                let vars = t.p.fields.get(case.fields).to_vec();
                if number {
                    // A number is a word, and so is its predecessor. The model says nothing about their values.
                    branches.push((
                        0,
                        match vars[..] {
                            [v] => {
                                let inner =
                                    v.map_or(env.clone(), |v| env.with(v, Bound::Level(outer + 1)));
                                own(
                                    Exp::Op(0, vec![outer - level]),
                                    body(t, case.body, &inner, outer + 2)?,
                                )
                            }
                            _ => body(t, case.body, env, outer + 1)?,
                        },
                    ));
                    continue;
                }
                let n = vars.len() as u32;
                let mut inner = env.clone();
                for (i, v) in (0..).zip(&vars) {
                    if let Some(v) = v {
                        inner = inner.with(*v, Bound::Level(outer + n - 1 - i));
                    }
                }
                // A field that is used after the value around it was moved is copied first.
                let (mut clones, mut depth) = (vec![], outer + n);
                for v in vars.into_iter().flatten().filter(|v| t.p.var(*v).detached) {
                    clones.push(depth - 1 - inner.level(v)?);
                    inner = inner.with(v, Bound::Level(depth));
                    depth += 1;
                }
                branches.push((n, cloning(clones, body(t, case.body, &inner, depth)?)));
            }
            Ok(if number {
                own(
                    Exp::Op(0, vec![outer - 1 - level]),
                    Exp::Cases(0, first, branches),
                )
            } else {
                Exp::Cases(outer - 1 - level, first, branches)
            })
        })
    }

    /// Runs `k` with the level of a variable for the value of `c`, which stays where it is if it has a place.
    fn place(
        &mut self,
        c: Id,
        env: &Env,
        depth: u32,
        k: &mut dyn FnMut(&mut Self, u32, u32) -> Res,
    ) -> Res {
        match self.p.get(c) {
            Code::Use(v, How::Borrow | How::Copy) => k(self, env.level(v)?, depth),
            Code::Let {
                var,
                value,
                alias,
                body,
            } => self.bind(var, value, alias, env, depth, &mut |t, env, depth| {
                t.place(body, env, depth, k)
            }),
            Code::Match { ind, value, cases } => {
                self.cases(ind, value, cases, env, depth, &mut |t, c, env, depth| {
                    t.place(c, env, depth, k)
                })
            }
            Code::Fail(_) => Ok(Exp::Fail),
            _ => {
                let value = self.value(c, env, depth)?;
                Ok(own(value, k(self, depth, depth + 1)?))
            }
        }
    }

    /// Evaluates arguments in order. Those with a flag are given away, and the others are lent.
    fn arguments(
        &mut self,
        args: &[Passed],
        env: &Env,
        depth: u32,
        k: &mut dyn FnMut(&mut Self, Vec<Arg>, u32) -> Res,
    ) -> Res {
        self.next_argument(args, &[], env, depth, k)
    }

    fn next_argument(
        &mut self,
        rest: &[Passed],
        done: &[(u32, Ready)],
        env: &Env,
        depth: u32,
        k: &mut dyn FnMut(&mut Self, Vec<Arg>, u32) -> Res,
    ) -> Res {
        let Some((&(a, i, given), rest)) = rest.split_first() else {
            let mut done = done.to_vec();
            done.sort_by_key(|d| d.0);
            let args = done.iter().map(|d| match d.1 {
                Ready::Word => Arg::Word(0),
                Ready::At(level, to) => to(depth - 1 - level),
            });
            return k(self, args.collect(), depth);
        };
        let and = |r: Ready| [done, &[(i, r)]].concat();
        if !given {
            return self.place(a, env, depth, &mut |t, level, depth| {
                t.next_argument(rest, &and(Ready::At(level, Arg::Lend)), env, depth, k)
            });
        }
        let ready = match self.p.get(a) {
            Code::Literal(_) if self.is_literal_word(a) => Ready::Word,
            Code::Use(v, How::Move) => Ready::At(env.level(v)?, Arg::Move),
            Code::Use(v, How::Copy) if self.is_word(self.p.var(v).ty) => {
                Ready::At(env.level(v)?, Arg::Copy)
            }
            _ => {
                let value = self.value(a, env, depth)?;
                return Ok(own(
                    value,
                    self.next_argument(rest, &and(Ready::At(depth, Arg::Move)), env, depth + 1, k)?,
                ));
            }
        };
        self.next_argument(rest, &and(ready), env, depth, k)
    }
}

/// The branches of a definition that finds the function to call.
struct Dispatch<'a, 'b> {
    t: &'a Translation<'b>,
    partial: &'a [(usize, usize)],
    once: bool,
    /// The level of each argument and whether the call owns it.
    arguments: Vec<(u32, bool)>,
}

impl Dispatch<'_, '_> {
    /// Continues with a function at the level `whole` that has `had` arguments and what it keeps at `kept`.
    fn go(&self, l: usize, kept: &[u32], had: &[u32], depth: u32, whole: u32) -> Exp {
        let f = &self.t.functions[l];
        let left = f.lends.len() - had.len();
        let Some(d) = &f.definition else {
            return Exp::Fail;
        };
        if f.runs_once() && !self.once {
            return Exp::Lost;
        }
        let mine = |levels: &[u32]| levels.iter().map(|v| (*v, self.once)).collect::<Vec<_>>();
        if self.arguments.len() < left {
            // The new value owns the function and all arguments so far.
            let all = [mine(had), self.arguments.clone()].concat();
            let (clones, mut args, depth) = owning(&all, &vec![true; all.len()], depth);
            let at = self
                .partial
                .iter()
                .position(|p| *p == (l, all.len()))
                .expect("a number of arguments");
            let c = self.t.first_function + (self.t.functions.len() + at) as u32;
            let whole = depth - 1 - whole;
            if self.once {
                args.insert(0, Arg::Move(whole));
                return cloning(clones, Exp::Con(c, args));
            }
            let under = args.iter().map(|a| match *a {
                Arg::Word(n) => Arg::Word(n),
                Arg::Copy(x) => Arg::Copy(x + 1),
                Arg::Move(x) => Arg::Move(x + 1),
                Arg::Lend(x) => Arg::Lend(x + 1),
            });
            let args = std::iter::once(Arg::Move(0)).chain(under).collect();
            return cloning(clones, own(Exp::Clone(whole), Exp::Con(c, args)));
        }
        let (now, later) = self.arguments.split_at(left);
        let (clones, args, depth) = owning(
            &[mine(kept), mine(had), now.to_vec()].concat(),
            &d.owned,
            depth,
        );
        let mut call = Exp::Call(d.at, args);
        if !later.is_empty() {
            let gives: Vec<bool> = later.iter().map(|a| a.1).collect();
            let next = self
                .t
                .dispatches
                .iter()
                .find(|d| d.0 && d.1 == gives)
                .expect("a call with fewer arguments")
                .2;
            let all = [&[(depth, true)], later].concat();
            let (more, args, _) = owning(&all, &[&[true], &gives[..]].concat(), depth + 1);
            call = own(call, cloning(more, Exp::Call(next, args)));
        }
        cloning(clones, call)
    }
}

/// Passes variables, given by their levels and whether they may be moved, to parameters with the flags `owned`. Gives the
/// variables to clone first, the arguments, and the number of variables then.
fn owning(vs: &[(u32, bool)], owned: &[bool], mut depth: u32) -> (Vec<u32>, Vec<Arg>, u32) {
    let (mut clones, mut args) = (vec![], vec![]);
    for (&(v, may_move), &own) in vs.iter().zip(owned) {
        if own && !may_move {
            clones.push(depth - 1 - v);
            args.push((depth, own));
            depth += 1;
        } else {
            args.push((v, own));
        }
    }
    let args = args.into_iter().map(|(v, own)| {
        if own {
            Arg::Move(depth - 1 - v)
        } else {
            Arg::Lend(depth - 1 - v)
        }
    });
    (clones, args.collect(), depth)
}

fn cloning(clones: Vec<u32>, e: Exp) -> Exp {
    clones
        .into_iter()
        .rev()
        .fold(e, |e, x| own(Exp::Clone(x), e))
}
