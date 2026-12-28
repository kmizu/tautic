//! Checks the output of [`tautic_backend::own`] again. That check infers, and this one only follows the moves that are
//! written in the code. `verification/lean/Tautic/OwnedHeap.lean` proves that the code accepted here frees each block
//! once and uses none of them later.
//!
//! The language is that of `OwnedCode.lean`. Variables count binders from the inside. The
//! compiler has no use for its `alias`, which gives another name to a variable.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arg {
    Word(u32),
    Copy(u32),
    Move(u32),
    Lend(u32),
}

impl Arg {
    pub fn gives(self) -> bool {
        !matches!(self, Arg::Lend(_))
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Exp {
    Word(u32),
    Copy(u32),
    Move(u32),
    Clone(u32),
    Op(u32, Vec<u32>),
    /// Constructors have different numbers in the whole program.
    Con(u32, Vec<Arg>),
    Own(Box<Exp>, Box<Exp>),
    Free(u32, Box<Exp>),
    /// The branches are for the constructors from the second number on. Each has the number of its fields.
    Cases(u32, u32, Vec<(u32, Exp)>),
    Call(u32, Vec<Arg>),
    Fail,
    /// The code gets here only if it borrows a function that runs once and calls it.
    Lost,
}

pub fn own(e: Exp, b: Exp) -> Exp {
    Exp::Own(e.into(), b.into())
}

/// A root and the fields that lead from it to a value.
pub type Place = (u32, Vec<u32>);

/// `gamma` has the place of each variable, the innermost last, and `own` says which roots the code may move.
#[derive(Clone)]
pub struct Ctx {
    pub own: Vec<bool>,
    pub gamma: Vec<Place>,
}

impl Ctx {
    pub fn of(owned: &[bool]) -> Ctx {
        Ctx {
            own: owned.to_vec(),
            gamma: (0..owned.len() as u32).rev().map(|i| (i, vec![])).collect(),
        }
    }
    fn get(&self, x: u32) -> Option<&Place> {
        self.gamma
            .len()
            .checked_sub(x as usize + 1)
            .map(|i| &self.gamma[i])
    }
    /// With a new value that the code owns.
    fn owning(&self) -> Ctx {
        let mut c = self.clone();
        c.gamma.push((self.own.len() as u32, vec![]));
        c.own.push(true);
        c
    }
    fn fields(&self, p: &Place, n: u32) -> Ctx {
        let mut c = self.clone();
        c.gamma.extend(
            (0..n)
                .rev()
                .map(|k| (p.0, p.1.iter().copied().chain([k]).collect())),
        );
        c
    }
    fn owns(&self, root: u32) -> bool {
        self.own.get(root as usize) == Some(&true)
    }
}

fn present(m: &[Place], p: &Place) -> bool {
    m.iter().all(|q| q.0 != p.0 || !p.1.starts_with(&q.1))
}
fn separate(p: &Place, q: &Place) -> bool {
    p.0 != q.0 || !p.1.starts_with(&q.1) && !q.1.starts_with(&p.1)
}
fn intact(m: &[Place], p: &Place) -> bool {
    m.iter().all(|q| separate(p, q))
}

/// The places that `e` may have moved, together with `m`. None if `e` breaks a rule. `sig` has a flag for each parameter
/// that a function owns.
pub fn check(sig: &[Vec<bool>], c: &Ctx, mut m: Vec<Place>, e: &Exp) -> Option<Vec<Place>> {
    let read = |m: &[Place], x: u32| c.get(x).is_some_and(|p| present(m, p));
    let lend = |m: &[Place], x: u32| c.get(x).is_some_and(|p| intact(m, p));
    let moved = |m: &mut Vec<Place>, x: u32| {
        let p = c.get(x).filter(|p| c.owns(p.0) && intact(m, p))?;
        m.push(p.clone());
        Some(())
    };
    let arguments = |m: &mut Vec<Place>, args: &[Arg]| {
        args.iter().try_for_each(|a| match *a {
            Arg::Copy(x) => read(m, x).then_some(()),
            Arg::Move(x) => moved(m, x),
            _ => Some(()),
        })
    };
    match e {
        Exp::Word(_) | Exp::Fail | Exp::Lost => {}
        Exp::Copy(x) if read(&m, *x) => {}
        Exp::Move(x) => moved(&mut m, *x)?,
        Exp::Clone(x) if lend(&m, *x) => {}
        Exp::Op(_, xs) if xs.iter().all(|x| read(&m, *x)) => {}
        Exp::Con(_, args) if args.iter().all(|a| a.gives()) => arguments(&mut m, args)?,
        Exp::Own(v, b) => {
            m = check(sig, c, m, v)?;
            m = check(sig, &c.owning(), m, b)?;
            m.retain(|p| (p.0 as usize) < c.own.len());
        }
        Exp::Free(x, b) => {
            let p = c.get(*x).filter(|p| c.owns(p.0) && p.1.is_empty())?;
            m.push(p.clone());
            return check(sig, c, m, b);
        }
        Exp::Cases(x, _, branches) => {
            let p = c.get(*x).filter(|p| present(&m, p))?;
            let mut all = m.clone();
            for (n, b) in branches {
                for q in check(sig, &c.fields(p, *n), m.clone(), b)? {
                    if !all.contains(&q) {
                        all.push(q);
                    }
                }
            }
            m = all;
        }
        Exp::Call(f, args) => {
            arguments(&mut m, args)?;
            let same = sig
                .get(*f as usize)
                .is_some_and(|s| s.iter().copied().eq(args.iter().map(|a| a.gives())));
            if !same
                || !args
                    .iter()
                    .all(|a| !matches!(a, Arg::Lend(x) if !lend(&m, *x)))
            {
                return None;
            }
        }
        _ => return None,
    }
    Some(m)
}

/// A definition in the language of the check.
#[derive(Clone)]
pub struct Checked {
    pub name: String,
    /// Its number in [`Result::sig`].
    pub at: u32,
    pub owned: Vec<bool>,
    pub body: Exp,
}

impl Checked {
    pub fn accepted(&self, sig: &[Vec<bool>]) -> bool {
        check(sig, &Ctx::of(&self.owned), vec![], &self.body).is_some()
    }
    /// Whether it only finds the function to call.
    pub fn generated(&self) -> bool {
        self.name.starts_with("call ")
    }
}

/// The definitions that the language covers, the flags of all functions, and the names of the other definitions.
#[derive(Clone)]
pub struct Program {
    pub defs: Vec<Checked>,
    pub sig: Vec<Vec<bool>>,
    pub outside: Vec<String>,
    /// How many function values run once.
    pub once: usize,
    /// How many function values have code that is not covered.
    pub unknown: usize,
    pub first_function: u32,
}

impl Program {
    pub fn rejected(&self) -> Vec<&str> {
        let sets = flow(self);
        let fits = |d: &Checked| {
            let vars = sets.of_params(d);
            sets.check(&vars, &d.body)
                .is_some_and(|s| s.is_subset(&sets.result(d.at)))
        };
        self.defs
            .iter()
            .filter(|d| !(d.accepted(&self.sig) && fits(d)))
            .map(|d| &*d.name)
            .collect()
    }
}

pub type Set = Rc<BTreeSet<u32>>;

fn union(a: &Set, b: &Set) -> Set {
    if b.is_subset(a) {
        a.clone()
    } else if a.is_subset(b) {
        b.clone()
    } else {
        Rc::new(a.union(b).copied().collect())
    }
}
fn one(c: u32) -> Set {
    Rc::new([c].into())
}

/// Which functions a value can be. Each parameter, each result and each field of a constructor has a set with the
/// constructors of these functions. Only functions that keep something count. A function inside of a value belongs to its
/// field.
#[derive(Clone, Default)]
pub struct Flow {
    pub first: u32,
    pub params: BTreeMap<(u32, u32), Set>,
    pub results: BTreeMap<u32, Set>,
    pub fields: BTreeMap<(u32, u32), Set>,
}

/// The variable `x` of a list with the innermost last.
fn var(vars: &[Set], x: u32) -> Option<&Set> {
    vars.len().checked_sub(x as usize + 1).map(|i| &vars[i])
}
fn with(vars: &[Set], more: impl IntoIterator<Item = Set>) -> Vec<Set> {
    vars.iter().cloned().chain(more).collect()
}

impl Flow {
    pub fn param(&self, f: u32, i: u32) -> Set {
        self.params.get(&(f, i)).cloned().unwrap_or_default()
    }
    pub fn field(&self, c: u32, i: u32) -> Set {
        self.fields.get(&(c, i)).cloned().unwrap_or_default()
    }
    pub fn result(&self, f: u32) -> Set {
        self.results.get(&f).cloned().unwrap_or_default()
    }
    /// The sets of the variables at the start of `d`, the innermost last.
    pub fn of_params(&self, d: &Checked) -> Vec<Set> {
        (0..d.owned.len() as u32)
            .rev()
            .map(|i| self.param(d.at, i))
            .collect()
    }
    fn skips(&self, s: &Set, c: u32, n: u32) -> bool {
        c >= self.first && n > 0 && !s.contains(&c)
    }
    fn made(&self, c: u32) -> Set {
        if c >= self.first {
            one(c)
        } else {
            Set::default()
        }
    }
    fn inside(&self, vars: &[Set], c: u32, n: u32) -> Vec<Set> {
        with(vars, (0..n).rev().map(|i| self.field(c, i)))
    }

    /// The functions that the result of `e` can be, if the variables can be those in `vars`. None if a set is too small, or
    /// if `e` can get to [`Exp::Lost`].
    pub fn check(&self, vars: &[Set], e: &Exp) -> Option<Set> {
        let fit = |args: &[Arg], set: &dyn Fn(u32) -> Set| {
            args.iter().enumerate().all(|(i, a)| match *a {
                Arg::Move(x) | Arg::Lend(x) => {
                    var(vars, x).is_some_and(|s| s.is_subset(&set(i as u32)))
                }
                _ => true,
            })
        };
        match e {
            Exp::Word(_) | Exp::Copy(_) | Exp::Op(..) | Exp::Fail => Some(Set::default()),
            Exp::Move(x) | Exp::Clone(x) => var(vars, *x).cloned(),
            Exp::Con(c, args) => fit(args, &|i| self.field(*c, i)).then(|| self.made(*c)),
            Exp::Own(v, b) => self.check(&with(vars, [self.check(vars, v)?]), b),
            Exp::Free(_, b) => self.check(vars, b),
            Exp::Cases(x, from, branches) => {
                let s = var(vars, *x)?;
                let mut all = Set::default();
                for (c, (n, b)) in (*from..).zip(branches) {
                    if !self.skips(s, c, *n) {
                        all = union(&all, &self.check(&self.inside(vars, c, *n), b)?);
                    }
                }
                Some(all)
            }
            Exp::Call(f, args) => fit(args, &|i| self.param(*f, i)).then(|| self.result(*f)),
            Exp::Lost => None,
        }
    }

    /// Makes the sets large enough for `e`, and gives the functions that its result can be.
    fn grow(&mut self, vars: &[Set], e: &Exp, changed: &mut bool) -> Set {
        let get = |x: u32| var(vars, x).expect("a variable").clone();
        let passed = |args: &[Arg]| -> Vec<(u32, Set)> {
            let moved = args.iter().enumerate().filter_map(|(i, a)| match *a {
                Arg::Move(x) | Arg::Lend(x) => Some((i as u32, get(x))),
                _ => None,
            });
            moved.collect()
        };
        match e {
            Exp::Move(x) | Exp::Clone(x) => get(*x),
            Exp::Con(c, args) => {
                passed(args)
                    .into_iter()
                    .for_each(|(i, s)| add(&mut self.fields, (*c, i), &s, changed));
                self.made(*c)
            }
            Exp::Own(v, b) => {
                let s = self.grow(vars, v, changed);
                self.grow(&with(vars, [s]), b, changed)
            }
            Exp::Free(_, b) => self.grow(vars, b, changed),
            Exp::Cases(x, from, branches) => {
                let s = get(*x);
                let mut all = Set::default();
                for (c, (n, b)) in (*from..).zip(branches) {
                    if !self.skips(&s, c, *n) {
                        let inner = self.inside(vars, c, *n);
                        all = union(&all, &self.grow(&inner, b, changed));
                    }
                }
                all
            }
            Exp::Call(f, args) => {
                passed(args)
                    .into_iter()
                    .for_each(|(i, s)| add(&mut self.params, (*f, i), &s, changed));
                self.result(*f)
            }
            _ => Set::default(),
        }
    }
}

fn add<K: Ord>(table: &mut BTreeMap<K, Set>, k: K, s: &Set, changed: &mut bool) {
    let old = table.entry(k).or_default();
    if !s.is_subset(old) {
        *old = union(old, s);
        *changed = true;
    }
}

/// The smallest sets for a program.
pub fn flow(p: &Program) -> Flow {
    let mut all = Flow {
        first: p.first_function,
        ..Flow::default()
    };
    let mut changed = true;
    while changed {
        changed = false;
        for d in &p.defs {
            let vars = all.of_params(d);
            let s = all.grow(&vars, &d.body, &mut changed);
            add(&mut all.results, d.at, &s, &mut changed);
        }
    }
    all
}

/// The same definitions, which free variables before their last call instead of after it, as LLVM output does:
///
///   - The arguments that the call owns move out of their variables first.
///   - A value that the caller owns and lends to the call alone goes to a copy of the callee that frees it.
///   - Then the caller frees everything that it does not lend.
pub fn early(p: &Program) -> Program {
    let sources = p.defs.iter().map(|d| (d.at, d)).collect();
    let mut e = Early {
        p,
        sources,
        sig: p.sig.clone(),
        known: HashMap::new(),
        variants: vec![],
    };
    let mut defs: Vec<Checked> = p
        .defs
        .iter()
        .map(|d| e.whole(d, d.owned.clone(), d.name.clone(), d.at))
        .collect();
    // The code of a copy can need more copies.
    let mut done = 0;
    while let Some((f, handed, at)) = e.variants.get(done).cloned() {
        let d = e.sources[&f];
        let which: Vec<String> = handed.iter().map(u32::to_string).collect();
        let owned = e.sig[at as usize].clone();
        defs.push(e.whole(d, owned, format!("{} with {}", d.name, which.join(" ")), at));
        done += 1;
    }
    Program {
        defs,
        sig: e.sig,
        ..p.clone()
    }
}

struct Early<'a> {
    p: &'a Program,
    sources: HashMap<u32, &'a Checked>,
    sig: Vec<Vec<bool>>,
    known: HashMap<(u32, BTreeSet<u32>), u32>,
    /// Copies of definitions that own more of their parameters.
    variants: Vec<(u32, BTreeSet<u32>, u32)>,
}

impl Early<'_> {
    fn whole(&mut self, d: &Checked, owned: Vec<bool>, name: String, at: u32) -> Checked {
        let body = if d.generated() {
            d.body.clone()
        } else {
            self.tail(&Ctx::of(&owned), vec![], &d.body)
        };
        Checked {
            name,
            at,
            owned,
            body,
        }
    }

    fn variant(&mut self, f: u32, handed: BTreeSet<u32>) -> u32 {
        if handed.is_empty() {
            return f;
        }
        let key = (f, handed);
        if let Some(&at) = self.known.get(&key) {
            return at;
        }
        let at = self.sig.len() as u32;
        self.sig.push(
            (0..)
                .zip(&self.p.sig[f as usize])
                .map(|(i, own)| *own || key.1.contains(&i))
                .collect(),
        );
        self.variants.push((f, key.1.clone(), at));
        self.known.insert(key, at);
        at
    }

    fn tail(&mut self, c: &Ctx, m: Vec<Place>, e: &Exp) -> Exp {
        let place = |x: u32| c.get(x).expect("a variable");
        match e {
            Exp::Own(v, b) => match check(&self.p.sig, c, m, v) {
                Some(m) => own((**v).clone(), self.tail(&c.owning(), m, b)),
                None => e.clone(),
            },
            Exp::Cases(x, first, branches) => {
                let p = place(*x);
                Exp::Cases(
                    *x,
                    *first,
                    branches
                        .iter()
                        .map(|(n, b)| (*n, self.tail(&c.fields(p, *n), m.clone(), b)))
                        .collect(),
                )
            }
            Exp::Call(f, args) => self.last(c, m, *f, args),
            _ => e.clone(),
        }
    }

    fn last(&mut self, c: &Ctx, m: Vec<Place>, f: u32, args: &[Arg]) -> Exp {
        let place = |x: u32| c.get(x).expect("a variable");
        let numbered = || (0u32..).zip(args.iter().copied());
        let lent: Vec<(u32, &Place)> = numbered()
            .filter_map(|(i, a)| {
                if let Arg::Lend(x) = a {
                    Some((i, place(x)))
                } else {
                    None
                }
            })
            .collect();
        let copied = self.sources.get(&f).is_some_and(|d| !d.generated());
        let alone = |&&(i, p): &&(u32, &Place)| {
            c.owns(p.0) && lent.iter().all(|(j, q)| i == *j || separate(p, q))
        };
        let handed: BTreeSet<u32> = if copied {
            lent.iter().filter(alone).map(|l| l.0).collect()
        } else {
            BTreeSet::new()
        };
        let mut moved = m;
        moved.extend(numbered().filter_map(|(_, a)| {
            if let Arg::Move(x) = a {
                Some(place(x).clone())
            } else {
                None
            }
        }));
        let mut needed = BTreeSet::new();
        for (i, p) in &lent {
            if handed.contains(i) {
                moved.push((*p).clone());
            } else {
                needed.insert(p.0);
            }
        }
        let done: Vec<u32> = (0..c.own.len() as u32)
            .filter(|s| c.owns(*s) && !needed.contains(s) && !moved.contains(&(*s, vec![])))
            .collect();
        if done.is_empty() && handed.is_empty() {
            return Exp::Call(f, args.to_vec());
        }
        let first: Vec<(u32, Exp)> = numbered()
            .filter_map(|(i, a)| match a {
                Arg::Copy(x) => Some((i, Exp::Copy(x))),
                Arg::Move(x) => Some((i, Exp::Move(x))),
                Arg::Lend(x) if handed.contains(&i) => Some((i, Exp::Move(x))),
                _ => None,
            })
            .collect();
        let n = first.len() as u32;
        let passed = numbered().map(|(i, a)| match first.iter().position(|(j, _)| *j == i) {
            Some(at) => Arg::Move(n - 1 - at as u32),
            None => match a {
                Arg::Lend(x) => Arg::Lend(x + n),
                a => a,
            },
        });
        let passed = passed.collect();
        let mut out = Exp::Call(self.variant(f, handed), passed);
        for s in done.into_iter().rev() {
            // The innermost variable that is the whole value.
            let x = c
                .gamma
                .iter()
                .rev()
                .position(|p| *p == (s, vec![]))
                .expect("a variable for each value") as u32;
            out = Exp::Free(x + n, out.into());
        }
        for (k, (_, e)) in (0..n).zip(first).rev() {
            let e = match e {
                Exp::Copy(x) => Exp::Copy(x + k),
                Exp::Move(x) => Exp::Move(x + k),
                e => e,
            };
            out = own(e, out);
        }
        out
    }
}
