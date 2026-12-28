//! Finds the places in a body where a borrowed variable is read for the last time, so that the value can be reused
//! instead of copied.
//!
//! A place is a variable with a path of field positions. A value that is only read counts as used until the operation
//! that reads it has run.

use crate::code::*;
use crate::paths::{HERE, Paths};
use std::rc::Rc;
use tautic_extracted::Seq;
use tautic_kernel::term::Fast;

/// Places in order of their numbers.
#[derive(Clone, Default)]
struct Places(Rc<Vec<(Var, u32)>>);

impl Places {
    fn of(mut all: Vec<(Var, u32)>) -> Places {
        all.sort_unstable();
        all.dedup();
        Places(Rc::new(all))
    }
    fn and(&self, other: &Places) -> Places {
        let (a, b) = if self.0.len() < other.0.len() { (other, self) } else { (self, other) };
        if Rc::ptr_eq(&a.0, &b.0) || b.0.iter().all(|p| a.0.binary_search(p).is_ok()) {
            return a.clone();
        }
        let mut all = Vec::with_capacity(a.0.len() + b.0.len());
        let (mut x, mut y) = (a.0.iter().peekable(), b.0.iter().peekable());
        while let (Some(p), Some(q)) = (x.peek(), y.peek()) {
            let order = p.cmp(q);
            all.push(**if order.is_le() { p } else { q });
            if order.is_le() {
                x.next();
            }
            if order.is_ge() {
                y.next();
            }
        }
        all.extend(x.chain(y));
        Places(Rc::new(all))
    }
}

struct Search<'a> {
    p: &'a Program,
    paths: Paths,
    aliases: Fast<Var, Places>,
    mentioned: Fast<u32, Places>,
    last: &'a mut [bool],
}

/// Marks the last uses in `body`. Nothing that such a use refers to is needed after it.
pub fn mark(p: &Program, body: Id, last: &mut [bool]) {
    let mut s = Search { p, paths: Paths::default(), aliases: Fast::default(), mentioned: Fast::default(), last };
    s.go(body, Places::default());
}

impl Search<'_> {
    fn places(&self, v: Var) -> Places {
        self.aliases.get(&v).cloned().unwrap_or_else(|| Places::of(vec![(v, HERE)]))
    }
    fn captured(&self, c: &Closure) -> Places {
        self.p.captures.get(c.captures).iter().fold(Places::default(), |all, c| all.and(&self.places(c.0)))
    }
    /// Everything that the value of `c` may refer to.
    fn mentions(&mut self, c: Id) -> Places {
        if let Some(known) = self.mentioned.get(&c.0) {
            return known.clone();
        }
        let r = match self.p.get(c) {
            Code::Use(v, _) => self.places(v),
            Code::Closure(f) => self.captured(&f),
            _ => {
                let mut all = Places::default();
                let p = self.p;
                p.each(c, |a| all = all.and(&self.mentions(a)));
                all
            }
        };
        self.mentioned.insert(c.0, r.clone());
        r
    }
    fn overlap(&self, a: &Places, b: &Places) -> bool {
        a.0.iter().any(|(v, p)| {
            let from = b.0.partition_point(|q| q.0 < *v);
            b.0[from..].iter().take_while(|q| q.0 == *v).any(|q| self.paths.overlap(*p, q.1))
        })
    }

    /// Visits `c`, after which `after` is still needed. Returns what is needed before it.
    fn go(&mut self, c: Id, after: Places) -> Places {
        let p = self.p;
        match p.get(c) {
            Code::Literal(_) | Code::Fail(_) => after,
            Code::Use(v, _) => {
                let here = self.places(v);
                if !self.overlap(&here, &after) {
                    self.last[c.0 as usize] = true;
                }
                after.and(&here)
            }
            Code::Construct { args, .. } | Code::Partial(_, args) => self.sequence(None, args, |_| false, after),
            Code::Int(_, args) | Code::Text(_, args) => self.sequence(None, args, |_| true, after),
            Code::Call(_, args) => self.sequence(None, args, |a| !a.flag, after),
            Code::Apply(f, args) => self.sequence(Some(f), args, |a| a.flag, after),
            Code::Clone(value) => self.go(value, after),
            Code::Let { var, value, alias, body } => {
                if alias {
                    let places = self.mentions(value);
                    self.aliases.insert(var, places);
                }
                let needed = self.go(body, after);
                self.go(value, needed)
            }
            Code::Match { value, cases, .. } => {
                let mut needed = after.clone();
                for case in p.cases.get(cases) {
                    for (i, v) in p.fields.get(case.fields).iter().enumerate() {
                        let Some(v) = *v else { continue };
                        let places = if let Code::Use(u, _) = p.get(value) {
                            let around = self.places(u);
                            Places::of(around.0.iter().map(|(w, path)| (*w, self.paths.field(*path, 0, i as u32))).collect())
                        } else {
                            self.mentions(value).and(&Places::of(vec![(v, HERE)]))
                        };
                        self.aliases.insert(v, places);
                    }
                    needed = needed.and(&self.go(case.body, after.clone()));
                }
                self.go(value, needed)
            }
            Code::Closure(f) => {
                let captured = self.captured(&f);
                self.go(f.body, captured.clone());
                after.and(&captured)
            }
        }
    }

    /// `borrowed` says which values are borrowed until all of them were computed.
    fn sequence(&mut self, first: Option<Id>, args: Seq<Arg>, borrowed: impl Fn(&Arg) -> bool, after: Places) -> Places {
        let p = self.p;
        let all = first.map(|f| (f, true)).into_iter().chain(p.args.get(args).iter().map(|a| (a.code, borrowed(a))));
        let mut held = Places::default();
        let mut steps = vec![];
        for (c, borrowed) in all {
            steps.push((c, held.clone()));
            if borrowed {
                held = held.and(&self.mentions(c));
            }
        }
        steps.into_iter().rev().fold(after, |needed, (c, held)| self.go(c, needed.and(&held)))
    }
}

type Vars = Vec<Var>;
fn union(a: &mut Vars, b: impl IntoIterator<Item = Var>) {
    for v in b {
        if !a.contains(&v) {
            a.push(v);
        }
    }
}

/// The variables from outside of `c` that lose their value in it, or a part of it. A borrow is among them if it is the
/// `last` one, because the output may turn it into a move.
pub fn given_away(p: &Program, c: Id, last: Option<&[bool]>) -> Vars {
    struct Away<'a> {
        p: &'a Program,
        last: Option<&'a [bool]>,
        from: Fast<Var, Vars>,
        out: Vars,
    }
    impl Away<'_> {
        fn give(&mut self, v: Var) {
            match self.from.get(&v) {
                Some(outer) => union(&mut self.out, outer.iter().copied()),
                None => union(&mut self.out, [v]),
            }
        }
        fn mentioned(&self, c: Id) -> Vars {
            let mut all = vec![];
            for v in variables(self.p, c) {
                match self.from.get(&v) {
                    Some(outer) => union(&mut all, outer.iter().copied()),
                    None => union(&mut all, [v]),
                }
            }
            all
        }
        fn go(&mut self, c: Id) {
            let p = self.p;
            match p.get(c) {
                Code::Use(v, How::Move) => self.give(v),
                Code::Use(v, _) => {
                    if self.last.is_some_and(|l| l[c.0 as usize]) {
                        self.give(v);
                    }
                }
                Code::Closure(f) => {
                    for (v, _) in p.params.get(f.params) {
                        self.from.insert(*v, vec![]);
                    }
                    for (v, how) in p.captures.get(f.captures) {
                        if *how == How::Move {
                            self.give(*v);
                        }
                    }
                    self.go(f.body);
                }
                Code::Let { var, value, alias, body } => {
                    self.go(value);
                    let outer = if alias { self.mentioned(value) } else { vec![] };
                    self.from.insert(var, outer);
                    self.go(body);
                }
                Code::Match { value, cases, .. } => {
                    self.go(value);
                    let around = self.mentioned(value);
                    for case in p.cases.get(cases) {
                        for v in p.fields.get(case.fields).iter().flatten() {
                            self.from.insert(*v, around.clone());
                        }
                    }
                    for case in p.cases.get(cases) {
                        self.go(case.body);
                    }
                }
                _ => p.each(c, |a| self.go(a)),
            }
        }
    }
    let mut away = Away { p, last, from: Fast::default(), out: vec![] };
    away.go(c);
    away.out
}

/// Whether the value of `c`, if it is only read, can be a part of something else.
pub fn lends(p: &Program, c: Id, is_word: &impl Fn(Var) -> bool) -> bool {
    match p.get(c) {
        Code::Use(v, _) => !is_word(v),
        Code::Let { body, .. } => lends(p, body, is_word),
        Code::Match { cases, .. } => p.cases.get(cases).iter().any(|b| lends(p, b.body, is_word)),
        Code::Closure(f) => !f.captures.is_empty(),
        _ => false,
    }
}

/// The variables that occur in `c`.
pub fn variables(p: &Program, c: Id) -> Vars {
    fn go(p: &Program, c: Id, out: &mut Vars) {
        match p.get(c) {
            Code::Use(v, _) => out.push(v),
            Code::Closure(f) => out.extend(p.captures.get(f.captures).iter().map(|c| c.0)),
            _ => p.each(c, |a| go(p, a, out)),
        }
    }
    let mut out = vec![];
    go(p, c, &mut out);
    out
}
