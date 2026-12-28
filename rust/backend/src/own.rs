//! Checks that run-time code can free every value at a statically known point.
//!
//! The input has no proofs or types left, so using a value in a `property` never counts. A parameter is borrowed unless
//! the body returns it, stores it or passes it to an owner. Borrowed values cannot be returned or stored, which makes
//! lifetimes unnecessary. The result has no influence on whether a proof is accepted.
//!
//! All facts about signatures only ever change in one direction, so repeating the pass over every definition reaches a
//! fixed point. Errors are collected in the last pass.

use crate::code::*;
use crate::paths::{HERE, Paths};
use crate::prepare::CLONE;
use std::rc::Rc;
use tautic_extracted::{At, Branch, Expr, Facts, IntOp, Module, Node, Passing, Seq, TextOp, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};
use tautic_syntax::{FileId, sym};

pub struct Signature {
    pub def: Name,
    pub params: Vec<(Name, Passing)>,
}

pub struct Error {
    pub def: Name,
    pub variable: Name,
    pub at: At,
    pub message: String,
    pub hint: String,
}

pub struct Checked {
    /// The code is complete if there are no errors.
    pub program: Program,
    pub errors: Vec<Error>,
    /// The parameters of each definition with the way they are passed.
    pub signatures: Vec<Signature>,
}

pub fn check(module: Module, names: &mut Names, facts: &Facts) -> Checked {
    Check::new(module, names, facts).run()
}

/// Number of a [`FnUse`].
type Use = u32;

/// What callers may assume about a function stored in one place: a parameter, a constructor field or a result.
#[derive(Clone, Copy)]
struct FnUse {
    file: Option<FileId>,
    many: bool,
    arity: u32,
    /// A bit for each argument that is lent.
    lends: u64,
    fixed: bool,
    once: bool,
    /// The signature alone says so.
    signed: bool,
}

impl FnUse {
    fn new(file: Option<FileId>, many: bool, arity: usize, lends: u64) -> FnUse {
        FnUse { file, many, arity: arity as u32, lends, fixed: false, once: false, signed: false }
    }
    /// Arguments after the first 64 are never lent.
    fn lends(&self, i: usize) -> bool {
        i < 64 && self.lends >> i & 1 == 1
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    /// A value that this code owns.
    Local,
    Param(u32),
    /// An argument lent to a closure.
    Lent,
}

/// The variable or temporary value that a place belongs to.
struct Root {
    name: Name,
    origin: Origin,
    closure: Option<Expr>,
    /// The places that a named closure refers to while it is alive.
    holds: Vec<Place>,
}

/// A variable or a field inside it, so that different fields can be moved separately.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Place {
    root: u32,
    path: u32,
    shared: bool,
}

/// A name for one or more places. A `match` can return a different place from each branch.
struct Binding {
    name: Name,
    ty: Ty,
    places: Vec<Place>,
    used: Option<Use>,
    copy: bool,
    cell: Var,
}
type Bound = u32;

/// Why a place lost its value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reason {
    Value,
    Argument(Use, u32),
    Called(Use),
    /// A function value that is kept took the variable with it.
    Captured,
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Why {
    by: Name,
    how: Reason,
}

/// `None` if this point cannot be reached. The order is that of the first move.
type Moved = Option<Rc<Vec<(Place, Why)>>>;

struct Res {
    ty: Ty,
    code: Id,
    /// The variables that a borrowed result refers to.
    places: Vec<(Expr, Bound)>,
    used: Option<Use>,
    /// The copyable ones.
    copies: Vec<Bound>,
}

impl Res {
    fn new(ty: Ty, code: Id) -> Res {
        Res { ty, code, places: vec![], used: None, copies: vec![] }
    }
}

/// How an expression is evaluated.
#[derive(Clone, Copy)]
struct Goal {
    /// As an owned value, and not only read.
    own: bool,
    /// The place that receives a function.
    to: Option<Use>,
    why: Reason,
    /// If not, parts of the value may have moved, because the caller only looks at its constructor.
    whole: bool,
}
const READ: Goal = Goal { own: false, to: None, why: Reason::Value, whole: true };
const OWN: Goal = Goal { own: true, ..READ };
impl Goal {
    fn to(self, to: Option<Use>) -> Goal {
        Goal { to, ..self }
    }
}

struct Known {
    clone: Name,
    rc: Name,
    bool: Ty,
}

struct Check<'a> {
    p: Program,
    names: &'a mut Names,
    facts: &'a Facts,
    known: Known,
    data: Fast<Name, u32>,
    defs: Fast<Name, u32>,
    contracts: Fast<(Name, Name), Passing>,
    /// For each definition and parameter, whether the definition owns the argument.
    owned: Vec<Vec<bool>>,
    uses: Vec<FnUse>,
    /// The convention for functions that pass through generic code, for each arity.
    generic: Vec<Use>,
    param_uses: Fast<(Name, u32), Use>,
    field_uses: Fast<(Name, Name, u32), Use>,
    result_uses: Fast<Name, Use>,
    let_uses: Fast<Expr, Use>,
    escaping: Fast<Expr, ()>,
    /// Nodes made here. Repeated passes have to see the same ones.
    splits: Fast<(Expr, Name), Expr>,
    lets: Fast<Expr, Expr>,
    copyable: Vec<Option<bool>>,
    changed: bool,
    errors: Vec<Error>,

    // The definition being checked.
    def: usize,
    file: FileId,
    paths: Paths,
    roots: Vec<Root>,
    bindings: Vec<Binding>,
    env: Vec<(Name, Bound)>,
    moved: Moved,
    /// The place of the innermost expression around the one being checked that has one.
    current: At,
}

impl<'a> Check<'a> {
    fn new(mut module: Module, names: &'a mut Names, facts: &'a Facts) -> Check<'a> {
        let bool = names.id("Bool");
        let known = Known { clone: names.id(CLONE), rc: names.id("Rc"), bool: module.types.data(bool, &[]) };
        let data = module.data.iter().enumerate().map(|(i, d)| (d.name, i as u32)).collect();
        let defs = module.defs.iter().enumerate().map(|(i, d)| (d.name, i as u32)).collect();
        let contracts = facts.params.iter().filter_map(|p| Some(((p.def, p.name), p.passing?))).collect();
        let mut p = Program::default();
        p.module = module;
        let mut c = Check {
            p, names, facts, known, data, defs, contracts,
            owned: vec![], uses: vec![], generic: vec![],
            param_uses: Fast::default(), field_uses: Fast::default(), result_uses: Fast::default(), let_uses: Fast::default(),
            escaping: Fast::default(), splits: Fast::default(), lets: Fast::default(),
            copyable: vec![], changed: false, errors: vec![],
            def: 0, file: 0, paths: Paths::default(), roots: vec![], bindings: vec![], env: vec![], moved: None, current: At::default(),
        };
        c.start();
        c
    }

    /// What the signatures say before the bodies are known.
    fn start(&mut self) {
        for i in 0..self.p.module.defs.len() {
            let (name, params, result) = { let d = &self.p.module.defs[i]; (d.name, d.params.clone(), d.result) };
            let file = self.facts.site(self.names, name).file;
            let mut owned = vec![];
            for (k, (n, t)) in params.into_iter().enumerate() {
                let written = self.contract(name, n);
                owned.push(matches!(written, Some(Passing::Own | Passing::OwnOnce)) && !self.is_copy(t));
                if self.arity(t) > 0 {
                    let once = matches!(written, Some(Passing::Once | Passing::OwnOnce));
                    let mut new = self.fn_use(file, t, written.is_some() && !once);
                    if written.is_some() {
                        // With a written word, callers depend on the signature alone.
                        (new.once, new.signed) = (once, true);
                    }
                    let id = self.new_use(new);
                    self.param_uses.insert((name, k as u32), id);
                }
            }
            self.owned.push(owned);
            if self.arity(result) > 0 {
                let mut new = self.fn_use(file, result, false);
                new.signed = !self.facts.unexported.contains_key(&name);
                let id = self.new_use(new);
                self.result_uses.insert(name, id);
            }
        }
        for i in 0..self.p.module.data.len() {
            let d = self.p.module.data[i].clone();
            let file = self.facts.site(self.names, d.name).file;
            for c in &d.constructors {
                for (k, (_, t)) in c.fields.iter().enumerate() {
                    if self.arity(*t) == 0 {
                        continue;
                    }
                    // The continuation of an effect tree returns the tree itself and runs at most once.
                    let continuation = matches!(self.p.module.types.get(self.result(*t)), Type::Data(n, _) if n == d.name);
                    // The runtime also calls these functions, so they always receive owned arguments.
                    let new = FnUse { fixed: true, ..FnUse::new(Some(file), !continuation, self.arity(*t), 0) };
                    let id = self.new_use(new);
                    self.field_uses.insert((d.name, c.name, k as u32), id);
                }
            }
        }
    }

    fn run(mut self) -> Checked {
        loop {
            self.changed = false;
            self.errors.clear();
            self.p.clear();
            for i in 0..self.p.module.defs.len() {
                self.body(i);
            }
            if !self.changed {
                break;
            }
        }
        let mut signatures = vec![];
        for i in 0..self.p.module.defs.len() {
            let d = self.p.module.defs[i].clone();
            let params = d.params.iter().enumerate().map(|(k, (n, t))| {
                let owned = self.owned[i][k];
                let once = self.param_uses.get(&(d.name, k as u32)).is_some_and(|u| !self.uses[*u as usize].many);
                let way = match (self.is_copy(*t), once, owned) {
                    (true, ..) => Passing::Copy,
                    (_, true, true) => Passing::OwnOnce,
                    (_, true, false) => Passing::Once,
                    (_, false, true) => Passing::Own,
                    (_, false, false) => Passing::Borrow,
                };
                (*n, way)
            });
            signatures.push(Signature { def: d.name, params: params.collect() });
        }
        Checked { program: self.p, errors: self.errors, signatures }
    }

    // Types

    fn arity(&self, mut t: Ty) -> usize {
        let mut n = 0;
        while let Type::Fun(_, r) = self.p.module.types.get(t) {
            n += 1;
            t = r;
        }
        n
    }
    fn result(&self, mut t: Ty) -> Ty {
        while let Type::Fun(_, r) = self.p.module.types.get(t) {
            t = r;
        }
        t
    }
    fn is_copy(&mut self, t: Ty) -> bool {
        if let Some(Some(known)) = self.copyable.get(t.0 as usize) {
            return *known;
        }
        let r = self.copies(t, &mut vec![]);
        self.copyable.resize(self.copyable.len().max(t.0 as usize + 1), None);
        self.copyable[t.0 as usize] = Some(r);
        r
    }
    fn copies(&mut self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        let Type::Data(name, args) = self.p.module.types.get(t) else { return matches!(t, Ty::UNIT | Ty::INT) };
        // A type that grows with every step is recursive, too.
        if seen.contains(&t) || seen.len() > 100 || name == self.known.rc {
            return false;
        }
        let Some(&d) = self.data.get(&name) else { return false };
        let d = &self.p.module.data[d as usize];
        let by: Vec<_> = d.params.iter().copied().zip(self.p.module.types.args(args).iter().copied()).collect();
        let fields: Vec<Ty> = d.constructors.iter().flat_map(|c| &c.fields).map(|f| f.1).collect();
        seen.push(t);
        let all = fields.into_iter().all(|f| {
            let f = self.p.module.types.substitute(f, &by);
            self.copies(f, seen)
        });
        seen.pop();
        all
    }
    /// Whether the type has no variables and no unknown parts.
    fn is_known(&self, t: Ty) -> bool {
        let types = &self.p.module.types;
        match types.get(t) {
            Type::Var(_) | Type::Any => false,
            Type::Data(_, args) => types.args(args).iter().all(|a| self.is_known(*a)),
            Type::Fun(a, b) => self.is_known(a) && self.is_known(b),
            _ => true,
        }
    }
    /// The substitution for the parameters of a definition or a type.
    fn by(&self, params: &[Name], args: Seq<Ty>) -> Vec<(Name, Ty)> {
        params.iter().copied().zip(self.p.module.type_args.get(args).iter().copied()).collect()
    }
    fn fields(&self, ind: Name, ctor: Name) -> &[(Name, Ty)] {
        let d = self.data.get(&ind).map(|d| &self.p.module.data[*d as usize]);
        d.and_then(|d| d.constructors.iter().find(|c| c.name == ctor)).map_or(&[], |c| &c.fields)
    }

    // What is known about functions

    fn new_use(&mut self, new: FnUse) -> Use {
        self.uses.push(new);
        self.uses.len() as Use - 1
    }
    fn generic(&mut self, arity: usize) -> Use {
        while self.generic.len() <= arity {
            let id = self.new_use(FnUse::new(None, true, self.generic.len(), 0));
            self.generic.push(id);
        }
        self.generic[arity]
    }
    fn contract(&self, def: Name, param: Name) -> Option<Passing> {
        let get = |d: Name| self.contracts.get(&(d, param)).copied();
        get(def).or_else(|| get(self.names.find(self.names.get(def).strip_suffix("_wf")?)?))
    }
    fn fn_use(&mut self, file: FileId, t: Ty, many: bool) -> FnUse {
        // A callback with a copyable result cannot keep its arguments, so it borrows them. One that turns any `A` into a
        // fixed type, as `A => String` does, has no use for keeping them.
        let result = self.result(t);
        let (copy, known) = (self.is_copy(result), self.is_known(result));
        let (mut lends, mut n, mut t) = (0, 0, t);
        while let Type::Fun(a, r) = self.p.module.types.get(t) {
            if n < 64 && (copy || known && matches!(self.p.module.types.get(a), Type::Var(_))) {
                lends |= 1 << n;
            }
            n += 1;
            t = r;
        }
        FnUse::new(Some(file), many, n, lends)
    }
    fn get(&self, u: Use) -> FnUse {
        self.uses[u as usize]
    }
    fn can_raise(&self, u: Use) -> bool {
        let u = self.get(u);
        !u.signed && u.file == Some(self.file)
    }
    fn make_many(&mut self, u: Use, name: Name, at: Option<Expr>) {
        if self.get(u).many {
        } else if self.get(u).once {
            let n = self.names.get(name);
            let message = format!("'{n}' is declared 'once', but it can be called more than once here");
            self.error(name, at, message, "Remove 'once', or restructure the code to need one call".into());
        } else if self.can_raise(u) {
            self.uses[u as usize].many = true;
            self.changed = true;
        } else {
            let message = format!("'{}' can be called only once", self.names.get(name));
            self.error(name, at, message, "Call it on a single path, or restructure the code to need one call".into());
        }
    }
    fn lend(&mut self, u: Use, i: usize) -> bool {
        let known = self.get(u);
        if i >= known.arity as usize {
            return false;
        }
        if known.lends(i) {
            return true;
        }
        if known.fixed || i >= 64 || !self.can_raise(u) {
            return false;
        }
        self.uses[u as usize].lends |= 1 << i;
        self.changed = true;
        true
    }

    // Places

    fn error(&mut self, variable: Name, at: Option<Expr>, message: String, hint: String) {
        let def = self.p.module.defs[self.def].name;
        if self.errors.iter().any(|e| e.def == def && e.variable == variable && e.message == message) {
            return;
        }
        let at = at.map(|v| self.p.module.at(v)).unwrap_or_default().or(self.current);
        self.errors.push(Error { def, variable, at, message, hint });
    }
    fn text(&self, n: Name) -> &str {
        self.names.get(n)
    }
    fn contains(&self, p: Place, other: Place) -> bool {
        p.root == other.root && self.paths.starts_with(other.path, p.path)
    }
    fn overlaps(&self, p: Place, q: Place) -> bool {
        p.root == q.root && self.paths.overlap(p.path, q.path)
    }
    fn moved(&self) -> &[(Place, Why)] {
        self.moved.as_ref().map_or(&[], |m| m)
    }
    fn mark(&mut self, places: impl IntoIterator<Item = (Place, Why)>) {
        if let Some(moved) = &mut self.moved {
            let moved = Rc::make_mut(moved);
            for (p, why) in places {
                match moved.iter_mut().find(|m| m.0 == p) {
                    Some(old) => old.1 = why,
                    None => moved.push((p, why)),
                }
            }
        }
    }
    fn mark_moved(&mut self, b: Bound, why: Why) {
        let places = self.bindings[b as usize].places.clone();
        self.mark(places.into_iter().map(|p| (p, why)));
    }
    fn var(&mut self, name: Name, ty: Ty) -> Var {
        self.p.vars.push(Variable { name, ty, detached: false });
        Var(self.p.vars.len() as u32 - 1)
    }
    fn binding(&mut self, name: Name, ty: Ty, places: Vec<Place>, used: Option<Use>) -> Bound {
        let (copy, cell) = (self.is_copy(ty), self.var(name, ty));
        self.bindings.push(Binding { name, ty, places, used, copy, cell });
        self.bindings.len() as Bound - 1
    }
    fn root(&mut self, root: Root) -> Place {
        self.roots.push(root);
        Place { root: self.roots.len() as u32 - 1, path: HERE, shared: false }
    }
    fn fresh(&mut self, name: Name, ty: Ty, origin: Origin, used: Option<Use>) -> Bound {
        let place = self.root(Root { name, origin, closure: None, holds: vec![] });
        self.binding(name, ty, vec![place], used)
    }
    fn b(&self, b: Bound) -> &Binding {
        &self.bindings[b as usize]
    }
    fn lookup(&self, name: Name) -> Option<Bound> {
        self.env.iter().rev().find(|v| v.0 == name).map(|v| v.1)
    }

    /// Copyable values stay usable after the value around them is gone.
    fn detach(&mut self, copies: &[Bound]) {
        for &b in copies {
            let b = self.b(b);
            if b.places.iter().any(|p| self.moved().iter().any(|m| self.contains(m.0, *p))) {
                let cell = b.cell;
                self.p.vars[cell.0 as usize].detached = true;
            }
        }
    }
    fn find(&self, p: Place, whole: bool) -> Option<Why> {
        if self.moved().is_empty() {
            return None;
        }
        let here = self.moved().iter().find(|(q, _)| self.contains(*q, p) || whole && self.contains(p, *q));
        here.map(|m| m.1).or_else(|| self.roots[p.root as usize].holds.iter().find_map(|h| self.find(*h, true)))
    }
    fn advice(&self, why: Why, otherwise: String) -> String {
        // A `clone` inside the function comes too late, because the function already owns the original.
        if why.how != Reason::Captured {
            return otherwise;
        }
        let x = self.text(why.by);
        format!("Write 'val copy = {x}.clone' before the inner function that uses '{x}', and use 'copy' inside it")
    }
    /// Whether `b` still has its value. A `match` needs the constructor but not every field.
    fn usable(&mut self, v: Expr, b: Bound, whole: bool) -> bool {
        let Some(why) = self.b(b).places.iter().find_map(|p| self.find(*p, whole)) else { return true };
        let name = self.b(b).name;
        match why.how {
            Reason::Argument(u, i) if self.lend(u, i as usize) => (),
            Reason::Called(u) => self.make_many(u, name, Some(v)),
            _ => {
                let (n, by) = (self.text(name), self.text(why.by));
                // `by_fields` names the field `a` of `t` as `t.a`.
                let message = if why.by == name || n.strip_suffix(by).is_some_and(|n| n.ends_with('.')) {
                    format!("'{n}' is used after it was moved")
                } else {
                    format!("'{n}' is used after '{by}', which shares data with it, was moved")
                };
                let hint = format!("Write '{by}.clone' where it is moved, or use '{n}' before that point");
                let hint = self.advice(why, hint);
                self.error(name, Some(v), message, hint);
            }
        }
        false
    }
    fn take(&mut self, v: Expr, b: Bound, why: Why) {
        let name = self.b(b).name;
        for p in self.b(b).places.clone() {
            let n = self.text(name);
            if p.shared {
                let message = format!("'{n}' is shared and cannot be moved out");
                let hint = format!("Write '{n}.clone' to take a copy");
                self.error(name, Some(v), message, hint);
            }
            let root = &self.roots[p.root as usize];
            let (closure, root_name) = (root.closure, root.name);
            match root.origin {
                Origin::Param(i) if !self.owned[self.def][i as usize] => {
                    match self.contract(self.p.module.defs[self.def].name, root_name) {
                        Some(way @ (Passing::Borrow | Passing::Once)) => {
                            let (n, whole, word) = (self.text(name), self.text(root_name), way.word());
                            let message = if name == root_name {
                                format!("'{n}' is declared '{word}' and cannot be kept")
                            } else {
                                format!("'{n}' is a part of '{whole}', which is declared '{word}' and cannot be kept")
                            };
                            let hint = format!("Write '{n}.clone' to keep a copy, or declare '{whole}' as 'own'");
                            self.error(name, Some(v), message, hint);
                        }
                        _ => {
                            self.owned[self.def][i as usize] = true;
                            self.changed = true;
                        }
                    }
                }
                Origin::Lent => {
                    let n = self.text(name);
                    let message = format!("'{n}' is only lent to this function and cannot be kept");
                    let hint = format!("Write '{n}.clone' to keep a copy");
                    self.error(name, Some(v), message, hint);
                }
                _ => (),
            }
            if let Some(k) = closure
                && self.escaping.insert(k, ()).is_none()
            {
                self.changed = true;
            }
        }
        self.mark_moved(b, why);
    }
    fn variable(&mut self, v: Expr, b: Bound, own: bool, why: Reason, whole: bool) -> Res {
        let &Binding { name, ty, used, copy, cell, .. } = self.b(b);
        if copy {
            self.detach(&[b]);
            let code = self.p.add(Code::Use(cell, How::Copy));
            return Res { used, copies: vec![b], ..Res::new(ty, code) };
        }
        if self.usable(v, b, whole) && own {
            self.take(v, b, Why { by: name, how: why });
        }
        let code = self.p.add(Code::Use(cell, if own { How::Move } else { How::Borrow }));
        Res { used, places: if own { vec![] } else { vec![(v, b)] }, ..Res::new(ty, code) }
    }
    /// The values lent to a call must still be there when the call starts.
    fn held(&mut self, places: &[(Expr, Bound)], copies: &[Bound]) {
        for (v, b) in places {
            self.usable(*v, *b, true);
        }
        self.detach(copies);
    }

    // Expressions

    fn body(&mut self, i: usize) {
        let d = self.p.module.defs[i].clone();
        (self.def, self.file) = (i, self.facts.site(self.names, d.name).file);
        self.paths = Paths::default();
        self.roots.clear();
        self.bindings.clear();
        self.env.clear();
        self.moved = Some(Rc::default());
        self.current = At::default();
        let mut cells = vec![];
        for (k, (n, t)) in d.params.iter().enumerate() {
            let used = self.param_uses.get(&(d.name, k as u32)).copied();
            let b = self.fresh(*n, *t, Origin::Param(k as u32), used);
            self.env.push((*n, b));
            cells.push(self.b(b).cell);
        }
        let body = if d.name == self.known.clone {
            let value = self.p.add(Code::Use(cells[0], How::Borrow));
            self.p.add(Code::Clone(value))
        } else {
            let to = self.result_uses.get(&d.name).copied();
            self.expr(d.body, OWN.to(to)).code
        };
        let params = cells.into_iter().zip(self.owned[i].iter().copied()).collect();
        self.p.defs.push(OwnedDef { name: d.name, params, result: d.result, body });
    }

    /// Operands are only read, after all of them were computed.
    fn operands(&mut self, args: Seq<Expr>) -> Seq<Arg> {
        let (mut places, mut copies, mut codes) = (vec![], vec![], vec![]);
        for (a, index) in self.in_order(args) {
            let r = self.expr(a, READ);
            places.extend(r.places);
            copies.extend(r.copies);
            codes.push(Arg { code: r.code, index, flag: false });
        }
        self.held(&places, &copies);
        self.p.args.add(codes)
    }

    /// Every promise that the destination needs must hold for the function that arrives.
    fn flows(&mut self, from: Use, to: Use, name: Name, at: Expr) {
        if self.get(to).many {
            self.make_many(from, name, Some(at));
        }
        for i in 0..self.get(to).arity as usize {
            if self.get(to).lends(i) && i < self.get(from).arity as usize && !self.get(from).lends(i) && !self.lend(from, i) {
                let message = format!("'{}' keeps its argument, but here the argument is only lent", self.text(name));
                self.error(name, Some(at), message, "Wrap it in a closure that clones the argument".into());
            }
        }
    }

    fn expr(&mut self, e: Expr, goal: Goal) -> Res {
        let outer = self.current;
        self.current = self.p.module.at(e).or(outer);
        let r = self.node(e, goal);
        self.p.locate(r.code, self.current);
        self.current = outer;
        r
    }

    fn node(&mut self, e: Expr, goal: Goal) -> Res {
        let node = self.p.module.get(e);
        match node {
            Node::Unit => self.literal(Ty::UNIT, e),
            Node::Int(_) | Node::BigInt(_) => self.literal(Ty::INT, e),
            Node::Text(_) => self.literal(Ty::STRING, e),
            Node::IntOp(op, args) => {
                let args = self.operands(args);
                let code = self.p.add(Code::Int(op, args));
                Res::new(if matches!(op, IntOp::Eq | IntOp::Le | IntOp::Lt) { self.known.bool } else { Ty::INT }, code)
            }
            Node::TextOp(op, args) => {
                let args = self.operands(args);
                let code = self.p.add(Code::Text(op, args));
                let ty = match op {
                    TextOp::Len | TextOp::ToInt | TextOp::IndexOf | TextOp::CodeAt => Ty::INT,
                    TextOp::Eq | TextOp::Contains | TextOp::IsInt | TextOp::StartsWith => self.known.bool,
                    _ => Ty::STRING,
                };
                Res::new(ty, code)
            }
            Node::Unreachable(reason) => {
                self.moved = None;
                let code = self.p.add(Code::Fail(reason));
                Res::new(Ty::ANY, code)
            }
            Node::Var(n) => match self.lookup(n) {
                Some(b) => {
                    let r = self.variable(e, b, goal.own, goal.why, goal.whole);
                    if let (Some(from), Some(to)) = (self.b(b).used, goal.to)
                        && self.arity(self.b(b).ty) > 0
                    {
                        self.flows(from, to, n, e);
                    }
                    r
                }
                None => self.constant(n, Seq::default(), &[], goal.to),
            },
            Node::Const(n, types) => self.constant(n, types, &[], goal.to),
            Node::Ctor { ind, ctor, types, args } => {
                let mut codes = Vec::with_capacity(args.len());
                for (a, index) in self.in_order(args) {
                    let used = match self.field_uses.get(&(ind, ctor, index)) {
                        Some(u) => Some(*u),
                        None if self.fields(ind, ctor).get(index as usize).is_none_or(|f| self.arity(f.1) == 0) => Some(self.generic(8)),
                        None => None,
                    };
                    codes.push(Arg { code: self.expr(a, OWN.to(used)).code, index, flag: false });
                }
                let args = self.p.args.add(codes);
                let code = self.p.add(Code::Construct { ind, ctor, args });
                let types = self.p.module.type_args.get(types).to_vec();
                Res::new(self.p.module.types.data(ind, &types), code)
            }
            Node::Lam(..) => match if goal.own { self.by_fields(e) } else { None } {
                Some(apart) => self.expr(apart, Goal { whole: true, ..goal }),
                None => {
                    let to = goal.to.unwrap_or_else(|| self.generic(8));
                    self.closure(e, goal.own, to).0
                }
            },
            Node::App(..) => self.call(e, goal.to),
            Node::Let(n, value, body) => self.let_in(n, value, body, goal),
            Node::Match(ind, value, branches) => self.match_on(ind, value, branches, goal),
        }
    }
    fn literal(&mut self, ty: Ty, e: Expr) -> Res {
        let code = self.p.add(Code::Literal(e));
        Res::new(ty, code)
    }

    fn let_in(&mut self, n: Name, value: Expr, body: Expr, goal: Goal) -> Res {
        let (b, code, alias) = if let Node::Lam(..) = self.p.module.get(value) {
            let used = self.let_use(value, |c| {
                let t = c.lam_type(value);
                c.fn_use(c.file, t, false)
            });
            let escapes = self.escaping.contains_key(&value);
            let (r, captured) = self.closure(value, escapes, used);
            let escapes = self.escaping.contains_key(&value);
            let holds = if escapes { vec![] } else { captured.iter().flat_map(|c| self.b(c.1).places.iter().copied()).collect() };
            let place = self.root(Root { name: n, origin: Origin::Local, closure: Some(value), holds });
            (self.binding(n, r.ty, vec![place], Some(used)), r.code, !escapes)
        } else {
            // Naming a value moves it only if the new name is moved later.
            let r = self.read(value, true);
            if r.places.is_empty() {
                (self.fresh(n, r.ty, Origin::Local, r.used), r.code, false)
            } else {
                let places = r.places.iter().flat_map(|p| self.b(p.1).places.iter().copied()).collect();
                (self.binding(n, r.ty, places, r.used), r.code, true)
            }
        };
        self.env.push((n, b));
        let mut r = self.expr(body, goal);
        self.env.pop();
        r.code = self.p.add(Code::Let { var: self.b(b).cell, value: code, alias, body: r.code });
        r
    }

    fn match_on(&mut self, ind: Name, value: Expr, branches: Seq<Branch>, goal: Goal) -> Res {
        let variable = if let Node::Var(n) = self.p.module.get(value) { self.lookup(n) } else { None };
        let s = match variable {
            Some(b) => {
                let &Binding { ty, used, copy, cell, .. } = self.b(b);
                // After an error the fields count as present, so that one mistake is reported once.
                if copy {
                    self.detach(&[b]);
                }
                let code = self.p.add(Code::Use(cell, if copy { How::Copy } else { How::Borrow }));
                let places = if copy || self.usable(value, b, false) { vec![(value, b)] } else { vec![] };
                Res { places, used, ..Res::new(ty, code) }
            }
            None => self.read(value, false),
        };
        let by: Vec<(Name, Ty)> = match (self.data.get(&ind), self.p.module.types.get(s.ty)) {
            (Some(&d), Type::Data(_, args)) => {
                let params = &self.p.module.data[d as usize].params;
                params.iter().copied().zip(self.p.module.types.args(args).iter().copied()).collect()
            }
            _ => vec![],
        };
        let before = self.moved.clone();
        let parents: Vec<Place> = if s.places.is_empty() {
            vec![self.root(Root { name: sym::EMPTY, origin: Origin::Local, closure: None, holds: vec![] })]
        } else {
            s.places.iter().flat_map(|p| self.b(p.1).places.iter().copied()).collect()
        };
        let shared = ind == self.known.rc;
        let mut after: Moved = None;
        let mut all = Res::new(Ty::ANY, s.code);
        let mut cases = Vec::with_capacity(branches.len());
        for i in branches.iter() {
            let Branch { ctor, fields, body } = self.p.module.branches.at(i);
            self.moved = before.clone();
            let height = self.env.len();
            for (k, at) in fields.iter().enumerate() {
                let n = self.p.module.names.at(at);
                if n == sym::WILD {
                    continue;
                }
                let t = self.fields(ind, ctor).get(k).map(|f| f.1);
                let t = t.map_or(Ty::ANY, |t| self.p.module.types.substitute(t, &by));
                let places = parents.iter().map(|p| Place { path: self.paths.field(p.path, ctor, k as u32), shared: p.shared || shared, ..*p });
                let places = places.collect();
                let arity = self.arity(t);
                let used = match self.field_uses.get(&(ind, ctor, k as u32)) {
                    Some(u) => Some(*u),
                    None => (arity > 0).then(|| self.generic(arity)),
                };
                let b = self.binding(n, t, places, used);
                self.env.push((n, b));
            }
            let r = self.expr(body, goal);
            let bound = &self.env[height..];
            let cells: Vec<_> = self.p.module.names.get(fields).iter().map(|n| bound.iter().find(|v| v.0 == *n).map(|v| self.b(v.1).cell)).collect();
            self.env.truncate(height);
            cases.push(Case { ctor, fields: self.p.fields.add(cells), body: r.code });
            if self.moved.is_some() {
                if all.ty == Ty::ANY {
                    all.ty = r.ty;
                }
                all.used = all.used.or(r.used);
            }
            all.places.extend(r.places);
            all.copies.extend(r.copies);
            let end = self.moved.take();
            after = match (after, end) {
                (Some(a), Some(b)) => Some(join(a, b)),
                (a, b) => a.or(b),
            };
        }
        self.moved = after;
        let cases = self.p.cases.add(cases);
        all.code = self.p.add(Code::Match { ind, value: s.code, cases });
        all
    }

    /// Reads a value. If one branch consumes what another branch would only lend, the result has to be an owned value in
    /// both.
    fn read(&mut self, e: Expr, whole: bool) -> Res {
        let before = self.moved.clone();
        let r = self.expr(e, Goal { whole, ..READ });
        let old: &[_] = before.as_ref().map_or(&[], |m| m);
        let gone = |p: Place| self.moved().iter().any(|(q, _)| self.overlaps(*q, p) && !old.iter().any(|(o, _)| self.contains(*o, *q)));
        if !r.places.iter().any(|(_, b)| self.b(*b).places.iter().any(|p| gone(*p))) {
            return r;
        }
        self.moved = before;
        self.expr(e, OWN)
    }

    fn lam_type(&mut self, e: Expr) -> Ty {
        let Node::Lam(_, t, body) = self.p.module.get(e) else { return Ty::ANY };
        let r = self.lam_type(body);
        self.p.module.types.fun(t, r)
    }
    fn let_use(&mut self, lam: Expr, make: impl FnOnce(&mut Self) -> FnUse) -> Use {
        if let Some(u) = self.let_uses.get(&lam) {
            return *u;
        }
        let new = make(self);
        let u = self.new_use(new);
        self.let_uses.insert(lam, u);
        u
    }

    /// A function that is kept takes the variables that it names. If a part of one has moved, but the function only uses
    /// other fields, it takes these instead: `x => f(o.b)` becomes `o match { case Mk(_, b) => (x => f(b)) }`.
    fn by_fields(&mut self, lam: Expr) -> Option<Expr> {
        if self.moved().is_empty() {
            return None;
        }
        let n = self.free(lam).into_iter().map(|v| v.0).find(|&n| {
            let Some(b) = self.lookup(n) else { return false };
            let b = self.b(b);
            !b.copy
                && self.shape(b.ty).is_some()
                && b.places.iter().any(|p| self.find(*p, true).is_some())
                && b.places.iter().all(|p| self.find(*p, false).is_none())
                && self.taken_apart(lam, n)
        })?;
        if let Some(e) = self.splits.get(&(lam, n)) {
            return Some(*e);
        }
        let (ind, c) = self.shape(self.b(self.lookup(n)?).ty)?;
        let (ctor, fields) = { let c = &self.p.module.data[c as usize].constructors[0]; (c.name, c.fields.clone()) };
        let fields: Vec<Name> = fields.iter().map(|f| self.names.id(&format!("{}.{}", self.names.get(n), self.names.get(f.0)))).collect();
        let body = self.with_fields(lam, n, &fields, &[]);
        let used = self.free(body);
        let bound: Vec<Name> = fields.into_iter().map(|f| if used.iter().any(|u| u.0 == f) { f } else { sym::WILD }).collect();
        let m = &mut self.p.module;
        let branch = Branch { ctor, fields: m.names.add(bound), body };
        let value = m.add(Node::Var(n), At::default());
        let branches = m.branches.add([branch]);
        let e = m.add(Node::Match(ind, value, branches), At::default());
        self.splits.insert((lam, n), e);
        Some(e)
    }
    /// The name and the number of a type with exactly one constructor.
    fn shape(&self, t: Ty) -> Option<(Name, u32)> {
        let Type::Data(ind, _) = self.p.module.types.get(t) else { return None };
        let d = *self.data.get(&ind)?;
        (self.p.module.data[d as usize].constructors.len() == 1).then_some((ind, d))
    }

    /// `used` tells how often the closure runs and whether its arguments are lent. Also returns what a closure that does
    /// not escape refers to.
    fn closure(&mut self, lam: Expr, escapes: bool, used: Use) -> (Res, Vec<(Expr, Bound)>) {
        let (height, first_root) = (self.env.len(), self.roots.len() as u32);
        let limit = self.get(used).arity.max(1) as usize;
        let (mut params, mut body) = (vec![], lam);
        while params.len() < limit
            && let Node::Lam(n, t, b) = self.p.module.get(body)
        {
            params.push((n, t));
            body = b;
        }
        for (i, (n, t)) in params.iter().enumerate() {
            let origin = if self.get(used).lends(i) { Origin::Lent } else { Origin::Local };
            let arity = self.arity(*t);
            let generic = (arity > 0).then(|| self.generic(arity));
            let b = self.fresh(*n, *t, origin, generic);
            self.env.push((*n, b));
        }
        let cells: Vec<_> = params
            .iter()
            .map(|p| {
                let b = self.b(self.lookup(p.0).expect("a parameter"));
                (b.cell, self.roots[b.places[0].root as usize].origin == Origin::Lent)
            })
            .collect();
        let before = self.moved.clone();
        let to = matches!(self.p.module.get(body), Node::Lam(..)).then(|| self.generic(8));
        let r = self.expr(body, OWN.to(to));
        self.env.truncate(height);
        // Only what existed outside of the closure.
        let old: &[_] = before.as_ref().map_or(&[], |m| m);
        let new = self.moved().iter().filter(|(p, _)| p.root < first_root && !old.iter().any(|(o, _)| self.contains(*o, *p)));
        let gone: Vec<(Place, Why)> = new.copied().collect();
        self.moved = before;
        let mut seen = vec![];
        let (mut copies, mut captured) = (vec![], vec![]);
        for (n, v) in self.free(lam) {
            if let Some(b) = self.lookup(n)
                && !seen.contains(&b)
            {
                seen.push(b);
                if self.b(b).copy { copies.push(b) } else { captured.push((v, b)) }
            }
        }
        self.detach(&copies);
        let taken = |c: &Self, b: Bound| -> Vec<(Place, Why)> {
            gone.iter().filter(|(p, _)| c.b(b).places.iter().any(|q| c.overlaps(*q, *p))).copied().collect()
        };
        for &(v, b) in &captured {
            let taken = taken(self, b);
            if self.get(used).many {
                for (_, why) in &taken {
                    match why.how {
                        Reason::Called(u) => self.make_many(u, self.b(b).name, Some(v)),
                        Reason::Argument(u, i) if self.lend(u, i as usize) => (),
                        _ => {
                            let by = self.text(why.by);
                            let message = format!("'{by}' is moved out of a function that can run more than once");
                            let hint = self.advice(*why, format!("Write '{by}.clone' inside the function"));
                            self.error(why.by, Some(v), message, hint);
                        }
                    }
                }
            }
            if escapes {
                self.variable(v, b, true, Reason::Captured, true);
            } else if taken.is_empty() {
                self.variable(v, b, false, Reason::Value, true);
            } else if self.b(b).places.iter().all(|p| !self.moved().iter().any(|(q, _)| self.overlaps(*q, *p))) || self.usable(v, b, true) {
                self.mark(taken);
            }
        }
        let ty = params.iter().rev().fold(r.ty, |t, p| self.p.module.types.fun(p.1, t));
        // A closure that takes only a field of a variable reaches it through a borrow.
        let all_gone = |b: Bound| self.b(b).places.iter().any(|p| gone.iter().any(|(q, _)| self.contains(*q, *p)));
        let how = |b: Bound| if escapes || all_gone(b) { How::Move } else { How::Borrow };
        let captures: Vec<_> =
            copies.iter().map(|b| (self.b(*b).cell, How::Copy)).chain(captured.iter().map(|c| (self.b(c.1).cell, how(c.1)))).collect();
        if escapes {
            captured.clear();
        } else {
            captured.retain(|c| taken(self, c.1).is_empty());
        }
        let (params, captures) = (self.p.params.add(cells), self.p.captures.add(captures));
        let code = self.p.add(Code::Closure(Closure { params, captures, body: r.code, escapes }));
        (Res { places: captured.clone(), used: Some(used), ..Res::new(ty, code) }, captured)
    }

    fn call(&mut self, app: Expr, to: Option<Use>) -> Res {
        let (mut head, mut args) = (app, vec![]);
        while let Node::App(f, a) = self.p.module.get(head) {
            args.push(a);
            head = f;
        }
        args.reverse();
        match self.p.module.get(head) {
            Node::Const(n, _) if n == self.known.clone && args.len() == 1 => {
                let r = self.expr(args[0], READ);
                // A copy of a function runs as often as the original.
                let code = self.p.add(Code::Clone(r.code));
                Res { used: r.used, ..Res::new(r.ty, code) }
            }
            Node::Const(n, types) => self.constant(n, types, &args, to),
            Node::Var(n) if self.lookup(n).is_none() => self.constant(n, Seq::default(), &args, to),
            // `x |> (y => e)` names `x` without moving it.
            Node::Lam(n, _, body) if !args[1..].iter().any(|a| self.p.module.mentions(*a, n)) => {
                let e = match self.lets.get(&app) {
                    Some(e) => *e,
                    None => {
                        let m = &mut self.p.module;
                        let body = args[1..].iter().fold(body, |f, a| m.add(Node::App(f, *a), At::default()));
                        let e = m.add(Node::Let(n, args[0], body), At::default());
                        self.lets.insert(app, e);
                        e
                    }
                };
                self.expr(e, OWN.to(to))
            }
            _ => self.apply(head, &args),
        }
    }

    /// Calls a function value.
    fn apply(&mut self, f: Expr, args: &[Expr]) -> Res {
        if let Node::Lam(..) = self.p.module.get(f) {
            // The name of a parameter also occurs in a later argument.
            let used = self.let_use(f, |c| FnUse::new(Some(c.file), false, args.len(), 0));
            let (r, places) = self.closure(f, false, used);
            let args1 = self.arguments(args, used, &places);
            let code = self.p.add(Code::Apply(r.code, args1));
            return Res::new(self.peel(r.ty, args.len()), code);
        }
        let r = self.expr(f, READ);
        let used = r.used.unwrap_or_else(|| self.generic(args.len()));
        let args1 = self.arguments(args, used, &r.places);
        let code = self.p.add(Code::Apply(r.code, args1));
        for &(v, b) in &r.places {
            if self.get(used).many {
                continue;
            }
            let root = |p: &Place| &self.roots[p.root as usize];
            let places = &self.b(b).places;
            // The caller keeps a parameter that is only called, even if it can run just once.
            let whole = places.iter().all(|p| p.path == HERE && (root(p).closure.is_some() || matches!(root(p).origin, Origin::Param(_))));
            // A function inside a value that stays with the caller must survive the call.
            let def = self.p.module.defs[self.def].name;
            let stays = places.iter().any(|p| match root(p).origin {
                Origin::Param(_) => self.contract(def, root(p).name) == Some(Passing::Borrow),
                Origin::Lent => true,
                Origin::Local => false,
            });
            let name = self.b(b).name;
            let why = Why { by: name, how: Reason::Called(used) };
            if !whole && stays {
                self.make_many(used, name, Some(v));
            } else {
                if whole {
                    self.mark_moved(b, why);
                } else {
                    self.take(v, b, why);
                }
                self.p.spends.insert(r.code, ());
            }
        }
        Res::new(self.peel(r.ty, args.len()), code)
    }

    fn arguments(&mut self, args: &[Expr], used: Use, function: &[(Expr, Bound)]) -> Seq<Arg> {
        let (mut places, mut copies, mut codes) = (function.to_vec(), vec![], vec![]);
        for (a, index) in self.order(args) {
            let lent = self.get(used).lends(index as usize);
            let to = Some(self.generic(8));
            let r = self.expr(a, Goal { own: !lent, to, why: Reason::Argument(used, index), whole: true });
            places.extend(r.places);
            if lent {
                copies.extend(r.copies);
            }
            codes.push(Arg { code: r.code, index, flag: lent });
        }
        self.held(&places, &copies);
        self.p.args.add(codes)
    }
    fn peel(&self, mut t: Ty, n: usize) -> Ty {
        for _ in 0..n {
            let Type::Fun(_, r) = self.p.module.types.get(t) else { return Ty::ANY };
            t = r;
        }
        t
    }

    /// Calls or mentions a definition. Missing arguments make a closure that keeps the others.
    fn constant(&mut self, n: Name, types: Seq<Ty>, args: &[Expr], to: Option<Use>) -> Res {
        let generic = self.generic(8);
        let Some(&callee) = self.defs.get(&n) else {
            for a in args {
                self.expr(*a, OWN.to(Some(generic)));
            }
            let reason = format!("'{}' has no run-time definition", self.text(n));
            let reason = self.names.id(&reason);
            let code = self.p.add(Code::Fail(reason));
            return Res::new(Ty::ANY, code);
        };
        let callee = callee as usize;
        let (count, result) = { let d = &self.p.module.defs[callee]; (d.params.len(), d.result) };
        let by = self.by(&self.p.module.defs[callee].type_params, types);
        let (direct, extra) = args.split_at(count.min(args.len()));
        let partial = direct.len() < count;
        let param = |c: &mut Self, i: usize| {
            let t = c.p.module.defs[callee].params[i].1;
            c.p.module.types.substitute(t, &by)
        };
        let (mut calls, mut places, mut copies, mut codes) = (vec![], vec![], vec![], vec![]);
        for (a, index) in self.order(direct) {
            let i = index as usize;
            let own = self.owned[callee][i];
            if partial && own && to.is_some_and(|u| self.get(u).many) {
                let t = param(self, i);
                if !self.is_copy(t) {
                    let name = self.text(n);
                    let message = format!("'{name}' keeps its argument, but the function built here can run more than once");
                    let hint = format!("Keep a clone of the argument inside '{name}', or write a closure that clones it");
                    self.error(n, None, message, hint);
                }
            }
            let used = self.param_uses.get(&(n, index)).copied();
            let r = self.expr(a, Goal { own: own || partial, ..READ }.to(used.or(Some(generic))));
            // Lending a function to a callee that calls it uses up its one call.
            if let Some(dest) = used {
                for &(v, b) in &r.places {
                    if let Some(from) = self.b(b).used
                        && !self.get(dest).many
                        && !self.get(from).many
                    {
                        calls.push((v, b, from, r.code));
                    }
                }
            }
            places.extend(r.places);
            if !own {
                copies.extend(r.copies);
            }
            codes.push(Arg { code: r.code, index, flag: own });
        }
        if partial {
            for i in direct.len()..count {
                if to.is_some_and(|u| self.get(u).lends(i - direct.len())) && self.owned[callee][i] {
                    let t = param(self, i);
                    if !self.is_copy(t) {
                        let message = format!("'{}' keeps its argument, but here the argument is only lent", self.text(n));
                        self.error(n, None, message, "Write a closure that clones the argument".into());
                    }
                }
            }
            let mut ty = self.p.module.types.substitute(result, &by);
            for i in (direct.len()..count).rev() {
                let t = param(self, i);
                ty = self.p.module.types.fun(t, ty);
            }
            let args = self.p.args.add(codes);
            let code = self.p.add(Code::Partial(n, args));
            return Res { used: to, ..Res::new(ty, code) };
        }
        self.held(&places, &copies);
        for (v, b, from, code) in calls {
            if self.usable(v, b, true) {
                self.mark_moved(b, Why { by: self.b(b).name, how: Reason::Called(from) });
                self.p.spends.insert(code, ());
            }
        }
        let mut rest = vec![];
        for (i, a) in extra.iter().enumerate() {
            rest.push(Arg { code: self.expr(*a, OWN.to(Some(generic))).code, index: i as u32, flag: false });
        }
        let args = self.p.args.add(codes);
        let mut code = self.p.add(Code::Call(n, args));
        if !rest.is_empty() {
            let rest = self.p.args.add(rest);
            code = self.p.add(Code::Apply(code, rest));
        }
        let ty = self.p.module.types.substitute(result, &by);
        let ty = self.peel(ty, extra.len());
        let arity = self.arity(ty);
        let used = if extra.is_empty() { self.result_uses.get(&n).copied() } else { None };
        if let (Some(from), Some(to)) = (used, to)
            && arity > 0
            && self.get(to).many
            && !self.get(from).many
        {
            if self.can_raise(from) {
                self.uses[from as usize].many = true;
                self.changed = true;
            } else {
                let message = format!("The function that '{}' returns can be called only once", self.text(n));
                self.error(n, None, message, "Call it on a single path".into());
            }
        }
        Res { used: used.or_else(|| (arity > 0).then(|| self.generic(arity))), ..Res::new(ty, code) }
    }

    // Syntax

    fn in_order(&self, args: Seq<Expr>) -> Vec<(Expr, u32)> {
        self.order(self.p.module.exprs.get(args))
    }
    /// Arguments in evaluation order. Expressions have no effects, so native code may run `length(xs)` in
    /// `f(xs, length(xs))` before it hands over `xs`. Arguments that only read come first. Fields come before whole
    /// variables for the same reason.
    fn order(&self, args: &[Expr]) -> Vec<(Expr, u32)> {
        let mut all: Vec<_> = args.iter().enumerate().map(|(i, a)| (*a, i as u32)).collect();
        if all.len() > 1 {
            all.sort_by_cached_key(|a| self.rank(a.0));
        }
        all
    }
    fn rank(&self, e: Expr) -> u32 {
        let m = &self.p.module;
        match m.get(e) {
            Node::Var(_) => 3,
            Node::Match(_, s, bs) if matches!(m.branches.get(bs), [b] if matches!(m.get(b.body), Node::Var(_))) => self.rank(s).min(2),
            _ => !self.reads(e) as u32,
        }
    }
    /// Whether every variable in `e` is only an operand or the source of a clone.
    fn reads(&self, e: Expr) -> bool {
        let m = &self.p.module;
        let is_var = |a: Expr| matches!(m.get(a), Node::Var(_));
        match m.get(e) {
            Node::Var(_) | Node::Lam(..) | Node::Let(..) | Node::Match(..) => false,
            Node::App(f, a) => {
                matches!(m.get(f), Node::Const(c, _) if c == self.known.clone) && is_var(a) || self.reads(f) && self.reads(a)
            }
            Node::Ctor { args, .. } => m.exprs.get(args).iter().all(|a| self.reads(*a)),
            Node::IntOp(_, args) | Node::TextOp(_, args) => m.exprs.get(args).iter().all(|a| is_var(*a) || self.reads(*a)),
            _ => true,
        }
    }
    /// Whether `e` uses the variable `n` only to read its fields.
    fn taken_apart(&self, e: Expr, n: Name) -> bool {
        let m = &self.p.module;
        let inside = |b: &Branch| m.names.get(b.fields).contains(&n) || self.taken_apart(b.body, n);
        match m.get(e) {
            Node::Var(v) => v != n,
            Node::Match(_, s, bs) if m.get(s) == Node::Var(n) && bs.len() == 1 => inside(&m.branches.get(bs)[0]),
            Node::Match(_, s, bs) => self.taken_apart(s, n) && m.branches.get(bs).iter().all(inside),
            Node::Lam(v, _, b) => v == n || self.taken_apart(b, n),
            Node::Let(v, value, b) => self.taken_apart(value, n) && (v == n || self.taken_apart(b, n)),
            Node::App(f, a) => self.taken_apart(f, n) && self.taken_apart(a, n),
            Node::Ctor { args, .. } | Node::IntOp(_, args) | Node::TextOp(_, args) => {
                m.exprs.get(args).iter().all(|a| self.taken_apart(*a, n))
            }
            _ => true,
        }
    }
    /// Replaces each `match` on `n` by its body, in which the fields have the names in `fields`. `names` has the new names
    /// of variables. Below a binder with the name `n`, that is `n` itself.
    fn with_fields(&mut self, e: Expr, n: Name, fields: &[Name], names: &[(Name, Name)]) -> Expr {
        let without = |bound: &[Name]| -> Vec<(Name, Name)> {
            let mut left: Vec<_> = names.iter().copied().filter(|v| !bound.contains(&v.0)).collect();
            if bound.contains(&n) {
                left.push((n, n));
            }
            left
        };
        let at = self.p.module.at(e);
        let node = self.p.module.get(e);
        let new = match node {
            Node::Var(v) => match names.iter().find(|m| m.0 == v) {
                Some(new) => Node::Var(new.1),
                None => return e,
            },
            Node::Match(_, s, bs) if bs.len() == 1 && self.p.module.get(s) == Node::Var(n) && !names.iter().any(|v| v.0 == n) => {
                let b = self.p.module.branches.get(bs)[0];
                let bound = self.p.module.names.get(b.fields).to_vec();
                let mut inner: Vec<_> = names.iter().copied().filter(|v| !bound.contains(&v.0)).collect();
                for (v, field) in bound.iter().zip(fields).filter(|b| *b.0 != sym::WILD) {
                    inner.retain(|old| old.0 != *v);
                    inner.push((*v, *field));
                }
                let r = self.with_fields(b.body, n, fields, &inner);
                self.p.module.locate(r, at);
                return r;
            }
            Node::Match(ind, s, bs) => {
                let s = self.with_fields(s, n, fields, names);
                let mut new = vec![];
                for i in bs.iter() {
                    let b = self.p.module.branches.at(i);
                    let inner = without(self.p.module.names.get(b.fields));
                    new.push(Branch { body: self.with_fields(b.body, n, fields, &inner), ..b });
                }
                Node::Match(ind, s, self.p.module.branches.add(new))
            }
            Node::Lam(v, t, b) => Node::Lam(v, t, self.with_fields(b, n, fields, &without(&[v]))),
            Node::Let(v, value, b) => {
                let value = self.with_fields(value, n, fields, names);
                Node::Let(v, value, self.with_fields(b, n, fields, &without(&[v])))
            }
            Node::App(f, a) => {
                let f = self.with_fields(f, n, fields, names);
                Node::App(f, self.with_fields(a, n, fields, names))
            }
            Node::Ctor { args, .. } | Node::IntOp(_, args) | Node::TextOp(_, args) => {
                let new: Vec<Expr> = args.iter().map(|i| self.with_fields(self.p.module.exprs.at(i), n, fields, names)).collect();
                let args = self.p.module.exprs.add(new);
                match node {
                    Node::Ctor { ind, ctor, types, .. } => Node::Ctor { ind, ctor, types, args },
                    Node::IntOp(op, _) => Node::IntOp(op, args),
                    Node::TextOp(op, _) => Node::TextOp(op, args),
                    other => other,
                }
            }
            _ => return e,
        };
        self.p.module.add(new, at)
    }
    /// The variables from outside of `e` in the order of their first use, with this use.
    fn free(&self, e: Expr) -> Vec<(Name, Expr)> {
        fn go(m: &Module, e: Expr, bound: &mut Vec<Name>, seen: &mut Fast<Name, ()>, out: &mut Vec<(Name, Expr)>) {
            let height = bound.len();
            match m.get(e) {
                Node::Var(n) => {
                    if !bound.contains(&n) && seen.insert(n, ()).is_none() {
                        out.push((n, e));
                    }
                }
                Node::Lam(n, _, b) => {
                    bound.push(n);
                    go(m, b, bound, seen, out);
                }
                Node::Let(n, v, b) => {
                    go(m, v, bound, seen, out);
                    bound.push(n);
                    go(m, b, bound, seen, out);
                }
                Node::Match(_, s, bs) => {
                    go(m, s, bound, seen, out);
                    for b in m.branches.get(bs) {
                        bound.extend(m.names.get(b.fields));
                        go(m, b.body, bound, seen, out);
                        bound.truncate(height);
                    }
                }
                _ => m.each(e, |a| go(m, a, bound, seen, out)),
            }
            bound.truncate(height);
        }
        let mut out = vec![];
        go(&self.p.module, e, &mut vec![], &mut Fast::default(), &mut out);
        out
    }
}

/// What has moved after one of two paths. The second one says why.
fn join(mut a: Rc<Vec<(Place, Why)>>, b: Rc<Vec<(Place, Why)>>) -> Rc<Vec<(Place, Why)>> {
    if Rc::ptr_eq(&a, &b) {
        return a;
    }
    // Both begin with what had moved before.
    let same = a.iter().zip(b.iter()).take_while(|(x, y)| x == y).count();
    if same < b.len() {
        let a = Rc::make_mut(&mut a);
        for (p, why) in &b[same..] {
            match a.iter_mut().find(|m| m.0 == *p) {
                Some(old) => old.1 = *why,
                None => a.push((*p, *why)),
            }
        }
    }
    a
}
