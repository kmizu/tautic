//! The typing rules, and how each kind of declaration is accepted.
//!
//! Types are values. A term is checked in a scope that has the value and type of each variable, so
//! nothing is computed again when a variable is added.

use crate::env::{Constructor, Decl, Def, Entry, Inductive, level_ok};
use crate::eval::{Cell, Scope, V, Val};
use crate::term::{Level, MatchParts, Name, Node, PROP, Tag, Term, op};
use crate::{Error, Kernel, Res, fail, policy};
use std::rc::Rc;

/// Where a term is checked: its scope and the number of variables in it.
#[derive(Clone, Copy)]
pub struct Ctx {
    pub scope: Scope,
    pub depth: u32,
}

pub const EMPTY: Ctx = Ctx { scope: 0, depth: 0 };

/// How a definition is to be used once it is accepted.
#[derive(Clone, Copy, Debug, Default)]
pub struct Flags {
    pub transparent: bool,
    pub property: bool,
    pub partial: bool,
    pub ground_only: bool,
}

/// A local variable for a question: its type, and its value if it has one. Both are terms under the variables before.
pub type Local = (Term, Option<Term>);

impl Kernel {
    /// Add a variable without a value. Returns the variable too.
    pub fn assume(&mut self, ctx: Ctx, ty: Val) -> (Ctx, Val) {
        let v = self.heap.var(ctx.depth);
        (Ctx { scope: self.heap.declare(ctx.scope, v, ty), depth: ctx.depth + 1 }, v)
    }

    /// The universe of the type `t`.
    pub fn sort_of(&mut self, ctx: Ctx, t: Term) -> Res<Level> {
        let ty = self.infer(ctx, t)?;
        match self.force(ty)?.1 {
            Cell { tag: V::Sort, a, .. } => Ok(a),
            _ => fail("K010", "Expected a type"),
        }
    }

    pub fn check(&mut self, ctx: Ctx, t: Term, expected: Val) -> Res<()> {
        self.step()?;
        let n = self.terms.node(t);
        match n.tag {
            Tag::Lam => {
                let (_, pi) = self.force(expected)?;
                if pi.tag == V::Pi {
                    self.sort_of(ctx, Term(n.a))?;
                    let domain = self.delay(ctx.scope, Term(n.a));
                    self.new_judgment();
                    if !self.convertible(ctx.depth, domain, Val(pi.a))? {
                        return fail("K011", "A function takes another type of argument than expected");
                    }
                    let (inner, v) = self.assume(ctx, domain);
                    let result = self.open_later(pi, v);
                    return self.check(inner, Term(n.b), result);
                }
            }
            Tag::Let => {
                let inner = self.check_let(ctx, n)?;
                return self.check(inner, Term(n.c), expected);
            }
            _ => {}
        }
        let ty = self.infer(ctx, t)?;
        self.new_judgment();
        if self.is_subtype(ctx.depth, ty, expected)? { Ok(()) } else { fail("K011", "Type mismatch") }
    }

    fn check_let(&mut self, ctx: Ctx, n: Node) -> Res<Ctx> {
        self.sort_of(ctx, Term(n.a))?;
        let ty = self.delay(ctx.scope, Term(n.a));
        self.check(ctx, Term(n.b), ty)?;
        let value = self.delay(ctx.scope, Term(n.b));
        Ok(Ctx { scope: self.heap.declare(ctx.scope, value, ty), depth: ctx.depth + 1 })
    }

    pub fn infer(&mut self, ctx: Ctx, t: Term) -> Res<Val> {
        // What a closed term means does not depend on the scope.
        let closed = self.terms.loose(t) == 0;
        if closed {
            if let Some(ty) = self.heap.known_type(t) {
                return Ok(ty);
            }
        }
        self.new_judgment();
        self.step()?;
        let ty = self.infer_new(ctx, t)?;
        if closed {
            self.heap.remember_type(t, ty, self.terms.len());
        }
        Ok(ty)
    }

    fn infer_new(&mut self, ctx: Ctx, t: Term) -> Res<Val> {
        let n = self.terms.node(t);
        Ok(match n.tag {
            Tag::Sort if level_ok(n.a) => self.heap.sort(n.a + 1),
            Tag::Sort => return fail("K002", "Invalid or exhausted universe level"),
            Tag::IntType | Tag::StrType => self.heap.sort(PROP + 1),
            Tag::Int | Tag::BigInt => self.heap.atom(V::IntType),
            Tag::Str => self.heap.atom(V::StrType),
            Tag::Op => self.infer_op(ctx, n)?,
            Tag::Farkas => self.infer_farkas(ctx, n)?,
            Tag::Var => match self.heap.type_of(ctx.scope, n.a) {
                Some(ty) => ty,
                None => return fail("K012", format!("Unbound variable #{}", n.a)),
            },
            Tag::Const => match self.env.get(n.a).map(|d| &**d) {
                Some(Decl::Def(Def { ty, .. }) | Decl::Axiom(ty)) => {
                    let ty = *ty;
                    self.delay(0, ty)
                }
                _ => return fail("K013", format!("Unknown constant '{}'", self.names.get(n.a))),
            },
            Tag::Ind => match self.env.get(n.a).map(|d| &**d) {
                Some(Decl::Inductive(_, ty, _) | Decl::Family(ty)) => {
                    let ty = *ty;
                    self.delay(0, ty)
                }
                _ => return fail("K014", format!("Unknown inductive type '{}'", self.names.get(n.a))),
            },
            Tag::Ctor => match self.env.get(n.a).map(|d| &**d) {
                Some(Decl::Inductive(d, _, types)) => match d.ctor(n.b) {
                    Some(i) => {
                        let ty = types[i];
                        self.delay(0, ty)
                    }
                    None => return fail("K015", format!("Unknown constructor '{}'", self.names.get(n.b))),
                },
                _ => return fail("K014", format!("Unknown inductive type '{}'", self.names.get(n.a))),
            },
            Tag::Pi => {
                let domain = self.sort_of(ctx, Term(n.a))?;
                let ty = self.delay(ctx.scope, Term(n.a));
                let (inner, _) = self.assume(ctx, ty);
                let codomain = self.sort_of(inner, Term(n.b))?;
                self.heap.sort(if codomain == PROP { PROP } else { domain.max(codomain) })
            }
            Tag::Lam => {
                self.sort_of(ctx, Term(n.a))?;
                let domain = self.delay(ctx.scope, Term(n.a));
                let (inner, _) = self.assume(ctx, domain);
                let result = self.infer(inner, Term(n.b))?;
                let domain = self.quote(ctx.depth, domain)?;
                let result = self.quote(inner.depth, result)?;
                let ty = self.terms.pi(domain, result);
                let ty = self.terms.labelled_as(ty, n.label);
                self.delay(ctx.scope, ty)
            }
            Tag::App => {
                let (head, args) = self.terms.split_apps(t);
                let mut ty = self.infer(ctx, head)?;
                for arg in args {
                    let (_, pi) = self.force(ty)?;
                    if pi.tag != V::Pi {
                        return fail("K016", "Cannot apply a term that is not a function");
                    }
                    self.check(ctx, arg, Val(pi.a))?;
                    let value = self.delay(ctx.scope, arg);
                    ty = self.open_later(pi, value);
                }
                ty
            }
            Tag::Let => {
                let inner = self.check_let(ctx, n)?;
                self.infer(inner, Term(n.c))?
            }
            Tag::Match => self.infer_match(ctx, n)?,
            Tag::Fix => {
                self.sort_of(ctx, Term(n.b))?;
                let ty = self.delay(ctx.scope, Term(n.b));
                let (inner, _) = self.assume(ctx, ty);
                self.check(inner, Term(n.c), ty)?;
                self.check_termination(ctx, &[(n.a, Term(n.b), Term(n.c))])?;
                ty
            }
            Tag::Mutual => {
                let functions: Vec<_> = (0..n.c / 3).map(|i| self.terms.member(n, i)).collect();
                if n.b >= functions.len() as u32 {
                    return fail("K020", "Invalid selection from a mutual group");
                }
                for f in &functions {
                    self.sort_of(ctx, f.1)?;
                }
                let types: Vec<Val> = functions.iter().map(|f| self.delay(ctx.scope, f.1)).collect();
                let inner = types.iter().fold(ctx, |inner, &ty| self.assume(inner, ty).0);
                for (f, &ty) in functions.iter().zip(&types) {
                    self.check(inner, f.2, ty)?;
                }
                self.check_termination(ctx, &functions)?;
                types[n.b as usize]
            }
        })
    }

    fn infer_op(&mut self, ctx: Ctx, n: Node) -> Res<Val> {
        let code = if n.b < op::STR { "K034" } else { "K036" };
        let Some((params, result)) = op::signature(n.b).filter(|s| s.0.len() == n.c as usize) else {
            return fail(code, "Wrong number of arguments for a primitive operation");
        };
        for (i, ty) in params.iter().enumerate() {
            let ty = self.heap.atom(if *ty == op::Ty::Int { V::IntType } else { V::StrType });
            self.check(ctx, self.terms.term_at(n.a as usize + i), ty)?;
        }
        Ok(match result {
            op::Ty::Int => self.heap.atom(V::IntType),
            op::Ty::Str => self.heap.atom(V::StrType),
            op::Ty::Bool if self.primitive_bool() => self.heap.ind(self.known.bool_, &[]),
            op::Ty::Bool => return fail(code, "A primitive operation needs Bool with exactly the constructors True and False"),
        })
    }

    fn infer_match(&mut self, ctx: Ctx, n: Node) -> Res<Val> {
        let m = self.terms.match_parts(n);
        let Some(decl) = self.inductive(m.ind) else {
            return fail("K014", format!("Unknown inductive type '{}' in match", self.names.get(m.ind)));
        };
        let Decl::Inductive(ind, ..) = &*decl else { unreachable!() };
        if m.num_params != ind.params.len() {
            return fail("K021", "Wrong number of type parameters in match");
        }

        // The parameters, as values and as the scope of the declaration.
        let mut params = vec![];
        let mut telescope = 0;
        for (i, &ty) in ind.params.iter().enumerate() {
            let param = self.terms.term_at(m.params + i);
            let ty = self.delay(telescope, ty);
            self.check(ctx, param, ty)?;
            let value = self.delay(ctx.scope, param);
            telescope = self.heap.bind(telescope, value);
            params.push(value);
        }

        let ty = self.infer(ctx, m.scrutinee)?;
        let (_, ty) = self.force(ty)?;
        if ty.tag != V::Ind || ty.a != m.ind {
            return fail("K024", format!("Match scrutinee must have type '{}'", self.names.get(m.ind)));
        }
        if ty.len as usize != ind.params.len() + ind.indices.len() {
            return fail("K022", "The type of the scrutinee is not fully applied");
        }
        self.new_judgment();
        for (i, &param) in params.iter().enumerate() {
            if !self.convertible(ctx.depth, param, self.heap.arg(ty, i))? {
                return fail("K023", "A parameter of the match is not that of the scrutinee");
            }
        }

        let target = self.motive_sort(ctx, ind, &params, telescope, m)?;
        // A proof may decide what is computed only if it carries no information.
        if !policy::elimination(ind.sort == PROP, target == PROP, ind.singleton) {
            return fail("K025", format!("Illegal elimination of the proposition '{}' into a type", self.names.get(m.ind)));
        }

        if m.num_branches != ind.ctors.len() {
            return fail("K026", format!("Non-exhaustive match on '{}'", self.names.get(m.ind)));
        }
        let motive = self.delay(ctx.scope, m.motive);
        for (i, ctor) in ind.ctors.iter().enumerate() {
            let branch = self.terms.branch(m, i);
            if branch.ctor != ctor.name {
                return fail("K027", "The branches of a match are not in the order of the constructors");
            }
            if branch.arity as usize != ctor.fields.len() {
                return fail("K028", format!("Wrong number of fields for constructor '{}'", self.names.get(ctor.name)));
            }
            let (mut inner, mut fields, mut args) = (ctx, telescope, params.clone());
            for &field in &ctor.fields {
                let ty = self.delay(fields, field);
                let v;
                (inner, v) = self.assume(inner, ty);
                fields = self.heap.bind(fields, v);
                args.push(v);
            }
            let mut of: Vec<Val> = ctor.indices.iter().map(|&t| self.delay(fields, t)).collect();
            of.push(self.heap.ctor(ind.name, ctor.name, &args));
            self.new_judgment();
            let expected = self.apply(motive, &of)?;
            self.check(inner, branch.body, expected)?;
        }

        let mut of: Vec<Val> = self.heap.args(ty).skip(params.len()).collect();
        of.push(self.delay(ctx.scope, m.scrutinee));
        self.new_judgment();
        self.apply(motive, &of)
    }

    /// Check that the motive takes the indices and a value of the type, and return the universe of its results.
    fn motive_sort(&mut self, ctx: Ctx, ind: &Inductive, params: &[Val], mut telescope: Scope, m: MatchParts) -> Res<Level> {
        const CODE: &str = "K029";
        let count = ind.indices.len();
        let mut args = params.to_vec();
        // While the motive is written as a function, its parameters are checked in place. Its type is needed only otherwise.
        let mut inner = ctx;
        let mut rest = m.motive;
        let mut ty: Option<Val> = None;
        for i in 0..=count {
            let expected = if i < count { self.delay(telescope, ind.indices[i]) } else { self.heap.ind(ind.name, &args) };
            let n = self.terms.node(rest);
            let domain;
            if ty.is_none() && n.tag == Tag::Lam {
                self.sort_of(inner, Term(n.a))?;
                domain = self.delay(inner.scope, Term(n.a));
            } else {
                let now = match ty {
                    Some(ty) => ty,
                    None => self.infer(inner, rest)?,
                };
                let (now, pi) = self.force(now)?;
                if pi.tag != V::Pi {
                    return fail(CODE, "The motive of a match takes too few arguments");
                }
                ty = Some(now);
                domain = Val(pi.a);
            }
            self.new_judgment();
            if !self.convertible(inner.depth, domain, expected)? {
                return fail(CODE, "The motive of a match takes another type of argument");
            }
            let v;
            (inner, v) = self.assume(inner, domain);
            telescope = self.heap.bind(telescope, v);
            args.push(v);
            match ty {
                Some(pi) => {
                    let pi = self.heap.cell(pi);
                    ty = Some(self.open(pi, v)?);
                }
                None => rest = Term(n.b),
            }
        }
        let ty = match ty {
            Some(ty) => ty,
            None => self.infer(inner, rest)?,
        };
        match self.force(ty)?.1 {
            Cell { tag: V::Sort, a, .. } => Ok(a),
            _ => fail(CODE, "The motive of a match must return a type"),
        }
    }

    fn unused(&self, name: Name) -> Res<()> {
        match self.env.get(name) {
            Some(_) => fail("K001", format!("Duplicate declaration name '{}'", self.names.get(name))),
            None => Ok(()),
        }
    }

    fn no_partial(&self, name: Name, partial: &[Name]) -> Res<()> {
        match partial.first() {
            Some(&p) => fail("K031", format!("'{}' cannot reference the partial function '{}'", self.names.get(name), self.names.get(p))),
            None => Ok(()),
        }
    }

    /// Check a definition or property, and add it.
    pub fn check_def(&mut self, name: Name, ty: Term, body: Term, flags: Flags) -> Result<(), Error> {
        self.heap.reset();
        self.unused(name)?;
        if flags.partial {
            if flags.property {
                return fail("K030", format!("Property '{}' cannot be declared partial", self.names.get(name)));
            }
            return self.check_partial(&[(name, ty, body)]);
        }
        let (axioms, partial) = self.dependencies([ty, body]);
        self.no_partial(name, &partial)?;
        self.sort_of(EMPTY, ty)?;
        let expected = self.delay(0, ty);
        self.check(EMPTY, body, expected)?;
        let Flags { transparent, property, partial, ground_only } = flags;
        let mut arity = 0;
        let mut n = self.terms.node(ty);
        while n.tag == Tag::Pi {
            arity += 1;
            n = self.terms.node(Term(n.b));
        }
        let def = Def { ty, body, transparent, property, partial, ground_only, arity };
        self.env.insert(name, (Rc::new(Decl::Def(def)), Rc::new(axioms)));
        Ok(())
    }

    /// Whether closed functions that call each other pass smaller data at the places that their numbers name. This only helps
    /// to choose these places: `check_def` asks again.
    pub fn terminates(&mut self, functions: &[(u32, Term, Term)]) -> Result<(), Error> {
        self.heap.reset();
        self.check_termination(EMPTY, functions)
    }

    /// Change where the body of an accepted definition is unfolded. Its body is equal to it in any case, so this decides
    /// only which equations are found. A partial function stays closed.
    pub fn show_body(&mut self, name: Name, transparent: bool, ground_only: bool) {
        let Some(old) = self.env.def(name).filter(|d| !d.partial) else { return };
        let def = Def { transparent, ground_only, ..old.clone() };
        let axioms = Rc::new(self.env.axioms(name).to_vec());
        self.env.insert(name, (Rc::new(Decl::Def(def)), axioms));
    }

    /// Check partial functions that may call each other without any limit. No total definition may use them.
    pub fn check_partial_group(&mut self, group: &[(Name, Term, Term)]) -> Result<(), Error> {
        self.heap.reset();
        if group.is_empty() {
            return fail("K030", "Mutual partial block cannot be empty");
        }
        for (i, f) in group.iter().enumerate() {
            if group[..i].iter().any(|g| g.0 == f.0) {
                return fail("K001", "Duplicate declaration names in mutual block");
            }
        }
        self.check_partial(group)
    }

    fn check_partial(&mut self, group: &[(Name, Term, Term)]) -> Res<()> {
        for &(name, ty, _) in group {
            self.unused(name)?;
            self.sort_of(EMPTY, ty)?;
            self.check_partial_result(ty)?;
        }
        let direct: Vec<Vec<Name>> = group.iter().map(|f| self.dependencies([f.1, f.2]).0).collect();
        // Inside the bodies each function is known only by its type.
        let entry = |ty, body, axioms: Vec<Name>| -> Entry {
            let def = Def { ty, body, transparent: false, property: false, partial: true, ground_only: false, arity: 0 };
            (Rc::new(Decl::Def(def)), Rc::new(axioms))
        };
        for f in group {
            let own = self.terms.constant(f.0);
            self.env.insert(f.0, entry(f.1, own, vec![]));
        }
        let mut result = Ok(());
        for f in group {
            let expected = self.delay(0, f.1);
            result = result.and_then(|()| self.check(EMPTY, f.2, expected));
        }
        if result.is_err() {
            group.iter().for_each(|f| self.env.remove(f.0));
            return result;
        }
        let calls: Vec<Vec<Name>> = group.iter().map(|f| self.dependencies([f.1, f.2]).1).collect();
        for (i, f) in group.iter().enumerate() {
            let mut reached = vec![i];
            let mut next = 0;
            while next < reached.len() {
                for (j, g) in group.iter().enumerate() {
                    if calls[reached[next]].contains(&g.0) && !reached.contains(&j) {
                        reached.push(j);
                    }
                }
                next += 1;
            }
            let mut axioms: Vec<Name> = reached.iter().flat_map(|&j| direct[j].iter().copied()).collect();
            axioms.sort_unstable();
            axioms.dedup();
            self.env.insert(f.0, entry(f.1, f.2, axioms));
        }
        Ok(())
    }

    /// A partial function may return only data. It could prove anything otherwise.
    fn check_partial_result(&mut self, ty: Term) -> Res<()> {
        let mut ctx = EMPTY;
        let mut result = self.delay(0, ty);
        loop {
            let (_, c) = self.force(result)?;
            match c.tag {
                V::Pi => {
                    let v;
                    (ctx, v) = self.assume(ctx, Val(c.a));
                    result = self.open(c, v)?;
                }
                V::Sort => return fail("K030", "A partial function cannot return a type"),
                _ => break,
            }
        }
        let normal = self.quote(ctx.depth, result)?;
        match self.sort_of(ctx, normal)? {
            PROP => fail("K030", "A partial function cannot return a proof"),
            _ => Ok(()),
        }
    }

    /// Check the statement of an axiom, and add it.
    pub fn check_axiom(&mut self, name: Name, ty: Term) -> Result<(), Error> {
        self.heap.reset();
        self.unused(name)?;
        let (mut axioms, partial) = self.dependencies([ty]);
        self.no_partial(name, &partial)?;
        self.sort_of(EMPTY, ty)?;
        axioms.push(name);
        axioms.sort_unstable();
        self.env.insert(name, (Rc::new(Decl::Axiom(ty)), Rc::new(axioms)));
        Ok(())
    }

    /// Check inductive types that may refer to each other, and add them. What the kernel sets itself is ignored in `block`.
    pub fn check_inductives(&mut self, block: &[Inductive]) -> Result<(), Error> {
        self.heap.reset();
        let Some(first) = block.first() else {
            return fail("K037", "A block of inductive types cannot be empty");
        };
        for (i, d) in block.iter().enumerate() {
            if block[..i].iter().any(|e| e.name == d.name) {
                return fail("K001", format!("Duplicate declaration name '{}'", self.names.get(d.name)));
            }
        }
        // Signatures come first and see only earlier declarations.
        for d in block {
            self.check_signature(d)?;
        }
        for d in &block[1..] {
            if d.params.len() != first.params.len() || d.params.iter().zip(&first.params).any(|(&a, &b)| !self.terms.same(a, b)) {
                return fail("K037", "Types that are declared together must have the same type parameters");
            }
            if d.sort != first.sort {
                return fail("K037", "Types that are declared together must live in the same universe");
            }
        }
        let parts = |d: &Inductive| -> Vec<Term> {
            let ctors = d.ctors.iter().flat_map(|c| c.fields.iter().chain(&c.indices));
            d.params.iter().chain(&d.indices).chain(ctors).copied().collect()
        };
        let axioms = Rc::new(self.dependencies(block.iter().flat_map(parts)).0);

        self.declare_families(block, axioms.clone());
        let result = self.check_block(block);
        block.iter().for_each(|d| self.env.remove(d.name));
        for d in result? {
            let name = d.name;
            let decl = self.complete(d);
            self.env.insert(name, (Rc::new(decl), axioms.clone()));
        }
        Ok(())
    }

    /// While a block is checked, only the types of its families are known. Nothing can be built or taken apart.
    pub(crate) fn declare_families(&mut self, block: &[Inductive], axioms: Rc<Vec<Name>>) {
        for d in block {
            let Decl::Inductive(_, full, _) = self.complete(Inductive { ctors: vec![], ..d.clone() }) else { unreachable!() };
            self.env.insert(d.name, (Rc::new(Decl::Family(full)), axioms.clone()));
        }
    }

    fn check_block(&mut self, block: &[Inductive]) -> Res<Vec<Inductive>> {
        let mut checked = vec![];
        for d in block {
            checked.push(self.check_ctors(d)?);
        }
        let containers = self.check_positivity(block)?;
        let simple = block.len() == 1 && containers.is_empty();
        let names: Vec<Name> = if block.len() == 1 { vec![] } else { block.iter().map(|d| d.name).collect() };
        for d in &mut checked {
            d.singleton = simple && self.is_singleton(d);
            d.block = names.clone();
            d.containers = containers.clone();
        }
        Ok(checked)
    }

    fn check_signature(&mut self, d: &Inductive) -> Res<()> {
        self.unused(d.name)?;
        if d.sort != PROP && !level_ok(d.sort) {
            return fail("K002", format!("Invalid or exhausted universe level in '{}'", self.names.get(d.name)));
        }
        let ctors = d.ctors.iter().flat_map(|c| c.fields.iter().chain(&c.indices));
        let (_, partial) = self.dependencies(d.params.iter().chain(&d.indices).chain(ctors).copied());
        self.no_partial(d.name, &partial)?;
        self.declare_all(EMPTY, d.params.iter().chain(&d.indices)).map(|_| ())
    }

    /// Check that each of `types` is a type under the variables before it, and add a variable of it.
    fn declare_all<'a>(&mut self, mut ctx: Ctx, types: impl IntoIterator<Item = &'a Term>) -> Res<Ctx> {
        for &ty in types {
            self.sort_of(ctx, ty)?;
            let ty = self.delay(ctx.scope, ty);
            ctx = self.assume(ctx, ty).0;
        }
        Ok(ctx)
    }

    fn check_ctors(&mut self, d: &Inductive) -> Res<Inductive> {
        let params = d.params.iter().fold(EMPTY, |ctx, &ty| {
            let ty = self.delay(ctx.scope, ty);
            self.assume(ctx, ty).0
        });
        let mut ctors: Vec<Constructor> = vec![];
        for (i, c) in d.ctors.iter().enumerate() {
            if d.ctors[..i].iter().any(|e| e.name == c.name) {
                return fail("K003", format!("Duplicate constructor names in '{}'", self.names.get(d.name)));
            }
        }
        for c in &d.ctors {
            if c.indices.len() != d.indices.len() {
                return fail("K004", format!("Wrong number of result indices in constructor '{}.{}'", self.names.get(d.name), self.names.get(c.name)));
            }
            let mut ctx = params;
            let mut proofs = vec![];
            for &field in &c.fields {
                let sort = self.sort_of(ctx, field)?;
                // A proposition may quantify over everything. A type may store only what is not larger than itself.
                if d.sort != PROP && sort > d.sort {
                    return fail("K005", format!("Universe level error in constructor '{}.{}'", self.names.get(d.name), self.names.get(c.name)));
                }
                proofs.push(sort == PROP);
                let ty = self.delay(ctx.scope, field);
                ctx = self.assume(ctx, ty).0;
            }
            let mut telescope = params.scope;
            for (&index, &ty) in c.indices.iter().zip(&d.indices) {
                let ty = self.delay(telescope, ty);
                self.check(ctx, index, ty)?;
                let value = self.delay(ctx.scope, index);
                telescope = self.heap.bind(telescope, value);
            }
            ctors.push(Constructor { proofs, ..c.clone() });
        }
        Ok(Inductive { ctors, ..d.clone() })
    }

    /// Whether every proof of `d` is the same: there is at most one constructor, and each of
    /// its fields is a proof or can be read off an index of the result.
    fn is_singleton(&mut self, d: &Inductive) -> bool {
        d.sort == PROP
            && match &d.ctors[..] {
                [] => true,
                [c] => (0..c.fields.len()).all(|i| {
                    let field = self.terms.var((c.fields.len() - 1 - i) as u32);
                    policy::singleton_field(c.proofs[i], c.indices.contains(&field))
                }),
                _ => false,
            }
    }

    /// Start a question about terms under `locals`. The types and values of `locals` are not checked.
    fn enter(&mut self, locals: &[Local]) -> Ctx {
        self.heap.reset();
        self.scope_of(locals)
    }

    /// Like `enter`, but what was computed about closed terms stays while the declarations are the same.
    /// Values from before must not be used afterwards.
    pub fn ask(&mut self, locals: &[Local]) -> Ctx {
        self.heap.reset_if(self.env.version());
        self.scope_of(locals)
    }

    /// A scope with `locals`, for values of the current question.
    pub fn scope_of(&mut self, locals: &[Local]) -> Ctx {
        locals.iter().fold(EMPTY, |ctx, &(ty, value)| {
            let ty = self.delay(ctx.scope, ty);
            match value {
                Some(value) => {
                    let value = self.delay(ctx.scope, value);
                    Ctx { scope: self.heap.declare(ctx.scope, value, ty), depth: ctx.depth + 1 }
                }
                None => self.assume(ctx, ty).0,
            }
        })
    }

    /// Compute with definitions that nobody checked, in place of those with the same names. They are gone afterwards, with
    /// everything that `f` declares, so nothing that is accepted later depends on them.
    pub fn with_program<T>(&mut self, program: Vec<(Name, Def)>, f: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.env.mark();
        let none = Rc::new(vec![]);
        for (name, d) in program {
            self.env.insert(name, (Rc::new(Decl::Def(d)), none.clone()));
        }
        self.heap.reset();
        let result = f(self);
        self.env.undo(mark);
        self.heap.reset();
        result
    }

    /// The type of `t`, in normal form.
    pub fn infer_term(&mut self, locals: &[Local], t: Term) -> Result<Term, Error> {
        let ctx = self.enter(locals);
        let ty = self.infer(ctx, t)?;
        self.new_judgment();
        self.quote(ctx.depth, ty)
    }

    pub fn check_term(&mut self, locals: &[Local], t: Term, ty: Term) -> Result<(), Error> {
        let ctx = self.enter(locals);
        let ty = self.delay(ctx.scope, ty);
        self.check(ctx, t, ty)
    }

    /// The normal form of `t`, which must have a type.
    pub fn normalize(&mut self, locals: &[Local], t: Term) -> Result<Term, Error> {
        let ctx = self.enter(locals);
        let v = self.delay(ctx.scope, t);
        self.quote(ctx.depth, v)
    }
}
