//! Erasing types and terms.

use crate::is_blank;
use std::collections::HashMap;
use std::rc::Rc;
use tautic_elab::env::{Res, attempt};
use tautic_elab::records::Head;
use tautic_elab::terms::{Binder, View};
use tautic_elab::context::EMPTY;
use tautic_elab::{Ctx, Elab, Fast, Name, Term, sym};
use tautic_extracted::{At, Branch, Expr, IntOp, Module, Node, TextOp, Ty, Type};
use tautic_kernel::term::{MatchParts, op};

/// An axiom says that a value exists, but does not compute it.
pub const AXIOM: &str = "no value is known for the axiom ";

/// What becomes of a parameter.
#[derive(Clone, Copy, Debug)]
pub enum Role {
    /// One of the leading type parameters.
    Type(Name),
    Value(Name, Ty),
    Proof,
    /// A type after the type parameters, or a function to types. Calls by name leave it out.
    LaterType,
}

pub struct Signature {
    pub roles: Vec<Role>,
    pub result: tautic_elab::Term,
    /// The parameters.
    pub ctx: Ctx,
}

/// Which parts of a type remain.
pub struct Shape {
    pub is_prop: bool,
    /// For each parameter whether it is a type.
    pub keep: Vec<bool>,
    pub indices: usize,
    pub ctors: Vec<CtorShape>,
}

pub struct CtorShape {
    pub name: Name,
    /// For each field whether it has a value at run time. Empty for a proposition.
    pub keep: Vec<bool>,
}

/// What a variable of a term is in the program.
#[derive(Clone, Copy)]
pub enum Local {
    Gone,
    Value(Name),
    /// A function in its own body. A parameter can have the same name.
    Function(Name),
}

pub struct Eraser<'a> {
    pub e: &'a mut Elab,
    pub m: Module,
    shapes: Fast<Name, Rc<Shape>>,
    signatures: Fast<Name, Option<Rc<Signature>>>,
    type_level: Fast<Name, bool>,
    types: HashMap<(Ctx, Term), Ty>,
    normal: HashMap<(Ctx, Term), Term>,
    props: HashMap<(Ctx, Term), bool>,
    /// The variables, the innermost last.
    pub locals: Vec<Local>,
    /// The type parameters of the definition.
    pub known: Vec<Name>,
}

impl Eraser<'_> {
    pub fn new(e: &mut Elab) -> Eraser<'_> {
        Eraser {
            e,
            m: Module::default(),
            shapes: Fast::default(),
            signatures: Fast::default(),
            type_level: Fast::default(),
            types: HashMap::new(),
            normal: HashMap::new(),
            props: HashMap::new(),
            locals: vec![],
            known: vec![],
        }
    }

    fn normalize(&mut self, ctx: Ctx, t: Term) -> Res<Term> {
        if let Some(&n) = self.normal.get(&(ctx, t)) {
            return Ok(n);
        }
        let n = self.e.normalize(ctx, t)?;
        self.normal.insert((ctx, t), n);
        Ok(n)
    }

    fn is_prop(&mut self, ctx: Ctx, t: Term) -> Res<bool> {
        if let Some(&known) = self.props.get(&(ctx, t)) {
            return Ok(known);
        }
        let is_prop = self.e.is_prop(ctx, t)?;
        self.props.insert((ctx, t), is_prop);
        Ok(is_prop)
    }

    /// Whether a function value takes an argument of this type at run time. A type argument counts, as a unit: generic
    /// code such as `map` passes its elements to the function, also when these are types. Only proofs are left out.
    fn is_passed(&mut self, ctx: Ctx, ty: Term) -> Res<bool> {
        let normal = self.normalize(ctx, ty)?;
        Ok(!self.is_prop(ctx, normal)?)
    }

    /// Whether a value of this type is neither a type nor a proof.
    fn is_value(&mut self, ctx: Ctx, ty: Term) -> Res<bool> {
        Ok(!matches!(self.e.head(ctx, ty)?, Head::Sort(_)) && self.is_passed(ctx, ty)?)
    }

    fn is_type(&self, ty: Term) -> bool {
        matches!(self.e.view(ty), View::Sort(level) if level > 0)
    }

    /// Whether a definition is a type, a proposition, or a function to them.
    fn is_type_level(&mut self, name: Name) -> Res<bool> {
        if let Some(&known) = self.type_level.get(&name) {
            return Ok(known);
        }
        let Some(ty) = self.e.def(name).map(|d| d.ty) else { return Ok(false) };
        let mut t = self.normalize(EMPTY, ty)?;
        while let View::Pi(_, result) = self.e.view(t) {
            t = result;
        }
        let found = matches!(self.e.view(t), View::Sort(_));
        self.type_level.insert(name, found);
        Ok(found)
    }

    /// The parameters of a type.
    pub fn params(&self, ind: Name) -> Vec<Binder> {
        let names = self.e.env.types.get(ind).map_or(&[][..], |t| &t.params);
        let types = self.e.data(ind).params.iter();
        types.enumerate().map(|(i, &ty)| Binder { name: names.get(i).copied().unwrap_or(sym::WILD), ty }).collect()
    }

    pub fn shape(&mut self, ind: Name) -> Res<Rc<Shape>> {
        if let Some(shape) = self.shapes.get(&ind) {
            return Ok(shape.clone());
        }
        let d = self.e.data(ind).clone();
        let is_prop = d.sort == 0;
        let outer = self.params(ind).iter().fold(EMPTY, |ctx, b| self.e.push(ctx, b.name, b.ty));
        let mut ctors = vec![];
        for (i, c) in d.ctors.iter().enumerate() {
            let (mut ctx, mut keep) = (outer, vec![]);
            if !is_prop {
                for (name, &ty) in self.e.field_names(ind, i).into_iter().zip(&c.fields) {
                    keep.push(self.is_value(ctx, ty)?);
                    ctx = self.e.push(ctx, name, ty);
                }
            }
            ctors.push(CtorShape { name: c.name, keep });
        }
        let keep = d.params.iter().map(|&p| self.is_type(p)).collect();
        let shape = Rc::new(Shape { is_prop, keep, indices: d.indices.len(), ctors });
        self.shapes.insert(ind, shape.clone());
        Ok(shape)
    }

    /// Nothing for what does not remain in the program: proofs, types, and definitions that no program may contain.
    pub fn signature(&mut self, name: Name) -> Res<Option<Rc<Signature>>> {
        if let Some(known) = self.signatures.get(&name) {
            return Ok(known.clone());
        }
        let found = match self.e.def(name).map(|d| (d.ty, d.property)) {
            Some((ty, false)) if !self.e.env.no_extract.has(name) && !self.is_prop(EMPTY, ty)? && !self.is_type_level(name)? => {
                Some(Rc::new(self.analyze(ty)?))
            }
            _ => None,
        };
        self.signatures.insert(name, found.clone());
        Ok(found)
    }

    fn analyze(&mut self, mut ty: Term) -> Res<Signature> {
        let (mut ctx, mut roles, mut leading) = (EMPTY, vec![], true);
        while let View::Pi(domain, result) = self.e.view(ty) {
            let name = self.binder(ctx, ty, "_p");
            leading &= self.is_type(domain);
            roles.push(if leading {
                Role::Type(name)
            } else if self.is_value(ctx, domain)? {
                Role::Value(name, self.ty(ctx, domain)?)
            } else if self.is_passed(ctx, domain)? {
                Role::LaterType
            } else {
                Role::Proof
            });
            ctx = self.e.push(ctx, name, domain);
            ty = result;
        }
        Ok(Signature { roles, result: ty, ctx })
    }

    /// The name of the variable that `t` binds, or one that begins with `other`.
    fn binder(&mut self, ctx: Ctx, t: Term, other: &str) -> Name {
        let name = self.e.binder(t);
        if is_blank(name) { self.numbered(other, self.e.depth(ctx)) } else { name }
    }

    fn numbered(&mut self, name: &str, n: impl std::fmt::Display) -> Name {
        self.e.name(&format!("{name}{n}"))
    }

    /// The body of a definition under those lambdas that belong to its parameters, with their number. The variables of
    /// the body become the locals.
    pub fn enter(&mut self, name: Name, signature: &Signature) -> (Term, Ctx, usize) {
        let body = self.e.body(name).expect("a definition");
        self.locals.clear();
        let (mut t, mut ctx) = match self.e.view(body) {
            View::Fix(_, ty, inner) => {
                self.locals.push(Local::Function(name));
                let own = self.e.binder(body);
                (inner, self.e.push(EMPTY, own, ty))
            }
            View::Mutual(n, selected) => {
                let names = self.e.k.terms.name_list(body).to_vec();
                let mut ctx = EMPTY;
                for (j, own) in names.into_iter().enumerate() {
                    self.locals.push(Local::Function(own));
                    let ty = self.e.k.terms.member(n, j as u32).1;
                    let ty = self.e.shift(ty, j as i32);
                    ctx = self.e.push(ctx, own, ty);
                }
                (self.e.k.terms.member(n, selected).2, ctx)
            }
            _ => (body, EMPTY),
        };
        let names = self.e.contexts.names(signature.ctx);
        let mut peeled = 0;
        while peeled < names.len()
            && let View::Lam(domain, inner) = self.e.view(t)
        {
            ctx = self.e.push(ctx, names[peeled], domain);
            self.locals.push(match signature.roles[peeled] {
                Role::Value(n, _) => Local::Value(n),
                _ => Local::Gone,
            });
            t = inner;
            peeled += 1;
        }
        (t, ctx, peeled)
    }

    pub fn ty(&mut self, ctx: Ctx, t: Term) -> Res<Ty> {
        if let Some(&known) = self.types.get(&(ctx, t)) {
            return Ok(known);
        }
        let normal = self.normalize(ctx, t)?;
        let ty = if self.is_prop(ctx, normal)? { Ty::UNIT } else { self.normal_ty(ctx, normal)? };
        self.types.insert((ctx, t), ty);
        Ok(ty)
    }

    fn normal_ty(&mut self, ctx: Ctx, t: Term) -> Res<Ty> {
        Ok(match self.e.view(t) {
            View::Sort(_) => Ty::UNIT,
            View::IntType => Ty::INT,
            View::StrType => Ty::STRING,
            View::Var(i) => match self.e.contexts.get(ctx, i) {
                Some(entry) => self.m.types.var(entry.name),
                None => Ty::ANY,
            },
            View::Pi(domain, result) => {
                let inner = self.e.push(ctx, self.e.binder(t), domain);
                let result = self.ty(inner, result)?;
                // The type of a function at run time has no proofs.
                if self.is_passed(ctx, domain)? {
                    let domain = self.ty(ctx, domain)?;
                    self.m.types.fun(domain, result)
                } else {
                    result
                }
            }
            _ => {
                let (head, args) = self.e.split(t);
                let View::Ind(ind) = self.e.view(head) else { return Ok(Ty::ANY) };
                let shape = self.shape(ind)?;
                if shape.is_prop {
                    return Ok(Ty::UNIT);
                }
                let args = self.type_args(ctx, &args, &shape)?;
                self.m.types.data(self.e.base(ind), &args)
            }
        })
    }

    /// The parameters of a type that are types.
    fn type_args(&mut self, ctx: Ctx, args: &[Term], shape: &Shape) -> Res<Vec<Ty>> {
        args.iter().zip(&shape.keep).filter(|(_, keep)| **keep).map(|(a, _)| self.ty(ctx, *a)).collect()
    }

    /// `t` for use in the body of the definition. A type that a function value takes as an argument is erased, so the
    /// types that mention it are unknown.
    fn closed(&mut self, t: Ty) -> Ty {
        let known = &self.known;
        self.m.types.map(t, &mut |types, t| match types.get(t) {
            Type::Var(n) if !known.contains(&n) => Some(Ty::ANY),
            _ => None,
        })
    }

    fn add(&mut self, node: Node) -> Expr {
        self.m.add(node, At::default())
    }

    fn lam(&mut self, name: Name, ty: Ty, body: Expr) -> Expr {
        let ty = self.closed(ty);
        self.add(Node::Lam(name, ty, body))
    }

    fn unreachable(&mut self, reason: &str) -> Expr {
        let reason = self.e.name(reason);
        self.add(Node::Unreachable(reason))
    }

    fn no_value(&mut self, axiom: Name) -> Expr {
        self.unreachable(&format!("{AXIOM}'{}'", self.e.text(axiom)))
    }

    fn terms(&mut self, ctx: Ctx, terms: &[Term]) -> Res<Vec<Expr>> {
        terms.iter().map(|t| self.term(ctx, *t)).collect()
    }

    pub fn term(&mut self, ctx: Ctx, t: Term) -> Res<Expr> {
        let result = self.unplaced(ctx, t)?;
        if let Some(place) = self.e.place_of_term(t)
            && !matches!(self.m.get(result), Node::Unit)
        {
            self.m.locate(result, At { file: place.file, span: place.span });
        }
        Ok(result)
    }

    fn unplaced(&mut self, ctx: Ctx, t: Term) -> Res<Expr> {
        let node = match self.e.view(t) {
            View::Sort(_) | View::IntType | View::StrType | View::Farkas(_) | View::Ind(_) | View::Pi(..) => Node::Unit,
            View::Int => self.m.int(self.e.k.terms.int_value(t)),
            View::Str(text) => Node::Text(text),
            View::Op(o) => {
                let args: Vec<Term> = self.e.parts(t).into_iter().map(|p| p.0).collect();
                let args = self.terms(ctx, &args)?;
                let args = self.m.exprs.add(args);
                if o >= op::STR { Node::TextOp(TextOp::ALL[(o - op::STR) as usize], args) } else { Node::IntOp(IntOp::ALL[o as usize], args) }
            }
            View::Var(i) => match self.local(i) {
                Local::Value(n) | Local::Function(n) => Node::Var(n),
                Local::Gone => Node::Unit,
            },
            View::Const(name) => {
                if self.e.is_axiom(name) {
                    return Ok(self.no_value(name));
                }
                if self.is_type_level(name)? {
                    return self.type_function(ctx, t);
                }
                let signature = self.signature(name)?;
                return Ok(self.call(ctx, name, vec![], &[], signature.as_ref().map_or(&[], |s| &s.roles)));
            }
            View::Ctor(ind, ctor) => {
                if self.shape(ind)?.is_prop {
                    Node::Unit
                } else {
                    let (types, args) = (self.m.type_args.add([]), self.m.exprs.add([]));
                    Node::Ctor { ind: self.e.base(ind), ctor, types, args }
                }
            }
            View::Lam(domain, body) => {
                let name = self.binder(ctx, t, "_x");
                let inner = self.e.push(ctx, name, domain);
                if !self.is_passed(ctx, domain)? {
                    return self.under(inner, &[Local::Gone], body);
                }
                let domain = self.ty(ctx, domain)?;
                let body = self.under(inner, &[Local::Value(name)], body)?;
                return Ok(self.lam(name, domain, body));
            }
            View::Let(ty, value, body) => {
                let name = self.binder(ctx, t, "_v");
                let inner = self.e.push_value(ctx, name, ty, value);
                if !self.is_value(ctx, ty)? {
                    return self.under(inner, &[Local::Gone], body);
                }
                let value = self.term(ctx, value)?;
                Node::Let(name, value, self.under(inner, &[Local::Value(name)], body)?)
            }
            View::App(..) => return self.app(ctx, t),
            View::Match(m) => return self.match_(ctx, t, m),
            View::Fix(_, _, body) => {
                let name = self.e.binder(t);
                if self.signature(name)?.is_none() {
                    return self.under(ctx, &[Local::Gone], body);
                }
                Node::Const(name, self.m.type_args.add([]))
            }
            View::Mutual(n, selected) => {
                let names = self.e.k.terms.name_list(t).to_vec();
                let name = names[selected as usize];
                if self.signature(name)?.is_none() {
                    let body = self.e.k.terms.member(n, selected).2;
                    let locals: Vec<Local> = names.into_iter().map(Local::Function).collect();
                    return self.under(ctx, &locals, body);
                }
                Node::Const(name, self.m.type_args.add([]))
            }
        };
        Ok(self.add(node))
    }

    fn local(&self, index: u32) -> Local {
        self.locals.iter().rev().nth(index as usize).copied().unwrap_or(Local::Gone)
    }

    /// `t` with more variables.
    fn under(&mut self, ctx: Ctx, locals: &[Local], t: Term) -> Res<Expr> {
        let count = self.locals.len();
        self.locals.extend_from_slice(locals);
        let result = self.term(ctx, t);
        self.locals.truncate(count);
        result
    }

    /// A function to types or propositions, used as a value: it takes the arguments that remain and returns a unit.
    fn type_function(&mut self, ctx: Ctx, t: Term) -> Res<Expr> {
        let mut lambdas = vec![];
        if let Ok(ty) = attempt(self.e.infer(ctx, t))? {
            let (mut ctx, mut ty) = (ctx, self.normalize(ctx, ty)?);
            while let View::Pi(domain, result) = self.e.view(ty) {
                let name = self.numbered("_x", self.e.depth(ctx));
                if self.is_passed(ctx, domain)? {
                    lambdas.push((name, self.ty(ctx, domain)?));
                }
                ctx = self.e.push(ctx, name, domain);
                ty = result;
            }
        }
        let unit = self.add(Node::Unit);
        Ok(lambdas.into_iter().rev().fold(unit, |body, (name, ty)| self.lam(name, ty, body)))
    }

    /// A successor, and the number before it.
    fn successor(&self, t: Term) -> Option<Term> {
        match self.e.view(t) {
            View::App(f, n) if matches!(self.e.view(f), View::Ctor(sym::BIG_UINT, sym::SUCC)) => Some(n),
            _ => None,
        }
    }

    fn app(&mut self, ctx: Ctx, t: Term) -> Res<Expr> {
        // A literal is a long chain of `Succ`, too deep for one call after the other.
        let (mut rest, mut count) = (t, 0);
        while let Some(n) = self.successor(rest) {
            (rest, count) = (n, count + 1);
        }
        if count > 0 {
            let mut n = self.term(ctx, rest)?;
            for _ in 0..count {
                let (types, args) = (self.m.type_args.add([]), self.m.exprs.add([n]));
                n = self.add(Node::Ctor { ind: sym::BIG_UINT, ctor: sym::SUCC, types, args });
            }
            return Ok(n);
        }
        let (head, args) = self.e.split(t);
        let function = match self.e.view(head) {
            View::Ctor(ind, ctor) => return self.constructor(ctx, ind, ctor, &args),
            View::Ind(_) => return Ok(self.add(Node::Unit)),
            View::Const(name) => {
                if self.e.is_axiom(name) {
                    return Ok(self.no_value(name));
                }
                if self.is_type_level(name)? {
                    return self.type_function(ctx, t);
                }
                if self.signature(name)?.is_none() && attempt(self.e.sort_of(ctx, t))?.is_ok() {
                    return Ok(self.add(Node::Unit));
                }
                Some(name)
            }
            View::Var(i) => match self.local(i) {
                Local::Function(name) => Some(name),
                _ => None,
            },
            View::Fix(..) => Some(self.e.binder(head)),
            View::Mutual(_, selected) => Some(self.e.k.terms.name_list(head)[selected as usize]),
            _ => None,
        };
        if let Some(name) = function
            && let Some(signature) = self.signature(name)?
        {
            return self.call_with(ctx, name, &args, &signature.roles);
        }
        let mut f = self.term(ctx, head)?;
        for arg in args {
            if let Ok(ty) = attempt(self.e.infer(ctx, arg))?
                && !self.is_passed(ctx, ty)?
            {
                continue;
            }
            let arg = self.term(ctx, arg)?;
            f = self.add(Node::App(f, arg));
        }
        Ok(f)
    }

    fn constructor(&mut self, ctx: Ctx, ind: Name, ctor: Name, args: &[Term]) -> Res<Expr> {
        let shape = self.shape(ind)?;
        if shape.is_prop {
            return Ok(self.add(Node::Unit));
        }
        let (params, fields) = args.split_at(shape.keep.len().min(args.len()));
        let types = self.type_args(ctx, params, &shape)?;
        let types: Vec<Ty> = types.into_iter().map(|t| self.closed(t)).collect();
        let keep = &shape.ctors.iter().find(|c| c.name == ctor).expect("a constructor").keep;
        let kept: Vec<Term> = fields.iter().zip(keep).filter(|(_, keep)| **keep).map(|(f, _)| *f).collect();
        let args = self.terms(ctx, &kept)?;
        let (types, args) = (self.m.type_args.add(types), self.m.exprs.add(args));
        Ok(self.add(Node::Ctor { ind: self.e.base(ind), ctor, types, args }))
    }

    fn call_with(&mut self, ctx: Ctx, name: Name, args: &[Term], roles: &[Role]) -> Res<Expr> {
        let (mut types, mut values) = (vec![], vec![]);
        for (i, &arg) in args.iter().enumerate() {
            match roles.get(i) {
                Some(Role::Type(_)) => types.push(self.ty(ctx, arg)?),
                Some(Role::Proof | Role::LaterType) => (),
                // The result can be a function, which gets the arguments that the signature does not have.
                Some(Role::Value(..)) | None => values.push(self.term(ctx, arg)?),
            }
        }
        Ok(self.call(ctx, name, types, &values, &roles[args.len().min(roles.len())..]))
    }

    /// A call that lacks the arguments `missing`. As a value it takes a unit for each type among them.
    fn call(&mut self, ctx: Ctx, name: Name, mut types: Vec<Ty>, args: &[Expr], missing: &[Role]) -> Expr {
        let is_type = |r: &Role| matches!(r, Role::Type(_) | Role::LaterType);
        let taken = &missing[..missing.iter().rposition(is_type).map_or(0, |last| last + 1)];
        types.extend(taken.iter().filter(|r| matches!(r, Role::Type(_))).map(|_| Ty::ANY));
        let types: Vec<Ty> = types.into_iter().map(|t| self.closed(t)).collect();
        let types = self.m.type_args.add(types);
        let head = self.add(Node::Const(self.e.base(name), types));
        let mut result = args.iter().fold(head, |f, a| self.add(Node::App(f, *a)));
        let depth = self.e.depth(ctx);
        let names: Vec<Name> = (0..taken.len()).map(|i| self.numbered(&format!("_a{depth}_"), i)).collect();
        for (role, &name) in taken.iter().zip(&names) {
            if let Role::Value(..) = role {
                let arg = self.add(Node::Var(name));
                result = self.add(Node::App(result, arg));
            }
        }
        for (role, name) in taken.iter().zip(names).rev() {
            result = match *role {
                Role::Proof => result,
                Role::Value(_, ty) => {
                    // Its variables belong to the function that is called.
                    let ty = if self.has_variable(ty) { Ty::ANY } else { ty };
                    self.lam(name, ty, result)
                }
                Role::Type(_) | Role::LaterType => self.lam(name, Ty::UNIT, result),
            };
        }
        result
    }

    fn has_variable(&self, t: Ty) -> bool {
        match self.m.types.get(t) {
            Type::Var(_) => true,
            Type::Data(_, args) => self.m.types.args(args).iter().any(|a| self.has_variable(*a)),
            Type::Fun(a, b) => self.has_variable(a) || self.has_variable(b),
            _ => false,
        }
    }

    fn match_(&mut self, ctx: Ctx, t: Term, m: MatchParts) -> Res<Expr> {
        let shape = self.shape(m.ind)?;
        let params: Vec<Term> = (0..m.num_params).map(|i| self.e.k.terms.term_at(m.params + i)).collect();
        let mut names = self.e.k.terms.name_list(t).to_vec().into_iter();
        let mut branches = vec![];
        for i in 0..m.num_branches {
            let b = self.e.k.terms.branch(m, i);
            let names: Vec<Name> = (0..b.arity).map(|_| names.next().unwrap_or(sym::WILD)).collect();
            let fields = self.e.fields_of(m.ind, i, &params);
            let inner = fields.iter().zip(&names).fold(ctx, |ctx, (f, n)| self.e.push(ctx, *n, f.ty));
            branches.push((names, inner, b.body));
        }
        if shape.is_prop {
            return match &branches[..] {
                [] => Ok(self.unreachable(&format!("eliminated empty Prop '{}'", self.e.text(m.ind)))),
                [(names, inner, body)] => self.proof_branch(ctx, m, names, *inner, *body, shape.indices),
                _ => Ok(self.unreachable(&format!("unexpected multi-branch Prop match on '{}'", self.e.text(m.ind)))),
            };
        }
        let value = self.term(ctx, m.scrutinee)?;
        // The type tells which branches of a type such as `Vec[A](Succ(n))` are impossible: they have another one.
        let expected = if shape.indices > 0 { self.type_of(ctx, t)? } else { None };
        let mut erased = vec![];
        for (c, (names, inner, body)) in shape.ctors.iter().zip(branches) {
            let found = if expected.is_some() { self.type_of(inner, body)? } else { None };
            let (mut locals, mut fields) = (vec![], vec![]);
            for (name, keep) in names.into_iter().zip(&c.keep) {
                let name = if is_blank(name) { sym::WILD } else { name };
                locals.push(if *keep { Local::Value(name) } else { Local::Gone });
                if *keep {
                    fields.push(name);
                }
            }
            let body = if found.is_some() && found != expected {
                self.unreachable(&format!("impossible indexed branch {}.{}", self.e.text(m.ind), self.e.text(c.name)))
            } else {
                self.under(inner, &locals, body)?
            };
            erased.push(Branch { ctor: c.name, fields: self.m.names.add(fields), body });
        }
        let branches = self.m.branches.add(erased);
        Ok(self.add(Node::Match(self.e.base(m.ind), value, branches)))
    }

    /// The erased type of `t`, if it has one.
    fn type_of(&mut self, ctx: Ctx, t: Term) -> Res<Option<Ty>> {
        match attempt(self.e.infer(ctx, t))? {
            Ok(ty) => Ok(Some(self.ty(ctx, ty)?)),
            Err(_) => Ok(None),
        }
    }

    /// The only branch of a match on a proof. A field that is no proof is an index of the type of the proof.
    fn proof_branch(&mut self, ctx: Ctx, m: MatchParts, names: &[Name], inner: Ctx, body: Term, indices: usize) -> Res<Expr> {
        let c = self.e.data(m.ind).ctors[0].clone();
        let mut actual = vec![];
        if indices > 0
            && let Ok(ty) = attempt(self.e.infer(ctx, m.scrutinee))?
        {
            let ty = self.normalize(ctx, ty)?;
            let (head, args) = self.e.split(ty);
            if matches!(self.e.view(head), View::Ind(_)) {
                actual = args[m.num_params..].to_vec();
            }
        }
        let (mut locals, mut values) = (vec![], vec![]);
        for (i, &name) in names.iter().enumerate() {
            let field = self.e.var((c.fields.len() - 1 - i) as u32);
            let index = c.indices.iter().position(|&t| self.e.k.terms.same(t, field)).and_then(|p| actual.get(p).copied());
            locals.push(match index {
                Some(index) if !c.proofs[i] => {
                    let name = if is_blank(name) { self.numbered("_idx", i) } else { name };
                    values.push((name, self.term(ctx, index)?));
                    Local::Value(name)
                }
                _ => Local::Gone,
            });
        }
        let mut result = self.under(inner, &locals, body)?;
        for (name, value) in values.into_iter().rev() {
            if self.m.mentions(result, name) {
                result = self.add(Node::Let(name, value, result));
            }
        }
        Ok(result)
    }

    /// `e` with every branch of the match `e` changed by `f`.
    fn in_branches(&mut self, e: Expr, mut f: impl FnMut(&mut Self, Expr) -> Expr) -> Expr {
        let Node::Match(ind, value, branches) = self.m.get(e) else { return e };
        let mut new = self.m.branches.get(branches).to_vec();
        for b in &mut new {
            b.body = f(self, b.body);
        }
        let branches = self.m.branches.add(new);
        self.m.add(Node::Match(ind, value, branches), self.m.at(e))
    }

    /// Applies the function that `e` returns to the parameter `arg`.
    pub fn apply_to(&mut self, e: Expr, arg: Name) -> Expr {
        let at = self.m.at(e);
        let node = match self.m.get(e) {
            Node::Unreachable(_) => return e,
            Node::Lam(n, _, body) if n == arg => return body,
            Node::Lam(n, _, body) => {
                let value = self.add(Node::Var(arg));
                Node::Let(n, value, body)
            }
            Node::Let(n, value, body) if n != arg => Node::Let(n, value, self.apply_to(body, arg)),
            Node::Match(_, _, bs) if !self.m.branches.get(bs).iter().any(|b| self.m.names.get(b.fields).contains(&arg)) => {
                return self.in_branches(e, |s, b| s.apply_to(b, arg));
            }
            _ => Node::App(e, self.add(Node::Var(arg))),
        };
        self.m.add(node, at)
    }

    pub fn apply_to_unit(&mut self, e: Expr) -> Expr {
        let at = self.m.at(e);
        let node = match self.m.get(e) {
            Node::Unreachable(_) => return e,
            Node::Lam(n, _, body) if !self.m.mentions(body, n) => return body,
            Node::Let(n, value, body) => Node::Let(n, value, self.apply_to_unit(body)),
            Node::Match(..) => return self.in_branches(e, Self::apply_to_unit),
            _ => Node::App(e, self.add(Node::Unit)),
        };
        self.m.add(node, at)
    }
}
