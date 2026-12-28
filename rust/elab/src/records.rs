//! The parts of types: fields, indices, matches and projections.

use crate::terms::{Binder, View};
use crate::{Ctx, Elab, Level, Name, Res, Term, sym};
use tautic_kernel::env::Inductive;

/// What a type is at its outermost level, after computing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    Sort(Level),
    Int,
    Str,
    Ind(Name),
    Pi,
    Meta(Name),
    Other,
}

/// A branch of a match: the constructor, the names of its fields, and the body under them.
pub type NewBranch = (Name, Vec<Name>, Term);

impl Elab {
    /// The outermost part of `t`, which must not have solved parts.
    pub fn head(&mut self, ctx: Ctx, t: Term) -> Res<Head> {
        let known = |e: &Elab, t: Term| {
            Some(match e.view(t) {
                View::Sort(l) => Head::Sort(l),
                View::IntType => Head::Int,
                View::StrType => Head::Str,
                View::Pi(..) => Head::Pi,
                View::Const(m) if Elab::is_meta(m) => Head::Meta(m),
                _ => Head::Ind(e.head_ind(t)?),
            })
        };
        if let Some(head) = known(self, t) {
            return Ok(head);
        }
        use tautic_kernel::eval::V;
        let at = self.ask(ctx);
        let v = self.k.delay(at.scope, t);
        let c = self.k.force(v)?.1;
        Ok(match c.tag {
            V::Sort => Head::Sort(c.a),
            V::IntType => Head::Int,
            V::StrType => Head::Str,
            V::Ind => Head::Ind(c.a),
            V::Pi => Head::Pi,
            V::Const if c.len == 0 && Elab::is_meta(c.a) => Head::Meta(c.a),
            _ => Head::Other,
        })
    }

    /// The arguments of the type `t` in normal form.
    pub fn args_of(&mut self, ctx: Ctx, t: Term) -> Res<Vec<Term>> {
        let normal = self.normalize(ctx, t)?;
        Ok(self.split(normal).1)
    }

    /// The parameter of a function type and its result, in normal form.
    pub fn as_pi(&mut self, ctx: Ctx, t: Term) -> Res<Option<(Binder, Term)>> {
        if self.head(ctx, t)? != Head::Pi {
            return Ok(None);
        }
        let normal = self.normalize(ctx, t)?;
        let View::Pi(ty, result) = self.view(normal) else { return Ok(None) };
        Ok(Some((Binder { name: self.binder(normal), ty }, result)))
    }

    pub fn is_prop(&mut self, ctx: Ctx, t: Term) -> Res<bool> {
        Ok(crate::env::attempt(self.sort_of(ctx, t))? == Ok(0))
    }

    /// The declaration of a type. It has to exist.
    pub fn data(&self, name: Name) -> &Inductive {
        self.inductive(name).expect("a declared type")
    }

    pub fn ind_type(&mut self, name: Name) -> Term {
        let t = self.ind(name);
        self.type_of_head(t).expect("a declared type")
    }

    pub fn ctor_type(&mut self, ind: Name, ctor: Name) -> Term {
        let t = self.ctor(ind, ctor);
        self.type_of_head(t).expect("a declared constructor")
    }

    /// The type of a type or of its constructor `ctor`, with the names of the parameters for people to read.
    pub fn readable_type(&mut self, ind: Name, ctor: Option<Name>) -> Term {
        let names = self.env.types.get(ind).cloned().unwrap_or_default();
        let Some(c) = ctor else {
            let ty = self.ind_type(ind);
            return self.rename_params(ty, &[names.params, names.indices].concat());
        };
        let fields = self.data(ind).ctor(c).map_or(vec![], |i| self.field_names(ind, i));
        let ty = self.ctor_type(ind, c);
        self.rename_params(ty, &[names.params, fields].concat())
    }

    fn rename_params(&mut self, ty: Term, names: &[Name]) -> Term {
        match (names, self.view(ty)) {
            ([name, rest @ ..], View::Pi(domain, result)) => {
                let result = self.rename_params(result, rest);
                self.pi(*name, domain, result)
            }
            _ => ty,
        }
    }

    /// The names of the fields of constructor `i`.
    pub fn field_names(&self, ind: Name, i: usize) -> Vec<Name> {
        let names = self.env.types.get(ind).and_then(|t| t.fields.get(i)).cloned();
        names.unwrap_or_else(|| vec![sym::WILD; self.data(ind).ctors[i].fields.len()])
    }

    /// The fields of constructor `i` for these parameters.
    pub fn fields_of(&mut self, ind: Name, i: usize, params: &[Term]) -> Vec<Binder> {
        let types = self.data(ind).ctors[i].fields.clone();
        let names = self.field_names(ind, i);
        let bind = |(k, (name, ty)): (usize, (Name, Term))| Binder { name, ty: self.k.terms.instantiate(ty, params, k as u32) };
        names.into_iter().zip(types).enumerate().map(bind).collect()
    }

    /// The indices of a type for these parameters.
    pub fn indices_of(&mut self, ind: Name, params: &[Term]) -> Vec<Binder> {
        let types = self.data(ind).indices.clone();
        let names = self.env.types.get(ind).map(|t| t.indices.clone()).unwrap_or_default();
        let name = |k: usize| names.get(k).copied().unwrap_or(sym::WILD);
        let bind = |(k, ty)| Binder { name: name(k), ty: self.k.terms.instantiate(ty, params, k as u32) };
        types.into_iter().enumerate().map(bind).collect()
    }

    /// The indices of the result of constructor `i`, under its fields.
    pub fn result_indices(&mut self, ind: Name, i: usize, params: &[Term]) -> Vec<Term> {
        let c = &self.data(ind).ctors[i];
        let (arity, indices) = (c.fields.len() as u32, c.indices.clone());
        indices.into_iter().map(|t| self.k.terms.instantiate(t, params, arity)).collect()
    }

    /// The variables `count - 1` to 0.
    pub fn vars(&mut self, count: usize) -> Vec<Term> {
        (0..count as u32).rev().map(|i| self.var(i)).collect()
    }

    pub fn shift_all(&mut self, ts: &[Term], by: i32) -> Vec<Term> {
        ts.iter().map(|&t| self.shift(t, by)).collect()
    }

    pub fn ind_apps(&mut self, name: Name, args: &[Term]) -> Term {
        let head = self.ind(name);
        self.apps(head, args)
    }

    pub fn const_apps(&mut self, name: Name, args: &[Term]) -> Term {
        let head = self.constant(name);
        self.apps(head, args)
    }

    pub fn ctor_apps(&mut self, ind: Name, ctor: Name, args: &[Term]) -> Term {
        let head = self.ctor(ind, ctor);
        self.apps(head, args)
    }

    /// Constructor `i` applied to the parameters and to the variables for its fields, under these fields.
    pub fn ctor_of_vars(&mut self, ind: Name, i: usize, params: &[Term]) -> Term {
        let c = &self.data(ind).ctors[i];
        let (name, arity) = (c.name, c.fields.len());
        let mut args = self.shift_all(params, arity as i32);
        args.extend(self.vars(arity));
        self.ctor_apps(ind, name, &args)
    }

    /// The type of the branch for constructor `i`, under its fields.
    pub fn branch_type(&mut self, ind: Name, i: usize, params: &[Term], motive: Term) -> Term {
        let mut args = self.result_indices(ind, i, params);
        args.push(self.ctor_of_vars(ind, i, params));
        let motive = self.shift(motive, self.data(ind).ctors[i].fields.len() as i32);
        self.apps(motive, &args)
    }

    /// The type of a motive that gives types of the universe `level`.
    pub fn motive_type(&mut self, ind: Name, params: &[Term], level: Level) -> Term {
        let indices = self.indices_of(ind, params);
        let value = self.matched_type(ind, params, indices.len());
        let sort = self.sort(level);
        let scrut = self.name("_scrut");
        let inner = self.pi(scrut, value, sort);
        self.pis(&indices, inner)
    }

    /// The type for these parameters under `indices` variables, which are its indices.
    pub fn matched_type(&mut self, ind: Name, params: &[Term], indices: usize) -> Term {
        let mut args = self.shift_all(params, indices as i32);
        args.extend(self.vars(indices));
        self.ind_apps(ind, &args)
    }

    pub fn match_(&mut self, ind: Name, params: &[Term], motive: Term, value: Term, branches: &[NewBranch]) -> Term {
        let plain: Vec<_> = branches.iter().map(|b| (b.0, b.1.len() as u32, b.2)).collect();
        let t = self.k.terms.match_(ind, params, motive, value, &plain);
        let names: Vec<Name> = branches.iter().flat_map(|b| b.1.iter().copied()).collect();
        if names.is_empty() { t } else { self.k.terms.named_list(t, &names) }
    }

    /// `value.field` and its type, for a value of the record `name` with these type arguments.
    pub fn project(&mut self, value: Term, name: Name, params: &[Term], field: Name) -> Option<(Term, Term)> {
        let index = self.env.records.get(name)?.iter().position(|&f| f == field)?;
        Some((self.read_field(index, value, name, params), self.field_type(index, value, name, params)))
    }

    /// A field type can refer to earlier fields, so the motive reads them from the value that it abstracts.
    fn read_field(&mut self, i: usize, of: Term, name: Name, params: &[Term]) -> Term {
        let fields = self.env.records.get(name).unwrap().clone();
        let inner = self.shift_all(params, 1);
        let v = self.var(0);
        let result = self.field_type(i, v, name, &inner);
        let (own, bound) = (self.ind_apps(name, params), self.name("_s"));
        let motive = self.lam(bound, own, result);
        let ctor = self.data(name).ctors[0].name;
        let body = self.var((fields.len() - 1 - i) as u32);
        self.match_(name, params, motive, of, &[(ctor, fields, body)])
    }

    fn field_type(&mut self, i: usize, of: Term, name: Name, params: &[Term]) -> Term {
        let ty = self.data(name).ctors[0].fields[i];
        let ty = self.k.terms.instantiate(ty, params, i as u32);
        let mut earlier = vec![];
        for k in 0..i {
            let used = self.mentions_var(ty, (i - 1 - k) as u32);
            earlier.push(if used { self.read_field(k, of, name, params) } else { self.k.terms.str_type() });
        }
        self.instantiate(ty, &earlier)
    }
}
