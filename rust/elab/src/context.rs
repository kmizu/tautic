//! Local contexts. Extending one gives a number, so a context is as cheap to copy and compare as a term.

use crate::{Elab, Name, Term};
use std::collections::HashMap;
use tautic_kernel::Res;
use tautic_kernel::check::{Ctx as Scoped, EMPTY as NOTHING};

/// A list of local variables. 0 has none.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Ctx(pub u32);

pub const EMPTY: Ctx = Ctx(0);

/// A variable, with its type and value in the context before it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Entry {
    pub name: Name,
    pub ty: Term,
    pub value: Option<Term>,
}

struct Link {
    entry: Entry,
    parent: Ctx,
    depth: u32,
    /// The context itself if a variable in it has a value, or else the empty one.
    values: Ctx,
}

#[derive(Default)]
pub struct Contexts {
    links: Vec<Link>,
    ids: HashMap<(Entry, Ctx), Ctx>,
    /// For each context the question of the kernel for which its scope was made, and that scope.
    scopes: Vec<(u32, Scoped)>,
    /// Normal forms, for one version of the environment.
    normal: crate::Fast<(Term, u32), Term>,
    version: u64,
}

impl Contexts {
    pub fn push(&mut self, ctx: Ctx, entry: Entry) -> Ctx {
        let next = Ctx(self.links.len() as u32 + 1);
        let id = *self.ids.entry((entry, ctx)).or_insert(next);
        if id == next {
            let depth = self.depth(ctx) + 1;
            let values = if entry.value.is_some() { id } else { self.values(ctx) };
            let values = if values == EMPTY { EMPTY } else { id };
            self.links.push(Link { entry, parent: ctx, depth, values });
        }
        id
    }

    /// The part of a context that the normal form of a term depends on.
    fn values(&self, ctx: Ctx) -> Ctx {
        if ctx == EMPTY { EMPTY } else { self.links[ctx.0 as usize - 1].values }
    }

    pub fn depth(&self, ctx: Ctx) -> u32 {
        if ctx == EMPTY { 0 } else { self.links[ctx.0 as usize - 1].depth }
    }

    /// The innermost variable, and the context around it.
    pub fn last(&self, ctx: Ctx) -> Option<(Entry, Ctx)> {
        (ctx != EMPTY).then(|| {
            let link = &self.links[ctx.0 as usize - 1];
            (link.entry, link.parent)
        })
    }

    /// The variables, the innermost first. Each has the index of its place.
    pub fn iter(&self, ctx: Ctx) -> impl Iterator<Item = Entry> + '_ {
        let mut at = ctx;
        std::iter::from_fn(move || {
            let (entry, parent) = self.last(at)?;
            at = parent;
            Some(entry)
        })
    }

    /// The variables, the outermost first.
    pub fn entries(&self, ctx: Ctx) -> Vec<Entry> {
        let mut all: Vec<Entry> = self.iter(ctx).collect();
        all.reverse();
        all
    }

    /// The names, the outermost first.
    pub fn names(&self, ctx: Ctx) -> Vec<Name> {
        let mut all: Vec<Name> = self.iter(ctx).map(|e| e.name).collect();
        all.reverse();
        all
    }

    pub fn get(&self, ctx: Ctx, index: u32) -> Option<Entry> {
        self.iter(ctx).nth(index as usize)
    }

    /// The context without its `count` innermost variables.
    pub fn outer(&self, mut ctx: Ctx, count: u32) -> Ctx {
        for _ in 0..count {
            ctx = self.links[ctx.0 as usize - 1].parent;
        }
        ctx
    }
}

impl Elab {
    pub fn depth(&self, ctx: Ctx) -> u32 {
        self.contexts.depth(ctx)
    }

    pub fn push(&mut self, ctx: Ctx, name: Name, ty: Term) -> Ctx {
        self.contexts.push(ctx, Entry { name, ty, value: None })
    }

    pub fn push_value(&mut self, ctx: Ctx, name: Name, ty: Term, value: Term) -> Ctx {
        self.contexts.push(ctx, Entry { name, ty, value: Some(value) })
    }

    /// The type of the variable `index`, as a term in `ctx`.
    pub fn type_of_var(&mut self, ctx: Ctx, index: u32) -> Option<Term> {
        let entry = self.contexts.get(ctx, index)?;
        Some(self.k.terms.shift(entry.ty, index as i32 + 1))
    }

    /// The value of the variable `index` if it has one, as a term in `ctx`.
    pub fn value_of_var(&mut self, ctx: Ctx, index: u32) -> Option<Term> {
        let value = self.contexts.get(ctx, index)?.value?;
        Some(self.k.terms.shift(value, index as i32 + 1))
    }

    /// Start a question for the kernel about terms in `ctx`. Values from before must not be used afterwards.
    pub fn ask(&mut self, ctx: Ctx) -> Scoped {
        self.k.ask(&[]);
        self.scoped(ctx)
    }

    /// The scope of `ctx` for values of the current question.
    pub fn scoped(&mut self, ctx: Ctx) -> Scoped {
        let question = self.k.heap.question();
        let mut missing = vec![];
        let mut at = ctx;
        let mut scope = loop {
            match self.contexts.scopes.get(at.0 as usize) {
                _ if at == EMPTY => break NOTHING,
                Some(&(q, scope)) if q == question => break scope,
                _ => {
                    let (entry, parent) = self.contexts.last(at).unwrap();
                    missing.push((at, entry));
                    at = parent;
                }
            }
        };
        for (at, entry) in missing.into_iter().rev() {
            scope = self.extend(scope, entry);
            let slot = at.0 as usize;
            if self.contexts.scopes.len() <= slot {
                self.contexts.scopes.resize(slot + 1, (0, NOTHING));
            }
            self.contexts.scopes[slot] = (question, scope);
        }
        scope
    }

    fn extend(&mut self, scope: Scoped, entry: Entry) -> Scoped {
        let ty = self.k.delay(scope.scope, entry.ty);
        match entry.value {
            None => self.k.assume(scope, ty).0,
            Some(value) => {
                let value = self.k.delay(scope.scope, value);
                Scoped { scope: self.k.heap.declare(scope.scope, value, ty), depth: scope.depth + 1 }
            }
        }
    }

    pub fn normalize(&mut self, ctx: Ctx, t: Term) -> Res<Term> {
        let version = self.k.env.version();
        if self.contexts.version != version {
            self.contexts.normal.clear();
            self.contexts.version = version;
        }
        let key = self.contexts.values(ctx).0;
        if let Some(&found) = self.contexts.normal.get(&(t, key)) {
            return Ok(found);
        }
        let at = self.ask(ctx);
        let normal = self.k.normal_form(at.scope, at.depth, t)?;
        self.contexts.normal.insert((t, key), normal);
        self.contexts.normal.insert((normal, key), normal);
        Ok(normal)
    }

    pub fn convertible(&mut self, ctx: Ctx, left: Term, right: Term) -> Res<bool> {
        let at = self.ask(ctx);
        let (left, right) = (self.k.delay(at.scope, left), self.k.delay(at.scope, right));
        self.k.convertible(at.depth, left, right)
    }

    pub fn is_subtype(&mut self, ctx: Ctx, sub: Term, sup: Term) -> Res<bool> {
        let at = self.ask(ctx);
        let (sub, sup) = (self.k.delay(at.scope, sub), self.k.delay(at.scope, sup));
        self.k.is_subtype(at.depth, sub, sup)
    }

    pub fn check(&mut self, ctx: Ctx, t: Term, ty: Term) -> Res<()> {
        let at = self.ask(ctx);
        let ty = self.k.delay(at.scope, ty);
        self.k.check(at, t, ty)
    }

    pub fn sort_of(&mut self, ctx: Ctx, t: Term) -> Res<crate::Level> {
        let at = self.ask(ctx);
        self.k.sort_of(at, t)
    }

    /// The type of `t`, after checking `t`. It is written as in the declaration that gives it, and in normal form if
    /// it had to be computed.
    pub fn infer(&mut self, ctx: Ctx, t: Term) -> Res<Term> {
        let at = self.ask(ctx);
        self.infer_at(ctx, at, t)
    }

    fn infer_at(&mut self, ctx: Ctx, at: Scoped, t: Term) -> Res<Term> {
        use crate::terms::View::*;
        match self.view(t) {
            Lam(domain, body) => {
                self.k.sort_of(at, domain)?;
                let name = self.binder(t);
                let inner = self.push(ctx, name, domain);
                let at = self.scoped(inner);
                let result = self.infer_at(inner, at, body)?;
                Ok(self.pi(name, domain, result))
            }
            Let(domain, value, body) => {
                self.k.sort_of(at, domain)?;
                let ty = self.k.delay(at.scope, domain);
                self.k.check(at, value, ty)?;
                let inner = self.push_value(ctx, self.binder(t), domain, value);
                let at = self.scoped(inner);
                let result = self.infer_at(inner, at, body)?;
                Ok(self.instantiate(result, &[value]))
            }
            view => {
                let ty = self.k.infer(at, t)?;
                Ok(match view {
                    Var(i) => self.type_of_var(ctx, i).expect("the variable has a type"),
                    Fix(_, ty, _) => ty,
                    Mutual(n, selected) => self.k.terms.member(n, selected).1,
                    Const(_) | Ind(_) | Ctor(..) => self.type_of_head(t).expect("the kernel found it"),
                    _ => {
                        self.k.new_judgment();
                        self.k.quote(at.depth, ty)?
                    }
                })
            }
        }
    }
}
