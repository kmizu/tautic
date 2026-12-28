//! Strict positivity: a type may not occur to the left of an arrow in its own constructors.
//! A field may pass a type of the block to an earlier inductive type, as in `List[Rose[A]]`. The
//! constructors of that container are then checked too, with its parameters filled in.

use crate::check::{Ctx, EMPTY};
use crate::env::{Constructor, Decl, Inductive};
use crate::eval::Scope;
use crate::term::{Level, Name, Tag, Term};
use crate::{Error, Kernel, Res, fail};

/// Instances of containers that one type may use. Bounds the search through types whose parameters grow.
const MAX_INSTANCES: usize = 64;

struct Search {
    /// The types of the block.
    names: Vec<Name>,
    sort: Level,
    /// The scope of the parameters of the block.
    params: Ctx,
    /// The containers seen so far, with their parameters under those of the block.
    instances: Vec<(Name, Vec<Term>)>,
}

fn violation<T>(reason: &str) -> Res<T> {
    fail("K006", format!("Strict positivity violation: {}", reason.replacen("it ", "the declared type ", 1)))
}

impl Kernel {
    /// Whether the types of `block`, whose universes are valid, occur only positively in them. This says nothing about
    /// whether they have a meaning at all, and `check_inductives` asks again. It is here to compare the answers with Lean.
    pub fn is_positive(&mut self, block: &[Inductive]) -> Result<(), Error> {
        self.heap.reset();
        self.declare_families(block, Default::default());
        let result = self.check_positivity(block);
        block.iter().for_each(|d| self.env.remove(d.name));
        result.map(|_| ())
    }

    /// Check the constructors of `block`, whose families are declared. Returns the containers, in the order of their numbers.
    pub(crate) fn check_positivity(&mut self, block: &[Inductive]) -> Res<Vec<Name>> {
        let mut containers = vec![];
        for d in block {
            let params = d.params.iter().fold(EMPTY, |ctx, &ty| {
                let ty = self.delay(ctx.scope, ty);
                self.assume(ctx, ty).0
            });
            let mut s = Search { names: block.iter().map(|d| d.name).collect(), sort: d.sort, params, instances: vec![] };
            self.positive_ctors(&mut s, d, params.scope)?;
            containers.extend(s.instances.into_iter().map(|i| i.0));
        }
        containers.sort_unstable();
        containers.dedup();
        Ok(containers)
    }

    /// Check the constructors of `d`, whose parameters have the values in `telescope`.
    fn positive_ctors(&mut self, s: &mut Search, d: &Inductive, telescope: Scope) -> Res<()> {
        for c in &d.ctors {
            self.positive_ctor(s, c, telescope).map_err(|mut e| {
                if e.code == "K006" {
                    e.message += &format!(", in constructor '{}.{}'", self.names.get(d.name), self.names.get(c.name));
                }
                e
            })?;
        }
        Ok(())
    }

    fn positive_ctor(&mut self, s: &mut Search, c: &Constructor, telescope: Scope) -> Res<()> {
            let (mut scope, mut depth) = (telescope, s.params.depth);
            for &field in &c.fields {
                let field = self.normal(scope, depth, field)?;
                self.positive(s, field, depth - s.params.depth)?;
                let v = self.heap.var(depth);
                scope = self.heap.bind(scope, v);
                depth += 1;
            }
            for &index in &c.indices {
                let index = self.normal(scope, depth, index)?;
                if self.terms.mentions(index, &s.names) {
                    return violation("it occurs in an index of the result of a constructor");
                }
            }
        Ok(())
    }

    fn normal(&mut self, scope: Scope, depth: u32, t: Term) -> Res<Term> {
        self.new_judgment();
        let v = self.delay(scope, t);
        self.quote(depth, v)
    }

    /// Whether the normal type `ty`, under `locals` variables besides the parameters, may be the type of a field.
    fn positive(&mut self, s: &mut Search, mut ty: Term, mut locals: u32) -> Res<()> {
        loop {
            if !self.terms.mentions(ty, &s.names) {
                return Ok(());
            }
            let n = self.terms.node(ty);
            if n.tag != Tag::Pi {
                break;
            }
            if self.terms.mentions(Term(n.a), &s.names) {
                return violation("it occurs to the left of '=>'");
            }
            ty = Term(n.b);
            locals += 1;
        }
        let (head, args) = self.terms.split_apps(ty);
        let head = self.terms.node(head);
        if head.tag != Tag::Ind {
            return violation("it occurs in a position that is not strictly positive");
        }
        if s.names.contains(&head.a) {
            if args.iter().any(|&a| self.terms.mentions(a, &s.names)) {
                return violation("it occurs inside its own type arguments");
            }
            return Ok(());
        }
        let Some(decl) = self.inductive(head.a) else {
            return violation("it occurs in a position that is not strictly positive");
        };
        let Decl::Inductive(container, ..) = &*decl else { unreachable!() };
        self.positive_instance(s, container, &args, locals)
    }

    fn positive_instance(&mut self, s: &mut Search, container: &Inductive, args: &[Term], locals: u32) -> Res<()> {
        let count = container.params.len();
        if args.len() != count + container.indices.len() || args[count..].iter().any(|&a| self.terms.mentions(a, &s.names)) {
            return violation("it occurs in an index of another type");
        }
        if container.sort != s.sort {
            return violation("it occurs inside a type of another universe");
        }
        let args = &args[..count];
        if args.iter().any(|&a| self.terms.mentions_vars(a, locals)) {
            return violation("it occurs in parameters that depend on another field");
        }
        let outer: Vec<Term> = args
            .iter()
            .map(|&a| {
                let a = self.terms.shift(a, -(locals as i32));
                self.terms.plain(a)
            })
            .collect();
        if s.instances.iter().any(|i| i.0 == container.name && i.1 == outer) {
            return Ok(());
        }
        let members: Vec<_> = container.family().into_iter().filter_map(|n| self.inductive(n)).collect();
        // Members of a block share their parameters, so they are one instance.
        for member in &members {
            let Decl::Inductive(d, ..) = &**member else { unreachable!() };
            if !s.instances.iter().any(|i| i.0 == d.name && i.1 == outer) {
                s.instances.push((d.name, outer.clone()));
            }
        }
        if s.instances.len() > MAX_INSTANCES {
            return violation("it is nested in too many different instances of other types");
        }
        let telescope = outer.iter().fold(0, |scope, &a| {
            let v = self.delay(s.params.scope, a);
            self.heap.bind(scope, v)
        });
        for member in &members {
            let Decl::Inductive(d, ..) = &**member else { unreachable!() };
            let (mut scope, mut depth) = (telescope, s.params.depth);
            for &index in &d.indices {
                let index = self.normal(scope, depth, index)?;
                if self.terms.mentions(index, &s.names) {
                    return violation("it occurs in the type of an index of another type");
                }
                let v = self.heap.var(depth);
                scope = self.heap.bind(scope, v);
                depth += 1;
            }
            self.positive_ctors(s, d, telescope)?;
        }
        Ok(())
    }
}
