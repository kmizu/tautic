//! Structural recursion: a function may call itself only on a part of its decreasing argument.

use crate::check::Ctx;
use crate::env::{Constructor, Decl, Inductive};
use crate::eval::{V, Val};
use crate::term::{Name, Node, PROP, Tag, Term};
use crate::{Kernel, Res, fail, policy};

/// Where the value of a variable or term stands below the decreasing argument.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum Place {
    #[default]
    Unrelated,
    /// The decreasing argument itself.
    Equal,
    Smaller,
}

/// The types on which a group of functions may decrease: the types declared together, and the containers
/// in which they are nested. Containers are used only for data. A constructor of a type in `Type(k)` has a
/// higher rank than each of its fields, whatever the parameters are.
#[derive(Default)]
struct Group {
    family: Vec<Name>,
    containers: Vec<Name>,
    data: bool,
}

/// What is known while the body of a function is checked.
#[derive(Default)]
pub(crate) struct Guard {
    group: Group,
    /// The decreasing arguments of the functions being defined.
    functions: Vec<u32>,
    /// The variables outside of these functions.
    outside: u32,
    /// The variables bound inside the bodies, after the functions.
    places: Vec<Place>,
}

impl Guard {
    fn depth(&self) -> u32 {
        self.outside + self.functions.len() as u32 + self.places.len() as u32
    }

    fn place(&self, index: u32) -> Place {
        let at = self.places.len().checked_sub(index as usize + 1);
        at.map_or(Place::Unrelated, |i| self.places[i])
    }

    /// The decreasing argument of the function that the variable `index` stands for.
    fn function(&self, index: u32) -> Option<u32> {
        let level = self.depth().checked_sub(index + 1)?.checked_sub(self.outside)?;
        self.functions.get(level as usize).copied()
    }
}

fn error<T>(reason: impl std::fmt::Display) -> Res<T> {
    fail("K020", format!("Termination error: {reason}"))
}

impl Kernel {
    /// Check that the functions, each a decreasing argument, a type and a body under all of them, end for all arguments.
    pub(crate) fn check_termination(&mut self, ctx: Ctx, functions: &[(u32, Term, Term)]) -> Res<()> {
        let mut decreasing = vec![];
        for &(at, ty, _) in functions {
            if at > i32::MAX as u32 {
                return error("the position of the decreasing argument is negative");
            }
            decreasing.push(self.decreasing_type(ctx, ty, at)?);
        }
        // Functions may be checked inside the types and bodies of others, but not while these are checked for termination.
        self.guard.group = self.group(&decreasing)?;
        self.guard.functions = functions.iter().map(|f| f.0).collect();
        self.guard.outside = ctx.depth;
        for (number, &(at, _, body)) in functions.iter().enumerate() {
            self.check_calls(at, body).map_err(|mut e| {
                if functions.len() > 1 && e.code == "K020" {
                    e.message += &format!(", in function {} of the group", number + 1);
                }
                e
            })?;
        }
        Ok(())
    }

    fn check_calls(&mut self, at: u32, body: Term) -> Res<()> {
            self.guard.places.clear();
            let mut t = body;
            for i in 0..=at {
                let n = self.terms.node(t);
                if n.tag != Tag::Lam {
                    return error("a function must bind its decreasing argument directly");
                }
                self.guarded(Term(n.a))?;
                self.guard.places.push(if i == at { Place::Equal } else { Place::Unrelated });
                t = Term(n.b);
            }
            self.guarded(t)?;
        Ok(())
    }

    /// The inductive type of argument number `at` of a function of type `ty`.
    fn decreasing_type(&mut self, ctx: Ctx, ty: Term, at: u32) -> Res<Name> {
        self.new_judgment();
        let mut ty = self.delay(ctx.scope, ty);
        for i in 0..=at {
            let (_, pi) = self.force(ty)?;
            if pi.tag != V::Pi {
                return error("the function has no such parameter as the decreasing one");
            }
            if i == at {
                let (_, domain) = self.force(Val(pi.a))?;
                if domain.tag == V::Ind {
                    return Ok(domain.a);
                }
                return error("the decreasing parameter must have an inductive type");
            }
            let v = self.heap.var(ctx.depth + i);
            ty = self.open(pi, v)?;
        }
        unreachable!()
    }

    fn group(&self, decreasing: &[Name]) -> Res<Group> {
        for &name in decreasing {
            let Some(Decl::Inductive(d, ..)) = self.env.get(name).map(|d| &**d) else { continue };
            let data = d.sort != PROP;
            let group = Group { family: d.family(), containers: if data { d.containers.clone() } else { vec![] }, data };
            if decreasing.iter().all(|n| group.family.contains(n) || group.containers.contains(n)) {
                return Ok(group);
            }
        }
        error("functions of a group must decrease on types that are declared or nested together")
    }

    fn guarded(&mut self, t: Term) -> Res<()> {
        // No function being defined is visible in `t`.
        if self.terms.loose(t) <= self.guard.places.len() as u32 {
            return Ok(());
        }
        self.step()?;
        let n = self.terms.node(t);
        match n.tag {
            Tag::Var => match self.guard.function(n.a) {
                Some(_) => error("a recursive function must be applied to a smaller argument"),
                None => Ok(()),
            },
            Tag::App => {
                let (head, args) = self.terms.split_apps(t);
                for &arg in &args {
                    self.guarded(arg)?;
                }
                let h = self.terms.node(head);
                if h.tag != Tag::Var {
                    return self.guarded(head);
                }
                let Some(at) = self.guard.function(h.a) else { return Ok(()) };
                match args.get(at as usize) {
                    None => error("a recursive call has too few arguments"),
                    Some(&arg) if self.place_of(arg)? == Place::Smaller => Ok(()),
                    Some(_) => error(format!("argument #{at} of a recursive call is not structurally smaller")),
                }
            }
            Tag::Let => {
                self.guarded(Term(n.a))?;
                self.guarded(Term(n.b))?;
                let place = self.place_of(Term(n.b))?;
                self.guard.places.push(place);
                self.guarded(Term(n.c))?;
                self.guard.places.pop();
                Ok(())
            }
            Tag::Match => {
                let m = self.terms.match_parts(n);
                for i in 0..m.num_params + 2 {
                    self.guarded(self.terms.term_at(m.params + i))?;
                }
                for i in 0..m.num_branches {
                    let before = self.enter_branch(n, i)?;
                    self.guarded(self.terms.branch(m, i).body)?;
                    self.guard.places.truncate(before);
                }
                Ok(())
            }
            _ => {
                let mut parts = vec![];
                self.terms.for_children(n, |t, binders| parts.push((t, binders)));
                for (part, binders) in parts {
                    let before = self.guard.places.len();
                    self.guard.places.resize(before + binders as usize, Place::Unrelated);
                    self.guarded(part)?;
                    self.guard.places.truncate(before);
                }
                Ok(())
            }
        }
    }

    /// Add the fields of branch `i` of the match `n`. Returns how many places there were before.
    fn enter_branch(&mut self, n: Node, i: usize) -> Res<usize> {
        let m = self.terms.match_parts(n);
        let branch = self.terms.branch(m, i);
        let before = self.guard.places.len();
        let related = self.guard.group.family.contains(&m.ind) || self.guard.group.containers.contains(&m.ind);
        let mut places = vec![Place::Unrelated; branch.arity as usize];
        let tracked = related && self.place_of(m.scrutinee)? != Place::Unrelated;
        if tracked {
            if let Some(decl) = self.inductive(m.ind) {
                let Decl::Inductive(d, ..) = &*decl else { unreachable!() };
                if let Some(c) = d.ctor(branch.ctor) {
                    let params: Vec<Term> = (0..m.num_params).map(|i| self.terms.term_at(m.params + i)).collect();
                    for (at, place) in places.iter_mut().enumerate().take(d.ctors[c].fields.len()) {
                        if policy::recursive_child(related, tracked, self.is_child(d, &params, &d.ctors[c], at)) {
                            *place = Place::Smaller;
                        }
                    }
                }
            }
        }
        self.guard.places.extend(places);
        Ok(before)
    }

    /// Whether field `at` of a value of the group holds a value of the group.
    fn is_child(&mut self, d: &Inductive, params: &[Term], c: &Constructor, at: usize) -> bool {
        let ty = c.fields[at];
        if self.guard.group.family.contains(&d.name) {
            let group = &self.guard.group;
            self.returns(ty, &group.family) || self.returns(ty, &group.containers) && self.terms.mentions(ty, &group.family)
        } else if params.len() == d.params.len() {
            let ty = self.terms.instantiate(ty, params, at as u32);
            let group = &self.guard.group;
            (self.returns(ty, &group.family) || self.returns(ty, &group.containers)) && self.terms.mentions(ty, &group.family)
        } else {
            false
        }
    }

    /// Whether `ty` is one of the types `names`, or a function to it.
    fn returns(&self, mut ty: Term, names: &[Name]) -> bool {
        loop {
            let n = self.terms.node(ty);
            if n.tag != Tag::Pi {
                let head = self.terms.head(ty);
                return head.tag == Tag::Ind && names.contains(&head.a);
            }
            ty = Term(n.b);
        }
    }

    /// Where the value of `t` stands. A child that is a function, applied to arguments, is a child. A match
    /// returns the value of one of its branches, so each branch must be at least as far down. That holds only for
    /// data: a proof that is moved to an equal proposition has no size, and propositional extensionality would
    /// make such a recursion contradictory.
    fn place_of(&mut self, t: Term) -> Res<Place> {
        self.step()?;
        let n = self.terms.node(t);
        Ok(match n.tag {
            Tag::Var => self.guard.place(n.a),
            Tag::App => {
                let head = self.terms.head(t);
                if head.tag == Tag::Var && self.guard.place(head.a) == Place::Smaller { Place::Smaller } else { Place::Unrelated }
            }
            Tag::Match if self.guard.group.data => {
                let count = self.terms.match_parts(n).num_branches;
                let mut found = if count == 0 { Place::Unrelated } else { Place::Smaller };
                for i in 0..count {
                    let before = self.enter_branch(n, i)?;
                    let place = self.place_of(self.terms.branch(self.terms.match_parts(n), i).body)?;
                    self.guard.places.truncate(before);
                    found = match (found, place) {
                        (Place::Unrelated, _) | (_, Place::Unrelated) => return Ok(Place::Unrelated),
                        (Place::Smaller, Place::Smaller) => Place::Smaller,
                        _ => Place::Equal,
                    };
                }
                found
            }
            _ => Place::Unrelated,
        })
    }
}
