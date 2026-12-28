//! The universe levels of the names in one declaration.
//!
//! A declaration is written for `Type`. A use in a larger universe refers to a copy, such as `List^1`, in which every
//! universe is one higher. The kernel checks the copy like any other declaration.
//!
//! A declaration is first read with level 0 everywhere, and nothing is remembered about levels. Only when that fails,
//! it is read again with notes on the arguments that did not fit. They tell which names need a higher level.
//! Levels only grow, so the result has the lowest ones.

use crate::env::attempt;
use crate::terms::View;
use crate::{Ctx, Elab, Fail, Name, Res, Span, Tag, Term, sym};
use tautic_kernel::check::Flags;
use tautic_kernel::env::{Constructor, Inductive};

pub(crate) const HIGHEST: u32 = 8;

/// The offset where a name is used, and the name without a level.
type Place = (u32, Name);

struct Argument {
    place: Place,
    ctx: Ctx,
    term: Term,
    expected: Term,
}

/// The notes of one attempt.
#[derive(Default)]
pub struct Universes {
    levels: Vec<(Place, u32)>,
    /// The places of names, by the label of the term.
    places: Vec<Place>,
    arguments: Vec<Argument>,
    requests: Vec<(Place, u32)>,
}

fn raise(all: &mut Vec<(Place, u32)>, at: Place, difference: u32) {
    match all.iter_mut().find(|r| r.0 == at) {
        Some(r) => r.1 = r.1.max(difference),
        None => all.push((at, difference)),
    }
}

impl Elab {
    /// `List` for `List^1`.
    pub fn base(&self, name: Name) -> Name {
        self.env.copies.get(name).map_or(name, |c| c.0)
    }

    fn level(&self, name: Name) -> u32 {
        self.env.copies.get(name).map_or(0, |c| c.1)
    }

    /// The name of the copy of `name` that is `by` universes higher.
    fn raised_name(&mut self, name: Name, by: u32) -> Name {
        let (base, level) = (self.base(name), self.level(name) + by);
        if level == 0 {
            return base;
        }
        let text = format!("{}^{level}", self.text(base));
        self.name(&text)
    }

    /// `name`, or its copy for larger universes if this use needs one.
    pub fn leveled(&mut self, name: Name, at: Span) -> Name {
        let Some(u) = &self.universes else { return name };
        let place = (at.start, self.base(name));
        let by = u.levels.iter().find(|l| l.0 == place).map_or(0, |l| l.1);
        if by == 0 { name } else { self.raised_name(name, by) }
    }

    /// The name `head`, with a note of where it was written.
    pub fn written(&mut self, head: Term, name: Name, at: Span) -> Term {
        let place = (at.start, self.base(name));
        let Some(u) = &mut self.universes else { return head };
        u.places.push(place);
        self.k.terms.placed(head, u.places.len() as u32)
    }

    fn place_of(&self, t: Term) -> Option<Place> {
        let u = self.universes.as_ref()?;
        let n = self.k.terms.head(t);
        if !matches!(n.tag, Tag::Const | Tag::Ind | Tag::Ctor) {
            return None;
        }
        u.places.get(n.label.number().checked_sub(1)? as usize).copied()
    }

    /// `function` was given `term` for a parameter of type `expected`.
    pub fn note_argument(&mut self, function: Term, ctx: Ctx, term: Term, expected: Term) {
        if self.universes.is_none() || !self.ends_in_type(expected) {
            return;
        }
        if let Some(place) = self.place_of(function) {
            self.universes.as_mut().unwrap().arguments.push(Argument { place, ctx, term, expected });
        }
    }

    /// `term` has the type `found` where `expected` was needed.
    pub fn note_mismatch(&mut self, error: &mut Fail, term: Term, expected: Term, found: Term) {
        if self.universes.is_none() {
            return;
        }
        let difference = self.gap(expected, found);
        if difference < 0 {
            self.request(term, difference.unsigned_abs() as u32);
        } else {
            error.too_high = difference as u32;
        }
    }

    /// `error` was found in an argument of `function`.
    pub fn note_failed(&mut self, error: &mut Fail, function: Term) {
        let difference = std::mem::take(&mut error.too_high);
        if difference > 0 {
            self.request(function, difference);
        }
    }

    fn request(&mut self, term: Term, difference: u32) {
        if let Some(at) = self.place_of(term) {
            raise(&mut self.universes.as_mut().unwrap().requests, at, difference);
        }
    }

    /// The levels for the next attempt, if a higher level can help.
    fn next_levels(&mut self) -> Res<Option<Vec<(Place, u32)>>> {
        let mut u = self.universes.take().unwrap_or_default();
        for a in std::mem::take(&mut u.arguments).into_iter().rev() {
            let depth = self.depth(a.ctx);
            let (term, ctx) = (self.zonk(a.term, depth), self.zonk_ctx(a.ctx));
            if self.k.terms.has_meta(term) {
                continue;
            }
            if let Ok(found) = attempt(self.infer(ctx, term))? {
                let expected = self.zonk(a.expected, depth);
                let (expected, found) = (self.normalize(ctx, expected)?, self.normalize(ctx, found)?);
                let difference = self.gap(expected, found);
                if difference > 0 {
                    raise(&mut u.requests, a.place, difference as u32);
                }
            }
        }
        for &(at, difference) in &u.requests {
            match u.levels.iter_mut().find(|l| l.0 == at) {
                Some(l) => l.1 += difference,
                None => u.levels.push((at, difference)),
            }
        }
        Ok((!u.requests.is_empty() && u.levels.iter().all(|l| l.1 <= HIGHEST)).then_some(u.levels))
    }

    /// Run `elaborate` with the lowest universe levels that work.
    pub fn with_levels<T>(&mut self, mut elaborate: impl FnMut(&mut Elab) -> Res<T>) -> Res<T> {
        let start = self.mark();
        let traced = self.trace.as_ref().map(|t| t.mark());
        let outer = self.universes.take();
        let first = elaborate(self);
        let result = match attempt(first) {
            Ok(Err(_)) => self.search_levels(start, traced, &mut elaborate),
            Ok(Ok(done)) => Ok(done),
            Err(limit) => Err(limit),
        };
        self.universes = outer;
        result
    }

    fn search_levels<T>(
        &mut self,
        start: crate::Mark,
        traced: Option<crate::trace::Mark>,
        elaborate: &mut impl FnMut(&mut Elab) -> Res<T>,
    ) -> Res<T> {
        let mut levels = vec![];
        loop {
            self.undo(start);
            if let (Some(trace), Some(mark)) = (&mut self.trace, traced) {
                trace.undo(mark);
            }
            for &((_, name), by) in &levels {
                let _ = self.copy(name, by)?;
            }
            self.universes = Some(Universes { levels, ..Default::default() });
            let error = match attempt(elaborate(self))? {
                Ok(done) => return Ok(done),
                Err(error) => error,
            };
            match self.next_levels()? {
                None => return Err(self.explain(error)),
                Some(higher) => {
                    self.undo(start);
                    for &((_, name), by) in &higher {
                        if let Err(reason) = self.copy(name, by)? {
                            return Err(error.hint(reason));
                        }
                    }
                    levels = higher;
                }
            }
        }
    }

    /// Say what a name such as `List^1` in the message is.
    fn explain(&self, error: Fail) -> Fail {
        let shown = [Some(&error.problem.message), error.expected.as_ref(), error.found.as_ref()];
        let shown = shown.into_iter().flatten().cloned().collect::<Vec<_>>().join(" ");
        let word = |c: char| c == '_' || c.is_ascii_alphanumeric();
        for (at, _) in shown.match_indices('^') {
            let start = shown[..at].rfind(|c| !word(c)).map_or(0, |i| i + shown[i..].chars().next().unwrap().len_utf8());
            let digits = shown[at + 1..].chars().take_while(char::is_ascii_digit).count();
            if start == at || digits == 0 {
                continue;
            }
            let (whole, name) = (&shown[start..at + 1 + digits], &shown[start..at]);
            let note = format!("'{whole}' is '{name}' for types in a larger universe, and the two do not mix");
            let hint = error.problem.hint.as_ref().map_or(note.clone(), |h| format!("{h}. {note}"));
            return error.hint(hint);
        }
        error
    }

    /// Whether a parameter of this type is a type, or a function to types.
    pub fn ends_in_type(&self, mut t: Term) -> bool {
        loop {
            match self.view(t) {
                View::Sort(level) => return level > 0,
                View::Pi(_, result) => t = result,
                _ => return false,
            }
        }
    }

    /// The name of the equality for values of the type `ty`.
    pub fn equality(&mut self, ctx: Ctx, ty: Term) -> Res<Name> {
        if let Ok(level) = attempt(self.sort_of(ctx, ty))?
            && level > 1
            && self.declared(sym::EQ)
            && self.copy(sym::EQ, level - 1)?.is_ok()
        {
            return Ok(self.raised_name(sym::EQ, level - 1));
        }
        Ok(sym::EQ)
    }

    /// How much higher the universes of `found` are, at the first place where the two terms differ in this.
    fn gap(&self, expected: Term, found: Term) -> i64 {
        let names = |a: Name, b: Name| {
            if self.base(a) == self.base(b) { self.level(b) as i64 - self.level(a) as i64 } else { 0 }
        };
        let both = |a, b, c, d| match self.gap(a, c) {
            0 => self.gap(b, d),
            n => n,
        };
        match (self.view(expected), self.view(found)) {
            _ if expected == found => 0,
            (View::Sort(i), View::Sort(j)) if i > 0 && j > 0 => j as i64 - i as i64,
            (View::Ind(a), View::Ind(b)) | (View::Const(a), View::Const(b)) | (View::Ctor(a, _), View::Ctor(b, _)) => names(a, b),
            (View::App(a, b), View::App(c, d)) | (View::Pi(a, b), View::Pi(c, d)) | (View::Lam(a, b), View::Lam(c, d)) => {
                both(a, b, c, d)
            }
            _ => 0,
        }
    }

    /// Add the copy of `name` that is `by` universes higher, with everything it needs.
    pub(crate) fn copy(&mut self, name: Name, by: u32) -> Copied {
        let target = self.raised_name(name, by);
        if by == 0 || self.declared(target) {
            return Ok(Ok(()));
        }
        if self.is_axiom(name) {
            let text = self.text(name);
            return Ok(Err(format!("'{text}' is an axiom, which holds only in the universe where it was declared")));
        }
        let is_type = self.inductive(name).is_some();
        if !is_type && self.def(name).is_none() {
            return Ok(Err(format!("Unknown name '{}'", self.text(name))));
        }
        // Leaving a level as it is gives terms that fit the rest of the program best. When a name is used both with a
        // type that was raised and with one that was not, only raising every use can work.
        let start = self.mark();
        let run = |e: &mut Elab, everywhere| if is_type { e.copy_types(name, by, everywhere) } else { e.copy_def(name, by, everywhere) };
        let Err(reason) = run(self, false)? else { return Ok(Ok(())) };
        self.undo(start);
        if run(self, true)?.is_ok() {
            return Ok(Ok(()));
        }
        self.undo(start);
        Ok(Err(reason))
    }

    fn copy_types(&mut self, name: Name, by: u32, everywhere: bool) -> Copied {
        let own = self.data(name).family();
        let mut r = Raising { by, own: own.clone(), everywhere, failure: None };
        let mut block = vec![];
        for &n in &own {
            let d = self.data(n).clone();
            let mut scope = vec![];
            let params = r.telescope(self, &d.params, &mut scope)?;
            let indices = r.telescope(self, &d.indices, &mut scope.clone())?;
            let mut ctors = vec![];
            for c in &d.ctors {
                let mut inner = scope.clone();
                let fields = r.telescope(self, &c.fields, &mut inner)?;
                let results = c.indices.iter().map(|&t| r.term(self, t, &inner)).collect::<Res<_>>()?;
                ctors.push(Constructor { name: c.name, fields, indices: results, proofs: vec![] });
            }
            let sort = if d.sort == 0 { 0 } else { d.sort + by };
            block.push(Inductive { name: self.raised_name(n, by), params, indices, sort, ctors, ..Default::default() });
        }
        if let Some(reason) = r.failure {
            return Ok(Err(reason));
        }
        if let Err(e) = attempt(self.k.check_inductives(&block))? {
            return Ok(Err(e.problem.message));
        }
        for (n, copy) in own.into_iter().zip(block) {
            self.describe(n, copy.name);
        }
        Ok(Ok(()))
    }

    fn copy_def(&mut self, name: Name, by: u32, everywhere: bool) -> Copied {
        let target = self.raised_name(name, by);
        let d = self.def(name).unwrap().clone();
        let mut r = Raising { by, own: vec![name], everywhere, failure: None };
        let (ty, body) = (r.term(self, d.ty, &[])?, r.term(self, d.body, &[])?);
        if let Some(reason) = r.failure {
            return Ok(Err(reason));
        }
        // The proof of an `ensures` unfolds its function, also one that hides its body from everything else.
        let function = self.env.postconditions.iter().find(|(_, all)| all.contains(&name)).map(|(f, _)| f);
        let hidden = function.map(|f| {
            let copy = self.raised_name(f, by);
            if self.def(copy).is_some() { copy } else { f }
        });
        let flags = Flags { transparent: d.transparent, property: d.property, partial: d.partial, ground_only: d.ground_only };
        let closed = hidden.and_then(|f| Some((f, self.def(f)?.transparent, self.def(f)?.ground_only)));
        if let Some((f, ..)) = closed {
            self.k.show_body(f, true, false);
        }
        let checked = self.k.check_def(target, ty, body, flags);
        if let Some((f, transparent, ground_only)) = closed {
            self.k.show_body(f, transparent, ground_only);
        }
        if let Err(e) = attempt(checked)? {
            return Ok(Err(e.problem.message));
        }
        self.describe(name, target);
        Ok(Ok(()))
    }

    /// What is known about a name holds for its copy too.
    fn describe(&mut self, name: Name, target: Name) {
        macro_rules! also {
            ($($table:ident)*) => { $(if let Some(v) = self.env.$table.get(name).cloned() { self.env.$table.set(target, v); })* };
        }
        also!(implicit types records traits no_extract preconditions postconditions);
        let copy = (self.base(name), self.level(name) + self.level_between(name, target));
        self.env.copies.set(target, copy);
        self.env.order.push(target);
    }

    fn level_between(&self, name: Name, target: Name) -> u32 {
        let level = |n: Name| self.text(n).rsplit_once('^').and_then(|(_, l)| l.parse::<u32>().ok()).unwrap_or(0);
        level(target) - if self.env.copies.has(name) { level(name) } else { 0 }
    }
}

/// The reason why there can be no copy, or a limit.
type Copied = Res<Result<(), String>>;

/// Raises the universes in the terms of one declaration. A name whose type arguments all stay as they were keeps its
/// level: `Eq[BigUInt]` is the same type in every copy. A scope tells for each variable whether its type was raised,
/// the innermost last.
struct Raising {
    by: u32,
    own: Vec<Name>,
    everywhere: bool,
    failure: Option<String>,
}

impl Raising {
    fn telescope(&mut self, e: &mut Elab, types: &[Term], scope: &mut Vec<bool>) -> Res<Vec<Term>> {
        let mut out = vec![];
        for &ty in types {
            let new = self.term(e, ty, scope)?;
            scope.push(new != ty);
            out.push(new);
        }
        Ok(out)
    }

    fn under(&mut self, e: &mut Elab, t: Term, scope: &[bool], raised: &[bool]) -> Res<Term> {
        self.term(e, t, &[scope, raised].concat())
    }

    fn term(&mut self, e: &mut Elab, t: Term, scope: &[bool]) -> Res<Term> {
        Ok(match e.view(t) {
            View::Sort(0) => t,
            View::Sort(level) => e.sort(level + self.by),
            View::App(..) | View::Const(_) | View::Ind(_) | View::Ctor(..) => {
                let (head, args) = e.split(t);
                let raised = args.iter().map(|&a| self.term(e, a, scope)).collect::<Res<Vec<_>>>()?;
                let new = match e.view(head) {
                    View::Const(n) => {
                        let n = self.refer(e, n, &args, &raised, scope, false)?;
                        e.constant(n)
                    }
                    View::Ind(n) => {
                        let n = self.refer(e, n, &args, &raised, scope, false)?;
                        e.ind(n)
                    }
                    View::Ctor(n, c) => {
                        let n = self.refer(e, n, &args, &raised, scope, true)?;
                        e.ctor(n, c)
                    }
                    // An unfolded function, as in the terms that tactics build.
                    View::Fix(_, ty, _) if self.keeps(e, ty, head, &args, &raised, scope) => head,
                    View::Mutual(n, i) if self.keeps(e, e.k.terms.member(n, i).1, head, &args, &raised, scope) => head,
                    _ => self.term(e, head, scope)?,
                };
                e.apps(new, &raised)
            }
            View::Match(m) => {
                let params: Vec<Term> = (0..m.num_params).map(|i| e.k.terms.term_at(m.params + i)).collect();
                let raised = params.iter().map(|&p| self.term(e, p, scope)).collect::<Res<Vec<_>>>()?;
                let ind = self.refer(e, m.ind, &params, &raised, scope, true)?;
                let motive = self.term(e, m.motive, scope)?;
                let value = self.term(e, m.scrutinee, scope)?;
                let outer: Vec<bool> = params.iter().zip(&raised).map(|(&p, &r)| self.changed(e, p, r, scope)).collect();
                let mut names = e.k.terms.name_list(t).to_vec().into_iter();
                let mut branches = vec![];
                for i in 0..m.num_branches {
                    let b = e.k.terms.branch(m, i);
                    let fields = e.data(m.ind).ctor(b.ctor).map_or(vec![], |c| e.data(m.ind).ctors[c].fields.clone());
                    // A field is raised if its type mentions something raised. Its own type parameters are those of the match.
                    let (mut inner, mut flags) = (outer.clone(), vec![]);
                    for f in fields {
                        let flag = e.ends_in_type(f) && ind != m.ind || self.changed(e, f, f, &inner);
                        inner.push(flag);
                        flags.push(flag);
                    }
                    let body = self.under(e, b.body, scope, &flags)?;
                    branches.push((b.ctor, (0..b.arity).map(|_| names.next().unwrap_or(sym::WILD)).collect(), body));
                }
                e.match_(ind, &raised, motive, value, &branches)
            }
            View::Mutual(n, _) => {
                let count = n.c / 3;
                let mut parts = vec![];
                let mut flags = vec![];
                for i in 0..count {
                    let ty = e.k.terms.member(n, i).1;
                    let new = self.term(e, ty, scope)?;
                    flags.push(new != ty);
                    parts.push(new);
                }
                let mut all = vec![];
                for i in 0..count {
                    all.push(parts[i as usize]);
                    all.push(self.under(e, e.k.terms.member(n, i).2, scope, &flags)?);
                }
                e.k.terms.rebuild(n, &all)
            }
            // The first part of a binder is the type of its variable.
            View::Pi(..) | View::Lam(..) | View::Let(..) | View::Fix(..) => {
                let parts = e.parts(t);
                let ty = self.term(e, parts[0].0, scope)?;
                let mut new = vec![ty];
                for &(p, binders) in &parts[1..] {
                    new.push(if binders == 0 { self.term(e, p, scope)? } else { self.under(e, p, scope, &[ty != parts[0].0])? });
                }
                e.k.terms.rebuild(e.k.terms.node(t), &new)
            }
            View::Op(_) | View::Farkas(_) => {
                let new = e.parts(t).iter().map(|&(p, _)| self.term(e, p, scope)).collect::<Res<Vec<_>>>()?;
                e.k.terms.rebuild(e.k.terms.node(t), &new)
            }
            View::Var(_) | View::IntType | View::Int | View::StrType | View::Str(_) => t,
        })
    }

    fn changed(&self, e: &Elab, old: Term, now: Term, scope: &[bool]) -> bool {
        old != now || scope.iter().rev().enumerate().any(|(i, &raised)| raised && e.mentions_var(old, i as u32))
    }

    fn keeps(&self, e: &Elab, ty: Term, head: Term, args: &[Term], raised: &[Term], scope: &[bool]) -> bool {
        self.stays(e, &positions(e, ty), args, raised, scope) && !self.changed(e, head, head, scope)
    }

    fn refer(&mut self, e: &mut Elab, name: Name, args: &[Term], raised: &[Term], scope: &[bool], params_only: bool) -> Res<Name> {
        if self.own.contains(&name) {
            return Ok(e.raised_name(name, self.by));
        }
        let types = match e.inductive(name) {
            Some(d) if params_only => {
                let types = d.params.iter().enumerate();
                types.filter(|(_, ty)| e.ends_in_type(**ty)).map(|(i, _)| i).collect()
            }
            Some(_) => {
                let ty = e.ind_type(name);
                positions(e, ty)
            }
            None => {
                let t = e.constant(name);
                e.type_of_head(t).map_or(vec![], |ty| positions(e, ty))
            }
        };
        if self.stays(e, &types, args, raised, scope) {
            return Ok(name);
        }
        if let Err(reason) = e.copy(name, self.by)? {
            self.failure.get_or_insert(reason);
        }
        Ok(e.raised_name(name, self.by))
    }

    /// Whether the type arguments at these positions are all given and none was raised.
    fn stays(&self, e: &Elab, types: &[usize], args: &[Term], raised: &[Term], scope: &[bool]) -> bool {
        types.is_empty() || !self.everywhere && types.iter().all(|&i| i < args.len() && !self.changed(e, args[i], raised[i], scope))
    }
}

/// The positions of the type arguments of a function with this type.
fn positions(e: &Elab, mut ty: Term) -> Vec<usize> {
    let (mut found, mut i) = (vec![], 0);
    while let View::Pi(domain, result) = e.view(ty) {
        if e.ends_in_type(domain) {
            found.push(i);
        }
        (ty, i) = (result, i + 1);
    }
    found
}
