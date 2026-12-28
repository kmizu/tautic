//! `match`: the cases of a program to one branch for each constructor.

use crate::metas::Store;
use crate::records::{Head, NewBranch};
use crate::terms::{Binder, View};
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, sym};
use num_bigint::BigInt;
use tautic_syntax::tree::{Expr, ExprId, MatchCase, Op, ParamBinder, PatId, Pattern, Range, Spanned, Stmt};

/// For each constructor that the cases cover, the names of its fields and the body.
type Expanded = Vec<Option<(Vec<Name>, ExprId)>>;

/// A case with a pattern for each column.
#[derive(Clone)]
struct Row {
    patterns: Vec<PatId>,
    guard: Option<ExprId>,
    body: ExprId,
}

/// What tells patterns apart that accept only some values.
#[derive(Clone, PartialEq, Eq)]
enum Key {
    Ctor(Name, usize),
    Number(BigInt),
    Text(Name),
}

impl Elab {
    /// The term and type of a `match`. With `expected`, that is the type.
    pub(crate) fn matching(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Option<Term>) -> Res<(Term, Term)> {
        let Expr::Match { scrutinee, motive, cases } = self.tree[e] else { unreachable!("not a match") };
        let span = self.span(e);
        let depth = self.depth(ctx);
        let cases = self.tree.get(cases).to_vec();
        let (value, ty) = self.infer_expr(s, ctx, scrutinee)?;
        let ty = self.zonk(ty, depth);
        let ind = match self.head(ctx, ty)? {
            Head::Ind(ind) => ind,
            Head::Int | Head::Str => return self.match_primitive(s, ctx, scrutinee, &cases, ty, expected, span),
            _ => {
                let normal = self.normalize(ctx, ty)?;
                let message = format!("Match scrutinee must have an inductive type, found '{}'", self.show(normal, ctx));
                return self.fail("E070", message, self.span(scrutinee));
            }
        };
        if self.inductive(ind).is_none() {
            let hint = if ind == sym::BOOL { " Add 'import Prelude.*'." } else { "" };
            return self.fail("E070", format!("Unknown inductive type '{}'.{hint}", self.text(ind)), self.span(scrutinee));
        }
        let args = self.args_of(ctx, ty)?;
        let (params, indices) = args.split_at(self.data(ind).params.len());
        let result = match expected {
            Some(ty) => ty,
            None => self.fresh_type(s, depth, "matchResult"),
        };
        let expanded = self.expand(ind, &cases, span, depth)?;
        let own = self.ind_apps(ind, params);
        self.warn_unreachable(scrutinee, &cases, Some(own));
        if expanded.iter().any(|c| c.is_none()) {
            if indices.is_empty() {
                return self.missing(ind, &expanded, span);
            }
            return self.match_some(s, ctx, (ind, params, indices), value, result, &expanded, span);
        }
        let expanded: Vec<(Vec<Name>, ExprId)> = expanded.into_iter().flatten().collect();
        // In a function with `termination_by`, what a branch knows about the value helps to show that measures decrease.
        if self.now.measured.is_some() && motive.is_none() && indices.is_empty() && self.inductive(sym::EQ).is_some() {
            return Ok((self.match_with_facts(s, ctx, ind, params, own, value, result, &expanded)?, result));
        }
        let motive = match motive {
            Some(motive) => self.written_motive(s, ctx, ind, params, motive)?,
            None => self.motive(ind, params, indices, value, result),
        };
        let mut branches = vec![];
        for (i, (names, body)) in expanded.into_iter().enumerate() {
            branches.push(self.branch(s, ctx, ind, i, params, motive, names, body)?);
        }
        Ok(self.matched(ind, params, indices, motive, value, &branches))
    }

    fn matched(&mut self, ind: Name, params: &[Term], indices: &[Term], motive: Term, value: Term, branches: &[NewBranch]) -> (Term, Term) {
        let term = self.match_(ind, params, motive, value, branches);
        let ty = self.apps(motive, indices);
        (term, self.app(ty, value))
    }

    fn missing<T>(&self, ind: Name, expanded: &Expanded, span: Span) -> Res<T> {
        let ctors = self.data(ind).ctors.iter().zip(expanded);
        let names: Vec<&str> = ctors.filter(|(_, e)| e.is_none()).map(|(c, _)| self.text(c.name)).collect();
        self.fail("E071", format!("Non-exhaustive match on '{}': missing case(s) for {}", self.text(ind), names.join(", ")), span)
    }

    /// The context in the branch for constructor `i`, whose fields get `names`.
    fn with_fields(&mut self, ctx: Ctx, ind: Name, i: usize, params: &[Term], names: &[Name]) -> Ctx {
        let fields = self.fields_of(ind, i, params);
        fields.iter().zip(names).fold(ctx, |ctx, (f, &name)| self.push(ctx, name, f.ty))
    }

    #[allow(clippy::too_many_arguments)]
    fn branch(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        ind: Name,
        i: usize,
        params: &[Term],
        motive: Term,
        names: Vec<Name>,
        body: ExprId,
    ) -> Res<NewBranch> {
        let inner = self.with_fields(ctx, ind, i, params, &names);
        let wanted = self.branch_type(ind, i, params, motive);
        let body = self.check_expr(s, inner, body, wanted)?;
        Ok((self.data(ind).ctors[i].name, names, body))
    }

    /// Each branch gets a proof that the value is the constructor that it handles.
    #[allow(clippy::too_many_arguments)]
    fn match_with_facts(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        ind: Name,
        params: &[Term],
        own: Term,
        value: Term,
        result: Term,
        cases: &[(Vec<Name>, ExprId)],
    ) -> Res<Term> {
        let eq = self.equality(ctx, own)?;
        let [bound, scrut] = ["_wfBranchEq", "_wfScrut"].map(|n| self.name(n));
        let fact = self.name(&format!("_wf_eq_{}", self.depth(ctx)));
        let args = [self.shift(own, 1), self.shift(value, 1), self.var(0)];
        let (domain, inner) = (self.ind_apps(eq, &args), self.shift(result, 2));
        let body = self.pi(bound, domain, inner);
        let motive = self.lam(scrut, own, body);
        let mut branches = vec![];
        for (i, (names, body)) in cases.iter().enumerate() {
            let arity = names.len() as i32;
            let inner = self.with_fields(ctx, ind, i, params, names);
            let args = [self.shift(own, arity), self.shift(value, arity), self.ctor_of_vars(ind, i, params)];
            let known = self.ind_apps(eq, &args);
            let inner = self.push(inner, fact, known);
            let wanted = self.shift(result, arity + 1);
            let body = self.check_expr(s, inner, *body, wanted)?;
            branches.push((self.data(ind).ctors[i].name, names.clone(), self.lam(fact, known, body)));
        }
        let term = self.match_(ind, params, motive, value, &branches);
        let refl = self.ctor_apps(eq, sym::REFL_CTOR, &[own, value]);
        Ok(self.app(term, refl))
    }

    /// The function from the indices and the value to the result type. Where these are variables, the result can depend
    /// on them.
    pub(crate) fn motive(&mut self, ind: Name, params: &[Term], indices: &[Term], value: Term, result: Term) -> Term {
        let count = indices.len() as u32;
        let var = |e: &Elab, t| if let View::Var(i) = e.view(t) { Some(i) } else { None };
        let value = var(self, value);
        let indices: Vec<Option<u32>> = indices.iter().map(|&t| var(self, t)).collect();
        let body = self.k.terms.map_vars(result, 0, &mut |terms, i, under| {
            let to = if value == Some(i) {
                0
            } else if let Some(at) = indices.iter().position(|&x| x == Some(i)) {
                count - at as u32
            } else {
                i + count + 1
            };
            terms.var(to + under)
        });
        self.motive_with(ind, params, body)
    }

    /// `body` under the indices and the value.
    pub(crate) fn motive_with(&mut self, ind: Name, params: &[Term], body: Term) -> Term {
        let mut binders = self.indices_of(ind, params);
        let ty = self.matched_type(ind, params, binders.len());
        binders.push(Binder { name: self.name("_scrut"), ty });
        self.lams(&binders, body)
    }

    fn written_motive(&mut self, s: &mut Store, ctx: Ctx, ind: Name, params: &[Term], motive: ExprId) -> Res<Term> {
        let ty = self.motive_type(ind, params, 1);
        if let Some(found) = self.tried(|e| e.check_expr(s, ctx, motive, ty))? {
            return Ok(found);
        }
        let ty = self.motive_type(ind, params, 0);
        self.check_expr(s, ctx, motive, ty)
    }

    /// A match without the cases that the index of the value rules out, as in `head(v: Vec[A](Succ(n)))` without `Nil`.
    /// The motive looks at that index. For the other constructors it gives a type that has a value anyway.
    #[allow(clippy::too_many_arguments)]
    fn match_some(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        (ind, params, indices): (Name, &[Term], &[Term]),
        value: Term,
        result: Term,
        expanded: &Expanded,
        span: Span,
    ) -> Res<(Term, Term)> {
        let types = self.indices_of(ind, params);
        let count = indices.len();
        let mut chosen = None;
        for at in 0..count {
            let index = self.normalize(ctx, indices[at])?;
            let View::Ctor(of, actual) = self.view(self.split(index).0) else { continue };
            let ctors = self.data(ind).ctors.iter().zip(expanded);
            let apart = ctors.filter(|(_, e)| e.is_none()).all(|(c, _)| {
                matches!(self.view(self.split(c.indices[at]).0), View::Ctor(i, c) if i == of && c != actual)
            });
            let (head, args) = self.split(types[at].ty);
            if apart && matches!(self.view(head), View::Ind(n) if n == of) {
                chosen = Some((at, of, args[..self.data(of).params.len()].to_vec(), actual));
                break;
            }
        }
        let Some((at, of, of_params, actual)) = chosen else { return self.missing(ind, expanded, span) };

        let under = count as i32 + 1;
        let index_type = self.shift(types[at].ty, (count - at) as i32 + 1);
        let known = self.zonk(result, self.depth(ctx));
        let level = crate::env::attempt(self.sort_of(ctx, known))?.unwrap_or(1);
        // A type with a value, and the value.
        let known = |e: &Elab, n| e.inductive(n).is_some();
        let filler = if level == 0 && known(self, sym::TRUE) {
            Some((sym::TRUE, sym::INTRO))
        } else if known(self, sym::UNIT) {
            Some((sym::UNIT, sym::MK))
        } else {
            None
        };
        let other = match filler {
            Some((ty, _)) => self.ind(ty),
            None => index_type,
        };
        let result = self.shift(result, under);
        let mut choices = vec![];
        for i in 0..self.data(of).ctors.len() {
            let (name, names) = (self.data(of).ctors[i].name, self.field_names(of, i));
            let body = if name == actual { result } else { other };
            choices.push((name, names.clone(), self.shift(body, names.len() as i32)));
        }
        let (sort, d) = (self.sort(level), self.name("_d"));
        let inner = self.lam(d, index_type, sort);
        let of_params = self.shift_all(&of_params, under - at as i32);
        let index = self.var((count - at) as u32);
        let body = self.match_(of, &of_params, inner, index, &choices);
        let motive = self.motive_with(ind, params, body);

        let mut branches = vec![];
        for (i, case) in expanded.iter().enumerate() {
            branches.push(match case {
                Some((names, body)) => self.branch(s, ctx, ind, i, params, motive, names.clone(), *body)?,
                None => {
                    let value = match filler {
                        Some((ty, ctor)) => self.ctor(ty, ctor),
                        None => self.result_indices(ind, i, params)[at],
                    };
                    (self.data(ind).ctors[i].name, self.field_names(ind, i), value)
                }
            });
        }
        Ok(self.matched(ind, params, indices, motive, value, &branches))
    }

    /// A match on a `BigInt` or `String`: a chain of comparisons.
    #[allow(clippy::too_many_arguments)]
    fn match_primitive(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        scrutinee: ExprId,
        cases: &[MatchCase],
        ty: Term,
        expected: Option<Term>,
        span: Span,
    ) -> Res<(Term, Term)> {
        let text = self.head(ctx, ty)? == Head::Str;
        let type_name = if text { "String" } else { "BigInt" };
        let last = cases.iter().position(|c| c.guard.is_none() && self.accepts_all(c.pattern));
        let Some(last) = last else {
            let message = format!("Non-exhaustive match on '{type_name}': add an unguarded fallback 'case _ => ...' branch");
            return self.fail("E071", message, span);
        };
        self.warn_unreachable(scrutinee, cases, None);
        let at = self.span(scrutinee);
        let name = match self.tree[scrutinee] {
            Expr::Var { .. } => None,
            _ => Some(self.name(&format!("_pmScrut_{}", span.start))),
        };
        let value = name.map_or(scrutinee, |name| self.var_expr(name, at));
        let bound = |e: &mut Elab, pattern: PatId, body: ExprId, at: Span| match e.tree[pattern] {
            Pattern::Var { name } => e.with_val(name, value, body, pattern.span(&e.tree), at),
            _ => body,
        };
        let mut chain = bound(self, cases[last].pattern, cases[last].body, cases[last].span);
        for c in cases[..last].iter().rev() {
            let at = c.span.to(self.span(chain));
            let here = c.pattern.span(&self.tree);
            if self.accepts_all(c.pattern) {
                let condition = c.guard.expect("only the last case accepts everything");
                chain = self.tree.expr(Expr::If { condition, yes: c.body, no: chain }, at);
                chain = bound(self, c.pattern, chain, at);
                continue;
            }
            let literal = match self.tree[c.pattern] {
                Pattern::StrLit { value } if text => Expr::StrLit { value },
                Pattern::ZLit { value } if !text => Expr::ZLit { value },
                Pattern::BigUIntLit { value } if !text => Expr::ZLit { value: self.tree.big(value.into()) },
                _ => {
                    let wanted = if text { "string" } else { "integer" };
                    let message = format!("Invalid pattern in match on '{type_name}' (expected {wanted} literal or '_')");
                    return self.fail("E072", message, here);
                }
            };
            let literal = self.tree.expr(literal, here);
            let mut condition = self.tree.expr(Expr::BinaryOp { op: Op::Equal, left: value, right: literal }, here);
            if let Some(guard) = c.guard {
                let at = here.to(self.span(guard));
                condition = self.tree.expr(Expr::BinaryOp { op: Op::AndAlso, left: condition, right: guard }, at);
            }
            chain = self.tree.expr(Expr::If { condition, yes: c.body, no: chain }, at);
        }
        if let Some(name) = name {
            chain = self.with_val(name, scrutinee, chain, at, span);
        }
        match expected {
            Some(ty) => Ok((self.check_expr(s, ctx, chain, ty)?, ty)),
            None => self.infer_expr(s, ctx, chain),
        }
    }

    // Patterns with parts.

    fn accepts_all(&self, p: PatId) -> bool {
        matches!(self.tree[p], Pattern::Wildcard | Pattern::Var { .. })
    }

    fn pattern(&mut self, p: Pattern, at: Span) -> PatId {
        self.tree.pattern(p, at)
    }

    fn ctor_pattern(&mut self, qualifier: Name, name: Name, args: &[PatId], at: Span) -> PatId {
        let args = self.tree.list(args);
        self.pattern(Pattern::Ctor { qualifier: Some(qualifier), name, args }, at)
    }

    /// Literals of types with constructors are constructors.
    fn as_ctor(&mut self, p: PatId) -> PatId {
        let at = p.span(&self.tree);
        match self.tree[p] {
            Pattern::BigUIntLit { value: 0 } => self.ctor_pattern(sym::BIG_UINT, sym::ZERO, &[], at),
            Pattern::BigUIntLit { value } if value > 0 => {
                let less = self.pattern(Pattern::BigUIntLit { value: value - 1 }, at);
                self.ctor_pattern(sym::BIG_UINT, sym::SUCC, &[less], at)
            }
            Pattern::BoolLit { value } => self.ctor_pattern(sym::BOOL, if value { sym::TRUE } else { sym::FALSE }, &[], at),
            Pattern::Cons { head, tail } => self.ctor_pattern(sym::LIST, sym::CONS, &[head, tail], at),
            Pattern::ListLit { elements } => {
                let nil = self.ctor_pattern(sym::LIST, sym::NIL, &[], at);
                self.tree.get(elements).to_vec().into_iter().rev().fold(nil, |tail, head| {
                    let at = head.span(&self.tree).to(tail.span(&self.tree));
                    self.ctor_pattern(sym::LIST, sym::CONS, &[head, tail], at)
                })
            }
            _ => p,
        }
    }

    /// One branch for each constructor, from cases in any order with patterns in patterns.
    fn expand(&mut self, ind: Name, cases: &[MatchCase], span: Span, depth: u32) -> Res<Expanded> {
        let base = self.base(ind);
        let mut rows = vec![];
        for c in cases {
            let mut pattern = self.as_ctor(c.pattern);
            let at = pattern.span(&self.tree);
            // `case Point(x, y)` for a case class, which has the constructor `Point.Mk`.
            if let Pattern::Ctor { qualifier: None, name, args } = self.tree[pattern]
                && name == base
                && matches!(&self.data(ind).ctors[..], [c] if c.name == sym::MK)
            {
                pattern = self.pattern(Pattern::Ctor { qualifier: Some(name), name: sym::MK, args }, at);
            }
            match self.tree[pattern] {
                Pattern::Wildcard | Pattern::Var { .. } => {}
                Pattern::Ctor { qualifier, name, args } => {
                    if let Some(q) = qualifier.filter(|&q| q != base) {
                        let [q, c, ty] = [q, name, ind].map(|n| self.text(n));
                        return self.fail("E072", format!("Pattern constructor '{q}.{c}' does not match type '{ty}'"), at);
                    }
                    let Some(i) = self.data(ind).ctor(name) else {
                        let message = format!("Inductive '{}' has no constructor '{}'", self.text(ind), self.text(name));
                        let mut error = Diag::new("E076", message, self.at(at));
                        error.problem.hint = self.ctor_hint(ind, name);
                        return Err(error);
                    };
                    let arity = self.data(ind).ctors[i].fields.len();
                    if args.len as usize != arity {
                        let [ty, c] = [ind, name].map(|n| self.text(n));
                        let message = format!("Constructor '{ty}.{c}' expects {arity} pattern argument(s), got {}", args.len);
                        return self.fail("E077", message, at);
                    }
                }
                _ => return self.fail("E075", format!("Unsupported pattern for '{}'", self.text(ind)), at),
            }
            rows.push((pattern, c.guard, c.body));
        }
        let mut result = vec![];
        for i in 0..self.data(ind).ctors.len() {
            let ctor = self.data(ind).ctors[i].name;
            // Inner matches on the same constructor must not hide outer fields.
            let mut fields = vec![];
            for (k, f) in self.field_names(ind, i).into_iter().enumerate() {
                fields.push(self.name(&format!("_f{depth}_{k}_{}", self.text(f))));
            }
            let mut kept: Vec<Row> = vec![];
            for &(pattern, guard, body) in &rows {
                let at = pattern.span(&self.tree);
                match self.tree[pattern] {
                    Pattern::Ctor { name, args, .. } if name == ctor => {
                        kept.push(Row { patterns: self.tree.get(args).to_vec(), guard, body });
                    }
                    Pattern::Ctor { .. } => {}
                    p => {
                        let patterns = self.wildcards(fields.len(), at);
                        let Pattern::Var { name } = p else {
                            kept.push(Row { patterns, guard, body });
                            continue;
                        };
                        let mut value = self.ctor_expr(base, ctor, at);
                        if !fields.is_empty() {
                            let args: Vec<ExprId> = fields.iter().map(|&f| self.var_expr(f, at)).collect();
                            value = self.call_expr(value, &args, at);
                        }
                        let guard = guard.map(|g| self.with_val(name, value, g, at, at));
                        kept.push(Row { patterns, guard, body: self.with_val(name, value, body, at, at) });
                    }
                }
            }
            result.push(match kept.first() {
                None => None,
                Some(first) if first.guard.is_none() && first.patterns.iter().all(|&p| self.accepts_all(p)) => {
                    let name = |(p, f): (&PatId, &Name)| if let Pattern::Var { name } = self.tree[*p] { name } else { *f };
                    Some((first.patterns.iter().zip(&fields).map(name).collect(), first.body))
                }
                Some(_) => {
                    let body = self.columns(&fields, &kept, span)?;
                    Some((fields, body))
                }
            });
        }
        Ok(result)
    }

    fn wildcards(&mut self, count: usize, at: Span) -> Vec<PatId> {
        (0..count).map(|_| self.pattern(Pattern::Wildcard, at)).collect()
    }

    /// `body` with the names that `patterns` give to the variables `columns`.
    fn with_names(&mut self, columns: &[Name], patterns: &[PatId], body: ExprId, span: Span) -> ExprId {
        let mut vals = vec![];
        for (&p, &column) in patterns.iter().zip(columns) {
            let at = p.span(&self.tree);
            match self.tree[p] {
                Pattern::Var { name } if name != column => {
                    let value = self.var_expr(column, at);
                    vals.push(Stmt::LocalVal { name, ty: None, value, span: at });
                }
                _ => {}
            }
        }
        self.block_expr(&vals, body, span)
    }

    /// The program that finds the first row that accepts the values of the variables `columns`.
    fn columns(&mut self, columns: &[Name], rows: &[Row], span: Span) -> Res<ExprId> {
        let Some((first, later)) = rows.split_first() else {
            return self.fail("E071", "Non-exhaustive match (a guarded case might fail without a matching fallback)", span);
        };
        let nested = |e: &Elab, row: &Row| row.patterns.iter().position(|&p| !e.accepts_all(p));
        let Some(column) = nested(self, first) else {
            let body = self.with_names(columns, &first.patterns, first.body, span);
            let Some(guard) = first.guard else { return Ok(body) };
            let no = self.columns(columns, later, span)?;
            let condition = self.with_names(columns, &first.patterns, guard, span);
            return Ok(self.tree.expr(Expr::If { condition, yes: body, no }, span));
        };
        let without = |mut row: Row, at: usize| {
            let p = row.patterns.remove(at);
            (p, row)
        };
        if rows.iter().any(|r| r.guard.is_some()) {
            // The rows after the first are a function, which each way to miss the first one calls.
            let no = self.columns(columns, later, span)?;
            let rest = self.name(&format!("_mgFb_{}_{}", span.start, rows.len()));
            let (unused, bool) = (self.name("_unused"), self.var_expr(sym::BOOL, span));
            let params = self.tree.list(&[ParamBinder::new(unused, Some(bool), span)]);
            let function = self.tree.expr(Expr::Arrow { params, body: no, pi: false }, span);
            let yes = self.tree.expr(Expr::BoolLit { value: true }, span);
            let call = self.call_name(rest, &[yes], span, span);
            let name = columns[column];
            let mut others = columns.to_vec();
            others.remove(column);
            let (pattern, first) = without(first.clone(), column);
            let patterns = self.wildcards(others.len(), span);
            let body = match first.guard {
                _ if !others.is_empty() => self.columns(&others, &[first, Row { patterns, guard: None, body: call }], span)?,
                Some(condition) => self.tree.expr(Expr::If { condition, yes: first.body, no: call }, span),
                None => first.body,
            };
            let any = self.pattern(Pattern::Wildcard, span);
            let cases = [
                MatchCase { pattern, body, guard: None, span: pattern.span(&self.tree) },
                MatchCase { pattern: any, body: call, guard: None, span },
            ];
            let value = self.var_expr(name, span);
            let matched = self.match_expr(value, &cases, span);
            return Ok(self.with_val(rest, function, matched, span, span));
        }
        let column = (0..columns.len()).find(|&c| rows.iter().any(|r| !self.accepts_all(r.patterns[c]))).unwrap_or(column);
        let mut others = columns.to_vec();
        let name = others.remove(column);
        // When a row can still fail in another column, the rows after it have to stay in reach.
        let elsewhere = |r: &Row| r.patterns.iter().enumerate().any(|(c, &p)| c != column && !self.accepts_all(p));
        if rows.len() > 1 && rows.iter().any(elsewhere) {
            return self.split_column(column, name, &others, rows, span);
        }
        let mut cases = vec![];
        for row in rows {
            let (pattern, row) = without(row.clone(), column);
            let body = if others.is_empty() { row.body } else { self.columns(&others, &[row], span)? };
            cases.push(MatchCase { pattern, body, guard: None, span: pattern.span(&self.tree) });
        }
        let value = self.var_expr(name, span);
        Ok(self.match_expr(value, &cases, span))
    }

    fn key(&self, p: PatId) -> Option<Key> {
        Some(match self.tree[p] {
            Pattern::Ctor { name, args, .. } => Key::Ctor(name, args.len as usize),
            Pattern::BigUIntLit { value } => Key::Number(value.into()),
            Pattern::ZLit { value } => Key::Number(self.tree.bigs[value.0 as usize].clone()),
            Pattern::StrLit { value } => Key::Text(value),
            _ => return None,
        })
    }

    /// Matches one column. Each constructor or literal in it keeps, in order, the rows that agree with it, and `case _`
    /// keeps those that accept everything.
    fn split_column(&mut self, column: usize, name: Name, others: &[Name], rows: &[Row], span: Span) -> Res<ExprId> {
        // In a column with `Succ`, numbers are constructors too. Otherwise they may be of type BigInt.
        let is_unary = |r: &Row| matches!(self.tree[r.patterns[column]], Pattern::Ctor { name: sym::ZERO | sym::SUCC, .. });
        let unary = rows.iter().any(is_unary);
        let mut all = vec![];
        for row in rows {
            let mut row = row.clone();
            let mut p = row.patterns.remove(column);
            if unary || !matches!(self.tree[p], Pattern::BigUIntLit { .. }) {
                p = self.as_ctor(p);
            }
            let at = p.span(&self.tree);
            row.body = self.with_names(&[name], &[p], row.body, at);
            all.push((p, self.key(p), row));
        }
        let mut cases = vec![];
        let mut seen: Vec<&Key> = vec![];
        for (first, key, _) in &all {
            let Some(key) = key.as_ref().filter(|k| !seen.contains(k)) else { continue };
            seen.push(key);
            let at = first.span(&self.tree);
            let (mut columns, mut pattern) = (vec![], *first);
            if let Pattern::Ctor { qualifier, name: ctor, args } = self.tree[*first] {
                for i in 0..args.len {
                    columns.push(self.name(&format!("{}_{i}", self.text(name))));
                }
                let args: Vec<PatId> = columns.iter().map(|&name| self.pattern(Pattern::Var { name }, at)).collect();
                let args = self.tree.list(&args);
                pattern = self.pattern(Pattern::Ctor { qualifier, name: ctor, args }, at);
            }
            let mut kept = vec![];
            for (p, own, row) in &all {
                if own.as_ref().is_none_or(|k| k == key) {
                    let mut patterns = match self.tree[*p] {
                        Pattern::Ctor { args, .. } => self.tree.get(args).to_vec(),
                        _ => self.wildcards(columns.len(), p.span(&self.tree)),
                    };
                    patterns.extend(&row.patterns);
                    kept.push(Row { patterns, ..row.clone() });
                }
            }
            columns.extend(others);
            let body = self.columns(&columns, &kept, span)?;
            cases.push(MatchCase { pattern, body, guard: None, span: at });
        }
        let rest: Vec<Row> = all.iter().filter(|(_, key, _)| key.is_none()).map(|(.., row)| row.clone()).collect();
        if !rest.is_empty() {
            let body = self.columns(others, &rest, span)?;
            let pattern = self.pattern(Pattern::Wildcard, span);
            cases.push(MatchCase { pattern, body, guard: None, span });
        }
        let value = self.var_expr(name, span);
        Ok(self.match_expr(value, &cases, span))
    }

    // Cases that no value can reach.

    /// Warn about each case for which the cases before it take every value that it accepts. A case that only the indices
    /// of a type rule out is not reported. `ty` is the type of the matched value, if it has constructors.
    fn warn_unreachable(&mut self, scrutinee: ExprId, cases: &[MatchCase], ty: Option<Term>) {
        // The matches on fields that `columns` makes have cases that the source does not have.
        let made = |text: &str| {
            text.strip_prefix("_f").is_some_and(|t| t.trim_start_matches(|c: char| c.is_ascii_digit()).starts_with('_') && !t.starts_with('_'))
        };
        if cases.len() < 2 || matches!(self.tree[scrutinee], Expr::Var { name } if made(self.text(name))) {
            return;
        }
        let mut earlier: Vec<Vec<Shape>> = vec![];
        for c in cases {
            let row = vec![Shape::Written(c.pattern)];
            if !self.reaches(&mut 0, earlier.clone(), row.clone(), vec![ty], 0) {
                let message = "This case is never reached: the cases before it take every value that it accepts";
                let mut warning = *Diag::new("W001", message, self.at(c.pattern.span(&self.tree)));
                warning.problem.warning = true;
                self.env.warnings.push(warning);
            }
            if c.guard.is_none() {
                earlier.push(row);
            }
        }
    }

    /// Whether `row` accepts values that no row of `earlier` accepts. The rows have a pattern for each type. The search can
    /// take exponential time, so it gives up at a limit and then says yes.
    fn reaches(&mut self, steps: &mut u32, earlier: Vec<Vec<Shape>>, row: Vec<Shape>, types: Vec<Option<Term>>, depth: u32) -> bool {
        *steps += 1;
        if *steps > 10_000 || depth > 500 {
            return true;
        }
        // The next column is the last one of each list.
        let Some((first, rest)) = row.split_last() else { return earlier.is_empty() };
        let (ty, types) = types.split_last().expect("a type for each pattern");
        let is_unary = |p: &Shape| {
            matches!(p, Shape::Written(p) if matches!(self.tree[*p], Pattern::Ctor { name: sym::ZERO | sym::SUCC, .. }))
        };
        let unary = is_unary(first) || earlier.iter().any(|r| is_unary(r.last().unwrap()));
        let split = |e: &Elab, r: Vec<Shape>| {
            let mut r = r;
            (e.accepts(r.pop().unwrap(), unary), r)
        };
        let rows: Vec<(Accepts, Vec<Shape>)> = earlier.into_iter().map(|r| split(self, r)).collect();
        let only = |accepts: &dyn Fn(&Accepts) -> bool| -> Vec<Vec<Shape>> {
            rows.iter().filter(|(a, _)| accepts(a)).map(|(_, r)| r.clone()).collect()
        };
        let mut with_ctor = |e: &mut Elab, name: Name, args: &[Shape]| {
            let mut kept = vec![];
            for (accepts, r) in &rows {
                let args = match accepts {
                    Accepts::Ctor(n, own) if *n == name && own.len() == args.len() => own.clone(),
                    Accepts::All => vec![Shape::Any; args.len()],
                    _ => continue,
                };
                kept.push([r.clone(), args.into_iter().rev().collect()].concat());
            }
            let row = [rest.to_vec(), args.iter().rev().copied().collect()].concat();
            let fields = e.field_types(*ty, name, args.len());
            let types = [types.to_vec(), fields.into_iter().rev().collect()].concat();
            e.reaches(steps, kept, row, types, depth + 1)
        };
        match self.accepts(*first, unary) {
            Accepts::Ctor(name, args) => with_ctor(self, name, &args),
            Accepts::Only(key) => {
                let kept = only(&|a| matches!(a, Accepts::All) || matches!(a, Accepts::Only(k) if *k == key));
                self.reaches(steps, kept, rest.to_vec(), types.to_vec(), depth + 1)
            }
            Accepts::All => {
                let used = |name| rows.iter().any(|(a, _)| matches!(a, Accepts::Ctor(n, _) if *n == name));
                let ctors: Option<Vec<(Name, usize)>> = ty
                    .and_then(|t| self.inductive(self.head_ind(t)?))
                    .map(|d| d.ctors.iter().map(|c| (c.name, c.fields.len())).collect());
                let some = rows.iter().any(|(a, _)| matches!(a, Accepts::Ctor(..)));
                match ctors {
                    Some(all) if some && all.iter().all(|c| used(c.0)) => {
                        all.into_iter().any(|(name, arity)| with_ctor(self, name, &vec![Shape::Any; arity]))
                    }
                    _ => {
                        let kept = only(&|a| matches!(a, Accepts::All));
                        self.reaches(steps, kept, rest.to_vec(), types.to_vec(), depth + 1)
                    }
                }
            }
        }
    }

    fn field_types(&mut self, ty: Option<Term>, ctor: Name, count: usize) -> Vec<Option<Term>> {
        let unknown = vec![None; count];
        let Some(ty) = ty else { return unknown };
        let (head, params) = self.split(ty);
        let View::Ind(ind) = self.view(head) else { return unknown };
        let Some(d) = self.inductive(ind) else { return unknown };
        let (wanted, Some(i)) = (d.params.len(), d.ctor(ctor)) else { return unknown };
        if d.ctors[i].fields.len() != count || params.len() < wanted {
            return unknown;
        }
        self.fields_of(ind, i, &params[..wanted]).into_iter().map(|b| Some(b.ty)).collect()
    }

    fn accepts(&self, p: Shape, unary: bool) -> Accepts {
        let p = match p {
            Shape::Any => return Accepts::All,
            Shape::Number(0) => return Accepts::Ctor(sym::ZERO, vec![]),
            Shape::Number(n) => return Accepts::Ctor(sym::SUCC, vec![Shape::Number(n - 1)]),
            Shape::Items(items, at) => {
                return match self.tree.get(items).get(at as usize) {
                    None => Accepts::Ctor(sym::NIL, vec![]),
                    Some(&first) => Accepts::Ctor(sym::CONS, vec![Shape::Written(first), Shape::Items(items, at + 1)]),
                };
            }
            Shape::Written(p) => p,
        };
        match self.tree[p] {
            Pattern::Wildcard | Pattern::Var { .. } => Accepts::All,
            Pattern::Ctor { name, args, .. } => Accepts::Ctor(name, self.tree.get(args).iter().map(|&p| Shape::Written(p)).collect()),
            Pattern::BoolLit { value } => Accepts::Ctor(if value { sym::TRUE } else { sym::FALSE }, vec![]),
            Pattern::Cons { head, tail } => Accepts::Ctor(sym::CONS, vec![Shape::Written(head), Shape::Written(tail)]),
            Pattern::ListLit { elements } => self.accepts(Shape::Items(elements, 0), unary),
            Pattern::BigUIntLit { value } if unary && value >= 0 => self.accepts(Shape::Number(value), unary),
            _ => Accepts::Only(self.key(p).expect("a literal")),
        }
    }
}

/// A pattern, or a part of one that the program does not write.
#[derive(Clone, Copy)]
enum Shape {
    Any,
    Written(PatId),
    Number(i32),
    /// The list literal from this element on.
    Items(Range<PatId>, u32),
}

enum Accepts {
    All,
    Ctor(Name, Vec<Shape>),
    Only(Key),
}
