//! Expressions to terms. Types flow in both directions: into an expression where one is expected, and out of it.

use crate::env::Hole;
use crate::metas::Store;
use crate::records::Head;
use crate::terms::{Binder, View};
use crate::{Ctx, Diag, Elab, Fail, Name, Res, Span, Term, sym};
use num_bigint::BigInt;
use tautic_kernel::term::op;
use tautic_syntax::tree::{Expr, ExprId, MatchCase, Op, ParamBinder, Pattern, Range, Spanned, Stmt};

/// Up to here a literal of `BigUInt` is a chain of `Succ`, which proofs can take apart.
const LARGEST_UNARY: u32 = 1_000_000;

impl Elab {
    pub(crate) fn fail<T>(&self, code: &'static str, message: impl Into<String>, at: Span) -> Res<T> {
        Err(Diag::new(code, message, self.at(at)))
    }

    /// Run `f`, and take back what it declared if it fails. A limit still ends the whole declaration.
    pub fn attempt<T>(&mut self, f: impl FnOnce(&mut Elab) -> Res<T>) -> Res<Result<T, Fail>> {
        let mark = self.mark();
        let result = crate::env::attempt(f(self))?;
        if result.is_err() {
            self.undo(mark);
        }
        Ok(result)
    }

    /// The type of `e`, read only to look at it, or nothing if it has an error.
    pub(crate) fn look(&mut self, ctx: Ctx, e: ExprId) -> Res<Option<Term>> {
        if let Some(&found) = self.now.looked.get(&(e, ctx.0)) {
            return Ok(found);
        }
        let (mark, trace) = (self.mark(), self.trace.take());
        let s = &mut self.store();
        let found = crate::env::attempt(self.infer_expr(s, ctx, e));
        self.trace = trace;
        let found = found?;
        self.undo(mark);
        let found = found.ok().map(|(_, ty)| self.zonk(ty, self.depth(ctx)));
        // With an unknown part in the context, the answer may change.
        if !self.contexts.iter(ctx).any(|v| self.k.terms.has_meta(v.ty)) {
            self.now.looked.insert((e, ctx.0), found);
        }
        Ok(found)
    }

    /// Whether `name` is neither a local variable nor declared, so that a word such as `refl` has its own meaning.
    pub(crate) fn is_free(&self, ctx: Ctx, name: Name) -> bool {
        !self.is_local(ctx, name) && !self.declared(name)
    }

    pub(crate) fn is_local(&self, ctx: Ctx, name: Name) -> bool {
        self.contexts.iter(ctx).any(|e| e.name == name)
    }

    pub(crate) fn require(&self, name: Name, at: Span) -> Res<()> {
        if self.declared(name) {
            return Ok(());
        }
        self.fail("E080", format!("Operator requires '{}' to be in scope (try 'import Prelude.*')", self.text(name)), at)
    }

    // New syntax, for forms that stand for others.

    pub(crate) fn var_expr(&mut self, name: Name, at: Span) -> ExprId {
        self.tree.expr(Expr::Var { name }, at)
    }

    pub(crate) fn select_expr(&mut self, receiver: ExprId, member: Name, at: Span) -> ExprId {
        self.tree.expr(Expr::Select { receiver, member }, at)
    }

    /// `ind.ctor`
    pub(crate) fn ctor_expr(&mut self, ind: Name, ctor: Name, at: Span) -> ExprId {
        let owner = self.var_expr(ind, at);
        self.select_expr(owner, ctor, at)
    }

    pub(crate) fn call_expr(&mut self, callee: ExprId, args: &[ExprId], at: Span) -> ExprId {
        let args = self.tree.list(args);
        self.tree.expr(Expr::Call { callee, args }, at)
    }

    pub(crate) fn call_name(&mut self, function: Name, args: &[ExprId], at: Span, span: Span) -> ExprId {
        let callee = self.var_expr(function, at);
        self.call_expr(callee, args, span)
    }

    pub(crate) fn block_expr(&mut self, stmts: &[Stmt], result: ExprId, at: Span) -> ExprId {
        if stmts.is_empty() {
            return result;
        }
        let stmts = self.tree.list(stmts);
        self.tree.expr(Expr::Block { stmts, result }, at)
    }

    /// `{ val name = value; result }`
    pub(crate) fn with_val(&mut self, name: Name, value: ExprId, result: ExprId, span: Span, at: Span) -> ExprId {
        self.block_expr(&[Stmt::LocalVal { name, ty: None, value, span }], result, at)
    }

    pub(crate) fn match_expr(&mut self, scrutinee: ExprId, cases: &[MatchCase], at: Span) -> ExprId {
        let cases = self.tree.list(cases);
        self.tree.expr(Expr::Match { scrutinee, motive: None, cases }, at)
    }

    pub(crate) fn span(&self, e: ExprId) -> Span {
        e.span(&self.tree)
    }

    pub(crate) fn exprs(&self, list: Range<ExprId>) -> Vec<ExprId> {
        self.tree.get(list).to_vec()
    }

    /// An expression that stands for `term`.
    pub(crate) fn elaborated(&mut self, term: Term, ty: Term, at: Span) -> ExprId {
        let e = self.var_expr(sym::EMPTY, at);
        self.now.read.insert(e, (term, ty));
        e
    }

    // Types.

    /// The type or proposition that `e` stands for.
    pub fn elaborate_type(&mut self, s: &mut Store, ctx: Ctx, e: ExprId) -> Res<Term> {
        let span = self.span(e);
        match self.tree[e] {
            Expr::Arrow { params, body, pi } => {
                let mut params = self.tree.get(params).to_vec();
                // `(A, B) => C` is a function type here. In the place of a value it binds two names.
                if !pi && params.iter().all(|p| p.ty.is_none()) {
                    for p in &mut params {
                        p.ty = Some(self.var_expr(p.name, p.span));
                        p.name = sym::WILD;
                    }
                }
                self.function_type(s, ctx, &params, body)
            }
            Expr::Exists { params, body } => self.exists(s, ctx, &self.tree.get(params).to_vec(), body, span),
            Expr::Refinement { binder, base, predicate } => {
                let (domain, predicate) = self.refinement(s, ctx, binder, base, predicate, span)?;
                let head = self.type_operator(ctx, sym::SUBSET, span, domain);
                Ok(self.apps(head, &[domain, predicate]))
            }
            Expr::BinaryOp { op: o @ (Op::And | Op::Or), left, right } => self.connective(s, ctx, o, left, right, span),
            Expr::BinaryOp { op: Op::Same, left, right } => self.equation(s, ctx, left, right, span),
            Expr::BinaryOp { op: Op::Differ, left, right } => {
                let t = self.equation(s, ctx, left, right, span)?;
                self.negation(t, span)
            }
            Expr::UnaryOp { op: Op::Complement, operand } => {
                let t = self.elaborate_type(s, ctx, operand)?;
                self.negation(t, span)
            }
            _ => {
                let (term, found) = self.infer_expr(s, ctx, e)?;
                let ty = self.zonk(found, self.depth(ctx));
                match self.head(ctx, ty)? {
                    Head::Sort(_) | Head::Meta(_) => Ok(term),
                    Head::Ind(sym::BOOL) if self.inductive(sym::EQ).is_some() => Ok(self.comparison(term)),
                    _ => self.fail("E040", format!("Expected a type expression, found term of type '{}'", self.show(ty, ctx)), span),
                }
            }
        }
    }

    pub(crate) fn connective(&mut self, s: &mut Store, ctx: Ctx, o: Op, left: ExprId, right: ExprId, at: Span) -> Res<Term> {
        let l = self.elaborate_type(s, ctx, left)?;
        let r = self.elaborate_type(s, ctx, right)?;
        let name = if o == Op::And { sym::AND } else { sym::OR };
        self.require(name, at)?;
        Ok(self.ind_apps(name, &[l, r]))
    }

    pub(crate) fn negation(&mut self, t: Term, at: Span) -> Res<Term> {
        self.require(sym::NOT, at)?;
        Ok(self.const_apps(sym::NOT, &[t]))
    }

    /// The proposition that a comparison is true. A type and an argument for `Prop` both use it.
    fn comparison(&mut self, t: Term) -> Term {
        let (inner, value) = match self.view(t) {
            View::App(f, x) if matches!(self.view(f), View::Const(sym::NOT_BOOL)) => (x, sym::FALSE),
            _ => (t, sym::TRUE),
        };
        let (ty, value) = (self.ind(sym::BOOL), self.ctor(sym::BOOL, value));
        self.ind_apps(sym::EQ, &[ty, inner, value])
    }

    fn function_type(&mut self, s: &mut Store, ctx: Ctx, params: &[ParamBinder], body: ExprId) -> Res<Term> {
        let Some((p, rest)) = params.split_first() else { return self.elaborate_type(s, ctx, body) };
        let domain = match p.ty {
            Some(ty) => self.elaborate_type(s, ctx, ty)?,
            None => self.sort(1),
        };
        let inner = self.push(ctx, p.name, domain);
        let result = self.function_type(s, inner, rest, body)?;
        Ok(self.pi(p.name, domain, result))
    }

    fn exists(&mut self, s: &mut Store, ctx: Ctx, params: &[ParamBinder], body: ExprId, at: Span) -> Res<Term> {
        let Some((p, rest)) = params.split_first() else { return self.elaborate_type(s, ctx, body) };
        self.require(sym::EXISTS, at)?;
        let Some(ty) = p.ty else {
            return self.fail("E041", format!("Exists binder '{}' requires a type annotation", self.text(p.name)), p.span);
        };
        let domain = self.elaborate_type(s, ctx, ty)?;
        let inner = self.push(ctx, p.name, domain);
        let predicate = self.exists(s, inner, rest, body, at)?;
        let predicate = self.lam(p.name, domain, predicate);
        let head = self.type_operator(ctx, sym::EXISTS, at, domain);
        Ok(self.apps(head, &[domain, predicate]))
    }

    fn refinement(&mut self, s: &mut Store, ctx: Ctx, binder: Name, base: ExprId, predicate: ExprId, at: Span) -> Res<(Term, Term)> {
        self.require(sym::SUBSET, at)?;
        let domain = self.elaborate_type(s, ctx, base)?;
        let inner = self.push(ctx, binder, domain);
        let body = self.elaborate_type(s, inner, predicate)?;
        Ok((domain, self.lam(binder, domain, body)))
    }

    /// The type `name` behind an operator, with `argument` as its first type argument.
    pub(crate) fn type_operator(&mut self, ctx: Ctx, name: Name, at: Span, argument: Term) -> Term {
        let leveled = self.leveled(name, at);
        let head = self.ind(leveled);
        let head = self.written(head, at);
        if let Some(&param) = self.data(leveled).params.first() {
            self.note_argument(head, ctx, argument, param);
        }
        head
    }

    pub(crate) fn equation(&mut self, s: &mut Store, ctx: Ctx, left: ExprId, right: ExprId, at: Span) -> Res<Term> {
        self.require(sym::EQ, at)?;
        let (l, ty) = self.infer_expr(s, ctx, left)?;
        let r = self.check_expr(s, ctx, right, ty)?;
        let head = self.type_operator(ctx, sym::EQ, at, ty);
        let ty = self.zonk(ty, self.depth(ctx));
        Ok(self.apps(head, &[ty, l, r]))
    }

    // Checking.

    /// The term for `e`, which must have the type `expected`.
    pub fn check_expr(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Term) -> Res<Term> {
        let expected = self.zonk(expected, self.depth(ctx));
        let term = self.check_node(s, ctx, e, expected)?;
        self.solve_known(s)?;
        Ok(self.located(term, e))
    }

    fn check_node(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Term) -> Res<Term> {
        let depth = self.depth(ctx);
        let span = self.span(e);
        let head = self.head(ctx, expected)?;
        let node = self.tree[e];
        match node {
            // The members of a `given`, in any order.
            Expr::RecordCopy { receiver, updates } if matches!(self.tree[receiver], Expr::Var { name: sym::GIVEN_MEMBERS }) => {
                return self.given_members(s, ctx, &self.tree.get(updates).to_vec(), head, expected, span);
            }
            Expr::Hole { name } if s.holes_are_goals => return Ok(self.fresh_goal(s, ctx, expected, name)),
            Expr::Hole { name } => {
                let hole = Hole { name, at: self.at(span), ctx, ty: expected, known: self.env.order.len() };
                self.trace_hole(&hole);
                self.env.holes.push(hole);
                if self.now.holes_are_sorry {
                    return self.sorry(ctx, expected);
                }
                return Ok(self.fresh(s, depth, expected, name));
            }
            Expr::Sorry => return self.sorry(ctx, expected),
            Expr::TacticBlock { tactics } => return self.prove_by(ctx, expected, "by", tactics, span),
            Expr::Block { stmts, result } => {
                return Ok(self.block(s, ctx, &self.tree.get(stmts).to_vec(), result, Some(expected))?.0);
            }
            Expr::IntLit { value } if head == Head::Int => return Ok(self.int(&value.into())),
            Expr::IntLit { value } if head == Head::Ind(sym::BIG_UINT) => return self.big_uint(&value.into(), span),
            Expr::LargeLit { value } if head == Head::Ind(sym::BIG_UINT) => {
                let value = self.tree.bigs[value.0 as usize].clone();
                return self.big_uint(&value, span);
            }
            Expr::BinaryOp { op: o @ (Op::Add | Op::Sub | Op::Mul), left, right } if head == Head::Int => {
                let int = self.k.terms.int_type();
                let args = [self.check_expr(s, ctx, left, int)?, self.check_expr(s, ctx, right, int)?];
                return Ok(self.k.terms.op(arithmetic(o), &args));
            }
            Expr::BinaryOp { op: o @ (Op::Add | Op::Sub | Op::Mul), left, right }
                if head == Head::Ind(sym::BIG_UINT) && self.is_bare_number(e) =>
            {
                let function = self.var_expr(big_uint_function(o), span);
                return Ok(self.call(s, ctx, function, &[left, right], span, None, None)?.0);
            }
            Expr::UnaryOp { op: Op::Sub, operand } if head == Head::Int && matches!(self.tree[operand], Expr::IntLit { .. }) => {
                let Expr::IntLit { value } = self.tree[operand] else { unreachable!() };
                return Ok(self.int(&-BigInt::from(value)));
            }
            // The element type is known, so that `[1, 2]` can be a `List[BigInt]`.
            Expr::ListLit { elements } if self.is_known_list(ctx, head, expected)? => {
                let mut cells = self.ctor_expr(sym::LIST, sym::NIL, span);
                for element in self.exprs(elements).into_iter().rev() {
                    let cons = self.ctor_expr(sym::LIST, sym::CONS, span);
                    let at = self.span(element).to(self.span(cells));
                    cells = self.call_expr(cons, &[element, cells], at);
                }
                return self.check_expr(s, ctx, cells, expected);
            }
            Expr::BinaryOp { op: Op::Cons, left, right } if self.is_known_list(ctx, head, expected)? => {
                let cons = self.ctor_expr(sym::LIST, sym::CONS, span);
                let call = self.call_expr(cons, &[left, right], span);
                return self.check_expr(s, ctx, call, expected);
            }
            Expr::BinaryOp { op: Op::Append, left, right }
                if self.is_known_list(ctx, head, expected)? && !self.is_local(ctx, sym::APPEND) =>
            {
                let (function, ty) = self.identifier(s, ctx, sym::APPEND, true, span)?;
                if let View::Pi(first, _) = self.view(ty) {
                    let _ = self.unify(s, ctx, first, expected, false)?;
                }
                return Ok(self.apply_args(s, ctx, function, ty, &[left, right], None)?.0);
            }
            Expr::Var { name: sym::REFL } if self.is_free(ctx, sym::REFL) => return self.refl(s, ctx, head, expected, span),
            Expr::Var { name: sym::PROVE } if self.is_free(ctx, sym::PROVE) => return self.auto_prove(ctx, expected, span),
            Expr::Var { name: sym::VERIFY } if self.is_free(ctx, sym::VERIFY) => return self.auto_verify(ctx, expected, span),
            Expr::Call { callee, args }
                if matches!(self.tree[callee], Expr::Var { name: sym::REFINE })
                    && matches!(args.len, 1 | 2)
                    && self.is_free(ctx, sym::REFINE) =>
            {
                return self.refine(s, ctx, &self.exprs(args), head, expected, span);
            }
            Expr::If { condition, yes, no } => {
                if self.if_gives_facts(ctx, head, expected)? {
                    return self.if_with_facts(s, ctx, condition, yes, no, expected);
                }
                let desugared = self.if_as_match(condition, yes, no, span);
                return self.check_expr(s, ctx, desugared, expected);
            }
            Expr::Match { .. } => return Ok(self.matching(s, ctx, e, Some(expected))?.0),
            Expr::Arrow { params, body, pi } => match head {
                Head::Sort(_) => return self.elaborate_type(s, ctx, e),
                Head::Pi if !pi => return self.function(s, ctx, &self.tree.get(params).to_vec(), body, expected, span),
                _ => {}
            },
            _ => {}
        }
        match self.known_ctor(s, ctx, e, head, expected)? {
            Some(term) => Ok(term),
            None => self.infer_and_unify(s, ctx, e, expected),
        }
    }

    fn given_members(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        members: &[tautic_syntax::tree::Update],
        head: Head,
        expected: Term,
        span: Span,
    ) -> Res<Term> {
        let Head::Ind(name) = head else { return self.no_trait(ctx, expected, span) };
        if !self.env.traits.has(name) {
            return self.no_trait(ctx, expected, span);
        }
        let wanted = self.env.records.get(name).unwrap().clone();
        let given: Vec<Name> = members.iter().map(|m| m.field).collect();
        let missing: Vec<Name> = wanted.iter().copied().filter(|w| !given.contains(w)).collect();
        let unknown: Vec<Name> = given.iter().copied().filter(|g| !wanted.contains(g)).collect();
        let repeated: Vec<Name> =
            given.iter().enumerate().filter(|(i, g)| wanted.contains(g) && given[..*i].contains(g)).map(|(_, g)| *g).collect();
        let list = |names: &[Name]| names.iter().map(|n| self.text(*n)).collect::<Vec<_>>().join(", ");
        let mut problems = vec![];
        if !missing.is_empty() {
            problems.push(format!("This given is missing {}", list(&missing)));
        }
        if !unknown.is_empty() {
            problems.push(format!("'{}' does not have {}", self.text(name), list(&unknown)));
        }
        if !repeated.is_empty() {
            problems.push(format!("This given repeats {}", list(&repeated)));
        }
        if !problems.is_empty() {
            return self.fail("E124", problems.join(". "), span);
        }
        let params = self.args_of(ctx, expected)?;
        let (ctor, ty) = self.ctor_with(name, 0, &params);
        let value = |w: &Name| members.iter().find(|m| m.field == *w).unwrap().value;
        let args: Vec<ExprId> = wanted.iter().map(value).collect();
        Ok(self.apply_args(s, ctx, ctor, ty, &args, None)?.0)
    }

    fn no_trait<T>(&self, ctx: Ctx, expected: Term, span: Span) -> Res<T> {
        self.fail("E124", format!("A given with members needs a trait as its type, found '{}'", self.show(expected, ctx)), span)
    }

    /// Constructor `i` with its parameters, and its type.
    pub(crate) fn ctor_with(&mut self, ind: Name, i: usize, params: &[Term]) -> (Term, Term) {
        let ctor = self.data(ind).ctors[i].name;
        let fields = self.fields_of(ind, i, params);
        let mut args = self.shift_all(params, fields.len() as i32);
        args.extend(self.result_indices(ind, i, params));
        let result = self.ind_apps(ind, &args);
        (self.ctor_apps(ind, ctor, params), self.pis(&fields, result))
    }

    pub(crate) fn sorry(&mut self, ctx: Ctx, ty: Term) -> Res<Term> {
        self.declare_sorry()?;
        let name = if self.is_prop(ctx, ty)? { sym::SORRY_PROP } else { sym::SORRY };
        Ok(self.const_apps(name, &[ty]))
    }

    /// The axioms behind `sorry`: `(A: Type) => A`, and the same for propositions.
    pub(crate) fn declare_sorry(&mut self) -> Res<()> {
        if !self.declared(sym::SORRY) {
            for (name, param, level) in [(sym::SORRY, "A", 1), (sym::SORRY_PROP, "P", 0)] {
                let (sort, v, param) = (self.sort(level), self.var(0), self.name(param));
                let ty = self.pi(param, sort, v);
                self.k.check_axiom(name, ty)?;
                self.env.order.push(name);
            }
        }
        Ok(())
    }

    pub(crate) fn big_uint(&mut self, value: &BigInt, at: Span) -> Res<Term> {
        if self.inductive(sym::BIG_UINT).is_none() {
            return self.fail("E050", format!("Integer literal '{value}' requires 'BigUInt' to be in scope"), at);
        }
        if *value > LARGEST_UNARY.into() {
            if self.declared(sym::BIG_UINT_LITERAL) {
                return Ok(self.large_number(value));
            }
            let message = format!("The literal '{value}' is too large for this BigUInt, which is not that of the library");
            let hint = format!("Write '{value}z' for a BigInt, or name the type that the literal should have");
            return Err(Diag::new("E050", message, self.at(at)).hint(hint));
        }
        let (zero, succ) = (self.ctor(sym::BIG_UINT, sym::ZERO), self.ctor(sym::BIG_UINT, sym::SUCC));
        let count = u32::try_from(value).unwrap_or(0);
        Ok((0..count).fold(zero, |n, _| self.app(succ, n)))
    }

    /// Numbers without a suffix, and sums, differences and products of them. They are `BigInt` unless a `BigUInt` is
    /// expected.
    pub(crate) fn is_bare_number(&self, e: ExprId) -> bool {
        match self.tree[e] {
            Expr::IntLit { .. } | Expr::LargeLit { .. } => true,
            Expr::BinaryOp { op: Op::Add | Op::Sub | Op::Mul, left, right } => self.is_bare_number(left) && self.is_bare_number(right),
            _ => false,
        }
    }

    /// Whether a list is expected whose element type has no unknown part.
    fn is_known_list(&mut self, ctx: Ctx, head: Head, expected: Term) -> Res<bool> {
        let Head::Ind(name) = head else { return Ok(false) };
        if self.base(name) != sym::LIST {
            return Ok(false);
        }
        if !self.k.terms.has_meta(expected) {
            return Ok(true);
        }
        Ok(self.args_of(ctx, expected)?.iter().all(|&a| !self.k.terms.has_meta(a)))
    }

    /// The type, the left side and the right side of an equation, with the name of the equality.
    pub(crate) fn as_equation(&mut self, ctx: Ctx, t: Term) -> Res<Option<(Name, [Term; 3])>> {
        let Head::Ind(eq) = self.head(ctx, t)? else { return Ok(None) };
        if self.base(eq) != sym::EQ {
            return Ok(None);
        }
        Ok(self.args_of(ctx, t)?.try_into().ok().map(|parts| (eq, parts)))
    }

    fn refl(&mut self, s: &mut Store, ctx: Ctx, _: Head, expected: Term, at: Span) -> Res<Term> {
        let depth = self.depth(ctx);
        let Some((eq, [ty, left, right])) = self.as_equation(ctx, expected)? else {
            let text = self.show(expected, ctx);
            return self.fail("E058", format!("'refl' expects an equality type ('a === b'), found '{text}'"), at);
        };
        if self.unifies(s, ctx, left, right, false)? {
            let args = [self.zonk(ty, depth), self.zonk(left, depth)];
            return Ok(self.ctor_apps(eq, sym::REFL_CTOR, &args));
        }
        let mut text = |t| {
            if self.quiet {
                return Ok(String::new());
            }
            let t = self.zonk(t, depth);
            let normal = self.normalize(ctx, t)?;
            Ok::<_, Fail>(self.show(normal, ctx))
        };
        let (left, right) = (text(left)?, text(right)?);
        self.fail("E058", format!("'refl' failed: '{left}' is not definitionally equal to '{right}'"), at)
    }

    /// `refine(value)` and `refine(value, proof)`
    fn refine(&mut self, s: &mut Store, ctx: Ctx, args: &[ExprId], head: Head, expected: Term, at: Span) -> Res<Term> {
        if head != Head::Ind(sym::SUBSET) {
            let what = if args.len() == 1 { "..." } else { "val, proof" };
            let text = self.show(expected, ctx);
            let message = format!("'refine({what})' expects a refinement type '{{ x: T | P(x) }}' / 'Subset[T, P]', found '{text}'");
            return self.fail("E068", message, at);
        }
        let parts = self.args_of(ctx, expected)?;
        let (domain, predicate) = (parts[0], parts[1]);
        let value = self.check_expr(s, ctx, args[0], domain)?;
        let value = self.zonk(value, self.depth(ctx));
        let goal = self.app(predicate, value);
        let goal = self.normalize(ctx, goal)?;
        let proof = match args.get(1) {
            Some(&proof) => self.check_expr(s, ctx, proof, goal)?,
            None => {
                let known = self.zonk_ctx(ctx);
                match self.tried(|e| e.auto_prove(known, goal, at))? {
                    Some(proof) => proof,
                    None => {
                        let text = self.show(goal, ctx);
                        return self.fail("E068", format!("Refinement check failed for 'refine(...)': could not prove '{text}'"), at);
                    }
                }
            }
        };
        Ok(self.ctor_apps(sym::SUBSET, sym::MK, &[domain, predicate, value, proof]))
    }

    pub(crate) fn if_as_match(&mut self, condition: ExprId, yes: ExprId, no: ExprId, span: Span) -> ExprId {
        let cases = [(true, yes), (false, no)].map(|(value, body)| MatchCase {
            pattern: self.tree.pattern(Pattern::BoolLit { value }, span),
            body,
            guard: None,
            span: self.span(body),
        });
        self.match_expr(condition, &cases, span)
    }

    /// Whether the branches of an `if` of this type can use what the condition says.
    fn if_gives_facts(&mut self, ctx: Ctx, head: Head, expected: Term) -> Res<bool> {
        if self.inductive(sym::EQ).is_none() || self.inductive(sym::BOOL).is_none() {
            return Ok(false);
        }
        let bounded = match head {
            Head::Ind(sym::SUBSET | sym::OPTION | sym::INT32 | sym::INT64 | sym::UINT32 | sym::UINT64) => true,
            Head::Ind(n) => self.inductive(n).is_some_and(|d| d.ctors.iter().any(|c| c.proofs.contains(&true))),
            _ => false,
        };
        Ok(bounded || self.is_prop(ctx, expected)?)
    }

    /// `x => body` where a function type is expected.
    fn function(&mut self, s: &mut Store, ctx: Ctx, params: &[ParamBinder], body: ExprId, expected: Term, span: Span) -> Res<Term> {
        let Some((p, rest)) = params.split_first() else { return self.check_expr(s, ctx, body, expected) };
        let expected = self.zonk(expected, self.depth(ctx));
        let Some((own, result)) = self.as_pi(ctx, expected)? else {
            let normal = self.normalize(ctx, expected)?;
            return self.fail("E044", format!("Lambda expression cannot have non-function type '{}'", self.show(normal, ctx)), span);
        };
        // `(k, v) => …` where one pair is expected names its two parts.
        if let [first, second] = params
            && params.iter().all(|p| p.ty.is_none() && !p.bare)
            && !self.is_pi(result)
            && self.head_ind(own.ty).is_some_and(|n| self.base(n) == sym::PAIR)
        {
            let at = first.span.to(second.span);
            let parts = [first, second].map(|p| {
                let pattern = if p.name == sym::WILD { Pattern::Wildcard } else { Pattern::Var { name: p.name } };
                self.tree.pattern(pattern, p.span)
            });
            let args = self.tree.list(&parts);
            let pattern = self.tree.pattern(Pattern::Ctor { qualifier: Some(sym::PAIR), name: sym::MK, args }, at);
            let case = MatchCase { pattern, body, guard: None, span: at.to(self.span(body)) };
            let pair = self.name("_pair");
            let value = self.var_expr(pair, at);
            let body = self.match_expr(value, &[case], span);
            return self.function(s, ctx, &[ParamBinder::new(pair, None, at)], body, expected, span);
        }
        // `x => body` is read like `_: x`.
        let (name, written) = match (p.bare && p.name == sym::WILD, p.ty.map(|t| self.tree[t])) {
            (true, Some(Expr::Var { name })) => (name, None),
            (true, _) => (own.name, p.ty),
            _ => (p.name, p.ty),
        };
        let domain = match written {
            None => own.ty,
            Some(ty) => {
                let domain = self.elaborate_type(s, ctx, ty)?;
                if let Err(why) = self.unify(s, ctx, domain, own.ty, false)? {
                    let message = format!("Lambda parameter type mismatch: {}", self.why(&why));
                    return self.fail("E043", message, self.span(ty));
                }
                domain
            }
        };
        let inner = self.push(ctx, name, domain);
        let body = self.function(s, inner, rest, body, result, span)?;
        Ok(self.lam(name, domain, body))
    }

    /// Where `Ind[T]` is expected, `Ind.Ctor(…)`, `Ctor(…)` and `Record(…)` can leave out the type arguments.
    fn known_ctor(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, head: Head, expected: Term) -> Res<Option<Term>> {
        let Head::Ind(ind) = head else { return Ok(None) };
        let Some(d) = self.inductive(ind).filter(|d| !d.params.is_empty()) else { return Ok(None) };
        let count = d.params.len();
        let span = self.span(e);
        let base = self.base(ind);
        let (callee, args) = match self.tree[e] {
            Expr::Call { callee, args } => (callee, self.exprs(args)),
            _ => (e, vec![]),
        };
        let called = matches!(self.tree[e], Expr::Call { .. });
        let ctor = match self.tree[callee] {
            Expr::Select { receiver, member } if matches!(self.tree[receiver], Expr::Var { name } if name == base) => member,
            Expr::Var { name } if called && name == base && self.env.records.has(ind) => sym::MK,
            Expr::Var { name } if name != sym::EMPTY && self.is_free(ctx, name) => name,
            _ => return Ok(None),
        };
        let d = self.data(ind);
        let Some(i) = d.ctor(ctor).filter(|&i| d.ctors[i].fields.len() == args.len()) else { return Ok(None) };
        let params = self.args_of(ctx, expected)?[..count].to_vec();
        let (function, ty) = self.ctor_with(ind, i, &params);
        let (term, found) = self.apply_args(s, ctx, function, ty, &args, None)?;
        if self.unifies(s, ctx, found, expected, true)? {
            return Ok(Some(term));
        }
        Err(self.mismatch(ctx, term, expected, found, span, false)?)
    }

    fn infer_and_unify(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Term) -> Res<Term> {
        let called = match self.tree[e] {
            Expr::Call { callee, .. } => match self.tree[callee] {
                Expr::Var { name } => Some(name),
                _ => None,
            },
            _ => None,
        };
        let row = match called {
            Some(name)
                if self.env.implicit.get(name).is_some_and(|&n| n > 0)
                    && !self.is_local(ctx, name)
                    && self.head(ctx, expected)? == Head::Ind(sym::EFF) =>
            {
                self.args_of(ctx, expected)?.first().copied()
            }
            _ => None,
        };
        let span = self.span(e);
        let (term, found) = match self.tree[e] {
            Expr::Call { callee, args } if row.is_some() => self.call(s, ctx, callee, &self.exprs(args), span, row, Some(expected))?,
            _ => self.infer_hinted(s, ctx, e, Some(expected))?,
        };
        let is = |e: &Elab, t, head| e.k.terms.node(t).tag == crate::Tag::Ind && e.head_ind(t) == Some(head);
        if matches!(self.view(expected), View::Sort(0)) && is(self, found, sym::BOOL) && self.inductive(sym::EQ).is_some() {
            return Ok(self.comparison(term));
        }
        if self.unifies(s, ctx, found, expected, true)? {
            return Ok(term);
        }
        Err(self.mismatch(ctx, term, expected, found, span, true)?)
    }

    fn mismatch(&mut self, ctx: Ctx, term: Term, expected: Term, found: Term, at: Span, explain: bool) -> Res<Fail> {
        if self.quiet {
            return Ok(Diag::new("E042", "Type mismatch", self.at(at)));
        }
        let depth = self.depth(ctx);
        let (expected, found) = (self.zonk(expected, depth), self.zonk(found, depth));
        let (expected, found) = (self.normalize(ctx, expected)?, self.normalize(ctx, found)?);
        let mut error = Diag::new("E042", "Type mismatch", self.at(at));
        error.expected = Some(self.compact(expected, ctx, 360));
        error.found = Some(self.compact(found, ctx, 360));
        if explain && let Some((e, f)) = self.first_difference(expected, found, &mut self.contexts.names(ctx)) {
            error.problem.hint = Some(match (e.as_str(), f.as_str()) {
                ("Float64", "BigInt" | "BigUInt") => {
                    "Write a literal with a point, such as '2.0', or convert a BigInt with 'floatOf(n)'".into()
                }
                ("BigInt", "BigUInt") if matches!(self.view(expected), View::IntType) => {
                    "Convert the BigUInt with 'bigUIntToBigInt(n)' from the module BigUInt".into()
                }
                _ => format!("First difference: expected '{e}' vs found '{f}'"),
            });
            error.ai = Some(crate::obj! { "diffExpected": e, "diffFound": f });
        }
        self.note_mismatch(&mut error, term, expected, found);
        Ok(error)
    }

    /// `t` as text of at most `max` characters.
    pub fn compact(&self, t: Term, ctx: Ctx, max: usize) -> String {
        self.compact_with(t, &self.contexts.names(ctx), max)
    }

    pub(crate) fn compact_with(&self, t: Term, names: &[Name], max: usize) -> String {
        let full = self.show_with(t, names);
        if full.chars().count() <= max { full } else { full.chars().take(max - 3).chain("...".chars()).collect() }
    }

    /// The smallest parts, one in the other's place, in which two terms differ.
    pub fn first_difference(&self, a: Term, b: Term, names: &mut Vec<Name>) -> Option<(String, String)> {
        if self.k.terms.same(a, b) {
            return None;
        }
        let inside = match (self.view(a), self.view(b)) {
            (View::App(..), View::App(..)) => true,
            (View::Pi(..), View::Pi(..)) | (View::Lam(..), View::Lam(..)) => true,
            (View::Op(x), View::Op(y)) => x == y,
            (View::Match(x), View::Match(y)) => x.ind == y.ind && x.num_branches == y.num_branches,
            _ => false,
        };
        if inside {
            let (mut xs, mut ys) = (self.parts(a), self.parts(b));
            let mut fields = vec![];
            if let (View::Match(m), View::Match(other)) = (self.view(a), self.view(b)) {
                // The value and the branches.
                xs.drain(..m.num_params + 1);
                ys.drain(..other.num_params + 1);
                fields = self.k.terms.name_list(a).to_vec();
            }
            let mut fields = fields.into_iter();
            if xs.len() == ys.len() {
                for (&(x, binders), &(y, _)) in xs.iter().zip(&ys) {
                    let depth = names.len();
                    if matches!(self.view(a), View::Match(_)) {
                        names.extend((0..binders).map(|_| fields.next().unwrap_or(sym::WILD)));
                    } else if binders > 0 {
                        names.push(self.binder(a));
                    }
                    let found = self.first_difference(x, y, names);
                    names.truncate(depth);
                    if found.is_some() {
                        return found;
                    }
                }
            }
        }
        Some((self.compact_with(a, names, 160), self.compact_with(b, names, 160)))
    }

    // Inference.

    /// The term for `e` and its type.
    pub fn infer_expr(&mut self, s: &mut Store, ctx: Ctx, e: ExprId) -> Res<(Term, Term)> {
        self.infer_hinted(s, ctx, e, None)
    }

    /// `expected` is a hint for calls: the type that the result has to have, if it is known. The caller still compares
    /// the types.
    pub(crate) fn infer_hinted(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Option<Term>) -> Res<(Term, Term)> {
        let result = self.infer_node(s, ctx, e, expected);
        self.locate_wanted(s, self.span(e));
        let (term, ty) = result?;
        self.solve_known(s)?;
        Ok((self.located(term, e), ty))
    }

    pub(crate) fn infer_node(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, expected: Option<Term>) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let span = self.span(e);
        Ok(match self.tree[e] {
            Expr::Sort { prop, level } => {
                let level = if prop { 0 } else { level as u32 + 1 };
                (self.sort(level), self.sort(level + 1))
            }
            // Nothing around the number asks for a `BigUInt`.
            Expr::IntLit { value } => (self.int(&value.into()), self.k.terms.int_type()),
            Expr::LargeLit { value } | Expr::ZLit { value } => {
                let value = self.tree.bigs[value.0 as usize].clone();
                (self.int(&value), self.k.terms.int_type())
            }
            Expr::StrLit { value } => (self.k.terms.str(value), self.k.terms.str_type()),
            Expr::InterpStr { parts } => self.interpolation(s, ctx, &self.tree.get(parts).to_vec())?,
            Expr::RecordCopy { receiver, updates } => {
                if self.is_path(receiver) {
                    return self.record_copy(s, ctx, receiver, &self.tree.get(updates).to_vec(), span);
                }
                // The copy reads several fields, but the receiver is computed only once.
                let mut name = self.name("copied");
                let mentioned = |e: &Elab, name| {
                    e.tree.get(updates).iter().any(|u| u.field == name || e.mentions_name(u.value, name))
                };
                while mentioned(self, name) {
                    name = self.name(&format!("{}1", self.text(name)));
                }
                let at = self.span(receiver);
                let value = self.var_expr(name, at);
                let copy = self.tree.expr(Expr::RecordCopy { receiver: value, updates }, span);
                let block = self.with_val(name, receiver, copy, at, span);
                self.infer_expr(s, ctx, block)?
            }
            Expr::BoolLit { value } => {
                if self.inductive(sym::BOOL).is_none() {
                    return self.fail("E051", format!("Boolean literal '{value}' requires 'Bool' to be in scope"), span);
                }
                (self.ctor(sym::BOOL, if value { sym::TRUE } else { sym::FALSE }), self.ind(sym::BOOL))
            }
            Expr::ListLit { elements } => {
                if self.inductive(sym::LIST).is_none() {
                    return self.fail("E056", "List literal '[...]' requires 'List' to be in scope (try 'import List.*')", span);
                }
                let mut list = self.ctor_expr(sym::LIST, sym::NIL, span);
                for left in self.exprs(elements).into_iter().rev() {
                    let at = self.span(left).to(self.span(list));
                    list = self.tree.expr(Expr::BinaryOp { op: Op::Cons, left, right: list }, at);
                }
                self.infer_expr(s, ctx, list)?
            }
            Expr::Calc { first, steps } => self.calc(s, ctx, first, &self.tree.get(steps).to_vec(), span)?,
            Expr::Hole { name } => {
                let ty = self.fresh_type(s, depth, "holeType");
                if s.holes_are_goals {
                    return Ok((self.fresh_goal(s, ctx, ty, name), ty));
                }
                let term = self.fresh(s, depth, ty, name);
                let known = self.env.order.len();
                self.env.holes.push(Hole { name, at: self.at(span), ctx, ty, known });
                (term, ty)
            }
            Expr::Sorry => {
                self.declare_sorry()?;
                let ty = self.fresh_type(s, depth, "sorryType");
                (self.const_apps(sym::SORRY, &[ty]), ty)
            }
            Expr::Ascribe { expr, ty } => {
                let ty = self.elaborate_type(s, ctx, ty)?;
                (self.check_expr(s, ctx, expr, ty)?, ty)
            }
            Expr::Var { name: sym::EMPTY } if self.now.read.contains_key(&e) => self.now.read[&e],
            Expr::Var { name } => self.identifier(s, ctx, name, true, span)?,
            Expr::Select { receiver, member } => self.select(s, ctx, receiver, member, true, span)?,
            Expr::TypeApp { callee, args } => self.type_app(s, ctx, callee, &self.exprs(args), span)?,
            Expr::Using { callee, values } => self.using(s, ctx, callee, &self.exprs(values), span)?,
            Expr::Call { callee, args } => {
                let args = self.exprs(args);
                if let Expr::Var { name } = self.tree[callee] {
                    if matches!(name, sym::TASKS_JOB | sym::TASKS_PARALLEL | sym::TASKS_ADD | sym::TASKS_CHECKED) {
                        return self.tasks(s, ctx, name, &args, span);
                    }
                    if self.is_free(ctx, name) {
                        match (name, &args[..]) {
                            (sym::SYM, &[eq]) => return self.symmetry(s, ctx, eq, span),
                            (sym::TRANS, &[first, second]) => return self.transitivity(s, ctx, first, second, span),
                            (sym::CONG, &[f, eq]) => return self.congruence(s, ctx, f, eq, span),
                            _ => {}
                        }
                        if let Some(o) = primitive(name)
                            && let Some((params, result)) = op::signature(o)
                            && params.len() == args.len()
                        {
                            let result = self.primitive_type(result);
                            if matches!(self.view(result), View::Ind(_)) {
                                self.require(sym::BOOL, span)?;
                            }
                            let mut terms = vec![];
                            for (&arg, &ty) in args.iter().zip(params) {
                                let ty = self.primitive_type(ty);
                                terms.push(self.check_expr(s, ctx, arg, ty)?);
                            }
                            return Ok((self.k.terms.op(o, &terms), result));
                        }
                    }
                }
                self.call(s, ctx, callee, &args, span, None, expected)?
            }
            Expr::UnaryOp { op: o, operand } => self.unary(s, ctx, o, operand, span)?,
            Expr::BinaryOp { op: o, left, right } => self.binary(s, ctx, o, left, right, span)?,
            Expr::Arrow { params, body, pi } => {
                let params = self.tree.get(params).to_vec();
                // `x => body` looks like a function type. It is a function if `x` is no type.
                if !pi
                    && let [ParamBinder { name: sym::WILD, ty: Some(x), bare: true, span: at, .. }] = params[..]
                    && let Expr::Var { name } = self.tree[x]
                    && self.tried(|e| e.elaborate_type(s, ctx, x))?.is_none()
                {
                    return self.typed_function(s, ctx, &[ParamBinder::new(name, None, at)], body);
                }
                if !pi && params.iter().any(|p| p.name != sym::WILD) {
                    return self.typed_function(s, ctx, &params, body);
                }
                let term = self.function_type(s, ctx, &params, body)?;
                let known = self.zonk(term, depth);
                let ty = match crate::env::attempt(self.infer(ctx, known))? {
                    Ok(ty) => ty,
                    Err(_) => self.sort(1),
                };
                (term, ty)
            }
            Expr::Exists { params, body } => {
                (self.exists(s, ctx, &self.tree.get(params).to_vec(), body, span)?, self.sort(0))
            }
            Expr::Refinement { binder, base, predicate } => {
                let (domain, predicate) = self.refinement(s, ctx, binder, base, predicate, span)?;
                (self.ind_apps(sym::SUBSET, &[domain, predicate]), self.sort(1))
            }
            Expr::EffectType { result, effects } => {
                self.require(sym::EFF, span)?;
                let result = self.elaborate_type(s, ctx, result)?;
                let effects = self.exprs(effects);
                let row = if effects.is_empty() {
                    self.require(sym::PURE_EFFECT, span)?;
                    self.ind(sym::PURE_EFFECT)
                } else {
                    if effects.len() > 1 {
                        self.require(sym::EFF_ADD, span)?;
                    }
                    let mut terms = vec![];
                    for &e in effects.iter().rev() {
                        terms.push(self.elaborate_type(s, ctx, e)?);
                    }
                    terms.into_iter().reduce(|row, e| self.ind_apps(sym::EFF_ADD, &[e, row])).unwrap()
                };
                (self.ind_apps(sym::EFF, &[row, result]), self.sort(1))
            }
            Expr::Block { stmts, result } => self.block(s, ctx, &self.tree.get(stmts).to_vec(), result, None)?,
            Expr::If { condition, yes, no } => {
                let desugared = self.if_as_match(condition, yes, no, span);
                self.matching(s, ctx, desugared, None)?
            }
            Expr::Match { .. } => self.matching(s, ctx, e, None)?,
            Expr::TacticBlock { .. } => {
                let message = "Tactic block 'by { ... }' requires a known expected type (e.g. a property return type)";
                return self.fail("E054", message, span);
            }
        })
    }

    /// A name, or a field of a field of one.
    pub(crate) fn is_path(&self, e: ExprId) -> bool {
        match self.tree[e] {
            Expr::Var { .. } => true,
            Expr::Select { receiver, .. } => self.is_path(receiver),
            _ => false,
        }
    }

    /// Whether `name` occurs in `e` as a name of any kind.
    pub(crate) fn mentions_name(&self, e: ExprId, name: Name) -> bool {
        self.tree.any(e, |e| match self.tree[e] {
            Expr::Var { name: n } | Expr::Select { member: n, .. } => n == name,
            Expr::Arrow { params, .. } | Expr::Exists { params, .. } => self.tree.get(params).iter().any(|p| p.name == name),
            Expr::Refinement { binder, .. } => binder == name,
            _ => false,
        })
    }

    /// `(x: A) => body` where no type is expected.
    fn typed_function(&mut self, s: &mut Store, ctx: Ctx, params: &[ParamBinder], body: ExprId) -> Res<(Term, Term)> {
        let Some((p, rest)) = params.split_first() else { return self.infer_expr(s, ctx, body) };
        let domain = match p.ty {
            Some(ty) => self.elaborate_type(s, ctx, ty)?,
            None => {
                let sort = self.sort(1);
                self.fresh(s, self.depth(ctx), sort, Some(p.name))
            }
        };
        let inner = self.push(ctx, p.name, domain);
        let (body, ty) = self.typed_function(s, inner, rest, body)?;
        Ok((self.lam(p.name, domain, body), self.pi(p.name, domain, ty)))
    }

    /// The term and type of a block. With `expected`, that is the type.
    fn block(&mut self, s: &mut Store, ctx: Ctx, stmts: &[Stmt], result: ExprId, expected: Option<Term>) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let Some((stmt, rest)) = stmts.split_first() else {
            return match expected {
                Some(ty) => Ok((self.check_expr(s, ctx, result, ty)?, ty)),
                None => self.infer_expr(s, ctx, result),
            };
        };
        let (name, value, ty, at) = match *stmt {
            Stmt::LocalVal { name, ty, value, span } => {
                let (value, ty) = match ty {
                    Some(ty) => {
                        let ty = self.elaborate_type(s, ctx, ty)?;
                        (self.check_expr(s, ctx, value, ty)?, ty)
                    }
                    None => self.infer_expr(s, ctx, value)?,
                };
                let ty = self.zonk(ty, depth);
                (name, self.zonk(value, depth), ty, span)
            }
            Stmt::AssertStmt { prop, proof, span } => {
                let prop = self.elaborate_type(s, ctx, prop)?;
                let prop = self.zonk(prop, depth);
                let proof = match proof {
                    Some(proof) => self.check_expr(s, ctx, proof, prop)?,
                    None => {
                        let known = self.zonk_ctx(ctx);
                        match self.tried(|e| e.auto_prove(known, prop, span))? {
                            Some(proof) => proof,
                            None => {
                                let text = self.show(prop, ctx);
                                return self.fail("E067", format!("Assertion failed: could not prove '{text}'"), span);
                            }
                        }
                    }
                };
                (self.name(&format!("_assert_{depth}")), self.zonk(proof, depth), prop, span)
            }
            Stmt::ExprStmt { expr } => {
                let (value, ty) = self.infer_expr(s, ctx, expr)?;
                (sym::WILD, value, ty, self.span(expr))
            }
        };
        let inner = self.push_value(ctx, name, ty, value);
        let expected = expected.map(|t| self.shift(t, 1));
        let (body, body_type) = self.block(s, inner, rest, result, expected)?;
        let term = self.let_(name, ty, value, body);
        Ok((self.located_at(term, at), self.instantiate(body_type, &[value])))
    }

    pub(crate) fn primitive_type(&mut self, ty: op::Ty) -> Term {
        match ty {
            op::Ty::Int => self.k.terms.int_type(),
            op::Ty::Str => self.k.terms.str_type(),
            op::Ty::Bool => self.ind(sym::BOOL),
        }
    }

    /// A named operation as a function value.
    pub(crate) fn primitive_function(&mut self, o: u32) -> (Term, Term) {
        let (params, result) = op::signature(o).unwrap();
        let result = self.primitive_type(result);
        let mut binders = vec![];
        for (i, &ty) in params.iter().enumerate() {
            binders.push(Binder { name: self.name(&format!("x{}", i + 1)), ty: self.primitive_type(ty) });
        }
        let args = self.vars(params.len());
        let body = self.k.terms.op(o, &args);
        (self.lams(&binders, body), self.pis(&binders, result))
    }

}

pub(crate) fn arithmetic(o: Op) -> u32 {
    match o {
        Op::Add => op::ADD,
        Op::Sub => op::SUB,
        _ => op::MUL,
    }
}

pub(crate) fn big_uint_function(o: Op) -> Name {
    match o {
        Op::Add => sym::ADD,
        Op::Sub => sym::SUB,
        _ => sym::MUL,
    }
}

/// The operation of the kernel that a name stands for. No module declares it.
pub(crate) fn primitive(name: Name) -> Option<u32> {
    if name == sym::STR_CONCAT {
        return Some(op::CONCAT);
    }
    (sym::BIG_INT_MOD..=sym::STR_STARTS_WITH).contains(&name).then_some(())?;
    [op::MOD].into_iter().chain(op::LEN..=op::FROM_CODE).find(|&o| o != op::STR_EQ && crate::pretty::primitive_name(o) == name)
}
