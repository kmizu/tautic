//! Names, calls and what stands before a dot.

use crate::expr::primitive;
use crate::json::Json;
use crate::metas::Store;
use crate::records::Head;
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, obj, sym};
use tautic_kernel::term::op;
use tautic_syntax::names::{is_local, readable};
use tautic_syntax::tree::{Expr, ExprId, Range, TacId};

/// The function with `termination_by` whose body is being read.
#[derive(Clone, Copy)]
pub struct Measured {
    pub function: Name,
    /// How many parameters it has.
    pub params: u32,
    /// The measure, under the parameters.
    pub measure: Term,
    /// The levels of the function itself, the current measure, the proof that smaller measures end, and the proof that
    /// the current measure is that of the arguments.
    pub own: u32,
    pub current: u32,
    pub smaller: u32,
    pub equal: u32,
    pub decreasing_by: Option<Range<TacId>>,
}

impl Elab {
    fn type_of_const(&mut self, name: Name) -> Option<Term> {
        let t = self.constant(name);
        self.type_of_head(t)
    }

    /// The term and type for a name. With `implicit`, unknown parts stand for the arguments that a use leaves out.
    pub(crate) fn identifier(&mut self, s: &mut Store, ctx: Ctx, written: Name, implicit: bool, span: Span) -> Res<(Term, Term)> {
        let local = self.contexts.iter(ctx).position(|e| e.name == written);
        if let Some(i) = local {
            let (term, ty) = (self.var(i as u32), self.type_of_var(ctx, i as u32).unwrap());
            let count = self.env.implicit.get(written).copied().unwrap_or(0);
            if implicit && count > 0 && self.now.recursive.contains(&written) {
                return self.insert_implicit(s, ctx, term, ty, count);
            }
            return Ok((term, ty));
        }
        let name = self.leveled(written, span);
        if let Some(problem) = self.unclear(name, span) {
            return Err(problem);
        }
        if let Some(ty) = self.type_of_const(name) {
            let term = self.constant(name);
            let term = self.written(term, name, span);
            let count = self.env.implicit.get(name).copied().unwrap_or(0);
            return if implicit { self.insert_implicit(s, ctx, term, ty, count) } else { Ok((term, ty)) };
        }
        if self.inductive(name).is_some() {
            let (term, ty) = (self.ind(name), self.ind_type(name));
            return Ok((self.written(term, name, span), ty));
        }
        match name {
            sym::BIG_INT => return Ok((self.k.terms.int_type(), self.sort(1))),
            sym::STRING => return Ok((self.k.terms.str_type(), self.sort(1))),
            _ => {}
        }
        // A named operation without its arguments, as in `map(bigIntToString, ns)`.
        if let Some(o) = primitive(name) {
            if op::signature(o).unwrap().1 == op::Ty::Bool {
                self.require(sym::BOOL, span)?;
            }
            return Ok(self.primitive_function(o));
        }
        let owners = self.env.short_ctors.get(name).cloned().unwrap_or_default();
        let owners: Vec<Name> = owners.into_iter().filter(|&n| self.now.scope.sees(&self.k.names, n)).collect();
        match owners[..] {
            [] => {}
            [owner] => {
                let ind = self.leveled(owner, span);
                let (term, ty) = (self.ctor(ind, name), self.ctor_type(ind, name));
                let term = self.written(term, ind, span);
                let count = self.data(ind).params.len() as u32;
                return if implicit { self.insert_implicit(s, ctx, term, ty, count) } else { Ok((term, ty)) };
            }
            _ => {
                let options: Vec<String> = owners.iter().rev().map(|n| format!("{}.{}", self.text(*n), self.text(name))).collect();
                let message = format!(
                    "Ambiguous constructor '{}'; qualify with inductive type name: {}",
                    self.text(name),
                    options.join(", ")
                );
                return self.fail("E060", message, span);
            }
        }
        Err(self.undefined(ctx, name, span))
    }

    /// The error for a name that several modules declare, or that the file did not import.
    fn unclear(&self, name: Name, span: Span) -> Option<crate::Fail> {
        let scope = &self.now.scope;
        let modules = scope.clashes.get(&name);
        let unopened = scope.unopened.get(&name);
        if modules.is_none() && unopened.is_none() {
            return None;
        }
        // A name that stands for an operator, or comes after a module, is clear.
        let text = self.text(name);
        let rest = self.sources[self.file as usize].text.get(span.start as usize..)?;
        if !rest.starts_with(text) || rest[text.len()..].starts_with(|c: char| c == '_' || c.is_alphanumeric()) {
            return None;
        }
        let (problem, hint) = match (modules, unopened) {
            (Some(modules), _) => {
                let names: Vec<&str> = modules.iter().map(|m| self.text(*m)).collect();
                let advice = "Give one a name, as in 'import";
                ("Ambiguous", format!("{} declare it. {advice} {} as M', and write 'M.{text}'", names.join(" and "), names[0]))
            }
            (None, Some(add)) if add.starts_with("import ") => ("Undefined", format!("Add '{add}'")),
            (None, one) => {
                let one = one.unwrap();
                let module = one.split('.').next().unwrap();
                let alias = scope.aliases.keys().any(|a| self.text(*a) == module);
                let way = if alias { "import the module without 'as'" } else { "add it to the import" };
                ("Undefined", format!("Write '{one}', or {way}"))
            }
        };
        Some(Diag::new("E061", format!("{problem} identifier '{text}'"), self.at(span)).hint(hint))
    }

    /// `Module.name` as the name alone, so that types and constructors work after a module too.
    fn without_module(&mut self, ctx: Ctx, e: ExprId) -> ExprId {
        let span = self.span(e);
        match self.tree[e] {
            Expr::Select { receiver, member } => match self.tree[receiver] {
                Expr::Var { name: m }
                    if self.env.modules.has(m)
                        && self.declared(member)
                        && !self.is_local(ctx, m)
                        && !self.inductive(m).is_some_and(|d| d.ctor(member).is_some()) =>
                {
                    self.var_expr(member, span)
                }
                _ => e,
            },
            Expr::TypeApp { callee, args } => {
                let inner = self.without_module(ctx, callee);
                if inner == callee { e } else { self.tree.expr(Expr::TypeApp { callee: inner, args }, span) }
            }
            Expr::Using { callee, values } => {
                let inner = self.without_module(ctx, callee);
                if inner == callee { e } else { self.tree.expr(Expr::Using { callee: inner, values }, span) }
            }
            _ => e,
        }
    }

    /// Whether `receiver`, a name or a path of names, has the field `name`. A field wins over a function of that name.
    fn has_field(&mut self, s: &mut Store, ctx: Ctx, receiver: ExprId, name: Name) -> Res<bool> {
        if !self.env.field_names.has(name) || !self.is_path(receiver) {
            return Ok(false);
        }
        let (saved, mark) = (self.save(s), self.mark());
        let found = crate::env::attempt(self.infer_expr(s, ctx, receiver))?;
        let mut answer = false;
        if let Ok((_, ty)) = found {
            let ty = self.zonk(ty, self.depth(ctx));
            if let Head::Ind(record) = self.head(ctx, ty)? {
                answer = self.env.records.get(record).is_some_and(|fields| fields.contains(&name));
            }
        }
        self.undo(mark);
        self.restore(s, &saved);
        Ok(answer)
    }

    pub(crate) fn select(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        selected: ExprId,
        member: Name,
        implicit: bool,
        span: Span,
    ) -> Res<(Term, Term)> {
        let receiver = self.without_module(ctx, selected);
        if let Expr::Var { name: owner } = self.tree[receiver] {
            let member_of_module = self.env.modules.has(owner) && self.declared(member);
            if self.inductive(owner).is_some() {
                let ind = self.leveled(owner, span);
                if self.data(ind).ctor(member).is_some() {
                    let (term, ty) = (self.ctor(ind, member), self.ctor_type(ind, member));
                    let term = self.written(term, ind, span);
                    let count = self.data(ind).params.len() as u32;
                    return if implicit { self.insert_implicit(s, ctx, term, ty, count) } else { Ok((term, ty)) };
                }
                if self.is_trait_member(owner, member) {
                    return self.trait_member(s, ctx, owner, &[], member, span);
                }
                if member_of_module {
                    return self.identifier(s, ctx, member, implicit, span);
                }
                let message = format!("Inductive '{}' has no constructor '{}'", self.text(owner), self.text(member));
                let mut error = Diag::new("E062", message, self.at(span));
                error.problem.hint = self.ctor_hint(ind, member);
                return Err(error);
            }
            if member_of_module {
                return self.identifier(s, ctx, member, implicit, span);
            }
            if self.env.modules.has(owner) && self.is_free(ctx, owner) {
                let message = format!("Module '{}' has no public name '{}'", self.text(owner), self.text(member));
                let mut error = Diag::new("E061", message, self.at(span));
                error.problem.hint = self.private_hint(member);
                return Err(error);
            }
        }
        let (value, ty) = self.infer_expr(s, ctx, receiver)?;
        let ty = self.zonk(ty, self.depth(ctx));
        let head = self.head(ctx, ty)?;
        match (head, member) {
            (Head::Ind(record), _) if self.env.records.get(record).is_some_and(|f| f.contains(&member)) => {
                let mut params = self.args_of(ctx, ty)?;
                params.truncate(self.data(record).params.len());
                return Ok(self.project(value, record, &params, member).unwrap());
            }
            (Head::Str, sym::LENGTH) => return Ok((self.k.terms.op(op::LEN, &[value]), self.k.terms.int_type())),
            (Head::Str, sym::TRIM) => return Ok((self.k.terms.op(op::TRIM, &[value]), self.k.terms.str_type())),
            (Head::Int, sym::TO_STRING) => return Ok((self.k.terms.op(op::FROM_INT, &[value]), self.k.terms.str_type())),
            _ => {}
        }
        // `value.member` is `member(value)`.
        let owner = self.type_name(ctx, ty)?;
        if let Some(method) = owner.and_then(|o| self.find_method(o, member)) {
            let value = self.elaborated(value, ty, self.span(receiver));
            let call = self.method_call(method, value, &[], span, span);
            return self.infer_expr(s, ctx, call);
        }
        let function = self.global(member);
        if self.type_of_const(function).is_some() {
            let callee = self.var_expr(function, span);
            return self.call(s, ctx, callee, &[receiver], span, None, None);
        }
        let mut traits: Vec<Name> = self.env.traits.iter().map(|(t, _)| t).filter(|&t| self.is_trait_member(t, member)).collect();
        if let [one] = traits[..] {
            // `x.combine(y)` for a method of a trait: `Monoid.combine(x, y)`
            let callee = self.ctor_expr(one, member, span);
            return self.call(s, ctx, callee, &[receiver], span, None, None);
        }
        traits.sort_by(|a, b| self.text(*a).cmp(self.text(*b)));
        let name = self.text(member);
        let message = format!("No field or function '{name}' applicable to value of type '{}'", self.show(ty, ctx));
        let mut error = Diag::new("E063", message, self.at(span));
        error.problem.hint = if traits.is_empty() {
            self.library_method_hint(owner, member)
        } else {
            let options: Vec<String> = traits.iter().map(|t| format!("{}.{name}", self.text(*t))).collect();
            Some(format!("Several traits have it. Write {}", options.join(" or ")))
        };
        Err(error)
    }

    fn is_trait_member(&self, name: Name, member: Name) -> bool {
        self.env.traits.has(name) && self.env.records.get(name).is_some_and(|f| f.contains(&member))
    }

    /// `Monoid.combine` with the instance left out, as if it were a function with a `using` parameter.
    fn trait_member(&mut self, s: &mut Store, ctx: Ctx, name: Name, types: &[ExprId], member: Name, span: Span) -> Res<(Term, Term)> {
        let name = self.leveled(name, span);
        let count = self.data(name).params.len();
        let (head, ty) = (self.ind(name), self.ind_type(name));
        let head = self.written(head, name, span);
        let own = if types.is_empty() {
            self.insert_implicit(s, ctx, head, ty, count as u32)?.0
        } else if types.len() != count {
            let message = format!("'{}' has {count} type parameter(s), got {}", self.text(self.base(name)), types.len());
            return self.fail("E065", message, span);
        } else {
            self.apply_args(s, ctx, head, ty, types, None)?.0
        };
        let instance = self.fresh_name(s, self.depth(ctx), own, Some(self.base(name)));
        s.wanted.push((instance, ctx));
        let instance = self.constant(instance);
        let params = self.split(own).1;
        Ok(self.project(instance, name, &params, member).unwrap())
    }

    pub(crate) fn type_app(&mut self, s: &mut Store, ctx: Ctx, callee: ExprId, types: &[ExprId], span: Span) -> Res<(Term, Term)> {
        let at = self.span(callee);
        let (head, ty) = match self.tree[callee] {
            Expr::Var { name } if name != sym::EMPTY => self.identifier(s, ctx, name, false, at)?,
            Expr::Select { receiver, member } => {
                if let Expr::Var { name } = self.tree[receiver]
                    && self.is_trait_member(name, member)
                    && !self.is_local(ctx, name)
                {
                    return self.trait_member(s, ctx, name, types, member, at);
                }
                self.select(s, ctx, receiver, member, false, at)?
            }
            _ => self.infer_expr(s, ctx, callee)?,
        };
        let _ = span;
        self.apply_args(s, ctx, head, ty, types, None)
    }

    /// `f(using a, b)`
    pub(crate) fn using(&mut self, s: &mut Store, ctx: Ctx, callee: ExprId, values: &[ExprId], span: Span) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let before = s.wanted.len();
        let callee = self.without_module(ctx, callee);
        let (term, ty) = self.infer_node(s, ctx, callee, None)?;
        let open: Vec<Name> = s.wanted[before.min(s.wanted.len())..].iter().map(|w| w.0).collect();
        if open.len() != values.len() {
            return self.fail("E125", format!("{} 'using' parameter(s) expected, but {} given", open.len(), values.len()), span);
        }
        for (&value, &id) in values.iter().zip(&open) {
            let goal = self.metas.get(id).ty;
            let goal = self.zonk(goal, depth);
            let found = match self.check_expr(s, ctx, value, goal) {
                Ok(found) => found,
                Err(mut error) => {
                    self.note_failed(&mut error, term);
                    return Err(error);
                }
            };
            let part = self.constant(id);
            if !self.unifies(s, ctx, part, found, false)? {
                return self.fail("E125", "This value does not fit the 'using' parameter", self.span(value));
            }
            s.wanted.retain(|w| w.0 != id);
        }
        Ok((self.zonk(term, depth), self.zonk(ty, depth)))
    }

    /// `expected_row` is the effect row that the result must have. The parts of the call can depend on it.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn call(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        function: ExprId,
        args: &[ExprId],
        span: Span,
        expected_row: Option<Term>,
        expected: Option<Term>,
    ) -> Res<(Term, Term)> {
        let callee = self.without_module(ctx, function);
        if let Some(m) = self.now.measured {
            match self.tree[callee] {
                Expr::Var { name } if name == m.function => return self.measured_call(s, ctx, m, args, true, span),
                Expr::TypeApp { callee, args: types } if matches!(self.tree[callee], Expr::Var { name } if name == m.function) => {
                    let all = [self.exprs(types), args.to_vec()].concat();
                    return self.measured_call(s, ctx, m, &all, false, span);
                }
                _ => {}
            }
        }
        match self.tree[callee] {
            // `value.method(a, b)` is `method(value, a, b)`.
            Expr::Select { receiver, member } => {
                let at = self.span(callee);
                let qualified = matches!(self.tree[receiver], Expr::Var { name } if self.inductive(name).is_some() || self.env.modules.has(name));
                if !qualified {
                    if let Some((method, value)) = self.select_method(s, ctx, receiver, member)? {
                        let call = self.method_call(method, value, args, at, span);
                        return self.infer_hinted(s, ctx, call, expected);
                    }
                    let with_receiver = [&[receiver], args].concat();
                    if matches!(member, sym::MAP | sym::FILTER) && args.len() == 1 && self.env.modules.has(sym::LIST) {
                        let helper = if member == sym::MAP { sym::MAP_LIST_ITEMS } else { sym::FILTER_LIST_ITEMS };
                        if self.type_of_const(helper).is_some() {
                            let helper = self.var_expr(helper, at);
                            return self.call(s, ctx, helper, &with_receiver, span, None, expected);
                        }
                    }
                    let builtin = match member {
                        sym::CONTAINS => Some(sym::STR_CONTAINS),
                        sym::STARTS_WITH => Some(sym::STR_STARTS_WITH),
                        sym::INDEX_OF => Some(sym::STR_INDEX_OF),
                        sym::SLICE => Some(sym::STR_SLICE),
                        sym::REPLACE => Some(sym::STR_REPLACE),
                        _ => None,
                    };
                    if let Some(builtin) = builtin
                        && self.is_free(ctx, builtin)
                        && self.is_text(ctx, receiver)?
                    {
                        let call = self.call_name(builtin, &with_receiver, at, span);
                        return self.infer_hinted(s, ctx, call, expected);
                    }
                    if self.type_of_const(member).is_some() && !self.has_field(s, ctx, receiver, member)? {
                        let function = self.var_expr(member, at);
                        return self.call(s, ctx, function, &with_receiver, span, None, expected);
                    }
                }
            }
            Expr::Var { name }
                if (name == sym::BIND && args.len() == 2 || name == sym::PURE && args.len() == 1) && !self.is_local(ctx, name) =>
            {
                let at = self.span(callee);
                if let Some(call) = self.block_method(s, ctx, name, args, expected, (at, span))? {
                    return self.infer_hinted(s, ctx, call, expected);
                }
            }
            // `Pair(a, b)` is `Pair.Mk(a, b)`.
            Expr::Var { name } if self.env.records.has(name) => {
                let mk = self.ctor_expr(name, sym::MK, self.span(callee));
                return self.call(s, ctx, mk, args, span, None, expected);
            }
            Expr::TypeApp { callee: class, args: types } => {
                if let Expr::Var { name } = self.tree[class]
                    && self.env.records.has(name)
                {
                    let at = self.span(class);
                    let mk = self.ctor_expr(name, sym::MK, at);
                    let mk = self.tree.expr(Expr::TypeApp { callee: mk, args: types }, at);
                    return self.call(s, ctx, mk, args, span, None, expected);
                }
            }
            _ => {}
        }
        let (function, ty) = self.infer_expr(s, ctx, callee)?;
        if let Some(row) = expected_row {
            self.expect_row(s, ctx, function, row)?;
        }
        // Calling a function of `Unit` without arguments gives it one. A definition without parameters, such as
        // `readLine()`, is a value and gets none.
        let mut args = args.to_vec();
        if args.is_empty() {
            let known = self.zonk(ty, self.depth(ctx));
            if let View::Pi(domain, _) = self.view(known)
                && matches!(self.view(domain), View::Ind(sym::UNIT))
            {
                args.push(self.ctor_expr(sym::UNIT, sym::MK, span));
            }
        }
        let (term, ty) = self.apply_args(s, ctx, function, ty, &args, expected)?;
        let named = match self.tree[callee] {
            Expr::TypeApp { callee, .. } | Expr::Using { callee, .. } => self.tree[callee],
            e => e,
        };
        match named {
            Expr::Var { name } if self.env.preconditions.has(name) => self.discharge(ctx, name, term, ty, span),
            _ => Ok((term, ty)),
        }
    }

    /// Tell a call the effect row of its result before its first argument is read. What the argument has to prove about
    /// its effects depends on it. Only a row that is directly a type parameter can be told.
    fn expect_row(&mut self, s: &mut Store, ctx: Ctx, function: Term, row: Term) -> Res<()> {
        let (head, args) = self.split(function);
        let View::Const(name) = self.view(head) else { return Ok(()) };
        let Some(d) = self.def(name) else { return Ok(()) };
        let (mut ty, mut depth) = (d.ty, 0);
        while let View::Pi(_, result) = self.view(ty) {
            (ty, depth) = (result, depth + 1);
        }
        if let (head, parts) = self.split(ty)
            && let [first, _] = parts[..]
            && matches!(self.view(head), View::Ind(sym::EFF))
            && let View::Var(i) = self.view(first)
            && let Some(&param) = args.get((depth - 1 - i) as usize)
        {
            let _ = self.unify(s, ctx, param, row, false)?;
        }
        Ok(())
    }

    /// The rest of a function type after `count` arguments, if it does not depend on their values.
    fn after_args(&mut self, mut ty: Term, count: usize) -> Option<Term> {
        for _ in 0..count {
            match self.view(ty) {
                View::Pi(_, result) if !self.mentions_var(result, 0) => ty = self.shift(result, -1),
                _ => return None,
            }
        }
        Some(ty)
    }

    /// Give `args` to `function`, which has the type `ty`.
    pub(crate) fn apply_args(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        function: Term,
        ty: Term,
        args: &[ExprId],
        expected: Option<Term>,
    ) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        // Compare the result with the type that it has to have before the arguments are read: `append([1], [2])` where a
        // `List[BigInt]` is wanted. The types are compared again after the call, so nothing is lost if they differ here.
        if let Some(expected) = expected {
            let known = self.zonk(ty, depth);
            if self.k.terms.has_meta(known)
                && let Some(found) = self.after_args(known, args.len())
                && self.head_ind(found).is_some()
                && self.k.terms.has_meta(found)
            {
                let _ = self.unify(s, ctx, found, expected, true)?;
            }
        }
        // The value before a dot is known first, so `option.map(x => …)` knows the type of `x` although the function
        // comes first.
        for (i, arg) in args.iter().enumerate() {
            if let Some(&(_, own)) = self.now.read.get(arg) {
                let known = self.zonk(ty, depth);
                if let Some(rest) = self.after_args(known, i)
                    && let View::Pi(domain, _) = self.view(rest)
                {
                    let _ = self.unify(s, ctx, own, domain, true)?;
                }
            }
        }
        let (mut term, mut ty, mut normal) = (function, ty, false);
        for &arg in args {
            let known = self.zonk(ty, depth);
            if !normal || known != ty {
                if self.head(ctx, known)? != Head::Pi {
                    let shown = self.normalize(ctx, known)?;
                    let message = format!("Cannot apply argument to non-function of type '{}'", self.show(shown, ctx));
                    return self.fail("E064", message, self.span(arg));
                }
                ty = self.normalize(ctx, known)?;
            }
            let View::Pi(domain, result) = self.view(ty) else {
                let message = format!("Cannot apply argument to non-function of type '{}'", self.show(ty, ctx));
                return self.fail("E064", message, self.span(arg));
            };
            let value = match self.check_expr(s, ctx, arg, domain) {
                Ok(value) => value,
                Err(mut error) => {
                    self.note_failed(&mut error, function);
                    return Err(error);
                }
            };
            self.note_argument(function, ctx, value, domain);
            term = self.app(term, value);
            // Only a dependent result needs the value. Running a closed argument here would execute the program while
            // checking it.
            normal = !self.mentions_var(result, 0);
            ty = if normal {
                self.shift(result, -1)
            } else {
                let value = self.zonk(value, depth);
                self.instantiate(result, &[value])
            };
        }
        if !normal && !args.is_empty() {
            ty = self.normalize(ctx, ty)?;
        }
        Ok((term, ty))
    }

    /// Put unknown parts for the first `count` arguments.
    pub(crate) fn insert_implicit(&mut self, s: &mut Store, ctx: Ctx, term: Term, ty: Term, count: u32) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let function = term;
        let (mut term, mut ty) = (term, ty);
        for _ in 0..count {
            let known = self.zonk(ty, depth);
            // The definitions that the type names stay folded, so that a goal can match them by name.
            let (name, domain, result, computed) = match self.view(known) {
                View::Pi(domain, result) => (self.binder(known), domain, result, false),
                _ => match self.as_pi(ctx, known)? {
                    Some((p, result)) => (p.name, p.ty, result, true),
                    None => break,
                },
            };
            let id = self.fresh_name(s, depth, domain, Some(name));
            if self.trait_of(domain).is_some() {
                s.wanted.push((id, ctx));
            }
            let part = self.constant(id);
            self.note_argument(function, ctx, part, domain);
            term = self.app(term, part);
            ty = self.instantiate(result, &[part]);
            if computed {
                ty = self.normalize(ctx, ty)?;
            }
        }
        Ok((term, ty))
    }

    /// Prove the `requires` clauses of a function for these arguments, unless the call gives the proofs.
    fn discharge(&mut self, ctx: Ctx, function: Name, term: Term, ty: Term, span: Span) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let (mut term, mut ty) = (term, ty);
        for _ in 0..*self.env.preconditions.get(function).unwrap() {
            let known = self.zonk(ty, depth);
            let Some((p, result)) = self.as_pi(ctx, known)?.filter(|(p, _)| self.text(p.name).starts_with("_req_")) else { break };
            let goal = self.zonk(p.ty, depth);
            let inside = self.zonk_ctx(ctx);
            let Some(proof) = self.tried(|e| e.auto_prove(inside, goal, span))? else {
                let normal = self.normalize(inside, goal)?;
                let message = format!(
                    "Precondition violation calling '{}': could not prove '{}'",
                    self.text(function),
                    self.show(normal, ctx)
                );
                return self.fail("E066", message, span);
            };
            term = self.app(term, proof);
            let next = self.instantiate(result, &[proof]);
            ty = self.normalize(ctx, next)?;
        }
        Ok((term, ty))
    }

    /// A recursive call in the body of a function with `termination_by`: `f(a)` is
    /// `f_wf(a, smaller(measure of a, proof that it is less than the current one))`.
    fn measured_call(&mut self, s: &mut Store, ctx: Ctx, m: Measured, args: &[ExprId], implicit: bool, span: Span) -> Res<(Term, Term)> {
        let depth = self.depth(ctx);
        let own = depth - 1 - m.own;
        let (function, ty) = (self.var(own), self.type_of_var(ctx, own).unwrap());
        let count = if implicit { self.env.implicit.get(m.function).copied().unwrap_or(0) } else { 0 };
        let (function, ty) = self.insert_implicit(s, ctx, function, ty, count)?;
        let (term, ty) = self.apply_args(s, ctx, function, ty, args, None)?;
        let known = self.zonk(term, depth);
        let given = self.split(known).1;
        if given.len() != m.params as usize {
            let message = format!(
                "Recursive call to '{}' expected {} total argument(s), got {}",
                self.text(m.function),
                m.params,
                given.len()
            );
            return self.fail("E065", message, span);
        }
        let next = self.instantiate(m.measure, &given);
        let next = self.zonk(next, depth);
        let current = self.shift(m.measure, (depth - 1 - m.params) as i32);
        let goal = self.const_apps(sym::LT, &[next, current]);
        let inside = self.zonk_ctx(ctx);
        let decrease = self.prove_decrease(inside, goal, m.decreasing_by, span)?;
        let [now, smaller, equal] = [m.current, m.smaller, m.equal].map(|level| self.var(depth - 1 - level));
        let proof = self.const_apps(sym::EQ_SUBST_LT, &[next, current, now, decrease, equal]);
        let smaller = self.apps(smaller, &[next, proof]);
        let known = self.zonk(ty, depth);
        let result = match self.as_pi(ctx, known)? {
            Some((_, result)) => {
                let result = self.instantiate(result, &[smaller]);
                self.normalize(ctx, result)?
            }
            None => ty,
        };
        Ok((self.app(term, smaller), result))
    }

    // Advice.

    pub(crate) fn private_hint(&self, name: Name) -> Option<String> {
        let text = self.text(name);
        self.env.order.iter().map(|n| self.text(*n)).find(|n| n.contains("$private$") && readable(n) == text).map(|n| {
            let owner = &n[n.find("$private$").unwrap() + "$private$".len()..];
            let owner: String = owner.chars().take_while(|c| *c == '_' || c.is_alphanumeric()).collect();
            format!("'{text}' is in '{owner}' without 'export'. Write 'export' before its declaration to use it here")
        })
    }

    pub(crate) fn ctor_hint(&self, ind: Name, name: Name) -> Option<String> {
        let known: Vec<&str> = self.data(ind).ctors.iter().map(|c| self.text(c.name)).collect();
        if let Some(c) = known.iter().find(|c| c.to_lowercase() == self.text(name).to_lowercase()) {
            return Some(format!("Did you mean: {c}?"));
        }
        (!known.is_empty() && known.len() <= 12).then(|| format!("Constructors: {}", known.join(", ")))
    }

    fn undefined(&mut self, ctx: Ctx, name: Name, span: Span) -> crate::Fail {
        let text = &self.text(name).to_owned();
        // The parser turns `1.5` into a call of this function.
        if name == sym::FLOAT_DECIMAL {
            let message = "A number with a decimal point needs the floating point library";
            return Diag::new("E061", message, self.at(span)).hint("Add 'import Float.*'");
        }
        let mut error = Diag::new("E061", format!("Undefined identifier '{text}'"), self.at(span));
        let names = match renamed(text) {
            Some(new) => vec![(new.to_owned(), (text == "Z").then(|| "Type".to_owned()))],
            None => self.similar_names(ctx, text).into_iter().map(|(n, signature)| (n, Some(signature))).collect(),
        };
        error.problem.hint = self.private_hint(name).or_else(|| self.library_function_hint(name)).or_else(|| {
            let names: Vec<&str> = names.iter().map(|n| n.0.as_str()).collect();
            (!names.is_empty()).then(|| format!("Did you mean: {}?", names.join(", ")))
        });
        error.ai = (!names.is_empty()).then(|| {
            let names = names.into_iter().map(|(n, signature)| obj! { "name": n, "signature": signature });
            obj! { "status": "UNDEFINED_SYMBOL", "symbol": text, "didYouMean": names.collect::<Json>() }
        });
        error
    }

    /// The five visible names that are closest to `query`, with their signatures.
    fn similar_names(&self, ctx: Ctx, query: &str) -> Vec<(String, String)> {
        let query = query.to_lowercase();
        let length = query.encode_utf16().count();
        let limit = length.div_ceil(2).clamp(2, 5);
        let mut found: Vec<(usize, String, String)> = vec![];
        let mut seen = std::collections::HashSet::new();
        let mut consider = |name: &str, signature: &dyn Fn() -> String| {
            if name.is_empty() || name.starts_with('_') || !seen.insert(name.to_owned()) {
                return;
            }
            let lower = name.to_lowercase();
            let within = lower.contains(&query) || query.contains(&lower);
            let distance = distance(&query, &lower);
            if distance <= limit || length >= 3 && within {
                let rank = if lower == query {
                    0
                } else if lower.starts_with(&query) || query.starts_with(&lower) {
                    distance
                } else {
                    distance + if within { 1 } else { 2 }
                };
                found.push((rank, name.to_owned(), signature()));
            }
        };
        self.contexts.iter(ctx).for_each(|e| consider(self.text(e.name), &|| "local".into()));
        BUILT_IN.iter().for_each(|(n, ty)| consider(n, &|| (*ty).into()));
        for &n in &self.env.order {
            if self.env.copies.has(n) {
                continue;
            }
            let text = self.text(n).replace("$own$", "");
            match self.inductive(n) {
                Some(d) => {
                    let global = self.text(n);
                    consider(&text, &|| format!("inductive {global}"));
                    d.ctors.iter().for_each(|c| consider(self.text(c.name), &|| format!("{global}.{}", self.text(c.name))));
                }
                None => {
                    if let Some(d) = self.def(n).filter(|_| !is_local(&text)) {
                        consider(&text, &|| self.compact(d.ty, crate::context::EMPTY, 100));
                    }
                }
            }
        }
        found.sort_by(|a, b| (a.0, a.1.len(), &a.1).cmp(&(b.0, b.1.len(), &b.1)));
        found.into_iter().take(5).map(|f| (f.1, f.2)).collect()
    }
}

/// Words that no module declares, with their types.
const BUILT_IN: &[(&str, &str)] = &[
    ("strLen", "String => BigInt"),
    ("strConcat", "String => String => String"),
    ("strContains", "String => String => Bool"),
    ("strSlice", "String => BigInt => BigInt => String"),
    ("strIndexOf", "String => String => BigInt"),
    ("strReplace", "String => String => String => String"),
    ("strTrim", "String => String"),
    ("strStartsWith", "String => String => Bool"),
    ("strCodeAt", "String => BigInt => BigInt"),
    ("strFromCode", "BigInt => String"),
    ("bigIntToString", "BigInt => String"),
    ("strIsBigInt", "String => Bool"),
    ("strToBigInt", "String => BigInt"),
    ("bigIntMod", "BigInt => BigInt => BigInt"),
    ("BigInt", "Type"),
    ("String", "Type"),
];

/// The present name of a function for `BigInt` that had another one.
fn renamed(name: &str) -> Option<&'static str> {
    Some(match name {
        "Z" => "BigInt",
        "strToZ" => "strToBigInt",
        "strIsZ" => "strIsBigInt",
        "zToString" => "bigIntToString",
        "zMod" => "bigIntMod",
        "parseZ" => "parseBigInt",
        "absZ" => "absBigInt",
        "minZ" => "minBigInt",
        "maxZ" => "maxBigInt",
        "clampZ" => "clampBigInt",
        "signZ" => "signBigInt",
        "powZ" => "powBigInt",
        "isEvenZ" => "isEvenBigInt",
        _ => return None,
    })
}

/// How many letters have to be added, removed or replaced.
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.chars().enumerate() {
        let mut before = std::mem::replace(&mut row[0], i + 1);
        for (j, y) in b.iter().enumerate() {
            let next = (before + (x != *y) as usize).min(row[j] + 1).min(row[j + 1] + 1);
            before = std::mem::replace(&mut row[j + 1], next);
        }
    }
    row[b.len()]
}
