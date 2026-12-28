//! Declarations of types, functions, properties and axioms.

use crate::calls::Measured;
use crate::metas::Store;
use crate::terms::{Binder, TypeNames, View};
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, sym};
use tautic_kernel::check::Flags;
use tautic_kernel::env::{Constructor, Inductive};
use tautic_syntax::tree::{Decl, DeclId, Def, EnsuresClause, EnumCaseDecl, Expr, ExprId, Mark, ParamBinder, Range, Spanned};

/// An enum, or a case class as an enum with one case.
struct TypeDecl {
    annotations: Range<Mark>,
    name: Name,
    params: Vec<ParamBinder>,
    indices: Vec<ParamBinder>,
    sort: Option<ExprId>,
    cases: Vec<EnumCaseDecl>,
    is_class: bool,
    span: Span,
}

/// A function of a `mutual` block with its type.
struct Signature {
    def: Def,
    binders: Vec<Binder>,
    result: Term,
    ty: Term,
    ctx: Ctx,
}

impl Elab {
    /// The answer of the kernel, as an error at `at`.
    pub(crate) fn accepted<T>(&self, answer: Result<T, tautic_kernel::Error>, at: Span) -> Res<T> {
        answer.map_err(|e| Diag::new(e.code, e.message, self.at(at)))
    }

    pub(crate) fn has_mark(&self, annotations: Range<Mark>, name: Name) -> bool {
        self.tree.get(annotations).iter().any(|a| a.name == name)
    }

    pub(crate) fn added(&mut self, name: Name, at: Span) {
        self.env.order.push(name);
        self.env.places.set(name, self.at(at));
    }

    /// Every part of a finished declaration has to be known.
    pub(crate) fn all_solved(&mut self, s: &mut Store, at: Span) -> Res<()> {
        self.solve_wanted(s, at)?;
        let unsolved = self.unsolved(s);
        if unsolved.is_empty() {
            return Ok(());
        }
        let show = |m: &Name| {
            let meta = self.metas.get(*m);
            let name = meta.name.map_or_else(|| (m - tautic_kernel::term::META).to_string(), |n| self.text(n).to_owned());
            format!("?{name} : {}", self.show_with(meta.ty, &[]))
        };
        let all: Vec<String> = unsolved.iter().map(show).collect();
        let message = format!("Could not infer implicit argument(s) or unsolved hole(s): {}", all.join(", "));
        Err(Diag::new("E081", message, self.at(at)).hint("Provide explicit type arguments with [...] or fill in '?' holes"))
    }

    fn typed(&mut self, s: &mut Store, ctx: Ctx, ty: ExprId) -> Res<Term> {
        let t = self.elaborate_type(s, ctx, ty)?;
        Ok(self.zonk(t, self.depth(ctx)))
    }

    /// Put `params` after the variables of `ctx`. A type parameter without a type is a `Type`. For others `missing` is the
    /// error.
    fn parameters(
        &mut self,
        s: &mut Store,
        mut ctx: Ctx,
        params: &[ParamBinder],
        missing: Option<(&'static str, &dyn Fn(&str) -> String)>,
        binders: &mut Vec<Binder>,
    ) -> Res<Ctx> {
        for p in params {
            let ty = match (p.ty, missing) {
                (Some(ty), _) => self.typed(s, ctx, ty)?,
                (None, None) => self.sort(1),
                (None, Some((code, message))) => return self.fail(code, message(self.text(p.name)), p.span),
            };
            binders.push(Binder { name: p.name, ty });
            ctx = self.push(ctx, p.name, ty);
        }
        Ok(ctx)
    }

    // Types.

    /// Declare types together. Each may refer to the others in its constructors. Types without a written universe live in
    /// the lowest one that holds their fields.
    pub(crate) fn declare_types(&mut self, decls: &[DeclId], span: Span) -> Res<()> {
        let mut types = vec![];
        for &d in decls {
            let span = d.span(&self.tree);
            types.push(match self.tree[d] {
                Decl::EnumDecl { annotations, name, type_params, index_params, sort, cases } => TypeDecl {
                    annotations,
                    name,
                    params: self.tree.get(type_params).to_vec(),
                    indices: self.tree.get(index_params).to_vec(),
                    sort,
                    cases: self.tree.get(cases).to_vec(),
                    is_class: false,
                    span,
                },
                Decl::CaseClassDecl { annotations, name, type_params, fields, sort } => TypeDecl {
                    annotations,
                    name,
                    params: self.tree.get(type_params).to_vec(),
                    indices: vec![],
                    sort,
                    cases: vec![EnumCaseDecl { name: sym::MK, fields, result: None, span }],
                    is_class: true,
                    span,
                },
                _ => unreachable!("only types are declared together"),
            });
        }
        let start = self.mark();
        let mut level = 0;
        let block = loop {
            let mut block = self.type_block(&types, level)?;
            let error = match self.k.check_inductives(&block) {
                Ok(()) => break block,
                Err(e) => e,
            };
            let about = |t: &&TypeDecl| error.message.contains(&format!("'{}.", self.text(t.name)));
            if error.code == "K005" && level < crate::universes::HIGHEST && types.iter().any(|t| t.sort.is_none() && about(&t)) {
                block.clear();
                self.undo(start);
                level += 1;
                continue;
            }
            let at = types.iter().find(about).map_or(span, |t| t.span);
            return Err(Diag::new(error.code, error.message, self.at(at)));
        };
        for (t, ind) in types.iter().zip(&block) {
            for c in &ind.ctors {
                let mut owners = self.env.short_ctors.get(c.name).cloned().unwrap_or_default();
                if !owners.contains(&t.name) {
                    owners.push(t.name);
                    self.env.short_ctors.set(c.name, owners);
                }
            }
            if t.is_class {
                let fields: Vec<Name> = self.tree.get(t.cases[0].fields).iter().map(|f| f.name).collect();
                for &f in &fields {
                    self.env.field_names.set(f, ());
                }
                self.env.records.set(t.name, fields);
            }
            if self.has_mark(t.annotations, sym::TRAIT) {
                self.env.traits.set(t.name, ());
            }
            if self.has_mark(t.annotations, sym::NOEXTRACT) {
                self.env.no_extract.set(t.name, ());
            }
            self.added(t.name, t.span);
        }
        Ok(())
    }

    /// The types with their constructors, for the kernel. Their names and parameter counts are known afterwards.
    fn type_block(&mut self, types: &[TypeDecl], level: u32) -> Res<Vec<Inductive>> {
        let mut block = vec![];
        let mut contexts = vec![];
        for t in types {
            let s = &mut self.store();
            let (mut params, mut indices) = (vec![], vec![]);
            let ctx = self.parameters(s, crate::context::EMPTY, &t.params, None, &mut params)?;
            let missing = |p: &str| format!("Index parameter '{p}' requires a type annotation");
            self.parameters(s, ctx, &t.indices, Some(("E003", &missing)), &mut indices)?;
            let sort = match t.sort.map(|e| (e, self.tree[e])) {
                None => level + 1,
                Some((_, Expr::Sort { prop: true, .. })) => 0,
                Some((_, Expr::Sort { level, .. })) => level as u32 + 1,
                Some((e, _)) => return self.fail("E004", "Enum sort must be 'Type', 'TypeN', or 'Prop'", self.span(e)),
            };
            let names = |bs: &[Binder]| bs.iter().map(|b| b.name).collect::<Vec<_>>();
            let fields = t.cases.iter().map(|c| self.tree.get(c.fields).iter().map(|f| f.name).collect()).collect();
            self.env.types.set(t.name, TypeNames { params: names(&params), indices: names(&indices), fields });
            self.env.implicit.set(t.name, params.len() as u32);
            let types = |bs: Vec<Binder>| bs.into_iter().map(|b| b.ty).collect();
            block.push(Inductive { name: t.name, params: types(params), indices: types(indices), sort, ..Default::default() });
            contexts.push(ctx);
        }
        // Constructor fields can refer to every type of the block. Until they are known, the types have no constructors.
        let start = self.mark();
        let checked = self.k.check_inductives(&block);
        self.accepted(checked, types[0].span)?;
        for ((t, ind), ctx) in types.iter().zip(&mut block).zip(contexts) {
            ind.ctors = self.constructors(t, ctx)?;
        }
        self.undo_declarations(start)?;
        Ok(block)
    }

    fn constructors(&mut self, t: &TypeDecl, ctx: Ctx) -> Res<Vec<Constructor>> {
        let s = &mut self.store();
        let mut ctors = vec![];
        for c in &t.cases {
            let mut fields = vec![];
            let missing = |f: &str| format!("Constructor field '{f}' requires a type annotation");
            let inner = self.parameters(s, ctx, &self.tree.get(c.fields).to_vec(), Some(("E005", &missing)), &mut fields)?;
            let [ty, name] = [t.name, c.name].map(|n| self.text(n).to_owned());
            let count = t.indices.len();
            let indices = match c.result {
                None if count == 0 => vec![],
                None => {
                    let message = format!("Indexed enum constructor '{ty}.{name}' must specify return type with {count} index argument(s)");
                    return self.fail("E006", message, c.span);
                }
                Some(result) => {
                    let found = self.typed(s, inner, result)?;
                    let (head, args) = self.split(found);
                    if !matches!(self.view(head), View::Ind(n) if n == t.name) {
                        let message = format!("Constructor '{ty}.{name}' must return '{ty}', found '{}'", self.show(found, inner));
                        return self.fail("E007", message, self.span(result));
                    }
                    let expected = t.params.len() + count;
                    if args.len() != expected {
                        let message =
                            format!("Constructor '{ty}.{name}' return type has {} argument(s), expected {expected}", args.len());
                        return self.fail("E008", message, self.span(result));
                    }
                    args[t.params.len()..].to_vec()
                }
            };
            ctors.push(Constructor { name: c.name, fields: fields.into_iter().map(|f| f.ty).collect(), indices, proofs: vec![] });
        }
        Ok(ctors)
    }

    // Functions.

    pub(crate) fn declare_def(&mut self, d: Def, span: Span) -> Res<()> {
        let name = self.text(d.name).to_owned();
        if d.partial && d.property {
            return self.fail("E016", format!("Property '{name}' cannot be declared partial"), span);
        }
        if d.partial && d.termination_by.is_some() {
            return self.fail("E016", format!("Partial function '{name}' does not need a termination_by clause"), span);
        }
        if d.termination_by.is_some() {
            return self.declare_measured(d, span);
        }
        let s = &mut self.store();
        let recursive = !matches!(self.tree[d.body], Expr::TacticBlock { .. }) && self.mentions_name(d.body, d.name);
        let (binders, ctx) = self.def_parameters(s, d)?;
        let result = match d.result {
            Some(ty) => self.typed(s, ctx, ty)?,
            None if recursive || d.partial => {
                return self.fail("E011", format!("Recursive/partial function '{name}' requires an explicit return type"), span);
            }
            None => self.fresh_type(s, self.depth(ctx), "returnType"),
        };
        let full = self.pis(&binders, result);
        if d.property {
            self.solve_wanted(s, span)?;
        }
        let body = if d.partial {
            self.partial_body(s, d, ctx, full, result, span)?
        } else if let Expr::TacticBlock { tactics } = self.tree[d.body] {
            let goal = self.zonk(result, self.depth(ctx));
            let at = self.span(d.body);
            self.prove_by(ctx, goal, &name, tactics, at)?
        } else if recursive {
            self.recursive_body(s, d, &binders, full, result, span)?
        } else {
            self.finished(s, ctx, d.body, result, span)?
        };
        let body = if recursive && !d.partial { body } else { self.lams(&binders, body) };
        let full = self.zonk(full, 0);
        let full = self.unplaced(full);

        // `@ground` and `@opaque` hide the body only after the `ensures` clauses are proved, because those proofs have to
        // unfold it.
        let opaque = self.has_mark(d.annotations, sym::OPAQUE) || d.property || d.partial;
        let ground = self.has_mark(d.annotations, sym::GROUND) && !opaque;
        let sealed_later = opaque && !d.property && !d.partial && !d.ensures.is_empty();
        let flags = Flags { transparent: !opaque || sealed_later, property: d.property, partial: d.partial, ground_only: false };
        let before = self.mark();
        let body = self.placed_body(d.name, body);
        let checked = self.k.check_def(d.name, full, body, flags);
        self.accepted(checked, span)?;
        if d.anonymous {
            self.undo(before);
            return Ok(());
        }
        self.register(d, span);
        if self.has_mark(d.annotations, sym::GIVEN) {
            self.env.givens.push(d.name);
        }
        if !d.requires.is_empty() {
            self.env.preconditions.set(d.name, d.requires.len);
        }
        self.prove_ensures(d)?;
        if sealed_later || ground {
            self.k.show_body(d.name, !sealed_later, ground);
        }
        Ok(())
    }

    fn register(&mut self, d: Def, span: Span) {
        self.env.implicit.set(d.name, d.type_params.len);
        self.added(d.name, span);
        if self.has_mark(d.annotations, sym::SIMP) {
            self.env.simp.push(d.name);
        }
        if self.has_mark(d.annotations, sym::HINT) {
            self.env.hints.push(d.name);
        }
        if self.has_mark(d.annotations, sym::WF) {
            self.env.wf.push(d.name);
        }
        if self.has_mark(d.annotations, sym::NOEXTRACT) {
            self.env.no_extract.set(d.name, ());
        }
    }

    /// Type parameters, value parameters, and one for the proof of each `requires`.
    fn def_parameters(&mut self, s: &mut Store, d: Def) -> Res<(Vec<Binder>, Ctx)> {
        let mut binders = vec![];
        let types = self.tree.get(d.type_params).to_vec();
        let mut values = self.tree.get(d.value_params).to_vec();
        for (i, e) in self.exprs(d.requires).into_iter().enumerate() {
            values.push(ParamBinder::new(self.name(&format!("_req_{i}")), Some(e), self.span(e)));
        }
        let ctx = self.parameters(s, crate::context::EMPTY, &types, None, &mut binders)?;
        let function = self.text(d.name).to_owned();
        let missing = |p: &str| format!("Parameter '{p}' in '{function}' requires a type annotation");
        let ctx = self.parameters(s, ctx, &values, Some(("E010", &missing)), &mut binders)?;
        Ok((binders, ctx))
    }

    /// The term for `e` without unknown parts.
    fn finished(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, ty: Term, span: Span) -> Res<Term> {
        let t = self.with_places(|own| own.check_expr(s, ctx, e, ty))?;
        self.all_solved(s, span)?;
        Ok(self.zonk(t, self.depth(ctx)))
    }

    /// Inside its body a partial function is known only by its type.
    fn partial_body(&mut self, s: &mut Store, d: Def, ctx: Ctx, full: Term, result: Term, span: Span) -> Res<Term> {
        let start = self.mark();
        let assumed = self.k.check_axiom(d.name, full);
        self.accepted(assumed, span)?;
        self.env.implicit.set(d.name, d.type_params.len);
        let body = self.finished(s, ctx, d.body, result, span)?;
        self.undo_declarations(start)?;
        Ok(body)
    }

    /// `body` with `functions` as local variables.
    fn inside<T>(&mut self, functions: &[(Name, u32)], f: impl FnOnce(&mut Elab) -> Res<T>) -> Res<T> {
        let before = self.now.recursive.len();
        let old: Vec<Option<u32>> = functions.iter().map(|f| self.env.implicit.get(f.0).copied()).collect();
        for &(name, implicit) in functions {
            self.now.recursive.push(name);
            self.env.implicit.set(name, implicit);
        }
        let result = f(self);
        self.now.recursive.truncate(before);
        for (&(name, _), old) in functions.iter().zip(old) {
            self.env.implicit.set(name, old.unwrap_or(0));
        }
        result
    }

    fn push_all(&mut self, ctx: Ctx, binders: &[Binder]) -> Ctx {
        binders.iter().fold(ctx, |ctx, b| self.push(ctx, b.name, b.ty))
    }

    /// The function itself, which calls itself with smaller arguments.
    fn recursive_body(&mut self, s: &mut Store, d: Def, binders: &[Binder], full: Term, result: Term, span: Span) -> Res<Term> {
        // The types are closed, so they mean the same with a variable outside.
        let ctx = self.push(crate::context::EMPTY, d.name, full);
        let ctx = self.push_all(ctx, binders);
        let body = self.inside(&[(d.name, d.type_params.len)], |e| e.finished(s, ctx, d.body, result, span))?;
        let body = self.lams(binders, body);
        // The name meant something else.
        if !self.mentions_var(body, 0) {
            return Ok(self.shift(body, -1));
        }
        let full = self.zonk(full, 0);
        let at = self.decreasing(d, binders, full, body, span)?;
        Ok(self.fix(d.name, at, full, body))
    }

    /// The parameters that `@decreasing` names, or all that have a data type.
    fn candidates(&self, d: Def, binders: &[Binder]) -> (Option<Mark>, Vec<u32>) {
        let mark = self.tree.get(d.annotations).iter().find(|a| a.name == sym::DECREASING).copied();
        let Some(mark) = mark else {
            let data = binders.iter().enumerate().filter(|(_, b)| self.head_ind(b.ty).is_some());
            return (None, data.map(|(i, _)| i as u32).collect());
        };
        let place = self.tree.get(mark.args).first().and_then(|&a| match self.tree[a] {
            Expr::IntLit { value } => Some(value as u32),
            Expr::Var { name } => binders.iter().position(|b| b.name == name).map(|i| i as u32),
            _ => None,
        });
        (Some(mark), place.into_iter().collect())
    }

    fn decreasing(&mut self, d: Def, binders: &[Binder], full: Term, body: Term, span: Span) -> Res<u32> {
        let (mark, candidates) = self.candidates(d, binders);
        let name = self.text(d.name).to_owned();
        let mut last = String::new();
        for &at in &candidates {
            match crate::env::attempt(self.k.terminates(&[(at, full, body)]))? {
                Ok(()) => return Ok(at),
                Err(e) => last = e.problem.message,
            }
        }
        if let Some(mark) = mark {
            if candidates.is_empty() {
                return self.fail("E012", format!("Invalid @decreasing annotation on '{name}'"), mark.span);
            }
            return self.fail("K020", last, span);
        }
        if candidates.is_empty() {
            let message = format!("Termination error in '{name}': recursive function has no inductive parameter to decrease on");
            return self.fail("K020", message, span);
        }
        let message = format!("Could not prove termination of '{name}' on any inductive parameter. Last check: {last}");
        Err(Diag::new("K020", message, self.at(span)).hint("Ensure recursive calls pass a structurally smaller pattern-matched subterm"))
    }

    // Functions that call each other.

    pub(crate) fn declare_mutual(&mut self, decls: &[DeclId], span: Span) -> Res<()> {
        let defs: Vec<(Def, Span)> = decls
            .iter()
            .map(|&d| match self.tree[d] {
                Decl::DefDecl { def } => (def, d.span(&self.tree)),
                _ => unreachable!("a mutual block has functions"),
            })
            .collect();
        let refuse = |e: &Elab, message: &str| e.fail("E017", message, span);
        if defs.is_empty() {
            return refuse(self, "'mutual' block cannot be empty");
        }
        let count = |f: &dyn Fn(&Def) -> bool| defs.iter().filter(|(d, _)| f(d)).count();
        let partial = count(&|d| d.partial);
        if partial > 0 && partial < defs.len() {
            return refuse(self, "Cannot mix total 'def' and 'partial def' inside the same 'mutual' block");
        }
        let properties = count(&|d| d.property);
        if properties > 0 && properties < defs.len() {
            return refuse(self, "Put the functions and the properties in separate 'mutual' blocks");
        }
        if let Some((d, at)) = defs.iter().find(|(d, _)| !d.requires.is_empty() || !d.ensures.is_empty()) {
            let name = self.text(d.name);
            let message = format!(
                "'requires' and 'ensures' are not supported inside 'mutual' blocks. State them in a separate property about '{name}'"
            );
            return self.fail("E017", message, *at);
        }
        if count(&|d| d.termination_by.is_some()) > 0 {
            return refuse(self, "'termination_by' is not supported inside 'mutual' blocks; use structural recursion or 'partial def'");
        }
        let mut all = vec![];
        for &(def, at) in &defs {
            let s = &mut self.store();
            let (binders, ctx) = self.def_parameters(s, def)?;
            let Some(result) = def.result else {
                let message = format!("Mutually recursive function '{}' requires an explicit return type", self.text(def.name));
                return self.fail("E011", message, at);
            };
            let result = self.typed(s, ctx, result)?;
            let ty = self.pis(&binders, result);
            all.push(Signature { def, binders, result, ty: self.zonk(ty, 0), ctx });
        }
        if partial > 0 {
            return self.mutual_partial(&defs, &all, span);
        }
        let names: Vec<(Name, u32)> = defs.iter().map(|(d, _)| (d.name, d.type_params.len)).collect();
        let mut outer = crate::context::EMPTY;
        for f in &all {
            outer = self.push(outer, f.def.name, f.ty);
        }
        let mut bodies = vec![];
        for (f, &(_, at)) in all.iter().zip(&defs) {
            let s = &mut self.store();
            let ctx = self.push_all(outer, &f.binders);
            let body = self.inside(&names, |e| e.finished(s, ctx, f.def.body, f.result, at))?;
            bodies.push(self.lams(&f.binders, body));
        }
        let candidates: Vec<Vec<u32>> = all.iter().map(|f| self.candidates(f.def, &f.binders).1).collect();
        let group = |choice: &[usize]| -> Vec<(u32, Term, Term)> {
            all.iter().zip(&bodies).enumerate().map(|(i, (f, &body))| (candidates[i][choice[i]], f.ty, body)).collect()
        };
        let mut last = "No valid decreasing inductive parameter combination found".to_owned();
        let mut choice = vec![0; all.len()];
        let found = 'search: loop {
            if candidates.iter().any(|c| c.is_empty()) {
                break None;
            }
            let functions = group(&choice);
            match crate::env::attempt(self.k.terminates(&functions))? {
                Ok(()) => break Some(functions),
                Err(e) => last = e.problem.message,
            }
            // The last function changes first.
            for i in (0..choice.len()).rev() {
                choice[i] += 1;
                if choice[i] < candidates[i].len() {
                    continue 'search;
                }
                choice[i] = 0;
            }
            break None;
        };
        let Some(functions) = found else {
            let hint = "Ensure every mutual recursive call passes a structurally smaller pattern-matched subterm of the same inductive \
                        type, or of a type declared or nested together with it";
            let message = format!("Could not prove mutual structural termination: {last}");
            return Err(Diag::new("K020", message, self.at(span)).hint(hint));
        };
        let labels: Vec<Name> = names.iter().map(|n| n.0).collect();
        for (i, (f, &(d, at))) in all.iter().zip(&defs).enumerate() {
            let opaque = self.has_mark(d.annotations, sym::OPAQUE) || d.property;
            let term = self.k.terms.mutual(&functions, i as u32);
            let term = self.k.terms.named_list(term, &labels);
            let flags = Flags { transparent: !opaque, property: d.property, partial: false, ground_only: false };
            let term = self.placed_body(d.name, term);
            let checked = self.k.check_def(d.name, f.ty, term, flags);
            self.accepted(checked, at)?;
            self.register(d, at);
        }
        Ok(())
    }

    fn mutual_partial(&mut self, defs: &[(Def, Span)], all: &[Signature], span: Span) -> Res<()> {
        let start = self.mark();
        for (f, &(d, at)) in all.iter().zip(defs) {
            let assumed = self.k.check_axiom(d.name, f.ty);
            self.accepted(assumed, at)?;
            self.env.implicit.set(d.name, d.type_params.len);
        }
        let mut group = vec![];
        for (f, &(d, at)) in all.iter().zip(defs) {
            let s = &mut self.store();
            let body = self.finished(s, f.ctx, d.body, f.result, at)?;
            let body = self.lams(&f.binders, body);
            group.push((d.name, f.ty, self.placed_body(d.name, body)));
        }
        self.undo_declarations(start)?;
        let checked = self.k.check_partial_group(&group);
        self.accepted(checked, span)?;
        for &(d, at) in defs {
            self.env.implicit.set(d.name, d.type_params.len);
            self.added(d.name, at);
            if self.has_mark(d.annotations, sym::NOEXTRACT) {
                self.env.no_extract.set(d.name, ());
            }
        }
        Ok(())
    }

    // `termination_by`

    /// `f` with a measure becomes `f_wf`, which recurses on a proof that every chain of smaller measures ends, and `f`,
    /// which starts it with that proof.
    fn declare_measured(&mut self, d: Def, span: Span) -> Res<()> {
        for name in [sym::BIG_UINT, sym::EQ, sym::ACC, sym::LT, sym::BIG_UINT_WF, sym::EQ_SUBST_LT] {
            if !self.declared(name) {
                let message = format!("'termination_by' requires '{}' to be in scope (add 'import WellFounded.*')", self.text(name));
                return self.fail("E018", message, span);
            }
        }
        let s = &mut self.store();
        let (binders, ctx) = self.def_parameters(s, Def { requires: Range::default(), ..d })?;
        let count = binders.len() as u32;
        let Some(result) = d.result else {
            let message = format!("Well-founded function '{}' requires an explicit return type", self.text(d.name));
            return self.fail("E011", message, span);
        };
        let result = self.typed(s, ctx, result)?;
        let (number, less) = (self.ind(sym::BIG_UINT), self.constant(sym::LT));
        let measure = d.termination_by.unwrap();
        let at = self.span(measure);
        let measure = self.finished(s, ctx, measure, number, at)?;
        let measure = self.unplaced(measure);

        // The variables of the helper: itself, the parameters, the proof, the current measure, the proofs for smaller ones,
        // and the proof that the current measure is that of the parameters.
        let [acc, current, smaller, equal, m, a, eq, smaller_name, proof] =
            ["_wfAcc", "_wfCurMeasure", "_wfInv", "_wfEqM", "_wfM", "_wfA", "_wfEq", "smaller", "relProof"].map(|n| self.name(n));
        let helper = self.name(&format!("{}_wf", self.text(d.name)));
        let mut outer = binders.clone();
        outer.push(Binder { name: acc, ty: self.ind_apps(sym::ACC, &[number, less, measure]) });
        let own_result = self.shift(result, 1);
        let full = self.pis(&outer, own_result);
        // Under the parameters of the helper the proof is one more variable.
        let (measure_at, result_at) = (self.shift(measure, 1), own_result);

        let v = |e: &mut Elab, i| e.var(i);
        let [v0, v1] = [v(self, 0), v(self, 1)];
        let known = [number, self.shift(measure_at, 2), v1];
        let known = self.ind_apps(sym::EQ, &known);
        let wanted = self.shift(result_at, 3);
        let motive = self.pi(eq, known, wanted);
        let of = self.ind_apps(sym::ACC, &[number, less, v0]);
        let motive = self.lam(a, of, motive);
        let motive = self.lam(m, number, motive);
        let is_less = self.const_apps(sym::LT, &[v0, v1]);
        let ends = self.ind_apps(sym::ACC, &[number, less, v1]);
        let inverse = self.pi(proof, is_less, ends);
        let inverse = self.pi(smaller_name, number, inverse);

        let inner = self.push(crate::context::EMPTY, helper, full);
        let inner = self.push_all(inner, &outer);
        let inner = self.push(inner, current, number);
        let inner = self.push(inner, smaller, inverse);
        let inner = self.push(inner, equal, known);
        let measured = Measured {
            function: d.name,
            params: count,
            measure,
            own: 0,
            current: count + 2,
            smaller: count + 3,
            equal: count + 4,
            decreasing_by: d.decreasing_by,
        };
        self.env.implicit.set(d.name, d.type_params.len);
        let before = self.now.measured.replace(measured);
        let s = &mut self.store();
        let body = self.finished(s, inner, d.body, wanted, span);
        self.now.measured = before;
        let body = self.lam(equal, known, body?);
        let matched = self.match_(sym::ACC, &[number, less], motive, v0, &[(sym::INTRO, vec![current, smaller], body)]);
        let refl = self.ctor_apps(sym::EQ, sym::REFL_CTOR, &[number, measure_at]);
        let body = self.app(matched, refl);
        let body = self.lams(&outer, body);
        let term = self.fix(helper, count, full, body);
        let open = Flags { transparent: true, property: false, partial: false, ground_only: false };
        let term = self.placed_body(helper, term);
        let checked = self.k.check_def(helper, full, term, open);
        self.accepted(checked, span)?;
        self.added(helper, span);

        let full = self.pis(&binders, result);
        let mut args = self.vars(binders.len());
        args.push(self.const_apps(sym::BIG_UINT_WF, &[measure]));
        let call = self.const_apps(helper, &args);
        let wrapper = self.lams(&binders, call);
        let opaque = self.has_mark(d.annotations, sym::OPAQUE);
        let checked = self.k.check_def(d.name, full, wrapper, Flags { transparent: !opaque, ..open });
        self.accepted(checked, span)?;
        self.register(d, span);
        Ok(())
    }

    // `ensures`

    /// Prove each `ensures` clause as the property `f_ensures`.
    fn prove_ensures(&mut self, d: Def) -> Res<()> {
        let clauses = self.tree.get(d.ensures).to_vec();
        for (i, clause) in clauses.iter().enumerate() {
            let function = self.text(d.name);
            let name = if clauses.len() == 1 { format!("{function}_ensures") } else { format!("{function}_ensures_{i}") };
            let name = self.name(&name);
            self.prove_clause(d, name, *clause)?;
        }
        Ok(())
    }

    fn prove_clause(&mut self, d: Def, name: Name, clause: EnsuresClause) -> Res<()> {
        let s = &mut self.store();
        let at = clause.span;
        let mut binders = vec![];
        let mut ctx = crate::context::EMPTY;
        let mut ty = self.def(d.name).unwrap().ty;
        for _ in 0..d.type_params.len + d.value_params.len + d.requires.len {
            let View::Pi(domain, result) = self.view(ty) else { unreachable!("the type has every parameter") };
            let name = self.binder(ty);
            binders.push(Binder { name, ty: domain });
            ctx = self.push(ctx, name, domain);
            ty = result;
        }
        let args = self.vars(binders.len());
        let call = self.const_apps(d.name, &args);
        let inner = self.push_value(ctx, clause.result, ty, call);
        let goal = self.typed(s, inner, clause.predicate)?;
        let goal = self.instantiate(goal, &[call]);
        let proof = match clause.proof {
            Some(proof) => self.check_expr(s, ctx, proof, goal)?,
            None => match self.attempt(|e| e.auto_verify(ctx, goal, at))? {
                Ok(proof) => proof,
                Err(_) => self.prove_by_condition(s, ctx, d, goal, at)?,
            },
        };
        let proof = self.zonk(proof, self.depth(ctx));
        let (full, term) = (self.pis(&binders, goal), self.lams(&binders, proof));
        let checked = self.k.check_def(name, full, term, Flags { transparent: false, property: true, partial: false, ground_only: false });
        self.accepted(checked, at)?;
        self.added(name, at);
        self.env.implicit.set(name, d.type_params.len);
        if !d.requires.is_empty() {
            self.env.preconditions.set(name, d.requires.len);
        }
        let mut all = self.env.postconditions.get(d.name).cloned().unwrap_or_default();
        all.push(name);
        self.env.postconditions.set(d.name, all);
        Ok(())
    }

    /// If the function ends in an `if`, prove the clause for each branch.
    fn prove_by_condition(&mut self, s: &mut Store, ctx: Ctx, d: Def, goal: Term, at: Span) -> Res<Term> {
        let last = match self.tree[d.body] {
            Expr::Block { result, .. } => result,
            _ => d.body,
        };
        if let Expr::If { condition, .. } = self.tree[last] {
            let verify = self.var_expr(sym::VERIFY, at);
            if let Some(proof) = self.tried(|e| e.if_with_facts(s, ctx, condition, verify, verify, goal))? {
                return Ok(proof);
            }
        }
        let function = self.text(d.name).to_owned();
        if let Some(example) = self.refuted(ctx, goal)? {
            let message = format!("Postcondition in '{function}' refuted by concrete counterexample:\n{example}");
            let mut error = Diag::new("E090", message, self.at(at)).hint(format!("Fix '{function}' or its ensures postcondition for this input."));
            error.ai = Some(example.json());
            return Err(error);
        }
        let normal = self.normalize(ctx, goal)?;
        let message = format!("Postcondition violation in '{function}': could not prove '{}'", self.compact(normal, ctx, 360));
        self.fail("E069", message, at)
    }

    // Values and axioms.

    pub(crate) fn declare_val(&mut self, name: Name, ty: Option<ExprId>, value: ExprId, span: Span) -> Res<()> {
        let s = &mut self.store();
        let ctx = crate::context::EMPTY;
        let (ty, body) = match ty {
            Some(ty) => {
                let ty = self.typed(s, ctx, ty)?;
                (ty, self.finished(s, ctx, value, ty, span)?)
            }
            None => {
                let (body, ty) = self.infer_expr(s, ctx, value)?;
                self.all_solved(s, span)?;
                (self.zonk(ty, 0), self.zonk(body, 0))
            }
        };
        let flags = Flags { transparent: true, property: false, partial: false, ground_only: false };
        let body = self.placed_body(name, body);
        let checked = self.k.check_def(name, ty, body, flags);
        self.accepted(checked, span)?;
        self.added(name, span);
        Ok(())
    }

    pub(crate) fn declare_axiom(&mut self, name: Name, types: Range<ParamBinder>, values: Range<ParamBinder>, ty: ExprId, span: Span) -> Res<()> {
        let s = &mut self.store();
        let mut binders = vec![];
        let ctx = self.parameters(s, crate::context::EMPTY, &self.tree.get(types).to_vec(), None, &mut binders)?;
        let missing = |p: &str| format!("Axiom parameter '{p}' requires a type annotation");
        let ctx = self.parameters(s, ctx, &self.tree.get(values).to_vec(), Some(("E010", &missing)), &mut binders)?;
        let result = self.typed(s, ctx, ty)?;
        let full = self.pis(&binders, result);
        let checked = self.k.check_axiom(name, full);
        self.accepted(checked, span)?;
        self.added(name, span);
        self.env.implicit.set(name, types.len);
        Ok(())
    }
}
