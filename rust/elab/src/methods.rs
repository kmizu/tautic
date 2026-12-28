//! Functions with the same short name for different types: `@method(map) def mapOption…`.
//!
//! `option.map(f)` calls `mapOption(f, option)`. `do` and `yield` use the methods `bind` and `pure`, so that one
//! file can have blocks over several types. A function that is called `map` itself and takes the type first goes before
//! a method.

use crate::metas::Store;
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, sym};
use tautic_syntax::names::readable;
use tautic_syntax::tree::{Decl, DeclId, Def, Expr, ExprId, Op, Spanned};

/// A function that `value.name(…)` calls for values of one type. `receiver` is the place of the value among the
/// arguments. A project can replace a method of the standard library.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Method {
    pub function: Name,
    pub receiver: u32,
    pub standard: bool,
}

/// The method that an operator calls if the type on its left has it.
pub fn of_operator(op: Op) -> Option<Name> {
    Some(match op {
        Op::Add => sym::PLUS,
        Op::Sub => sym::MINUS,
        Op::Mul => sym::TIMES,
        Op::Div => sym::DIV,
        Op::Mod => sym::MOD,
        _ => return None,
    })
}

impl Elab {
    /// The name of a type, without its arguments.
    fn type_head(&self, ty: Term) -> Option<Name> {
        match self.view(ty) {
            View::IntType => Some(sym::BIG_INT),
            View::StrType => Some(sym::STRING),
            _ => self.head_ind(ty).map(|n| self.base(n)),
        }
    }

    /// The name of a type in this context, looking through definitions.
    pub fn type_name(&mut self, ctx: Ctx, ty: Term) -> Res<Option<Name>> {
        let known = self.zonk(ty, self.depth(ctx));
        if let Some(name) = self.type_head(known) {
            return Ok(Some(name));
        }
        let normal = self.normalize(ctx, known)?;
        Ok(self.type_head(normal))
    }

    /// The parameters that a call writes, and the result.
    fn explicit(&mut self, function: Name) -> Option<(Vec<Term>, Term)> {
        let t = self.constant(function);
        let mut ty = self.type_of_head(t)?;
        let mut params = vec![];
        while let View::Pi(domain, result) = self.view(ty) {
            params.push(domain);
            ty = result;
        }
        let implicit = self.env.implicit.get(function).map_or(0, |n| *n as usize);
        params.drain(..implicit.min(params.len()));
        Some((params, ty))
    }

    /// The name of the type that a method returns.
    pub fn method_result(&mut self, ty: Name, method: Name) -> Option<Name> {
        let function = self.env.methods.get((ty, method))?.function;
        let result = self.explicit(function)?.1;
        self.type_head(result)
    }

    /// Adds the methods that the annotations of a checked declaration name.
    pub fn register_methods(&mut self, d: DeclId) -> Res<()> {
        let functions: Vec<Def> = match self.tree[d] {
            Decl::DefDecl { def } => vec![def],
            Decl::MutualDecl { declarations } => {
                let defs = self.tree.get(declarations).iter();
                defs.filter_map(|d| if let Decl::DefDecl { def } = self.tree[*d] { Some(def) } else { None }).collect()
            }
            _ => return Ok(()),
        };
        for d in functions {
            for note in self.tree.get(d.annotations).to_vec() {
                if note.name == sym::METHOD {
                    self.register_method(d, note.span, &self.tree.get(note.args).to_vec())?;
                }
            }
        }
        Ok(())
    }

    fn register_method(&mut self, d: Def, at: Span, args: &[ExprId]) -> Res<()> {
        let place = self.at(at);
        let wrong = |message: String| {
            let advice = "Write '@method(name)' when the first parameter is the value before the dot, or '@method(name, parameter)'";
            Err(Diag::new("E078", message, place).hint(advice))
        };
        let mut names = vec![];
        for &a in args {
            if let Expr::Var { name } = self.tree[a] {
                let text = self.text(name).replace("$own$", "");
                names.push(self.name(&text));
            }
        }
        if names.len() != args.len() || names.is_empty() || names.len() > 2 {
            return wrong("'@method' takes the name of the method".into());
        }
        let (params, result) = self.explicit(d.name).unwrap_or_else(|| (vec![], self.k.terms.sort(0)));
        let receiver = match names.get(1) {
            None => 0,
            Some(p) => match self.tree.get(d.value_params).iter().position(|q| q.name == *p) {
                Some(i) => i,
                None => return wrong(format!("'{}' has no parameter '{}'", readable(self.text(d.name)), self.text(*p))),
            },
        };
        // `pure` has no value to start from. The type that it makes selects it.
        let pure = names[0] == sym::PURE;
        let subject = if pure { Some(result) } else { params.get(receiver).copied() };
        let Some(ty) = subject.and_then(|t| self.type_head(t)) else {
            let what = if pure { "result" } else { "parameter" };
            return wrong(format!("A method belongs to a type such as an enum or a case class, and this {what} has none"));
        };
        let standard = self.in_library(self.file);
        if let Some(other) = self.env.methods.get((ty, names[0]))
            && other.function != d.name
            && other.standard == standard
        {
            let [ty, name, other] = [ty, names[0], other.function].map(|n| readable(self.text(n)));
            return wrong(format!("'{ty}' already has the method '{name}': {other}"));
        }
        self.env.methods.set((ty, names[0]), Method { function: d.name, receiver: receiver as u32, standard });
        self.env.method_names.set(names[0], ());
        Ok(())
    }

    /// The method of a type, unless a visible function of that name already starts with this type.
    pub fn find_method(&mut self, ty: Name, name: Name) -> Option<Method> {
        let method = *self.env.methods.get((ty, name))?;
        let global = self.global(name);
        let own = self.explicit(global).and_then(|(params, result)| {
            let subject = if name == sym::PURE { Some(result) } else { params.first().copied() };
            self.type_head(subject?)
        });
        (own != Some(ty)).then_some(method)
    }

    /// The name that `name` stands for in the file.
    pub fn global(&mut self, name: Name) -> Name {
        self.now.scope.global(&mut self.k.names, name)
    }

    pub(crate) fn method_call(&mut self, method: Method, receiver: ExprId, args: &[ExprId], at: Span, span: Span) -> ExprId {
        let mut all = args.to_vec();
        all.insert((method.receiver as usize).min(args.len()), receiver);
        self.call_name(method.function, &all, at, span)
    }

    /// The value before the dot, read once, and the method for its type.
    pub(crate) fn select_method(&mut self, s: &mut Store, ctx: Ctx, receiver: ExprId, name: Name) -> Res<Option<(Method, ExprId)>> {
        if !self.env.method_names.has(name) {
            return Ok(None);
        }
        let (saved, mark) = (self.save(s), self.mark());
        if let Ok((term, ty)) = self.attempt(|e| e.infer_expr(s, ctx, receiver))?
            && let Some(owner) = self.type_name(ctx, ty)?
            && !self.env.records.get(owner).is_some_and(|fields| fields.contains(&name))
            && let Some(method) = self.find_method(owner, name)
        {
            let value = self.elaborated(term, ty, receiver.span(&self.tree));
            return Ok(Some((method, value)));
        }
        self.undo(mark);
        self.forget(s, &saved);
        Ok(None)
    }

    /// `bind(action, next)` and `pure(value)`, which `do` and `yield` stand for, by the type of the block.
    pub(crate) fn block_method(
        &mut self,
        s: &mut Store,
        ctx: Ctx,
        name: Name,
        args: &[ExprId],
        expected: Option<Term>,
        (at, span): (Span, Span),
    ) -> Res<Option<ExprId>> {
        if !self.env.method_names.has(name) {
            return Ok(None);
        }
        let ty = match expected {
            Some(ty) => self.type_name(ctx, ty)?,
            None => None,
        };
        Ok(match ty {
            Some(ty) => self.find_method(ty, name).map(|m| {
                if name == sym::PURE { self.call_name(m.function, args, at, span) } else { self.method_call(m, args[0], &args[1..], at, span) }
            }),
            None if name == sym::BIND => {
                self.select_method(s, ctx, args[0], name)?.map(|(m, action)| self.method_call(m, action, &args[1..], at, span))
            }
            None => None,
        })
    }
}
