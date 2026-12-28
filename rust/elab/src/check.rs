//! Checking files: their imports, their declarations in order, and all errors at once.

use crate::env::{Diag, Fail, LIMIT, Report, Written, WrittenParam};
use crate::json::Json;
use crate::terms::View;
use crate::{Elab, Fast, FileId, Name, Now, Res, Span, Term, graph, model, sym};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tautic_syntax::modules::{Loaded, Loader, Module, Options, Packages};
use tautic_syntax::names::{OWN, readable};
use tautic_syntax::source::Problem;
use tautic_syntax::tree::{Decl, DeclId, Def, Expr, ExprId, Mark, ParamBinder, Range, Selector, Spanned, Tree};

/// Where files come from.
#[derive(Default)]
pub struct Files {
    pub loader: Loader,
    pub paths: Vec<PathBuf>,
    pub packages: Packages,
    /// Names of the earlier texts of a session that the library also declares.
    pub earlier: Fast<Name, Name>,
}

/// The errors of a run. A declaration that uses a name from a failed one is skipped: its own errors would mostly repeat
/// the first mistake.
#[derive(Default)]
pub struct Log {
    pub errors: Vec<Diag>,
    broken: Fast<Name, ()>,
    /// Whether the declarations after the first error were checked too.
    went_on: bool,
}

/// The errors of this file are in the log.
pub struct Failed;

impl Elab {
    /// Check a program: a file with everything that it imports. The errors come in the order of the declarations.
    pub fn check_program(&mut self, path: &Path, text: Option<&str>) -> Result<(), Vec<Diag>> {
        self.log = Log::default();
        let result = self.check_file(path, text, false);
        if result.is_ok() && self.log.errors.is_empty() { Ok(()) } else { Err(std::mem::take(&mut self.log.errors)) }
    }

    /// Check a text that goes on where the last one ended, as in a session. After an error, which is the first one, everything
    /// is as before.
    pub fn check_more(&mut self, path: &Path, text: &str) -> Res<()> {
        self.log = Log::default();
        let mark = self.mark();
        self.files.loader.forget();
        let scope = self.now.scope.clone();
        self.files.earlier = scope.renames.iter().filter(|(_, g)| self.text(**g).ends_with(OWN)).map(|(n, g)| (*n, *g)).collect();
        let result = self.check_file(path, Some(text), false);
        let mut errors = std::mem::take(&mut self.log.errors);
        if result.is_ok() && errors.is_empty() {
            return Ok(());
        }
        self.undo(mark);
        self.now.scope = scope;
        Err(Box::new(errors.swap_remove(0)))
    }

    /// Check a program that may be unfinished. Gives the errors if the declarations without one can be used, which stay.
    pub fn check_usable(&mut self, path: &Path, text: &str) -> Result<Vec<Diag>, Vec<Diag>> {
        self.log = Log::default();
        let result = self.check_file(path, Some(text), false);
        let errors = std::mem::take(&mut self.log.errors);
        if result.is_ok() && errors.is_empty() || self.log.went_on && errors.iter().all(|d| d.problem.file == self.file) {
            Ok(errors)
        } else {
            Err(errors)
        }
    }

    /// Check only the imports at the start of a program, so that its text can change afterwards. False if one has an error.
    pub fn load_imports(&mut self, path: &Path, text: &str) -> bool {
        self.log = Log::default();
        let files = std::mem::take(&mut self.files);
        let Files { mut loader, paths, packages, .. } = files;
        let options = Options { paths, packages, ..Default::default() };
        let module = self.reading(|session| {
            let module = loader.resolve(session, path, Some(text), &options).ok()?;
            let tree = module.parse(session).0;
            Some((module, tree))
        });
        self.files = Files { loader, paths: options.paths, packages: options.packages, ..Default::default() };
        let Some((module, tree)) = module else { return false };
        (self.tree, self.file) = (tree, module.file);
        (self.now.scope, self.now.targets) = (module.scope, module.targets);
        let imports = self.leading_imports(self.tree.top);
        imports.into_iter().all(|d| match self.tree[d] {
            Decl::ImportDecl { module, selector, .. } => self.import(module, selector, d.span(&self.tree)).is_ok(),
            _ => true,
        })
    }

    fn leading_imports(&self, decls: Range<DeclId>) -> Vec<DeclId> {
        let decls = self.tree.get(decls);
        let count = decls.iter().take_while(|d| matches!(self.tree[**d], Decl::ImportDecl { .. })).count();
        let mut found = decls[..count].to_vec();
        if let Some(d) = decls.get(count)
            && let Decl::ModuleDecl { declarations, .. } = self.tree[*d]
        {
            found.extend(self.leading_imports(declarations));
        }
        found
    }

    fn report(&mut self, error: Fail) {
        let mut d = *error;
        let clean = |s: &mut String| *s = readable(s).into_owned();
        clean(&mut d.problem.message);
        [&mut d.problem.hint, &mut d.expected, &mut d.found].into_iter().flatten().for_each(clean);
        if !self.log.errors.contains(&d) {
            self.log.errors.push(d);
        }
    }

    fn report_problem(&mut self, problem: Problem) {
        let mut error = Diag::new(problem.code, "", crate::env::Place::NONE);
        error.problem = problem;
        self.report(error);
    }

    pub(crate) fn check_file(&mut self, path: &Path, text: Option<&str>, imported: bool) -> Result<(), Failed> {
        let files = std::mem::take(&mut self.files);
        let Files { mut loader, paths, packages, earlier } = files;
        let options = Options { paths, packages, earlier, imported };
        let module = self.reading(|session| loader.resolve(session, path, text, &options));
        let parsed = module.map(|m| {
            let parsed = self.reading(|session| {
                let (tree, mut problems) = m.parse(session);
                if !imported {
                    problems.extend(m.warnings(session));
                }
                (tree, problems)
            });
            (m, parsed)
        });
        self.files = Files { loader, paths: options.paths, packages: options.packages, ..Default::default() };
        let (module, (tree, problems)) = match parsed {
            Ok(found) => found,
            Err(problem) => {
                self.report_problem(problem);
                return Err(Failed);
            }
        };
        self.check_parsed(module, tree, problems, imported)
    }

    /// Check a program that was read already, after `load_imports`.
    pub fn check_read(&mut self, module: Module, tree: Tree, mut problems: Vec<Problem>) -> Result<(), Vec<Diag>> {
        self.log = Log::default();
        problems.extend(self.reading(|session| module.warnings(session)));
        let result = self.check_parsed(module, tree, problems, false);
        if result.is_ok() && self.log.errors.is_empty() { Ok(()) } else { Err(std::mem::take(&mut self.log.errors)) }
    }

    fn check_parsed(&mut self, module: Module, tree: Tree, problems: Vec<Problem>, imported: bool) -> Result<(), Failed> {
        let mut broken = false;
        for p in problems {
            if p.warning {
                let mut d = *Diag::new(p.code, "", crate::env::Place::NONE);
                d.problem = p;
                self.env.warnings.push(d);
            } else {
                self.report_problem(p);
                broken = true;
            }
        }
        if broken {
            return Err(Failed);
        }
        let top = tree.top;
        let Now { holes_are_sorry, skip_model_checks, .. } = self.now;
        let now = Now { scope: module.scope, targets: module.targets, holes_are_sorry, skip_model_checks, ..Default::default() };
        let outer = (std::mem::replace(&mut self.tree, tree), std::mem::replace(&mut self.now, now), self.file);
        self.file = module.file;
        let result = self.check_decls(&self.tree.get(top).to_vec());
        if imported {
            (self.tree, self.now, self.file) = outer;
        }
        result
    }

    pub(crate) fn check_decls(&mut self, decls: &[DeclId]) -> Result<(), Failed> {
        let mut failed = false;
        for (i, &d) in decls.iter().enumerate() {
            if !self.log.broken.is_empty() && self.mentions_any(d, |e, n| e.log.broken.contains_key(&n)) {
                self.break_names(d);
                continue;
            }
            if self.now.base.is_none() && !matches!(self.tree[d], Decl::ModuleDecl { .. } | Decl::ImportDecl { .. }) {
                self.now.base = Some(self.mark());
            }
            let result = match self.tree[d] {
                Decl::ModuleDecl { name, declarations } => {
                    let key = self.module_key(name);
                    self.env.modules.set(key, self.file);
                    self.check_decls(&self.tree.get(declarations).to_vec()).map_err(|_| None)
                }
                Decl::ImportDecl { module, selector, .. } => self.import(module, selector, d.span(&self.tree)),
                Decl::MachineDecl { .. } => match self.machine(d) {
                    Ok(parts) => {
                        // Nobody wrote the parts.
                        let mark = self.mark();
                        let result = self.check_decls(&parts).map_err(|_| None);
                        self.env.forget_written(mark);
                        result
                    }
                    Err(e) => Err(Some(e)),
                },
                _ => self.check_decl(d).map_err(Some),
            };
            let Err(error) = result else { continue };
            failed = true;
            if let Some(error) = error {
                let error = self.with_later(error, d, &decls[i + 1..]);
                self.report(error);
            }
            if !self.is_isolated(d) {
                return Err(Failed);
            }
            self.break_names(d);
        }
        self.log.went_on |= failed;
        if failed { Err(Failed) } else { Ok(()) }
    }

    /// Check declarations one after the other, whatever happens to the others. For tools that need what comes before a place.
    pub fn check_all(&mut self, decls: &[DeclId]) {
        for &d in decls {
            match self.tree[d] {
                Decl::ModuleDecl { name, .. } => {
                    let key = self.module_key(name);
                    self.env.modules.set(key, self.file);
                }
                Decl::ImportDecl { module, selector, .. } => _ = self.import(module, selector, d.span(&self.tree)),
                _ => _ = self.check_decl(d),
            }
        }
    }

    fn module_key(&mut self, name: Name) -> Name {
        if let Some(members) = self.now.scope.members.get(&name) {
            return members.key;
        }
        if self.now.scope.package.is_empty() {
            return name;
        }
        let key = format!("{}.{}", self.now.scope.package, self.text(name));
        self.name(&key)
    }

    fn import(&mut self, module: Name, selector: Selector, span: Span) -> Result<(), Option<Fail>> {
        let Some(target) = self.now.targets.get(&module).cloned() else {
            let name = self.text(module);
            let paths: Vec<String> = self.files.paths.iter().map(|p| p.display().to_string()).collect();
            let message = format!("Cannot find module '{name}' in search paths: {}", paths.join(", "));
            let hint = format!("Ensure '{name}.taut' exists in the workspace or stdlib directory");
            return Err(Some(Diag::new("E002", message, self.at(span)).hint(hint)));
        };
        let names = match selector {
            Selector::Wildcard => vec![],
            Selector::Single(name) => vec![name],
            Selector::Multiple(names) => self.tree.get(names).to_vec(),
        };
        if let Some(name) = names.into_iter().find(|n| !target.offers(*self.now.scope.former.get(n).unwrap_or(n)) && !target.offers(*n)) {
            let message = format!("Module '{}' has no public name '{}'", self.text(module), self.text(name));
            return Err(Some(Diag::new("E061", message, self.at(span)).hint("Constructors come with their type and are not listed")));
        }
        if self.env.modules.has(target.key) {
            return Ok(());
        }
        self.env.modules.set(target.key, target.file);
        if self.load_checked(target.key, &target.path) {
            return Ok(());
        }
        self.check_file(&target.path, None, true).map_err(|_| None)
    }

    /// Whether `file` is in the directory of the standard library that the program uses.
    pub fn in_library(&self, file: FileId) -> bool {
        self.library_directory().is_some_and(|dir| Path::new(&self.sources[file as usize].path).parent() == Some(dir))
    }

    pub(crate) fn library_directory(&self) -> Option<&Path> {
        let prelude = *self.env.modules.get(sym::PRELUDE)?;
        Path::new(&self.sources[prelude as usize].path).parent()
    }

    /// Check one declaration and add what it declares. A failure leaves nothing behind.
    pub fn check_decl(&mut self, d: DeclId) -> Res<()> {
        let mark = self.mark();
        self.now.looked.clear();
        let result = if matches!(self.tree[d], Decl::DirectiveDecl { .. }) {
            self.declare(d)
        } else {
            self.with_levels(|e| e.declare(d)).and_then(|_| self.register_methods(d)).and_then(|_| self.has_type(d)).map(|_| self.remember(d))
        };
        self.now.read.clear();
        result.map_err(|e| {
            self.undo(mark);
            if e.problem.code != LIMIT {
                return e;
            }
            let what = if e.problem.message.contains("step") { "normalization step" } else { "recursion depth" };
            Diag::new("E034", format!("Checking this declaration exceeded the {what} limit"), self.at(d.span(&self.tree)))
                .hint("A closed computation runs during checking. Take the large input as a parameter or read it at run time")
        })
    }

    fn remember(&mut self, d: DeclId) {
        let mut params = None;
        let name = match self.tree[d] {
            Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
                return self.tree.get(declarations).to_vec().into_iter().for_each(|d| self.remember(d));
            }
            Decl::DefDecl { def } => {
                let param = |p: &ParamBinder| WrittenParam { name: p.name, passing: p.passing, span: p.span };
                params = (!def.property).then(|| self.tree.get(def.value_params).iter().map(param).collect());
                def.name
            }
            Decl::ValDecl { name, .. } | Decl::EnumDecl { name, .. } | Decl::CaseClassDecl { name, .. } => name,
            _ => return,
        };
        let at = self.at(d.span(&self.tree));
        self.env.written.set(name, Written { at, params });
    }

    fn declare(&mut self, d: DeclId) -> Res<()> {
        let span = d.span(&self.tree);
        self.now.looked.clear();
        match self.tree[d] {
            Decl::CaseClassDecl { annotations, .. } if self.has_mark(annotations, sym::FOREIGN) => {
                let closer = self.foreign_closer(d)?;
                self.declare_types(&[d], span)?;
                self.declare_def(closer, span)
            }
            Decl::EnumDecl { .. } | Decl::CaseClassDecl { .. } => self.declare_types(&[d], span),
            Decl::MutualTypes { declarations } => self.declare_types(&self.tree.get(declarations).to_vec(), span),
            Decl::DefDecl { def } if self.has_mark(def.annotations, sym::FOREIGN) => {
                let def = self.foreign_function(def)?;
                self.declare_def(def, span)
            }
            Decl::DefDecl { def } => self.declare_def(def, span),
            Decl::MutualDecl { declarations } => self.declare_mutual(&self.tree.get(declarations).to_vec(), span),
            Decl::ValDecl { name, ty, value, .. } => self.declare_val(name, ty, value, span),
            Decl::AxiomDecl { name, type_params, value_params, ty, .. } => self.declare_axiom(name, type_params, value_params, ty, span),
            Decl::DirectiveDecl { name, target } => self.directive(name, target, span),
            Decl::ModuleDecl { .. } | Decl::ImportDecl { .. } | Decl::MachineDecl { .. } => unreachable!("check_decls reads these"),
        }
    }

    // Written types.

    /// A reader and the importers of a file need the types of its declarations. The error names the type to write.
    fn has_type(&mut self, d: DeclId) -> Res<()> {
        let span = d.span(&self.tree);
        let (name, params) = match self.tree[d] {
            Decl::ValDecl { name, ty: None, .. } => (name, 0),
            Decl::DefDecl { def } if def.result.is_none() => (def.name, def.type_params.len + def.value_params.len),
            _ => return Ok(()),
        };
        let Some(d) = self.def(name) else { return Ok(()) };
        let mut ty = d.ty;
        let mut names = vec![];
        for _ in 0..params {
            let View::Pi(_, result) = self.view(ty) else { break };
            names.push(self.binder(ty));
            ty = result;
        }
        let mut known: Fast<Term, Name> = Fast::default();
        for &n in &self.env.order {
            if let Some(d) = self.def(n)
                && matches!(self.view(d.ty), View::Sort(_))
                && matches!(self.view(d.body), View::App(..))
                && !self.text(n).contains('$')
            {
                known.insert(self.k.terms.plain(d.body), n);
            }
        }
        let ty = self.rewrite(ty, 0, &|_, _, _| false, &mut |e, t, _| {
            let plain = e.k.terms.plain(t);
            let &n = known.get(&plain)?;
            Some(e.constant(n))
        });
        let text = self.type_arguments(&self.show_with(ty, &names));
        let message = format!("'{}' needs a written type", self.text(name));
        Err(Diag::new("E126", message, self.at(span)).hint(format!("Write ': {text}' before '='")))
    }

    /// `Parallel[Row]` for `Parallel(Row)`, as the source writes the arguments of type parameters.
    fn type_arguments(&self, text: &str) -> String {
        let word = |c: char| c == '_' || c.is_alphanumeric();
        let Some(open) = text.match_indices('(').map(|m| m.0).find(|&i| text[..i].ends_with(word)) else { return text.into() };
        let mut depth = 0;
        let end = text[open..].char_indices().find(|(_, c)| {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
            depth == 0
        });
        let end = end.map_or(text.len() - 1, |(i, _)| open + i);
        let start = text[..open].rfind(|c| !word(c)).map_or(0, |i| i + text[i..].chars().next().unwrap().len_utf8());
        let head = self.k.names.find(&text[start..open]);
        let generic = head.and_then(|n| self.env.implicit.get(n)).is_some_and(|&n| n > 0);
        let (left, right) = if generic { ('[', ']') } else { ('(', ')') };
        let (inside, rest) = (self.type_arguments(&text[open + 1..end]), self.type_arguments(&text[end + 1..]));
        format!("{}{left}{inside}{right}{rest}", &text[..open])
    }

    // What a failed declaration means for the others.

    /// Whether the declarations after a failed one can still be checked fairly.
    fn is_isolated(&self, d: DeclId) -> bool {
        // These register rules for automation. Later proofs can need them without naming them.
        let plain = |marks: Range<Mark>| {
            !self.tree.get(marks).iter().any(|m| matches!(m.name, sym::SIMP | sym::HINT | sym::WF | sym::METHOD))
        };
        match self.tree[d] {
            Decl::ModuleDecl { .. } | Decl::ImportDecl { .. } | Decl::MachineDecl { .. } => false,
            Decl::MutualTypes { declarations } | Decl::MutualDecl { declarations } => {
                self.tree.get(declarations).iter().all(|&d| self.is_isolated(d))
            }
            Decl::DefDecl { def: Def { annotations, .. } }
            | Decl::EnumDecl { annotations, .. }
            | Decl::CaseClassDecl { annotations, .. }
            | Decl::ValDecl { annotations, .. }
            | Decl::AxiomDecl { annotations, .. } => plain(annotations),
            Decl::DirectiveDecl { .. } => true,
        }
    }

    fn declared_names(&self, d: DeclId) -> Vec<Name> {
        match self.tree[d] {
            Decl::DefDecl { def } => vec![def.name],
            Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
                self.tree.get(declarations).iter().flat_map(|&d| self.declared_names(d)).collect()
            }
            Decl::EnumDecl { name, cases, .. } => {
                std::iter::once(name).chain(self.tree.get(cases).iter().map(|c| c.name)).collect()
            }
            Decl::CaseClassDecl { name, fields, .. } => {
                std::iter::once(name).chain(self.tree.get(fields).iter().map(|f| f.name)).collect()
            }
            Decl::ValDecl { name, .. } | Decl::AxiomDecl { name, .. } => vec![name],
            _ => vec![],
        }
    }

    fn break_names(&mut self, d: DeclId) {
        let names = self.declared_names(d);
        self.log.broken.extend(names.into_iter().map(|n| (n, ())));
    }

    /// Whether a name for which `f` holds occurs in a declaration, in any place.
    fn mentions_any(&mut self, d: DeclId, f: impl Fn(&Elab, Name) -> bool) -> bool {
        let (file, tree) = (self.file, std::mem::take(&mut self.tree));
        let text = self.reading(|session| tautic_syntax::show::declaration(session, file, &tree, d));
        self.tree = tree;
        // Every second part is inside of quotes. Names have no escapes, and literals are no names.
        let text = text.replace("\\\\", "").replace("\\\"", "");
        let parts: Vec<&str> = text.split('"').collect();
        let quoted = parts.chunks_exact(2).filter(|p| !p[0].ends_with("StrLitExpr("));
        quoted.into_iter().any(|p| self.k.names.find(p[1]).is_some_and(|n| f(self, n)))
    }

    /// Say how to use a name that the file declares further down.
    fn with_later(&mut self, error: Fail, user: DeclId, later: &[DeclId]) -> Fail {
        let message = readable(&error.problem.message).into_owned();
        let Some(name) = message.strip_prefix("Undefined identifier '").and_then(|m| m.strip_suffix('\'')) else { return error };
        let is_it = |e: &Elab, d: &DeclId| e.declared_names(*d).iter().any(|n| readable(e.text(*n)) == name);
        let Some(&found) = later.iter().find(|d| is_it(self, d)) else { return error };
        let users = self.declared_names(user);
        let change = if self.mentions_any(found, |_, n| users.contains(&n)) {
            "The two use each other, so put them in one 'mutual' block"
        } else {
            "Move it above this use"
        };
        let line = self.sources[self.file as usize].place(found.span(&self.tree).start).0;
        error.hint(format!("'{name}' is declared later, on line {line}. {change}"))
    }

    // Directives.

    fn directive(&mut self, name: Name, target: ExprId, span: Span) -> Res<()> {
        let directive = self.text(name).to_owned();
        let own = if let Expr::Var { name } = self.tree[target] { Some(name) } else { None };
        let mut data = None;
        let output = match directive.as_str() {
            "check" | "eval" => {
                let ctx = crate::context::EMPTY;
                let (term, ty) = self.inferred(target, span)?;
                if directive == "check" {
                    let ty = self.normalize(ctx, ty)?;
                    format!("{} : {}", self.show(term, ctx), self.show(ty, ctx))
                } else {
                    match self.evaluate(term) {
                        Ok(value) => self.show(value, ctx),
                        Err(message) => return self.fail("E033", message, span),
                    }
                }
            }
            "print" => {
                let Some(name) = own else { return self.fail("E030", "#print expects an identifier", span) };
                self.printed(name, span)?
            }
            "axioms" => {
                let Some(name) = own else { return self.fail("E031", "#axioms expects an identifier", span) };
                let text = self.text(name);
                if self.is_axiom(name) {
                    format!("'{text}' is an axiom")
                } else if self.def(name).is_none() {
                    return self.unknown_target(name, span);
                } else {
                    let mut used: Vec<&str> = self.k.env.axioms(name).iter().map(|n| self.text(*n)).collect();
                    used.sort_unstable();
                    if used.is_empty() {
                        format!("'{text}' is 100% axiom-free and kernel-verified!")
                    } else {
                        format!("'{text}' depends on axiom(s): {}", used.join(", "))
                    }
                }
            }
            "refute" => {
                let s = &mut self.store();
                let ctx = crate::context::EMPTY;
                let (term, _) = self.infer_expr(s, ctx, target)?;
                self.solve_wanted(s, span)?;
                let term = self.zonk(term, 0);
                let Some(example) = self.refuted(ctx, term)? else {
                    let message = format!("'#refute' could not find a counterexample for: {}", self.compact(term, ctx, 360));
                    let hint = "The proposition may be valid, or its preconditions may be unsatisfiable (vacuous).";
                    return Err(Diag::new("E091", message, self.at(span)).hint(hint));
                };
                format!("REFUTED as expected:\n{example}")
            }
            "model_check" if self.now.skip_model_checks => return Ok(()),
            "model_check" => {
                let (output, report) = self.model_check(target, span)?;
                data = Some(report);
                output
            }
            _ => return self.fail("E032", format!("Unknown directive '#{directive}'"), span),
        };
        self.env.reports.push(Report { directive, output, at: self.at(span), data });
        Ok(())
    }

    /// A closed expression with its type.
    pub(crate) fn inferred(&mut self, e: ExprId, span: Span) -> Res<(Term, Term)> {
        let s = &mut self.store();
        let (term, ty) = self.infer_expr(s, crate::context::EMPTY, e)?;
        self.solve_wanted(s, span)?;
        Ok((self.zonk(term, 0), self.zonk(ty, 0)))
    }

    /// The report about a machine, for people and for programs.
    fn model_check(&mut self, target: ExprId, span: Span) -> Res<(String, Json)> {
        let called = |e: &Elab, t: ExprId| match e.tree[t] {
            Expr::Call { callee, args } => match e.tree[callee] {
                Expr::Var { name } => Some((name, e.exprs(args))),
                _ => None,
            },
            _ => None,
        };
        let variable = |e: &Elab, t: ExprId| if let Expr::Var { name } = e.tree[t] { Some(name) } else { None };
        let outer = called(self, target);
        // These two ask about the whole graph of states.
        let graph = matches!(&outer, Some((sym::EXHAUSTIVE | sym::STEP_QUERY, _)));
        let (query, exhaustive) = match outer {
            Some((sym::EXHAUSTIVE, args)) if args.len() == 1 => (args[0], true),
            _ => (target, false),
        };
        let (machine, asked) = match (variable(self, query), called(self, query)) {
            (Some(machine), _) => (machine, None),
            (_, Some((kind @ (sym::REACH | sym::ALWAYS | sym::STEP_QUERY), args)))
                if args.len() == 2 && (graph || kind != sym::STEP_QUERY) && variable(self, args[0]).is_some() =>
            {
                let s = &mut self.store();
                let (predicate, _) = self.infer_expr(s, crate::context::EMPTY, args[1])?;
                self.all_solved(s, args[1].span(&self.tree))?;
                (variable(self, args[0]).unwrap(), Some((kind, self.zonk(predicate, 0))))
            }
            _ => {
                let step = if graph { ", or `step(<Machine>, pred)`" } else { "" };
                let or = if graph { "" } else { "or " };
                let forms = format!("`<Machine>`, `reach(<Machine>, pred)`, {or}`always(<Machine>, pred)`{step}");
                return self.fail("E092", format!("'#model_check' expects {forms}"), span);
            }
        };
        let (passed, code, output, report) = if graph {
            let mode = match asked {
                None => graph::Mode::Safety,
                Some((sym::REACH, p)) => graph::Mode::Reach(p),
                Some((sym::ALWAYS, p)) => graph::Mode::Always(p),
                Some((_, p)) => graph::Mode::Step(p),
            };
            let limits = model::Limits::default();
            let report = self.check_graph(Some(machine), mode, (!exhaustive).then_some(limits.depth), limits.states);
            let report = report.or_else(|message| self.fail("E092", message, span))?;
            (report.passed(), "E092", report.human(), report.json())
        } else {
            let mode = match asked {
                None => model::Mode::Safety,
                Some((sym::REACH, p)) => model::Mode::Reach(p),
                Some((_, p)) => model::Mode::Always(p),
            };
            let report = self.check_machine(Some(machine), mode, model::Limits::default());
            let report = report.or_else(|message| self.fail("E092", message, span))?;
            let code = if report.status == model::Status::Incomplete { "E093" } else { "E092" };
            (report.passed(), code, report.human(), report.json())
        };
        if passed {
            return Ok((output, report));
        }
        let mut error = Diag::new(code, output, self.at(span));
        error.ai = Some(report);
        Err(error)
    }

    fn printed(&mut self, name: Name, span: Span) -> Res<String> {
        let text = self.text(name).to_owned();
        if let Some(d) = self.def(name) {
            let (d, proof) = (d.clone(), self.packed_proof(name));
            let body = proof.unwrap_or(d.body);
            let kind = if d.property { "property" } else if d.partial { "partial def" } else { "def" };
            return Ok(format!("{kind} {text} : {} = {}", self.show_with(d.ty, &[]), self.show_with(body, &[])));
        }
        if self.inductive(name).is_some() {
            let ty = self.readable_type(name, None);
            let ctors: Vec<&str> = self.data(name).ctors.iter().map(|c| self.text(c.name)).collect();
            return Ok(format!("enum {text} : {} {{ {} }}", self.show_with(ty, &[]), ctors.join(", ")));
        }
        if self.is_axiom(name) {
            let t = self.constant(name);
            let ty = self.type_of_head(t).unwrap();
            return Ok(format!("axiom {text} : {}", self.show_with(ty, &[])));
        }
        self.unknown_target(name, span)
    }

    fn unknown_target<T>(&mut self, name: Name, span: Span) -> Res<T> {
        let s = &mut self.store();
        self.identifier(s, crate::context::EMPTY, name, false, span)?;
        self.fail("E031", format!("'{}' is not a definition, property or axiom", self.text(name)), span)
    }
}

/// The modules behind the imports of a file.
pub type Targets = Fast<Name, Rc<Loaded>>;

