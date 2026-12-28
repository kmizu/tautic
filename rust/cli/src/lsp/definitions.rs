//! Which declaration each name in a file means. Only places in sources: nothing here takes part in checking.

use super::places::{Loc, offset};
use crate::diagnostic::Diagnostic;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::rc::Rc;
use tautic_syntax::lexer::{Kind, Token};
use tautic_syntax::modules::Module;
use tautic_syntax::names::{is_private, readable};
use tautic_syntax::source::Source;
use tautic_syntax::tree::{Decl, DeclId, Expr, Node, Pattern, Range, ParamBinder, Spanned, Stmt, Tree};
use tautic_syntax::{Fast, Name, Session, Span};

/// A declaration as an editor lists it.
#[derive(Clone)]
pub struct Outline {
    pub name: String,
    pub kind: u32,
    pub span: Loc,
    pub selection: Loc,
    pub children: Vec<Outline>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Definition {
    pub name: String,
    pub at: Loc,
}

/// A function or constructor with its parameters as written.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature {
    pub name: String,
    pub params: Vec<String>,
    pub result: Option<String>,
}

impl Signature {
    fn ending(&self) -> String {
        self.result.as_ref().map_or(String::new(), |r| format!(": {r}"))
    }
    pub fn label(&self) -> String {
        format!("{}({}){}", self.name, self.params.join(", "), self.ending())
    }
    /// Without empty parentheses, which a call does not have either.
    pub fn spelling(&self) -> String {
        if self.params.is_empty() { self.name.clone() + &self.ending() } else { self.label() }
    }
}

/// The declarations of some files. The latest one of a name comes last.
#[derive(Default)]
pub struct Index {
    names: HashMap<String, Vec<Loc>>,
    signatures: HashMap<Loc, Signature>,
}

/// A binder with the part of the file in which its name means it.
struct Bound {
    name: Name,
    at: Span,
    from: u32,
    until: u32,
    except: Span,
}

/// A parameter of a function, with the token before its name.
pub struct Parameter {
    pub name: String,
    pub at: Span,
    pub before: Option<String>,
}

pub struct Definitions {
    pub file: Rc<str>,
    pub source: Source,
    pub outline: Vec<Outline>,
    /// Whether the file could be read as declarations.
    pub parsed: bool,
    /// What the library has renamed, at each place, with the present name.
    pub outdated: Vec<(Loc, String)>,
    pub outdated_warnings: Vec<Diagnostic>,
    pub dependencies: Vec<PathBuf>,
    local: Index,
    /// The declarations of other files have their global names here.
    imported: Rc<Index>,
    /// What `link` has added.
    linked: HashMap<String, Loc>,
    renamable: HashSet<Loc>,
    tokens: Vec<Token>,
    words: Fast<Name, Rc<str>>,
    ids: HashMap<Rc<str>, Name>,
    renames: HashMap<String, String>,
    aliases: HashMap<String, String>,
    bounds: Vec<Bound>,
    /// The declarations, without the modules around them.
    regions: Vec<Span>,
    functions: Vec<Span>,
    parameters: Vec<(String, Vec<Parameter>)>,
}

/// Reads the declarations of one file into an index.
struct Reader<'a> {
    session: &'a Session,
    tree: &'a Tree,
    tokens: &'a [Token],
    file: Rc<str>,
    source: &'a Source,
    local: bool,
    index: &'a mut Index,
    renamable: HashSet<Loc>,
}

/// The first token of the name in the region.
fn identifier(tokens: &[Token], name: Name, region: Span) -> Option<Span> {
    let from = tokens.partition_point(|t| t.span.start < region.start);
    tokens[from..].iter().take_while(|t| t.span.start < region.end).find(|t| t.is(name)).map(|t| t.span)
}

impl Reader<'_> {
    fn text(&self, name: Name) -> &str {
        self.session.names.get(name)
    }
    fn loc(&self, span: Span) -> Loc {
        Loc::of(&self.file, self.source, span)
    }
    fn spelling(&self, span: Span) -> &str {
        &self.source.text[span.start as usize..span.end as usize]
    }

    fn entry(&self, name: &str, kind: u32, region: Span, children: Vec<Outline>) -> Outline {
        let selection = self.session.names.find(name).and_then(|n| identifier(self.tokens, n, region)).unwrap_or(region);
        Outline { name: name.into(), kind, span: self.loc(region), selection: self.loc(selection), children }
    }

    fn add(&mut self, name: Name, kind: u32, region: Span, children: Vec<Outline>) -> Outline {
        let global = self.text(name).to_owned();
        let item = self.entry(&readable(&global), kind, region, children);
        let key = if self.local { item.name.clone() } else { global };
        self.index.names.entry(key).or_default().push(item.selection.clone());
        item
    }

    fn own(&mut self, item: Outline) -> Outline {
        if self.local {
            self.renamable.insert(item.selection.clone());
        }
        item
    }

    fn callable(&mut self, item: Outline, types: Range<ParamBinder>, params: Range<ParamBinder>, result: Option<Span>) -> Outline {
        let label = |b: &ParamBinder| self.spelling(b.span).to_owned();
        let types: Vec<String> = self.tree.get(types).iter().map(label).collect();
        let suffix = if types.is_empty() { String::new() } else { format!("[{}]", types.join(", ")) };
        let params = self.tree.get(params).iter().filter(|b| self.text(b.name) != "$unit").map(label).collect();
        let result = result.map(|s| closed(self.spelling(s)));
        self.index.signatures.insert(item.selection.clone(), Signature { name: item.name.clone() + &suffix, params, result });
        item
    }

    fn all(&mut self, decls: Range<DeclId>) -> Vec<Outline> {
        self.tree.get(decls).iter().flat_map(|d| self.read(*d)).collect()
    }

    fn read(&mut self, d: DeclId) -> Vec<Outline> {
        let span = d.span(self.tree);
        let tree = self.tree;
        let hidden = |r: &Self, n: Name| !r.local && is_private(r.text(n));
        match tree[d] {
            Decl::DefDecl { def } if hidden(self, def.name) || def.anonymous => vec![],
            Decl::ValDecl { name, .. } if hidden(self, name) => vec![],
            Decl::ModuleDecl { name, declarations } => {
                let children = self.all(declarations);
                vec![self.add(name, 2, span, children)]
            }
            Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => self.all(declarations),
            Decl::DefDecl { def } => {
                let item = self.add(def.name, 12, span, vec![]);
                let item = self.callable(item, def.type_params, def.value_params, def.result.map(|r| r.span(tree)));
                vec![self.own(item)]
            }
            Decl::MachineDecl { name, fields, actions, .. } => {
                let fields = tree.get(fields).iter().map(|f| self.entry(self.text(f.name), 8, f.span, vec![]));
                let actions = tree.get(actions).iter().map(|a| self.entry(self.text(a.name), 6, a.span, vec![]));
                let children = fields.chain(actions).collect();
                vec![self.add(name, 5, span, children)]
            }
            Decl::ValDecl { name, .. } => {
                let item = self.add(name, 13, span, vec![]);
                vec![self.own(item)]
            }
            Decl::AxiomDecl { name, type_params, value_params, ty, .. } => {
                let item = self.add(name, 14, span, vec![]);
                vec![self.callable(item, type_params, value_params, Some(ty.span(tree)))]
            }
            Decl::EnumDecl { name, type_params, cases, .. } => {
                let mut children = vec![];
                for c in tree.get(cases) {
                    let item = self.add(c.name, 22, c.span, vec![]);
                    let item = self.own(item);
                    children.push(self.callable(item, type_params, c.fields, c.result.map(|r| r.span(tree))));
                }
                let item = self.add(name, 10, span, children);
                vec![self.own(item)]
            }
            Decl::CaseClassDecl { name, type_params, fields, .. } => {
                let children = tree.get(fields).iter().map(|f| self.entry(self.text(f.name), 8, f.span, vec![])).collect();
                let item = self.add(name, 23, span, children);
                let item = self.own(item);
                vec![self.callable(item, type_params, fields, None)]
            }
            Decl::ImportDecl { .. } | Decl::DirectiveDecl { .. } => vec![],
        }
    }
}

/// With the parentheses that the span of an expression leaves out at its start or end.
fn closed(text: &str) -> String {
    let (mut depth, mut missing) = (0, 0);
    for c in text.chars() {
        match c {
            '(' => depth += 1,
            ')' if depth > 0 => depth -= 1,
            ')' => missing += 1,
            _ => (),
        }
    }
    "(".repeat(missing) + text + &")".repeat(depth)
}

fn within(a: Span, b: Span) -> Span {
    Span { start: a.start.max(b.start), end: a.end.min(b.end) }
}

/// Collects the binders below a node. Later ones win.
struct Binders<'a> {
    tree: &'a Tree,
    tokens: &'a [Token],
    found: Vec<Bound>,
}

impl Binders<'_> {
    fn bind(&mut self, name: Name, at: Span, region: Span, except: Span) {
        if let Some(token) = identifier(self.tokens, name, at) {
            let from = region.start.max(at.start);
            self.found.push(Bound { name, at: token, from, until: region.end, except });
        }
    }

    fn visit(&mut self, node: Node, region: Span) {
        let tree = self.tree;
        let nothing = Span::default();
        let region = match node {
            Node::Decl(d) => within(region, d.span(tree)),
            Node::Expr(e) => within(region, e.span(tree)),
            Node::Case(c) => within(region, c.span),
            _ => region,
        };
        if region.start >= region.end {
            return;
        }
        match node {
            // A parameter is not in scope in its own type.
            Node::Binder(p) => {
                let ty = p.ty.map_or(nothing, |t| t.span(tree));
                self.bind(p.name, p.span, region, ty);
                if let Some(ty) = p.ty {
                    self.visit(Node::Expr(ty), region);
                }
            }
            Node::Expr(e) if let Expr::Refinement { binder, base, predicate } = tree[e] => {
                self.bind(binder, e.span(tree), region, base.span(tree));
                self.visit(Node::Expr(base), region);
                self.visit(Node::Expr(predicate), region);
            }
            Node::Pattern(p) if let Pattern::Var { name } = tree[p] => self.bind(name, p.span(tree), region, nothing),
            Node::Stmt(Stmt::LocalVal { name, ty, value, span }) => {
                if let Some(at) = identifier(self.tokens, name, span) {
                    self.bind(name, span, Span { start: region.start.max(span.end), ..region }, nothing);
                    self.bind(name, span, within(region, at), nothing);
                }
                if let Some(ty) = ty {
                    self.visit(Node::Expr(ty), region);
                }
                self.visit(Node::Expr(value), region);
            }
            _ => node.parts(tree, &mut |n| self.visit(n, region)),
        }
    }
}

impl Definitions {
    /// The names of a file. Without `module` its imports are wrong, and without `tree` its declarations.
    pub fn new(session: &mut Session, file: &str, text: &str, module: Option<&Module>, tree: Option<&Tree>) -> Definitions {
        let file: Rc<str> = file.into();
        let mut found = Definitions {
            source: Source::new(file.to_string(), text.into()),
            file,
            outline: vec![],
            parsed: false,
            outdated: vec![],
            outdated_warnings: vec![],
            dependencies: vec![],
            local: Index::default(),
            imported: Rc::default(),
            linked: HashMap::new(),
            renamable: HashSet::new(),
            tokens: vec![],
            words: Fast::default(),
            ids: HashMap::new(),
            renames: HashMap::new(),
            aliases: HashMap::new(),
            bounds: vec![],
            regions: vec![],
            functions: vec![],
            parameters: vec![],
        };
        if let Some(module) = module {
            found.read(session, module, tree);
        }
        found
    }

    fn read(&mut self, session: &mut Session, module: &Module, tree: Option<&Tree>) {
        self.dependencies = module.dependencies.iter().map(|m| m.path.clone()).collect();
        let outdated = module.outdated(session);
        self.outdated = outdated.iter().map(|(t, now)| (self.loc(t.span), session.names.get(*now).to_owned())).collect();
        let warnings = module.warnings(session);
        self.outdated_warnings = warnings.iter().map(|w| Diagnostic::of_problem(&session.sources, w)).collect();
        for token in module.scope.resolve(&mut session.names, &module.scanned.tokens) {
            self.tokens.push(token);
            if token.kind == Kind::InterpStr {
                for part in module.interpolated(session, token.span) {
                    let part = module.scope.resolve(&mut session.names, &part);
                    self.tokens.extend(part.into_iter().filter(|t| t.kind != Kind::Eof));
                }
            }
        }
        for t in &self.tokens {
            if t.kind == Kind::Ident {
                for name in [t.value, t.global] {
                    let word = self.words.entry(name).or_insert_with(|| session.names.get(name).into());
                    self.ids.entry(word.clone()).or_insert(name);
                }
            }
        }
        let text = |n: &Name| session.names.get(*n).to_owned();
        self.renames = module.scope.renames.iter().map(|(n, g)| (text(n), text(g))).collect();
        let imports = &module.scanned.header.imports;
        self.aliases = imports.iter().filter_map(|i| Some((text(&i.alias?), text(&i.module)))).collect();
        let Some(tree) = tree else { return };
        let mut reader = Reader {
            session,
            tree,
            tokens: &module.scanned.tokens,
            file: self.file.clone(),
            source: &self.source,
            local: true,
            index: &mut self.local,
            renamable: HashSet::new(),
        };
        self.outline = reader.all(tree.top);
        self.renamable = reader.renamable;
        self.parsed = tree.top.len > 0 || self.tokens.len() <= 1;
        let mut binders = Binders { tree, tokens: &self.tokens, found: vec![] };
        let whole = Span::new(0, self.source.text.len() + 1);
        tree.get(tree.top).iter().for_each(|d| binders.visit(Node::Decl(*d), whole));
        self.bounds = binders.found;
        self.declared(session, tree, tree.top, false);
    }

    /// Where declarations are, and the parameters of the functions.
    fn declared(&mut self, session: &Session, tree: &Tree, decls: Range<DeclId>, nested: bool) {
        for d in tree.get(decls) {
            let span = d.span(tree);
            match tree[*d] {
                Decl::ModuleDecl { declarations, .. } => {
                    self.declared(session, tree, declarations, false);
                    continue;
                }
                Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
                    self.declared(session, tree, declarations, true);
                }
                Decl::DefDecl { def } => {
                    self.functions.push(span);
                    if !def.property {
                        let one = |p: &ParamBinder| {
                            let at = identifier(&self.tokens, p.name, p.span)?;
                            let i = self.tokens.partition_point(|t| t.span.start < at.start);
                            let before = i.checked_sub(1).map(|i| self.tokens[i]).filter(|t| t.kind == Kind::Ident);
                            let before = before.map(|t| session.names.get(t.value).to_owned());
                            Some(Parameter { name: session.names.get(p.name).to_owned(), at, before })
                        };
                        let params = tree.get(def.value_params).iter().filter_map(one).collect();
                        self.parameters.push((readable(session.names.get(def.name)).into_owned(), params));
                    }
                }
                _ => (),
            }
            if !nested {
                self.regions.push(span);
            }
        }
    }

    pub fn loc(&self, span: Span) -> Loc {
        Loc::of(&self.file, &self.source, span)
    }

    fn token_text(&self, token: &Token) -> &str {
        &self.words[&token.value]
    }

    pub fn parameters(&self) -> &[(String, Vec<Parameter>)] {
        &self.parameters
    }

    /// The whole declaration around `offset`.
    pub fn around(&self, offset: u32) -> Option<Span> {
        self.regions.iter().copied().find(|s| s.start <= offset && offset < s.end)
    }

    /// The uses of a name in the declaration around `offset`, in source order.
    pub fn uses_around(&self, name: &str, offset: u32) -> Vec<Span> {
        let (Some(region), Some(&name)) = (self.around(offset), self.ids.get(name)) else { return vec![] };
        self.tokens.iter().filter(|t| t.is(name) && region.start <= t.span.start && t.span.end <= region.end).map(|t| t.span).collect()
    }

    /// The global name of what the file calls `visible`.
    pub fn global(&self, visible: &str) -> String {
        if let Some(global) = self.renames.get(visible) {
            return global.clone();
        }
        let upper = visible.starts_with(char::is_uppercase);
        let found = visible.rmatch_indices('_').filter(|(i, _)| *i > 0).find_map(|(i, _)| {
            let rest = &visible[i..];
            let global = self.renames.get(&visible[..i])?;
            (upper || rest == "_wf" || rest.starts_with("_ensures")).then(|| format!("{global}{rest}"))
        });
        found.unwrap_or(visible.to_owned())
    }

    fn imported(&self, name: &str) -> &[Loc] {
        if let Some(target) = self.linked.get(name) {
            return std::slice::from_ref(target);
        }
        self.imported.names.get(name).map_or(&[], Vec::as_slice)
    }

    /// The declaration of a global name, if only one is visible.
    pub fn find(&self, name: &str) -> Option<Definition> {
        let visible = readable(name);
        // The name may mean a declaration of the library that this file declares again.
        let here = if self.global(&visible) == name { self.unique(&visible) } else { None };
        let there = if let [one] = self.imported(name) { Some(one) } else { None };
        Some(Definition { at: here.or(there)?.clone(), name: visible.into_owned() })
    }

    pub fn declares(&self, name: &str) -> bool {
        self.local.names.contains_key(name)
    }

    /// The module behind a name from `import Module as Name`.
    pub fn alias(&self, name: &str) -> Option<&str> {
        self.aliases.get(name).map(String::as_str)
    }

    fn signature_at(&self, at: &Loc) -> Option<&Signature> {
        self.local.signatures.get(at).or_else(|| self.imported.signatures.get(at))
    }
    pub fn signature_of(&self, name: &str) -> Option<&Signature> {
        self.signature_at(&self.find(name)?.at)
    }
    pub fn signature(&self, line: u32, col: u32) -> Option<&Signature> {
        self.signature_at(&self.lookup(line, col)?.at)
    }

    pub fn set_imported(&mut self, index: Rc<Index>) {
        self.imported = index;
    }

    pub fn depends_on(&self, file: &str) -> bool {
        self.dependencies.iter().any(|p| p.as_os_str() == file)
    }

    /// Lets the uses of a name lead to this declaration, without reading its file.
    pub fn link(&mut self, target: &Definition) {
        if !self.depends_on(&target.at.file) {
            return;
        }
        let differs = |t: &&Token| t.kind == Kind::Ident && t.global != t.value;
        let globals = self.tokens.iter().filter(differs).map(|t| &self.words[&t.global]);
        let mut globals: Vec<String> = globals.filter(|n| !is_private(n) && readable(n) == target.name).map(|n| n.to_string()).collect();
        if globals.is_empty() {
            globals.push(target.name.clone());
        }
        self.linked.extend(globals.into_iter().map(|n| (n, target.at.clone())));
    }

    pub fn unique(&self, name: &str) -> Option<&Loc> {
        match self.local.names.get(name).map(Vec::as_slice) {
            Some([one]) => Some(one),
            _ => None,
        }
    }

    fn binder(&self, name: Name, offset: u32) -> Option<Span> {
        let holds = |b: &&Bound| {
            b.name == name && b.from <= offset && offset < b.until && !(b.except.start <= offset && offset < b.except.end)
        };
        self.bounds.iter().rev().find(holds).map(|b| b.at)
    }

    /// Fields and parameters of constructors are visible outside of their declaration, so only names inside functions
    /// and whole declarations can change.
    pub fn can_rename(&self, name: &str, at: &Loc) -> bool {
        let inside = |s: &Span| s.start <= at.span.start && at.span.end <= s.end;
        let bound = || self.binder(*self.ids.get(name)?, at.span.start);
        self.renamable.contains(at) || (self.functions.iter().any(inside) && bound() == Some(at.span))
    }

    pub fn has_name(&self, name: &str) -> bool {
        let written = self.ids.get(name).is_some_and(|n| self.tokens.iter().any(|t| t.is(*n)));
        written || !self.imported(name).is_empty() || self.renames.contains_key(name)
    }

    fn index_at(&self, line: u32, col: u32) -> Option<usize> {
        let at = offset(&self.source.text, line, col)? as u32;
        // The tokens inside of a string come after it, so the last one that starts before is the innermost.
        let i = self.tokens.partition_point(|t| t.span.start <= at).checked_sub(1)?;
        (at < self.tokens[i].span.end).then_some(i)
    }

    pub fn identifier_at(&self, line: u32, col: u32) -> Option<Span> {
        self.index_at(line, col).map(|i| self.tokens[i]).filter(|t| t.kind == Kind::Ident).map(|t| t.span)
    }

    /// The global name at the position, if the source spells it differently.
    pub fn global_at(&self, line: u32, col: u32) -> Option<&str> {
        let token = self.tokens[self.index_at(line, col)?];
        (token.kind == Kind::Ident && token.global != token.value).then(|| &*self.words[&token.global])
    }

    /// Whether the name at the position is a declaration and not a local value.
    pub fn is_global(&self, line: u32, col: u32) -> bool {
        let Some(d) = self.lookup(line, col) else { return false };
        let only = |all: &Vec<Loc>| all.len() == 1 && all[0] == d.at;
        self.local.names.values().any(only) || self.imported.names.values().any(only)
    }

    pub fn lookup(&self, line: u32, col: u32) -> Option<Definition> {
        self.resolve(self.index_at(line, col)?)
    }

    fn resolve(&self, i: usize) -> Option<Definition> {
        let token = &self.tokens[i];
        if token.kind != Kind::Ident {
            return None;
        }
        let name = self.token_text(token);
        let qualified = i > 0 && self.tokens[i - 1].kind == Kind::Dot;
        if !qualified && let Some(at) = self.binder(token.value, token.span.start) {
            return Some(Definition { name: name.into(), at: self.loc(at) });
        }
        let global = if token.global != token.value { self.words[&token.global].to_string() } else { self.global(name) };
        self.find(&global).or_else(|| Some(Definition { name: name.into(), at: self.unique(name)?.clone() }))
    }

    /// Every use of a spelling with what it means.
    pub fn candidates(&self, name: &str) -> Vec<(Loc, Definition)> {
        let Some(&name) = self.ids.get(name) else { return vec![] };
        let uses = (0..self.tokens.len()).filter(|i| self.tokens[*i].is(name));
        uses.filter_map(|i| Some((self.loc(self.tokens[i].span), self.resolve(i)?))).collect()
    }
}

impl Index {
    /// Adds the declarations of an imported file.
    pub fn add(&mut self, session: &Session, module: &Module, tree: &Tree) {
        let source = &session.sources[module.file as usize];
        Reader {
            session,
            tree,
            tokens: &module.scanned.tokens,
            file: source.path.as_str().into(),
            source,
            local: false,
            index: self,
            renamable: HashSet::new(),
        }
        .all(tree.top);
    }
}
