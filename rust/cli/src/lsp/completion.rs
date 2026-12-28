//! Names to insert at a position, best first.

use super::definitions::{Definitions, Signature};
use super::modules::Modules;
use super::places::position;
use super::probe::{Position, Scope};
use super::templates::TEMPLATES;
use tautic_elab::context::{Ctx, EMPTY};
use tautic_elab::json::Json;
use tautic_elab::terms::{Binder, View};
use tautic_elab::{Elab, Name, Term, obj, sym};
use tautic_syntax::lexer::{Kind as Lexeme, tokenize};
use tautic_syntax::names::{is_local, is_private, readable};
use tautic_syntax::{Session, Span};

/// The numbers of the protocol for the kinds in use.
pub mod kind {
    pub const METHOD: u32 = 2;
    pub const FUNCTION: u32 = 3;
    pub const FIELD: u32 = 5;
    pub const VARIABLE: u32 = 6;
    pub const CLASS: u32 = 7;
    pub const MODULE: u32 = 9;
    pub const PROPERTY: u32 = 10;
    pub const KEYWORD: u32 = 14;
    pub const SNIPPET: u32 = 15;
    pub const REFERENCE: u32 = 18;
    pub const ENUM_MEMBER: u32 = 20;
    pub const EVENT: u32 = 23;
}

#[derive(Clone, Default)]
pub struct Item {
    pub label: String,
    pub kind: u32,
    pub detail: String,
    /// Inserted instead of the label.
    insert: String,
    snippet: bool,
    rank: u32,
    /// What a request for the comment looks up.
    pub symbol: Option<String>,
    importing: Option<Json>,
    source: Option<String>,
}

impl Item {
    fn new(label: impl Into<String>, kind: u32) -> Item {
        Item { label: label.into(), kind, ..Item::default() }
    }

    fn calling(self, (insert, snippet): (String, bool)) -> Item {
        Item { insert, snippet, ..self }
    }

    pub fn json(&self, uri: &str) -> Json {
        let mut out = obj! { "label": &self.label, "kind": self.kind, "sortText": format!("{}{}", self.rank, self.label) };
        if !self.detail.is_empty() {
            out = out.with("detail", &self.detail);
        }
        if !self.insert.is_empty() && self.insert != self.label {
            out = out.with("insertText", &self.insert);
        }
        if self.snippet {
            out = out.with("insertTextFormat", 2);
        }
        if let Some(m) = &self.source {
            out = out.with("labelDetails", obj! { "description": m });
        }
        if let Some(edit) = &self.importing {
            out = out.with("additionalTextEdits", Json::Arr(vec![edit.clone()]));
        }
        if let Some(name) = self.symbol.as_ref().or(self.source.as_ref().map(|_| &self.label)) {
            let mut data = obj! { "uri": uri, "name": name };
            if let Some(m) = &self.source {
                data = data.with("module", m);
            }
            out = out.with("data", data);
        }
        out
    }
}

/// Tactics in the preferred spelling: those without arguments and the others.
const TACTICS: [&[&str]; 2] = [
    &[
        "omega", "arith", "simp", "cc", "tauto", "decide", "refl", "auto", "trivial", "assumption", "split", "left", "right",
        "contradiction", "exfalso", "symmetry", "congr", "auto_cases", "auto_verify",
    ],
    &[
        "intro", "intros", "exact", "apply", "refine", "rewrite", "rewriteRev", "induct", "induction", "cases", "by_cases", "obtain",
        "have", "exists", "discriminate", "injection", "revert", "subst", "specialize", "trans", "unfold", "rename",
    ],
];

const DECLARATIONS: [&str; 15] = [
    "def", "property", "enum", "case class", "object", "import", "val", "partial def", "export def", "mutual", "machine", "axiom", "trait",
    "given", "foreign",
];

/// A call of a function with its arguments left open.
fn call_of(snippets: bool, name: &str, params: &[String], call: bool) -> (String, bool) {
    if !snippets || call || params.is_empty() {
        return (name.into(), false);
    }
    if let [p] = params
        && p.split_once(':').is_some_and(|(_, ty)| ty.contains("=>"))
    {
        return (format!("{name} {{ ${{1:x}} => $0 }}"), true);
    }
    (format!("{name}($1)$0"), true)
}

pub fn tactic_items(snippets: bool, rank: u32) -> Vec<Item> {
    let all = TACTICS.iter().zip([false, true]).flat_map(|(names, args)| names.iter().map(move |n| (*n, args)));
    let one = |(name, args): (&str, bool)| {
        let params = if args { vec!["_".to_owned()] } else { vec![] };
        Item { detail: "tactic".into(), rank, ..Item::new(name, kind::EVENT).calling(call_of(snippets, name, &params, false)) }
    };
    all.map(one).collect()
}

/// How a constructor is written after the name of its type.
fn short_name<'a>(ind: &str, ctor: &'a str) -> &'a str {
    match (ind, ctor) {
        ("Or", "Inl") => "Left",
        ("Or", "Inr") => "Right",
        _ => ctor,
    }
}

/// What the documentation request looks up.
fn symbol(name: &str) -> Option<String> {
    Some(if name.contains("$pkg$") { name.into() } else { readable(name).into_owned() })
}

struct Function {
    name: Name,
    property: bool,
    ty: Term,
    implicit: u32,
    params: Vec<Binder>,
    result: Term,
}

pub struct Completion<'a> {
    pub e: &'a mut Elab,
    pub definitions: Option<&'a Definitions>,
    pub modules: Modules<'a>,
    pub snippets: bool,
}

impl Completion<'_> {
    /// `word` is the part of the name before the cursor. `call` says that arguments follow already.
    pub fn items(&mut self, position: &Position, text: &str, word: &str, call: bool) -> Vec<Item> {
        match position {
            Position::Nothing => vec![],
            Position::Module => self.modules.names().into_iter().map(|m| Item::new(m, kind::MODULE)).collect(),
            Position::Imported(m) => {
                let mut all = vec![Item::new("*", kind::KEYWORD)];
                all.extend(self.offered(m));
                all
            }
            Position::Declaration => declarations(),
            Position::Member(s, q) => self.members(s, q.as_deref(), call),
            Position::Case(s, covered, q) => self.cases(s, covered, q.as_deref()),
            Position::Expression(s) if s.tactic => tactic_items(self.snippets, 1),
            Position::Type(s) => {
                let mut all = self.expression(s, true);
                all.extend(self.imports(text, word));
                all
            }
            Position::Expression(s) => {
                let mut all = self.expression(s, call);
                all.extend(self.imports(text, word));
                all
            }
            Position::Unknown(q) => q.as_ref().map_or(vec![], |q| self.offered(q)),
        }
    }

    fn offered(&mut self, module: &str) -> Vec<Item> {
        self.modules.offered(module).into_iter().flatten().map(|n| Item::new(n, kind::REFERENCE)).collect()
    }

    fn signature(&self, name: Name) -> Option<&Signature> {
        self.definitions?.signature_of(self.e.text(name))
    }

    fn detail(&self, name: Name, ty: Term) -> String {
        let text = self.e.text(name);
        self.signature(name).map_or_else(|| readable(&format!("{text}: {}", self.e.show(ty, EMPTY))).into_owned(), Signature::spelling)
    }

    fn call(&self, name: &str, params: &[String], call: bool) -> (String, bool) {
        call_of(self.snippets, name, params, call)
    }

    fn pis(&self, mut t: Term) -> (Vec<Binder>, Term) {
        let mut all = vec![];
        while let View::Pi(ty, result) = self.e.view(t) {
            all.push(Binder { name: self.e.binder(t), ty });
            t = result;
        }
        (all, t)
    }

    /// The functions as the source declares them, without the copies for larger universes.
    fn functions(&self) -> Vec<Function> {
        let mut seen = std::collections::HashSet::new();
        let mut all = vec![];
        for &name in &self.e.env.order {
            let text = self.e.text(name);
            if text.starts_with('$') || text.ends_with("_wf") || self.e.env.copies.has(name) || !seen.insert(name) {
                continue;
            }
            let Some(d) = self.e.def(name) else { continue };
            let implicit = self.e.env.implicit.get(name).copied().unwrap_or(0);
            let (binders, result) = self.pis(d.ty);
            let params = binders.into_iter().skip(implicit as usize).filter(|b| self.e.text(b.name) != "$unit").collect();
            all.push(Function { name, property: d.property, ty: d.ty, implicit, params, result });
        }
        all
    }

    fn explicit(&self, f: &Function) -> Vec<String> {
        if let Some(s) = self.signature(f.name).filter(|s| s.params.len() == f.params.len()) {
            return s.params.clone();
        }
        let one = |b: &Binder| format!("{}: {}", self.e.text(b.name), if matches!(self.e.view(b.ty), View::Pi(..)) { "_ => _" } else { "_" });
        f.params.iter().map(one).collect()
    }

    fn normal(&mut self, ctx: Ctx, t: Term) -> Term {
        self.e.normalize(ctx, t).unwrap_or(t)
    }

    // After a dot.

    fn members(&mut self, scope: &Scope, qualifier: Option<&str>, call: bool) -> Vec<Item> {
        let mut named: Vec<Item> = vec![];
        let bound = |c: &Self, q: &str| c.e.contexts.iter(scope.ctx).any(|v| c.e.text(v.name) == q);
        if let Some(q) = qualifier.filter(|q| !bound(self, q)) {
            let id = self.e.name(q);
            if let Some(d) = self.e.inductive(id) {
                let ctors: Vec<Name> = d.ctors.iter().map(|c| c.name).collect();
                for (i, c) in ctors.into_iter().enumerate() {
                    let label = self.e.text(c).to_owned();
                    named.push(self.constructor(id, i, &label, call, 0));
                }
            }
            let members = &self.e.now.scope.members;
            let packaged = members.get(&id).or_else(|| members.values().find(|m| m.key == id)).cloned();
            let alias = || self.definitions.and_then(|d| d.alias(q)).unwrap_or(q).to_owned();
            let module = packaged.as_ref().map_or_else(alias, |m| self.e.text(m.key).to_owned());
            let key = self.e.name(&module);
            let mut inside = vec![];
            if self.e.env.modules.has(key) {
                inside = self.modules.offered(&module).unwrap_or_default();
                if inside.is_empty()
                    && let Some(own) = self.definitions.and_then(|d| d.outline.iter().find(|o| o.name == module))
                {
                    inside = own.children.iter().map(|c| c.name.clone()).collect();
                }
            }
            for n in inside {
                let id = self.e.name(&n);
                let global = packaged.as_ref().and_then(|m| m.names.get(&id).copied()).unwrap_or(id);
                named.extend(self.global(global, call));
            }
        }
        if named.is_empty() {
            return scope.receiver.map_or(vec![], |r| self.methods(scope.ctx, r, call));
        }
        let mut seen = std::collections::HashSet::new();
        named.retain(|i| seen.insert(i.label.clone()));
        named
    }

    fn global(&mut self, name: Name, call: bool) -> Option<Item> {
        let text = self.e.text(name).to_owned();
        if let Some(d) = self.e.def(name) {
            let (ty, property) = (d.ty, d.property);
            let visible = readable(&text).into_owned();
            let params = self.signature(name).map_or(vec![], |s| s.params.clone());
            let insert = self.call(&visible, &params, call || property);
            let kind = if property { kind::PROPERTY } else { kind::FUNCTION };
            return Some(Item { detail: self.detail(name, ty), symbol: symbol(&text), ..Item::new(visible, kind).calling(insert) });
        }
        self.e.inductive(name).is_some().then(|| self.type_item(name))
    }

    fn methods(&mut self, ctx: Ctx, receiver: Term, call: bool) -> Vec<Item> {
        let ty = self.normal(ctx, receiver);
        let (head, args) = self.e.split(ty);
        let mut names = self.e.contexts.names(ctx);
        let mut all = vec![];
        let view = self.e.view(head);
        if let View::Ind(ind) = view
            && self.e.env.records.has(ind)
        {
            let count = self.e.data(ind).params.len();
            let fields = self.e.fields_of(ind, 0, &args[..count.min(args.len())]);
            for f in &fields {
                let name = self.e.text(f.name).to_owned();
                let detail = readable(&format!("{name}: {}", self.e.show_with(f.ty, &names))).into_owned();
                all.push(Item { detail, ..Item::new(name, kind::FIELD) });
                names.push(f.name);
            }
            let first = fields.first().map_or(String::new(), |f| self.e.text(f.name).to_owned());
            let detail = format!("copy({first} = ...): {}", readable(self.e.text(ind)));
            let snippet = self.snippets && !call;
            let insert = if snippet { format!("copy(${{1:{first}}} = $2)$0") } else { "copy".into() };
            all.push(Item { detail, rank: 1, ..Item::new("copy", kind::METHOD).calling((insert, snippet)) });
        }
        let builtin = |c: &Self, name: &str, params: &[&str], result: &str| {
            let params: Vec<String> = params.iter().map(|p| (*p).to_owned()).collect();
            let shown = if params.is_empty() { String::new() } else { format!("({})", params.join(", ")) };
            let detail = format!("{name}{shown}: {result}");
            Item { detail, rank: 1, ..Item::new(name, kind::METHOD).calling(c.call(name, &params, call)) }
        };
        match view {
            View::StrType => all.extend([
                builtin(self, "length", &[], "BigInt"),
                builtin(self, "trim", &[], "String"),
                builtin(self, "contains", &["part: String"], "Bool"),
                builtin(self, "startsWith", &["prefix: String"], "Bool"),
                builtin(self, "indexOf", &["part: String"], "BigInt"),
                builtin(self, "slice", &["start: BigInt", "end: BigInt"], "String"),
                builtin(self, "replace", &["from: String", "to: String"], "String"),
            ]),
            View::IntType => all.push(builtin(self, "toString", &[], "String")),
            View::Ind(sym::LIST) if self.e.env.modules.has(sym::LIST) => {
                let a = args.first().map_or("A".to_owned(), |a| readable(&self.e.show(*a, ctx)).into_owned());
                all.push(builtin(self, "map", &[&format!("transform: {a} => B")], "List[B]"));
                all.push(builtin(self, "filter", &[&format!("keep: {a} => Bool")], &format!("List[{a}]")));
            }
            _ => (),
        }
        let functions = self.functions();
        // `@method(sum) def listSum…` is `sum` after a dot.
        let mut annotated = vec![];
        if let Ok(Some(owner)) = self.e.type_name(ctx, ty) {
            let methods: Vec<(Name, Name, u32)> =
                self.e.env.methods.iter().filter(|((o, _), _)| *o == owner).map(|((_, label), m)| (m.function, label, m.receiver)).collect();
            for f in &functions {
                let Some(&(_, label, place)) = methods.iter().find(|m| m.0 == f.name && self.e.text(m.1) != "pure") else { continue };
                let label = self.e.text(label).to_owned();
                if all.iter().any(|i: &Item| i.label == label) {
                    continue;
                }
                let mut params = self.explicit(f);
                if (place as usize) < params.len() {
                    params.remove(place as usize);
                }
                let insert = self.call(&label, &params, call);
                let detail = self.detail(f.name, f.ty);
                annotated.push(Item { detail, rank: 1, symbol: symbol(self.e.text(f.name)), ..Item::new(label, kind::METHOD).calling(insert) });
            }
            annotated.sort_by(|a, b| a.label.cmp(&b.label));
        }
        all.extend(annotated);
        let taken: std::collections::HashSet<String> = all.iter().map(|i| i.label.clone()).collect();
        for f in &functions {
            let visible = readable(self.e.text(f.name)).into_owned();
            let Some(first) = f.params.first().filter(|_| !f.property && !taken.contains(&visible)) else { continue };
            if !self.e.now.scope.offers(&self.e.k.names, f.name) || !self.matches(first.ty, ty, f.implicit) {
                continue;
            }
            let generic = matches!(self.e.view(first.ty), View::Var(i) if i < f.implicit);
            let rest: Vec<String> = self.explicit(f).into_iter().skip(1).collect();
            let insert = self.call(&visible, &rest, call);
            let detail = self.detail(f.name, f.ty);
            let rank = if generic { 3 } else { 2 };
            all.push(Item { detail, rank, symbol: symbol(self.e.text(f.name)), ..Item::new(visible, kind::METHOD).calling(insert) });
        }
        all
    }

    /// Whether `actual` is an instance of `pattern`, whose first `implicit` variables stand for any type.
    fn matches(&self, pattern: Term, actual: Term, implicit: u32) -> bool {
        match (self.e.view(pattern), self.e.view(actual)) {
            (View::Var(i), _) => i < implicit,
            (View::App(f, a), View::App(g, b)) => self.matches(f, g, implicit) && self.matches(a, b, implicit),
            (View::App(..), _) => false,
            (View::Pi(..), other) => matches!(other, View::Pi(..)),
            (View::Lam(..), other) => matches!(other, View::Lam(..)),
            _ => self.e.k.terms.same(pattern, actual),
        }
    }

    // Branches of a match.

    fn cases(&mut self, scope: &Scope, covered: &[String], qualifier: Option<&str>) -> Vec<Item> {
        let inspected = scope.receiver.map(|t| self.normal(scope.ctx, t)).and_then(|t| self.e.head_ind(t));
        let Some(ind) = inspected.or_else(|| qualifier.and_then(|q| self.e.k.names.find(q))) else { return vec![] };
        let Some(d) = self.e.inductive(ind) else { return vec![] };
        let ctors: Vec<Name> = d.ctors.iter().map(|c| c.name).collect();
        let owner = self.e.text(ind).to_owned();
        let mut left = vec![];
        for (i, c) in ctors.into_iter().enumerate() {
            let name = self.e.text(c).to_owned();
            let short = short_name(&owner, &name).to_owned();
            if covered.iter().any(|c| *c == name || *c == short) {
                continue;
            }
            let shown = if qualifier.is_some() { short.clone() } else { self.pattern_name(ind, &name) };
            let fields = self.e.field_names(ind, i);
            let field = |(n, f): (usize, &Name)| {
                let text = self.e.text(*f);
                if text.starts_with('_') { format!("x{n}") } else { text.to_owned() }
            };
            let fields: Vec<String> = fields.iter().enumerate().map(field).collect();
            left.push((short, if fields.is_empty() { shown } else { format!("{shown}({})", fields.join(", ")) }));
        }
        let each = |(_, pattern): &(String, String)| {
            let insert = if self.snippets { format!("{pattern} => $0") } else { pattern.clone() };
            Item { detail: owner.clone(), ..Item::new(pattern.clone(), kind::ENUM_MEMBER).calling((insert, self.snippets)) }
        };
        let mut all: Vec<Item> = left.iter().map(each).collect();
        if self.snippets && qualifier.is_none() && left.len() > 1 {
            let line = |(n, (_, p)): (usize, &(String, String))| format!("{}{p} => ${{{}:?}}", if n == 0 { "" } else { "case " }, n + 1);
            let body: Vec<String> = left.iter().enumerate().map(line).collect();
            let names: Vec<&str> = left.iter().map(|l| l.0.as_str()).collect();
            let item = Item::new("all remaining cases", kind::SNIPPET).calling((body.join("\n"), true));
            all.push(Item { detail: names.join(", "), rank: 1, ..item });
        }
        all
    }

    fn pattern_name(&self, ind: Name, ctor: &str) -> String {
        let owner = readable(self.e.text(ind));
        if self.e.env.records.has(ind) || owner == "And" { owner.into_owned() } else { format!("{owner}.{}", short_name(&owner, ctor)) }
    }

    fn constructor(&mut self, ind: Name, i: usize, label: &str, call: bool, rank: u32) -> Item {
        let (name, types) = {
            let c = &self.e.data(ind).ctors[i];
            (c.name, c.fields.clone())
        };
        let mut names = self.e.env.types.get(ind).map_or(vec![], |t| t.params.clone());
        names.truncate(self.e.data(ind).params.len());
        let mut fields = vec![];
        for (field, ty) in self.e.field_names(ind, i).into_iter().zip(types) {
            fields.push(format!("{}: {}", self.e.text(field), readable(&self.e.show_with(ty, &names))));
            names.push(field);
        }
        let shown = if fields.is_empty() { String::new() } else { format!("({})", fields.join(", ")) };
        let detail = format!("{}{shown}: {}", self.e.text(name), readable(self.e.text(ind)));
        let plain: Vec<String> = fields.iter().map(|f| f.split(':').next().unwrap().to_owned()).collect();
        Item { detail, rank, ..Item::new(label, kind::ENUM_MEMBER).calling(self.call(label, &plain, call)) }
    }

    fn type_item(&self, ind: Name) -> Item {
        let text = self.e.text(ind);
        let name = readable(text).into_owned();
        let count = self.e.data(ind).params.len();
        let params = self.e.env.types.get(ind).map_or(vec![], |t| t.params.iter().take(count).map(|n| self.e.text(*n)).collect());
        let params = if params.is_empty() { String::new() } else { format!("[{}]", params.join(", ")) };
        let detail = format!("{name}{params}: {}", tautic_elab::pretty::sort(self.e.data(ind).sort));
        Item { detail, symbol: Some(text.into()), ..Item::new(name, kind::CLASS) }
    }

    // Expressions, types and proofs.

    fn expression(&mut self, scope: &Scope, call: bool) -> Vec<Item> {
        let ctx = scope.ctx;
        let goal = scope.expected.map(|t| self.normal(ctx, t));
        let is_type = goal.is_some_and(|g| matches!(self.e.view(g), View::Sort(_)));
        let is_proof = goal.is_some_and(|g| self.e.sort_of(ctx, g) == Ok(0));
        let is_function = goal.is_some_and(|g| matches!(self.e.view(g), View::Pi(..)));
        let wanted = goal.map(|g| self.e.split(g).0);
        let mut all = vec![];
        let entries: Vec<_> = self.e.contexts.iter(ctx).collect();
        for (i, entry) in entries.iter().enumerate() {
            let name = self.e.text(entry.name).to_owned();
            let internal = ["_", "$", "tautic__"].iter().any(|p| name.starts_with(p));
            if internal || entries[..i].iter().any(|e| e.name == entry.name) {
                continue;
            }
            let outer = self.e.contexts.outer(ctx, i as u32 + 1);
            let ty = self.normal(outer, entry.ty);
            let ty = self.e.shift(ty, i as i32 + 1);
            let exact = goal.is_some_and(|g| self.e.k.terms.same(ty, g));
            let detail = format!("{name}: {}", readable(&self.e.show(entry.ty, outer)));
            all.push(Item { detail, rank: if exact { 0 } else { 1 }, ..Item::new(name, kind::VARIABLE) });
        }
        if let Some(View::Ind(ind)) = wanted.map(|w| self.e.view(w)) {
            for i in 0..self.e.inductive(ind).map_or(0, |d| d.ctors.len()) {
                let name = self.e.text(self.e.data(ind).ctors[i].name).to_owned();
                let label = self.pattern_name(ind, &name);
                all.push(self.constructor(ind, i, &label, call, 2));
            }
        }
        // The result of calling something has the wanted type.
        let fits = |c: &Self, t: Term| {
            let Some(w) = wanted else { return false };
            let head = c.e.split(t).0;
            let open = |t| matches!(c.e.view(t), View::Var(_));
            !open(head) && !open(w) && c.e.k.terms.same(head, w)
        };
        for f in self.functions() {
            let text = self.e.text(f.name).to_owned();
            let visible = readable(&text).into_owned();
            let own = self.definitions.is_some_and(|d| d.declares(&visible));
            if (f.property && !is_proof) || !self.e.now.scope.offers(&self.e.k.names, f.name) || (is_private(&text) && !own) {
                continue;
            }
            let params = if is_function { vec![] } else { self.explicit(&f) };
            let insert = self.call(&visible, &params, call);
            let kind = if f.property { kind::PROPERTY } else { kind::FUNCTION };
            let rank = if fits(self, f.result) { 2 } else { 4 } + if own { 0 } else { 1 };
            all.push(Item { detail: self.detail(f.name, f.ty), rank, symbol: symbol(&text), ..Item::new(visible, kind).calling(insert) });
        }
        let rank = if is_type { 1 } else { 5 };
        for ind in types(self.e) {
            if self.e.now.scope.offers(&self.e.k.names, ind) {
                all.push(Item { rank, ..self.type_item(ind) });
            }
        }
        all.extend(["BigInt", "String", "Type", "Prop"].map(|n| Item { rank, ..Item::new(n, kind::CLASS) }));
        all
    }

    // Names from modules that are not imported yet.

    fn imports(&mut self, text: &str, word: &str) -> Vec<Item> {
        if word.is_empty() {
            return vec![];
        }
        let Some(edit) = Insertion::of(text) else { return vec![] };
        let word = word.to_lowercase();
        let mut all = vec![];
        for m in self.modules.names() {
            for n in self.modules.offered(&m).unwrap_or_default() {
                if !n.to_lowercase().starts_with(&word) {
                    continue;
                }
                let id = self.e.name(&n);
                if self.e.now.scope.unopened.contains_key(&id) || !self.e.declared(id) {
                    let detail = format!("import {m}.*");
                    let importing = Some(edit.json(&m));
                    all.push(Item { detail, rank: 6, importing, source: Some(m.clone()), ..Item::new(n, kind::REFERENCE) });
                }
            }
        }
        all
    }
}

/// The types as the source declares them.
pub fn types(e: &Elab) -> Vec<Name> {
    let mut seen = std::collections::HashSet::new();
    e.env.order.iter().copied().filter(|n| e.inductive(*n).is_some() && !e.env.copies.has(*n) && seen.insert(*n)).collect()
}

fn declarations() -> Vec<Item> {
    let words = DECLARATIONS.iter().map(|w| Item::new(*w, kind::KEYWORD));
    let shown = TEMPLATES.iter().filter(|t| ["def", "operator", "object", "foreign"].contains(&t.label));
    let one = |t: &super::templates::Template| Item {
        detail: t.detail.into(),
        insert: t.text.into(),
        rank: 1,
        ..Item::new(t.label, kind::SNIPPET)
    };
    words.chain(shown.map(one)).collect()
}

/// Where a new import goes: below the others, or at the start of the object or file.
struct Insertion {
    at: (u32, u32),
    before: &'static str,
    after: String,
}

impl Insertion {
    fn of(text: &str) -> Option<Insertion> {
        let read = |text: &str| {
            let mut session = Session::default();
            let file = session.add(String::new(), text.into());
            let tokens = tokenize(&mut session.names, &mut vec![], file, text, Span::new(0, text.len())).ok()?;
            Some((session, tokens))
        };
        let (session, tokens) = read(text).or_else(|| {
            // An unfinished document can still have complete lines at the start.
            let known = |l: &&str| {
                let l = l.trim();
                l.is_empty() || ["import", "object", "//"].iter().any(|w| l.starts_with(w))
            };
            read(&text.lines().take_while(known).collect::<Vec<_>>().join("\n"))
        })?;
        let place = |at| session.sources.last().unwrap().place(at);
        if let Some(t) = tokens.iter().rfind(|t| t.kind == Lexeme::KwImport) {
            let at = place(t.span.start);
            return Some(Insertion { at, before: "", after: format!("\n{}", " ".repeat(at.1 as usize - 1)) });
        }
        Some(match tokens.as_slice() {
            [object, _, open, ..] if object.kind == Lexeme::KwObject && open.kind == Lexeme::LBrace => {
                Insertion { at: place(open.span.end), before: "\n  ", after: String::new() }
            }
            _ => Insertion { at: (1, 1), before: "", after: "\n".into() },
        })
    }

    fn json(&self, module: &str) -> Json {
        let at = position(self.at.0 - 1, self.at.1 - 1);
        obj! { "range": obj! { "start": at.clone(), "end": at }, "newText": format!("{}import {module}.*{}", self.before, self.after) }
    }
}

/// Whether an editor may show a name in a list of everything.
pub fn listed(e: &Elab, definitions: &Definitions, name: Name) -> bool {
    let text = e.text(name);
    let hidden = is_local(text) && definitions.global(&readable(text)) != text;
    !text.starts_with('$') && !e.now.scope.unopened.contains_key(&name) && !hidden
}

