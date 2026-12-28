//! What the checker knows at one position of a document that may be incomplete.
//!
//! A hole goes to the position, and the checker reports the context of that hole. To learn the type of `e` in `e.|`, the
//! hole goes into `{ val it = e; ?hole }`. The normal check is the only source of types, and nothing found here is added
//! to the document.

use super::bench::{Bench, Opened, World};
use super::definitions::Definitions;
use std::path::Path;
use tautic_elab::context::EMPTY;
use tautic_elab::trace::Trace;
use tautic_elab::{Ctx, Elab, Name, Term, sym};
use tautic_syntax::lexer::{Kind, Token, tokenize};
use tautic_syntax::source::{Session, Span};
use tautic_syntax::tree::{Decl, DeclId, Def, Expr, ExprId, Node, PatId, Pattern, Range, Spanned, Stmt, Tree};

const MARKER: &str = "tautic__cursor";
const RECEIVER: &str = "tautic__receiver";
const REST: &str = "?rest";

/// The names and types at a position. `receiver` is the type of the expression before the dot, or of the value that a
/// `match` inspects.
#[derive(Clone, Copy)]
pub struct Scope {
    pub ctx: Ctx,
    pub expected: Option<Term>,
    pub receiver: Option<Term>,
    pub tactic: bool,
}

impl Scope {
    const NOTHING: Scope = Scope { ctx: EMPTY, expected: None, receiver: None, tactic: false };
}

pub enum Position {
    /// No name can be completed here.
    Nothing,
    Module,
    Imported(String),
    Declaration,
    Member(Scope, Option<String>),
    /// With the constructors that other branches have, and the type written before the dot.
    Case(Scope, Vec<String>, Option<String>),
    Expression(Scope),
    Type(Scope),
    Unknown(Option<String>),
}

/// A place in a document.
#[derive(Clone, Copy)]
pub struct Cursor<'a> {
    pub file: &'a str,
    pub world: &'a World<'a>,
}

fn holds(s: Span, at: u32) -> bool {
    s.start <= at && at < s.end
}

/// The tokens of a text, without the last one, which only ends it.
fn tokens(text: &str) -> Option<(Session, Vec<Token>)> {
    let mut session = Session::default();
    let file = session.add(String::new(), text.into());
    let mut all = tokenize(&mut session.names, &mut vec![], file, text, Span::new(0, text.len())).ok()?;
    all.retain(|t| t.kind != Kind::Eof);
    Some((session, all))
}

/// The kind of the position between `start` and `end`, whose text is replaced. The checker then knows the declarations
/// before it. The names of the document come with it, if it could be read.
pub fn at(bench: &mut Bench, cursor: Cursor, text: &str, start: usize, end: usize) -> (Position, Option<Definitions>) {
    let (prefix, rest) = (&text[..start], &text[end..]);
    // Inside a comment or a string the marker is not a token.
    let Some((session, all)) = tokens(&format!("{prefix}{MARKER}")) else {
        return match interpolated(text, start, end) {
            Some((text, start, end)) => at(bench, cursor, &text, start, end),
            None => (Position::Nothing, None),
        };
    };
    let name = |t: &Token| session.names.get(t.value).to_owned();
    let Some((marker, context)) = all.split_last().filter(|(t, _)| t.kind == Kind::Ident && name(t) == MARKER) else {
        return (Position::Nothing, None);
    };
    debug_assert_eq!(marker.span.start as usize, start);
    let last = context.last().map(|t| t.kind);
    use Kind::*;
    match last {
        Some(KwImport) => return (Position::Module, None),
        Some(KwDef | KwProperty | KwVal | KwEnum | KwClass | KwObject) => return (Position::Nothing, None),
        _ => (),
    }
    if let Some(i) = context.iter().rposition(|t| t.kind == KwImport) {
        match &context[i + 1..] {
            [m, dot] if m.kind == Ident && dot.kind == Dot => return (Position::Imported(name(m)), None),
            [m, dot, open, names @ ..]
                if m.kind == Ident && dot.kind == Dot && open.kind == LBrace && names.iter().all(|t| t.kind != RBrace) =>
            {
                return (Position::Imported(name(m)), None);
            }
            _ => (),
        }
    }
    let member = last == Some(Dot);
    let marker = if member || last == Some(KwCase) { MARKER.to_owned() } else { format!("?{MARKER}") };
    let ends = [
        format!("{marker}{rest}"),
        format!("{marker}\n{REST}\n{rest}"),
        format!("{marker} => {REST}\n{rest}"),
        marker.clone() + &closing(&session, &all),
    ];
    for end in ends {
        let source = format!("{prefix}{end}");
        let mut search = Search { bench, cursor, start: start as u32 };
        if let Some((position, definitions)) = search.find(&source) {
            return (position, Some(definitions));
        }
    }
    let whole = format!("{prefix}def {MARKER}: BigInt = {{ 0 }}\n{rest}");
    if !member {
        let opened = bench.open(Path::new(cursor.file), &whole, cursor.world);
        if opened.module.is_ok() && declares(bench.elab(), &opened.tree, opened.tree.top) {
            return (Position::Declaration, None);
        }
    }
    let before = context.len().checked_sub(2).map(|i| &context[i]).filter(|t| member && t.kind == Ident);
    (Position::Unknown(before.map(name)), None)
}

fn declares(e: &Elab, tree: &Tree, decls: Range<DeclId>) -> bool {
    tree.get(decls).iter().any(|d| match tree[*d] {
        Decl::ModuleDecl { declarations, .. } => declares(e, tree, declarations),
        Decl::DefDecl { def } => e.text(def.name) == MARKER,
        _ => false,
    })
}

/// For a position in `${...}` of a string, the document with that expression instead of the string.
fn interpolated(text: &str, start: usize, end: usize) -> Option<(String, usize, usize)> {
    let open = text[..start].rfind("${")?;
    let quote = text[..open].rfind("s\"")?;
    if text[quote..start].contains('\n') || text[open..start].contains('}') {
        return None;
    }
    let line = text[end..].find('\n').map_or(text.len(), |i| end + i);
    let close = text[end..line].find('}').map_or(end, |i| end + i);
    let after = text[close..line].find('"').map_or(line, |i| close + i + 1);
    let shift = open + 2 - quote;
    Some((format!("{}{}{}", &text[..quote], &text[open + 2..close], &text[after..]), start - shift, end - shift))
}

/// The declarations before the one at `at`, with the modules around them, and that one.
fn path(tree: &Tree, decls: Range<DeclId>, at: u32) -> Option<(Vec<DeclId>, DeclId)> {
    let decls = tree.get(decls);
    let i = decls.iter().position(|d| holds(d.span(tree), at))?;
    let mut earlier = decls[..i].to_vec();
    let target = decls[i];
    let Decl::ModuleDecl { declarations, .. } = tree[target] else { return Some((earlier, target)) };
    earlier.push(target);
    let (inner, target) = path(tree, declarations, at)?;
    earlier.extend(inner);
    Some((earlier, target))
}

/// Expressions and patterns around the position, innermost first.
fn enclosing(tree: &Tree, root: Node, at: u32) -> Vec<Node> {
    fn visit(tree: &Tree, node: Node, at: u32, found: &mut Vec<Node>) {
        let inside = match node {
            Node::Expr(e) => holds(e.span(tree), at),
            Node::Pattern(p) => holds(p.span(tree), at),
            _ => return node.parts(tree, &mut |n| visit(tree, n, at, found)),
        };
        if inside {
            found.push(node);
            node.parts(tree, &mut |n| visit(tree, n, at, found));
        }
    }
    let mut found = vec![];
    visit(tree, root, at, &mut found);
    found.reverse();
    found
}

struct Search<'a> {
    bench: &'a mut Bench,
    cursor: Cursor<'a>,
    start: u32,
}

impl Search<'_> {
    /// Reads a variant of the document and checks what precedes the declaration at `at`. Proofs cannot matter there.
    fn enter(&mut self, source: &str, at: u32) -> Option<(DeclId, Definitions)> {
        let file = self.cursor.file;
        let opened: Opened = self.bench.reopen(Path::new(file), source, self.cursor.world);
        opened.module.as_ref().ok()?;
        let (earlier, target) = path(&opened.tree, opened.tree.top, at)?;
        let definitions = opened.definitions(self.bench.elab(), file, source, true);
        let from = target.span(&opened.tree).start as usize;
        self.bench.enter(opened, &source[..from], |e| earlier.iter().map(|d| unproved(e, *d)).collect());
        Some((target, definitions))
    }

    fn find(&mut self, source: &str) -> Option<(Position, Definitions)> {
        let start = self.start;
        let (target, definitions) = self.enter(source, start)?;
        let e = self.bench.elab();
        let (marker, receiver_name) = (e.name(MARKER), e.name(RECEIVER));
        let tree = &e.tree;
        let nodes = enclosing(tree, Node::Decl(target), start);
        let patterns: Vec<PatId> = nodes.iter().filter_map(|n| if let Node::Pattern(p) = n { Some(*p) } else { None }).collect();
        let expressions: Vec<ExprId> = nodes.iter().filter_map(|n| if let Node::Expr(e) = n { Some(*e) } else { None }).collect();
        let a_match = |e: &ExprId| if let Expr::Match { scrutinee, cases, .. } = tree[*e] { Some((scrutinee, cases)) } else { None };
        let in_pattern = !patterns.is_empty();
        // Either `receiver.marker` or the marker itself.
        let receiver: Option<ExprId> = if in_pattern {
            expressions.iter().find_map(a_match).map(|m| m.0)
        } else {
            expressions.iter().find_map(|e| match tree[*e] {
                Expr::Select { receiver, member } if member == marker => Some(receiver),
                _ => None,
            })
        };
        let written = patterns.iter().find_map(|p| match tree[*p] {
            Pattern::Ctor { qualifier: Some(q), name, .. } if name == marker => Some(q),
            _ => None,
        });
        let variable = receiver.filter(|_| !in_pattern).and_then(|r| if let Expr::Var { name } = tree[r] { Some(name) } else { None });
        let qualifier = written.or(variable).map(|n| e.text(n).to_owned());
        let covered: Vec<String> = match expressions.iter().find_map(a_match) {
            Some((_, cases)) if in_pattern => {
                let others = tree.get(cases).iter().filter(|c| !holds(c.pattern.span(tree), start) && c.guard.is_none());
                let ctors = others.filter_map(|c| if let Pattern::Ctor { name, .. } = tree[c.pattern] { Some(name) } else { None });
                ctors.map(|n| e.text(n).to_owned()).collect()
            }
            _ => vec![],
        };
        let span = target.span(tree);
        let whole_type = types(tree, target, start);
        let receiver_span = receiver.map(|r| r.span(tree));
        // The parts whose text a block with the receiver can replace.
        let mut parts: Vec<(Span, Span)> = vec![];
        for x in &expressions {
            let s = x.span(tree);
            let around = receiver.is_none_or(|r| *x != r && s.start <= receiver_span.unwrap().start && receiver_span.unwrap().end <= s.end);
            if around && !parts.iter().any(|p| p.0 == s) {
                parts.push((s, replaced_part(tree, *x, start)));
            }
        }
        parts.truncate(6);

        let mut found = None;
        if receiver.is_none() {
            found = run(e, target, start, start, None);
        }
        for (_, part) in parts {
            if found.is_some() {
                break;
            }
            let head = receiver_span.map_or(String::new(), |r| {
                format!("{{ val {RECEIVER} = {}\n", &source[r.start as usize..r.end as usize])
            });
            let end = if receiver.is_none() { "" } else { " }" };
            let (from, until) = (part.start as usize, part.end as usize);
            let text = format!("{}{head}?{MARKER}{end}{}", &source[..from], &source[until..]);
            let hole = (from + head.len()) as u32;
            if let Some((d, _)) = self.enter(&text, hole) {
                found = run(self.bench.elab(), d, hole, start, receiver.map(|_| receiver_name));
            }
        }
        if found.is_none() {
            // In the statement of a property, a block cannot stand for a part of the type. The parameters are in scope
            // of the body too.
            let (target, _) = self.enter(source, start)?;
            let e = self.bench.elab();
            found = in_body(e, target, receiver.is_some(), start).and_then(|d| run(e, d, span.start, start, receiver.map(|_| receiver_name)));
            found = found.map(|s| Scope { expected: None, ..s });
        }
        let e = self.bench.elab();
        let position = if let Some(params) = whole_type.filter(|_| found.is_none() && receiver.is_none()) {
            let ty = e.sort(1);
            let ctx = params.into_iter().fold(EMPTY, |c, p| e.push(c, p, ty));
            Position::Type(Scope { ctx, expected: Some(ty), ..Scope::NOTHING })
        } else if in_pattern {
            Position::Case(found?, covered, qualifier)
        } else if qualifier.is_some() {
            Position::Member(found.unwrap_or(Scope::NOTHING), qualifier)
        } else if receiver.is_some() {
            Position::Member(found?, None)
        } else {
            Position::Expression(found?)
        };
        Some((position, definitions))
    }
}

/// The part of an expression that a hole can replace. The earlier statements of a block bring names into scope. Its type
/// is known even where a `val` has none.
fn replaced_part(tree: &Tree, e: ExprId, at: u32) -> Span {
    let Expr::Block { stmts, result } = tree[e] else { return e.span(tree) };
    let span = |s: &Stmt| match s {
        Stmt::LocalVal { span, .. } | Stmt::AssertStmt { span, .. } => *span,
        Stmt::ExprStmt { expr } => expr.span(tree),
    };
    let result = result.span(tree);
    let from = tree.get(stmts).iter().map(span).find(|s| holds(*s, at)).unwrap_or(result);
    Span { start: from.start, end: result.end }
}

/// The type parameters of a declaration if the position is in one of its written types.
fn types(tree: &Tree, target: DeclId, at: u32) -> Option<Vec<Name>> {
    let inner = match tree[target] {
        Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
            tree.get(declarations).iter().copied().find(|d| holds(d.span(tree), at)).unwrap_or(target)
        }
        _ => target,
    };
    let of = |list| tree.get(list).iter().filter_map(|p: &tautic_syntax::tree::ParamBinder| p.ty).collect::<Vec<ExprId>>();
    let (params, types) = match tree[inner] {
        Decl::DefDecl { def } => {
            let mut all = of(def.type_params);
            all.extend(of(def.value_params));
            all.extend(def.result);
            (def.type_params, all)
        }
        Decl::EnumDecl { type_params, cases, .. } => {
            (type_params, tree.get(cases).iter().flat_map(|c| of(c.fields).into_iter().chain(c.result)).collect())
        }
        Decl::CaseClassDecl { type_params, fields, .. } => (type_params, of(fields)),
        Decl::ValDecl { ty, .. } => (Range::default(), ty.into_iter().collect()),
        _ => return None,
    };
    let inside = types.into_iter().any(|t| holds(t.span(tree), at));
    inside.then(|| tree.get(params).iter().map(|p| p.name).collect())
}

fn with_def(e: &mut Elab, d: DeclId, f: impl FnOnce(&mut Elab, Def) -> Def) -> DeclId {
    let Decl::DefDecl { def } = e.tree[d] else { return d };
    let span = d.span(&e.tree);
    let def = f(e, def);
    e.tree.decl(Decl::DefDecl { def }, span)
}

fn unproved(e: &mut Elab, d: DeclId) -> DeclId {
    with_def(e, d, |e, def| {
        if !def.property {
            return def;
        }
        let span = def.body.span(&e.tree);
        Def { body: e.tree.expr(Expr::Sorry, span), ..def }
    })
}

/// The declaration with only the hole, or a block with the receiver and the hole, as its body.
fn in_body(e: &mut Elab, target: DeclId, with_receiver: bool, at: u32) -> Option<DeclId> {
    let Decl::DefDecl { def } = e.tree[target] else { return None };
    if !with_receiver && !def.property {
        return None;
    }
    let (marker, name) = (e.name(MARKER), e.name(RECEIVER));
    let nodes = enclosing(&e.tree, Node::Decl(target), at);
    let in_pattern = nodes.iter().any(|n| matches!(n, Node::Pattern(_)));
    let receiver = nodes.iter().find_map(|n| match n {
        Node::Expr(x) => match e.tree[*x] {
            Expr::Match { scrutinee, .. } if in_pattern => Some(scrutinee),
            Expr::Select { receiver, member } if !in_pattern && member == marker => Some(receiver),
            _ => None,
        },
        _ => None,
    });
    let span = target.span(&e.tree);
    let hole = e.tree.expr(Expr::Hole { name: Some(marker) }, span);
    let body = match receiver {
        None => hole,
        Some(value) => {
            let own = value.span(&e.tree);
            let stmts = e.tree.list(&[Stmt::LocalVal { name, ty: None, value, span: own }]);
            e.tree.expr(Expr::Block { stmts, result: hole }, span)
        }
    };
    let changed = |_: &mut Elab, def| Def { body, result: None, requires: Range::default(), ensures: Range::default(), property: false, ..def };
    Some(with_def(e, target, changed))
}

/// Checks the declaration and gives the scope of the hole at `at`. Its first variable is the receiver, if it has that name.
fn run(e: &mut Elab, d: DeclId, at: u32, cursor: u32, receiver: Option<Name>) -> Option<Scope> {
    let mut untyped = false;
    // A body that is only a hole needs a result type, whose value does not matter.
    let d = with_def(e, d, |e, def| {
        untyped = def.result.is_none();
        let result = def.result.unwrap_or_else(|| {
            let name = Expr::Var { name: sym::BIG_INT };
            e.tree.expr(name, d.span(&e.tree))
        });
        Def { result: Some(result), ..def }
    });
    let mark = e.mark();
    e.trace = Some(Trace::new(e.file));
    let _ = e.check_decl(d);
    let trace = e.trace.take().expect("it is only taken here");
    let hole = trace.holes.iter().find(|(h, _)| h.at.span.start == at).map(|(h, _)| (h.ctx, h.ty, false));
    // The cursor can also stand at a tactic, or in one that has another hole.
    let step = || {
        let steps = trace.blocks.iter().flat_map(|b| &b.steps).filter(|s| receiver.is_none() && holds(s.at, cursor));
        let s = steps.min_by_key(|s| s.at.end - s.at.start)?;
        s.before.state.open.first().map(|g| (g.ctx, g.target, s.at.start == at))
    };
    let scope = hole.or_else(step).map(|(inner, ty, tactic)| {
        let ctx = e.zonk_ctx(inner);
        let goal = e.zonk(ty, e.depth(inner));
        let bound = e.contexts.last(ctx).filter(|(entry, _)| Some(entry.name) == receiver);
        Scope {
            ctx: bound.map_or(ctx, |b| b.1),
            expected: Some(goal).filter(|_| !untyped),
            receiver: bound.map(|b| b.0.ty),
            tactic,
        }
    });
    e.undo(mark);
    // With a receiver in front, the type of the hole says nothing about the document.
    scope
}

/// Text that completes the constructs still open at the end of `tokens`.
fn closing(session: &Session, tokens: &[Token]) -> String {
    use Kind::*;
    #[derive(Clone, Default)]
    struct Frame {
        open: Option<Kind>,
        before: Option<Token>,
        /// What came before the parentheses in front of this.
        opener: Option<Token>,
        statement: Option<Kind>,
        binds: bool,
        pattern: bool,
        unfinished: bool,
        /// What came before the parentheses that closed last.
        closed: Option<Token>,
    }
    let is = |t: &Option<Token>, kind| t.is_some_and(|t| t.kind == kind);
    let source = &session.sources.last().unwrap();
    let line = |at| source.place(at).0;
    let mut stack = vec![Frame::default()];
    for (i, t) in tokens.iter().enumerate() {
        let previous = i.checked_sub(1).map(|i| tokens[i]);
        let top = stack.last_mut().unwrap();
        if previous.is_some_and(|p| line(t.span.start) > line(p.span.end) || matches!(p.kind, Semi | LBrace)) {
            top.statement = Some(t.kind);
            top.binds = false;
        }
        match t.kind {
            LParen | LBrace | LBracket => {
                let opener = top.closed.filter(|_| is(&previous, RParen));
                stack.push(Frame { open: Some(t.kind), before: previous, opener, ..Frame::default() });
            }
            RParen | RBrace | RBracket => {
                if stack.len() > 1 {
                    let f = stack.pop().unwrap();
                    stack.last_mut().unwrap().closed = f.before;
                }
            }
            // A `case` of an enum has no arrow.
            KwCase => top.pattern = is(&top.before, KwMatch) || is(&top.before, RParen),
            FatArrow => top.pattern = false,
            LeftArrow => top.binds = true,
            KwDef | KwProperty => top.unfinished = true,
            Eq => top.unfinished = false,
            _ => (),
        }
    }
    let mut text = String::new();
    for f in stack.iter().rev() {
        if f.pattern {
            text += " => ?rest";
        }
        if f.unfinished {
            text += " = ?rest";
        }
        match f.open {
            Some(LParen) => {
                text += ")";
                if is(&f.before, KwIf) {
                    text += " ?rest else ?rest";
                }
            }
            Some(LBracket) => text += "]",
            Some(LBrace) => {
                if f.before.is_some_and(|t| t.kind == Ident && session.names.get(t.value) == "do") {
                    text += "\nyield ?rest";
                } else if f.binds || f.statement == Some(KwVal) {
                    text += "\n?rest";
                }
                text += "\n}";
                if is(&f.opener, KwIf) {
                    text += " else { ?rest }";
                }
            }
            _ => (),
        }
    }
    text
}
