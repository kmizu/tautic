//! Recursive descent with precedence climbing. Braces delimit blocks, and indentation has no meaning.

use crate::lexer::{Kind, NONE, Token, tokenize};
use crate::names::Scope;
use crate::source::{FileId, Problem, Session, Span};
use crate::tree::*;
use crate::{Fast, Name, Names, Res, sym};
use Kind::*;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    Left,
    Right,
    Neither,
}

/// How strongly an operator binds.
#[derive(Clone, Copy)]
struct Binding {
    name: &'static str,
    power: u8,
    side: Side,
    means: Meaning,
}

#[derive(Clone, Copy)]
enum Meaning {
    Arrow { pi: bool },
    Pipe,
    Word(Name),
    Op(Op),
}

fn binding(t: Token) -> Option<Binding> {
    use Side::*;
    let op = |op: Op, power, side| Some(Binding { name: op.text(), power, side, means: Meaning::Op(op) });
    match t.kind {
        FatArrow => Some(Binding { name: "=>", power: 10, side: Right, means: Meaning::Arrow { pi: false } }),
        ThinArrow => Some(Binding { name: "->", power: 10, side: Right, means: Meaning::Arrow { pi: true } }),
        LogicOr => op(Op::Or, 20, Left),
        LogicAnd => op(Op::And, 30, Left),
        PipePipe => op(Op::OrElse, 45, Left),
        AmpAmp => op(Op::AndAlso, 46, Left),
        EqEqEq => op(Op::Same, 50, Neither),
        BangEqEq => op(Op::Differ, 50, Neither),
        PipeGt => Some(Binding { name: "|>", power: 55, side: Left, means: Meaning::Pipe }),
        EqEq => op(Op::Equal, 60, Neither),
        BangEq => op(Op::Unequal, 60, Neither),
        Lt => op(Op::Less, 60, Neither),
        LtEq => op(Op::LessEq, 60, Neither),
        Gt => op(Op::More, 60, Neither),
        GtEq => op(Op::MoreEq, 60, Neither),
        ColonColon => op(Op::Cons, 65, Right),
        PlusPlus => op(Op::Append, 65, Right),
        Plus => op(Op::Add, 70, Left),
        Minus => op(Op::Sub, 70, Left),
        Star => op(Op::Mul, 80, Left),
        Slash => op(Op::Div, 80, Left),
        Percent => op(Op::Mod, 80, Left),
        Ident if t.global == sym::OR_WORD => Some(Binding { name: "or", power: 20, side: Left, means: Meaning::Word(sym::OR_WORD) }),
        Ident if t.global == sym::AND_WORD => Some(Binding { name: "and", power: 30, side: Left, means: Meaning::Word(sym::AND_WORD) }),
        _ => None,
    }
}

const ANNOTATIONS: [&str; 8] = ["decreasing", "ground", "hint", "method", "noextract", "opaque", "simp", "wf"];

pub(crate) struct Parser<'a> {
    pub(crate) names: &'a mut Names,
    pub(crate) scope: &'a Scope,
    file: FileId,
    text: Arc<str>,
    tokens: Vec<Token>,
    pub(crate) position: usize,
    pub(crate) tree: Tree,
    errors: Vec<Problem>,
    /// Nothing after a declaration with unbalanced braces can be trusted.
    lost: bool,
    /// Where the current argument of `parallel.checked` begins. Only its outer `map` belongs to the job.
    pub(crate) job_start: u32,
    pub(crate) do_depth: u32,
}

/// The declarations of a file that parse, and the first error of each of the others.
/// `tokens` are from `tokenize` with the numbers in `bigs`.
pub fn parse(session: &mut Session, file: FileId, tokens: &[Token], bigs: Vec<num_bigint::BigInt>, scope: &Scope) -> (Tree, Vec<Problem>) {
    let mut p = Parser::new(session, file, tokens, bigs, scope);
    let mut decls = Vec::new();
    p.skip_semis();
    while p.kind() != Eof {
        match p.decl_or_skip() {
            Ok(d) => decls.extend(d),
            Err(_) => break,
        }
        p.skip_semis();
    }
    p.tree.top = p.tree.list(&decls);
    (p.tree, p.errors)
}

/// One expression, which has to be the whole text.
pub fn parse_expr(session: &mut Session, file: FileId, tokens: &[Token], bigs: Vec<num_bigint::BigInt>, scope: &Scope) -> Res<(Tree, ExprId)> {
    let mut p = Parser::new(session, file, tokens, bigs, scope);
    let e = p.expr()?;
    if p.kind() != Eof {
        return p.fail("P003", format!("Unexpected trailing token {}", p.found()), p.span());
    }
    Ok((p.tree, e))
}

/// The steps of a proof without the braces around them.
pub fn parse_tactics(session: &mut Session, file: FileId, tokens: &[Token], bigs: Vec<num_bigint::BigInt>, scope: &Scope) -> Res<(Tree, Vec<TacId>)> {
    let mut p = Parser::new(session, file, tokens, bigs, scope);
    let steps = p.tactics_until(Eof)?;
    Ok((p.tree, steps))
}

impl<'a> Parser<'a> {
    fn new(session: &'a mut Session, file: FileId, tokens: &[Token], bigs: Vec<num_bigint::BigInt>, scope: &'a Scope) -> Parser<'a> {
        let text = session.sources[file as usize].text.clone();
        let names = &mut session.names;
        let tokens = scope.resolve(names, tokens);
        let n = tokens.len();
        let tree = Tree { bigs, exprs: Vec::with_capacity(n / 2), expr_spans: Vec::with_capacity(n / 2), ..Default::default() };
        Parser { names, scope, file, text, tokens, position: 0, tree, errors: vec![], lost: false, job_start: NONE, do_depth: 0 }
    }

    // Tokens.

    pub(crate) fn token(&self) -> Token {
        self.tokens[self.position]
    }
    pub(crate) fn kind(&self) -> Kind {
        self.token().kind
    }
    pub(crate) fn span(&self) -> Span {
        self.token().span
    }
    pub(crate) fn ahead(&self, n: usize) -> Token {
        self.tokens[(self.position + n).min(self.tokens.len() - 1)]
    }
    /// The place of the token that was read last.
    pub(crate) fn last(&self) -> Span {
        self.tokens[self.position - 1].span
    }
    pub(crate) fn advance(&mut self) -> Token {
        let t = self.token();
        if self.position < self.tokens.len() - 1 {
            self.position += 1;
        }
        t
    }
    pub(crate) fn is(&self, word: Name) -> bool {
        self.token().is(word)
    }
    /// Reads `kind`, if it is next.
    pub(crate) fn eat(&mut self, kind: Kind) -> bool {
        let found = self.kind() == kind;
        if found {
            self.advance();
        }
        found
    }
    pub(crate) fn skip_semis(&mut self) {
        while self.eat(Semi) {}
    }

    #[cold]
    pub(crate) fn fail<T>(&self, code: &'static str, message: impl Into<String>, span: Span) -> Res<T> {
        Err(Box::new(Problem { code, message: message.into(), file: self.file, span, hint: None, warning: false }))
    }

    /// The current token, for a message.
    pub(crate) fn found(&self) -> String {
        let t = self.token();
        let text = |n: Name| self.names.get(n);
        let big = |n: u32| &self.tree.bigs[n as usize];
        match t.kind {
            Ident | StrLit | Directive | Annotation => format!("{:?}({})", t.kind, text(t.value)),
            TypeLevel | IntLit => format!("{:?}({})", t.kind, t.value),
            LargeLit | ZLit => format!("{:?}({})", t.kind, big(t.value)),
            FloatLit => format!("FloatLit({},{})", big(t.value), big(t.value + 1)),
            InterpStr => format!("InterpStr({})", &self.text[t.span.start as usize + 2..t.span.end as usize - 1]),
            Hole if t.value == NONE => "Hole(None)".into(),
            Hole => format!("Hole(Some({}))", text(t.value)),
            kind => format!("{kind:?}"),
        }
    }

    #[cold]
    fn unexpected<T>(&self, label: &str) -> Res<T> {
        self.fail("P001", format!("Expected {label}, found {}", self.found()), self.span())
    }
    pub(crate) fn expect(&mut self, kind: Kind, label: &str) -> Res<Span> {
        if self.kind() == kind { Ok(self.advance().span) } else { self.unexpected(label) }
    }
    pub(crate) fn expect_word(&mut self, word: Name, label: &str) -> Res<Span> {
        if self.is(word) { Ok(self.advance().span) } else { self.unexpected(label) }
    }

    fn identifier(&mut self, context: &str) -> Res<Token> {
        match self.kind() {
            Ident => Ok(self.advance()),
            Underscore => Ok(Token { value: sym::WILD, global: sym::WILD, ..self.advance() }),
            _ => self.fail("P002", format!("Expected identifier for {context}, found {}", self.found()), self.span()),
        }
    }
    pub(crate) fn ident(&mut self, context: &str) -> Res<(Name, Span)> {
        self.identifier(context).map(|t| (t.global, t.span))
    }
    /// An identifier that belongs to a type, such as a constructor. No declaration of the file renames it.
    pub(crate) fn member(&mut self, context: &str) -> Res<(Name, Span)> {
        self.identifier(context).map(|t| (t.value, t.span))
    }

    // Short forms for nodes.

    pub(crate) fn var(&mut self, name: Name, at: Span) -> ExprId {
        self.tree.expr(Expr::Var { name }, at)
    }
    pub(crate) fn call(&mut self, callee: ExprId, args: &[ExprId], at: Span) -> ExprId {
        let args = self.tree.list(args);
        self.tree.expr(Expr::Call { callee, args }, at)
    }
    pub(crate) fn call_name(&mut self, name: Name, at: Span, args: &[ExprId], whole: Span) -> ExprId {
        let callee = self.var(name, at);
        self.call(callee, args, whole)
    }
    pub(crate) fn select(&mut self, name: Name, member: Name, at: Span) -> ExprId {
        let receiver = self.var(name, at);
        self.tree.expr(Expr::Select { receiver, member }, at)
    }
    pub(crate) fn lambda(&mut self, param: ParamBinder, body: ExprId, at: Span) -> ExprId {
        let params = self.tree.list(&[param]);
        self.tree.expr(Expr::Arrow { params, body, pi: false }, at)
    }
    pub(crate) fn at(&self, e: ExprId) -> Span {
        e.span(&self.tree)
    }

    // Declarations.

    fn decl_or_skip(&mut self) -> Res<Option<DeclId>> {
        let start = self.position;
        if self.is(sym::EXPORT) && self.ahead(1).kind == LBrace {
            // The header has these names.
            while self.kind() != RBrace {
                self.advance();
            }
            self.advance();
            return Ok(None);
        }
        match self.top_decl() {
            Ok(d) => Ok(Some(d)),
            Err(e) if self.lost => Err(e),
            Err(e) => {
                self.errors.push(*e.clone());
                match self.next_declaration(start, self.position) {
                    Some(next) => {
                        self.position = next;
                        Ok(None)
                    }
                    None => {
                        self.lost = true;
                        Err(e)
                    }
                }
            }
        }
    }

    /// The declaration after a broken one, or the brace closing its object.
    fn next_declaration(&self, start: usize, failed: usize) -> Option<usize> {
        let mut depth = 0;
        for i in start.. {
            let kind = self.tokens[i].kind;
            if kind == Eof {
                return (depth == 0).then_some(i);
            }
            if i > start && i >= failed && depth == 0 && (kind == RBrace || self.starts_declaration(i)) {
                return Some(i);
            }
            match kind {
                LBrace | LParen | LBracket => depth += 1,
                RBrace | RParen | RBracket => depth -= 1,
                _ => (),
            }
        }
        None
    }

    fn starts_declaration(&self, i: usize) -> bool {
        let t = self.tokens[i];
        t.first
            && match t.kind {
                KwObject | KwImport | KwEnum | KwDef | KwPartial | KwMutual | KwProperty | KwSpec | KwVal | KwAxiom | Annotation | Directive => true,
                Ident => matches!(t.value, sym::MACHINE | sym::EXPORT | sym::TRAIT | sym::GIVEN | sym::FOREIGN),
                KwCase => self.tokens[i + 1].kind == KwClass,
                _ => false,
            }
    }

    fn annotations(&mut self) -> Res<Vec<Mark>> {
        let mut all = Vec::new();
        while self.kind() == Annotation {
            let t = self.advance();
            let args = if self.kind() == LParen { self.paren_exprs()? } else { vec![] };
            all.push(Mark { name: t.value, args: self.tree.list(&args), span: t.span });
        }
        Ok(all)
    }

    /// An annotation without an effect is an error, so that a misspelled one does not go unnoticed.
    fn check_annotations(&self, annotations: &[Mark]) -> Res<()> {
        for a in annotations {
            let name = self.names.get(a.name);
            let known = ANNOTATIONS.contains(&name);
            let allowed = match self.kind() {
                KwEnum | KwCase => name == "noextract",
                KwAxiom | Directive => false,
                Ident if matches!(self.token().value, sym::TRAIT | sym::FOREIGN | sym::MACHINE) => false,
                _ => known,
            };
            if !allowed {
                let message = if known {
                    format!("'@{name}' has no effect on this declaration")
                } else {
                    format!("Unknown annotation '@{name}'. Use one of {}", ANNOTATIONS.map(|a| format!("@{a}")).join(", "))
                };
                return self.fail("P095", message, a.span);
            }
        }
        Ok(())
    }

    /// One list of parameters or one pattern gives each name only once.
    fn reject_repeated(&self, names: impl IntoIterator<Item = (Name, Span)>) -> Res<()> {
        let mut seen: Vec<Name> = Vec::new();
        for (name, at) in names {
            if name != sym::WILD && seen.contains(&name) {
                let name = crate::names::readable(self.names.get(name));
                return self.fail("P096", format!("'{name}' is already the name of another part. Choose a different name"), at);
            }
            seen.push(name);
        }
        Ok(())
    }

    fn variables(&self, p: PatId, all: &mut Vec<(Name, Span)>) {
        match self.tree[p] {
            Pattern::Var { name } => all.push((name, p.span(&self.tree))),
            Pattern::Ctor { args: ps, .. } | Pattern::ListLit { elements: ps } => self.tree.get(ps).iter().for_each(|p| self.variables(*p, all)),
            Pattern::Cons { head, tail } => {
                self.variables(head, all);
                self.variables(tail, all);
            }
            _ => (),
        }
    }

    fn top_decl(&mut self) -> Res<DeclId> {
        let annotations = self.annotations()?;
        self.export()?;
        self.check_annotations(&annotations)?;
        match self.kind() {
            KwObject if !annotations.is_empty() => self.fail("P004", "Annotations are not supported on object declarations", self.span()),
            KwObject => self.object(),
            KwImport if !annotations.is_empty() => self.fail("P004", "Annotations are not supported on import declarations", self.span()),
            KwImport => self.import(),
            KwEnum => self.enumeration(&annotations),
            KwCase => self.case_class(&annotations),
            Ident if self.is(sym::TRAIT) => self.trait_(annotations),
            Ident if self.is(sym::GIVEN) => self.given(annotations),
            Ident if self.is(sym::FOREIGN) => self.foreign(annotations),
            _ => self.declaration(&annotations),
        }
    }

    /// `export` before a declaration. The header has noted it, so only the place is checked here.
    fn export(&mut self) -> Res<()> {
        if self.is(sym::EXPORT) {
            let at = self.advance().span;
            if matches!(self.kind(), KwObject | KwImport | KwMutual | Directive | Annotation) {
                let message = "Write 'export' directly before 'def', 'val', 'property', 'enum', 'case class' or another declaration with a name";
                return self.fail("P091", message, at);
            }
        } else if self.is(sym::PRIVATE) {
            return self.fail("P091", "Remove 'private'. Other files can name only declarations with 'export'", self.span());
        }
        Ok(())
    }

    fn declaration(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        match self.kind() {
            KwDef => self.def(annotations, false, None),
            KwPartial => {
                let at = self.advance().span;
                if self.kind() != KwDef {
                    return self.fail("P007", "Only 'def' declarations can be marked 'partial' (properties and rules must be total)", at);
                }
                self.def(annotations, false, Some(at))
            }
            KwMutual if !annotations.is_empty() => {
                self.fail("P004", "Annotations are not supported directly on 'mutual' blocks; place them on individual 'def's", self.span())
            }
            KwMutual => self.mutual(),
            KwProperty | KwSpec => self.def(annotations, true, None),
            KwVal => self.val(annotations),
            KwAxiom => self.axiom(annotations),
            Ident if self.is(sym::MACHINE) && self.ahead(1).kind == Ident && self.ahead(2).kind == LBrace => self.machine(annotations),
            Directive => {
                let t = self.advance();
                let target = self.expr()?;
                let at = t.span.to(self.at(target));
                Ok(self.tree.decl(Decl::DirectiveDecl { name: t.value, target }, at))
            }
            _ => self.fail("P005", format!("Expected top-level declaration, found {}", self.found()), self.span()),
        }
    }

    fn object(&mut self) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("object name")?;
        self.expect(LBrace, "'{' to open object body")?;
        let mut decls = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            decls.extend(self.decl_or_skip()?);
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' to close object body")?;
        let declarations = self.tree.list(&decls);
        Ok(self.tree.decl(Decl::ModuleDecl { name, declarations }, start.to(end)))
    }

    fn import(&mut self) -> Res<DeclId> {
        let start = self.advance().span;
        let (mut module, mut end) = self.ident("module name")?;
        // `csvkit.Table` names a module of a package.
        let next = self.ahead(1);
        if self.kind() == Dot && next.kind == Ident && crate::header::packaged(self.names.get(module), self.names.get(next.value)) {
            module = self.names.id(&format!("{}.{}", self.names.get(module), self.names.get(next.value)));
            self.advance();
            end = self.advance().span;
        }
        let mut alias = None;
        let mut selector = Selector::Wildcard;
        if self.is(sym::AS) {
            self.advance();
            let (name, at) = self.member("import alias")?;
            (alias, end) = (Some(name), at);
        } else if self.eat(Dot) {
            match self.kind() {
                Star => end = self.advance().span,
                LBrace => {
                    self.advance();
                    let mut names = Vec::new();
                    while !matches!(self.kind(), RBrace | Eof) {
                        if self.kind() != Ident {
                            return self.fail("P006", "Expected an imported name", self.span());
                        }
                        names.push(self.advance().value);
                        self.eat(Comma);
                    }
                    end = self.expect(RBrace, "'}' in import selector")?;
                    selector = Selector::Multiple(self.tree.list(&names));
                }
                Ident => {
                    let t = self.advance();
                    let name = crate::names::readable(self.names.get(t.global)).into_owned();
                    (selector, end) = (Selector::Single(self.names.id(&name)), t.span);
                }
                _ => {
                    let message = format!("Expected '*', identifier, or '{{...}}' after 'import {}.', found {}", self.names.get(module), self.found());
                    return self.fail("P006", message, self.span());
                }
            }
        }
        Ok(self.tree.decl(Decl::ImportDecl { module, selector, alias }, start.to(end)))
    }

    /// `: T`, if it is there.
    pub(crate) fn optional_type(&mut self) -> Res<Option<ExprId>> {
        if self.eat(Colon) { self.expr().map(Some) } else { Ok(None) }
    }
    fn type_params(&mut self) -> Res<Vec<ParamBinder>> {
        if self.kind() == LBracket { self.bracket_binders() } else { Ok(vec![]) }
    }
    fn fields(&mut self) -> Res<Vec<ParamBinder>> {
        if self.kind() == LParen { self.paren_binders(false) } else { Ok(vec![]) }
    }

    fn enumeration(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("enum name")?;
        let type_params = self.type_params()?;
        let index_params = self.fields()?;
        let sort = self.optional_type()?;
        self.expect(LBrace, "'{' to open enum body")?;
        let mut cases = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let first = self.enum_case()?;
            cases.push(first);
            if first.fields.is_empty() && first.result.is_none() {
                while self.eat(Comma) {
                    let (name, span) = self.member("enum case")?;
                    cases.push(EnumCaseDecl { name, fields: Range::default(), result: None, span });
                }
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' to close enum body")?;
        let t = &mut self.tree;
        let decl = Decl::EnumDecl {
            annotations: t.list(annotations),
            name,
            type_params: t.list(&type_params),
            index_params: t.list(&index_params),
            sort,
            cases: t.list(&cases),
        };
        Ok(t.decl(decl, start.to(end)))
    }

    fn enum_case(&mut self) -> Res<EnumCaseDecl> {
        let start = self.expect(KwCase, "'case'")?;
        let (name, at) = self.member("constructor name")?;
        let fields = self.fields()?;
        let result = self.optional_type()?;
        let end = result.map(|r| self.at(r)).or(fields.last().map(|f| f.span)).unwrap_or(at);
        Ok(EnumCaseDecl { name, fields: self.tree.list(&fields), result, span: start.to(end) })
    }

    fn case_class(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        let start = self.advance().span;
        self.expect(KwClass, "'class'")?;
        let (name, at) = self.ident("case class name")?;
        let type_params = self.type_params()?;
        let fields = self.fields()?;
        let sort = self.optional_type()?;
        let end = sort.map(|s| self.at(s)).or(fields.last().map(|f| f.span)).unwrap_or(at);
        Ok(self.class_decl(annotations, name, &type_params, &fields, sort, start.to(end)))
    }

    fn class_decl(
        &mut self, annotations: &[Mark], name: Name, type_params: &[ParamBinder], fields: &[ParamBinder],
        sort: Option<ExprId>, span: Span,
    ) -> DeclId {
        let t = &mut self.tree;
        let decl = Decl::CaseClassDecl { annotations: t.list(annotations), name, type_params: t.list(type_params), fields: t.list(fields), sort };
        t.decl(decl, span)
    }

    /// Puts an annotation in front that no source text has.
    fn mark(&mut self, annotations: &mut Vec<Mark>, name: Name, args: &[ExprId], span: Span) {
        let args = self.tree.list(args);
        annotations.insert(0, Mark { name, args, span });
    }

    /// A trait is a case class whose values can be left out where a parameter says `using`.
    fn trait_(&mut self, mut annotations: Vec<Mark>) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("trait name")?;
        let type_params = self.type_params()?;
        let sort = self.optional_type()?;
        let mut fields = Vec::new();
        let end = self.members(|p, at| {
            let (member, params, _) = p.member_head(at)?;
            p.expect(Colon, "':' and the type of the member")?;
            let ty = p.expr()?;
            let span = at.span.to(p.at(ty));
            let ty = if params.is_empty() {
                ty
            } else {
                let params = p.tree.list(&params);
                p.tree.expr(Expr::Arrow { params, body: ty, pi: true }, span)
            };
            fields.push(ParamBinder::new(member, Some(ty), span));
            Ok(())
        })?;
        self.mark(&mut annotations, sym::TRAIT, &[], start);
        Ok(self.class_decl(&annotations, name, &type_params, &fields, sort, start.to(end)))
    }

    /// The source spelling of a name, as a string.
    fn spelled(&mut self, name: Name, at: Span) -> ExprId {
        let text = crate::names::readable(self.names.get(name)).into_owned();
        let value = self.names.id(&text);
        self.tree.expr(Expr::StrLit { value }, at)
    }

    /// `closed by f` or `sized by f`.
    fn foreign_clause(&mut self, word: Name) -> Res<Option<ExprId>> {
        if !self.is(word) {
            return Ok(None);
        }
        self.advance();
        let label = format!("'by' after '{}'", self.names.get(word));
        self.expect(KwBy, &label)?;
        let (name, at) = self.ident("name of a C function")?;
        Ok(Some(self.spelled(name, at)))
    }

    /// `foreign "lib" type T closed by f` or `foreign "lib" def f(...): T`.
    fn foreign(&mut self, mut annotations: Vec<Mark>) -> Res<DeclId> {
        let start = self.advance().span;
        if self.kind() != StrLit {
            return self.fail("P094", "Expected the name of a C library in quotes, such as foreign \"sqlite3\"", self.span());
        }
        let t = self.advance();
        let library = self.tree.expr(Expr::StrLit { value: t.value }, t.span);
        if self.is(sym::TYPE) {
            self.advance();
            let (name, at) = self.ident("type name")?;
            let closer = self.foreign_clause(sym::CLOSED)?;
            let span = start.to(closer.map_or(at, |c| self.at(c)));
            let number = self.var(sym::BIG_INT, at);
            let args: Vec<_> = std::iter::once(library).chain(closer).collect();
            self.mark(&mut annotations, sym::FOREIGN, &args, span);
            return Ok(self.class_decl(&annotations, name, &[], &[ParamBinder::new(sym::HANDLE, Some(number), at)], None, span));
        }
        self.expect(KwDef, "'def' or 'type' after the library")?;
        let (name, at) = self.ident("function name")?;
        let (params, roles) = self.foreign_params()?;
        self.expect(Colon, "':' and the type of the result")?;
        let result = self.expr()?;
        let sized = self.foreign_clause(sym::SIZED)?;
        // The name in C, where the function has another one here.
        let symbol = if self.eat(Eq) {
            if self.kind() != StrLit {
                return self.fail("P094", "Expected the name of the C function in quotes", self.span());
            }
            let t = self.advance();
            self.tree.expr(Expr::StrLit { value: t.value }, t.span)
        } else {
            self.spelled(name, at)
        };
        let span = start.to(self.at(sized.unwrap_or(result))).to(self.at(symbol));
        let size = sized.unwrap_or_else(|| self.tree.expr(Expr::StrLit { value: sym::EMPTY }, span));
        let args: Vec<_> = [library, size].into_iter().chain(roles).collect();
        self.mark(&mut annotations, sym::FOREIGN, &args, span);
        Ok(self.plain_def(&annotations, name, &[], &params, Some(result), symbol, span))
    }

    fn plain_def(
        &mut self, annotations: &[Mark], name: Name, type_params: &[ParamBinder], value_params: &[ParamBinder],
        result: Option<ExprId>, body: ExprId, span: Span,
    ) -> DeclId {
        let t = &mut self.tree;
        let def = Def {
            annotations: t.list(annotations),
            name,
            type_params: t.list(type_params),
            value_params: t.list(value_params),
            result,
            body,
            property: false,
            partial: false,
            termination_by: None,
            decreasing_by: None,
            requires: Range::default(),
            ensures: Range::default(),
            anonymous: false,
            span,
        };
        t.decl(Decl::DefDecl { def }, span)
    }

    /// The parameters of a C function and the role of each: `in`, `out` or a constant.
    fn foreign_params(&mut self) -> Res<(Vec<ParamBinder>, Vec<ExprId>)> {
        self.expect(LParen, "'('")?;
        let (mut params, mut roles) = (Vec::new(), Vec::new());
        let mut more = self.kind() != RParen;
        while more {
            let t = self.token();
            let mode = if t.kind == Ident && matches!(t.value, sym::OUT | sym::OWN | sym::BORROW) && self.ahead(1).kind == Ident {
                self.advance();
                t.value
            } else {
                sym::IN
            };
            let (name, _) = self.ident("parameter name")?;
            self.expect(Colon, "':' and the type of the parameter")?;
            let ty = self.expr()?;
            let role = if self.kind() == Eq {
                if mode != sym::IN {
                    return self.fail("P094", "A parameter with a constant has no 'own', 'borrow' or 'out'", self.span());
                }
                self.advance();
                self.expr()?
            } else {
                self.var(if mode == sym::OUT { sym::OUT } else { sym::IN }, t.span)
            };
            let passing = match mode {
                sym::OWN => Some(Passing::Own),
                sym::BORROW => Some(Passing::Borrow),
                _ => None,
            };
            params.push(ParamBinder { passing, ..ParamBinder::new(name, Some(ty), t.span.to(self.at(ty))) });
            roles.push(role);
            more = self.eat(Comma) && self.kind() != RParen;
        }
        self.expect(RParen, "')'")?;
        Ok((params, roles))
    }

    fn given(&mut self, mut annotations: Vec<Mark>) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("name of the given value")?;
        let mut type_params = self.type_params()?;
        type_params.extend(self.using_params()?);
        self.expect(Colon, "':' and the type of the given value")?;
        let ty = self.expr()?;
        let body = if self.eat(Eq) {
            if self.kind() != LBrace {
                return self.fail("P082", format!("Expected '{{' after '=' in given {}", self.names.get(name)), self.span());
            }
            let open = self.advance().span;
            self.block_contents(open)?
        } else {
            let open = self.span();
            let mut updates = Vec::new();
            let end = self.members(|p, at| {
                let (field, params, property) = p.member_head(at)?;
                let result = p.optional_type()?;
                p.expect(Eq, "'='")?;
                let value = if property || p.kind() != LBrace {
                    p.expr()?
                } else {
                    let open = p.advance().span;
                    p.block_contents(open)?
                };
                let span = p.at(value);
                let typed = result.map_or(value, |ty| p.tree.expr(Expr::Ascribe { expr: value, ty }, span));
                let value = if params.is_empty() {
                    typed
                } else {
                    let params = p.tree.list(&params);
                    p.tree.expr(Expr::Arrow { params, body: typed, pi: false }, at.span.to(span))
                };
                updates.push(Update { field, value });
                Ok(())
            })?;
            let receiver = self.var(sym::GIVEN_MEMBERS, open);
            let updates = self.tree.list(&updates);
            self.tree.expr(Expr::RecordCopy { receiver, updates }, open.to(end))
        };
        self.mark(&mut annotations, sym::GIVEN, &[], start);
        let span = start.to(self.last());
        Ok(self.plain_def(&annotations, name, &type_params, &[], Some(ty), body, span))
    }

    fn members(&mut self, mut member: impl FnMut(&mut Self, Token) -> Res<()>) -> Res<Span> {
        self.expect(LBrace, "'{'")?;
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            if !matches!(self.kind(), KwDef | KwProperty | KwSpec) {
                return self.fail("P005", format!("Expected 'def' or 'property', found {}", self.found()), self.span());
            }
            let at = self.advance();
            member(self, at)?;
            self.skip_semis();
        }
        self.expect(RBrace, "'}'")
    }

    fn member_head(&mut self, at: Token) -> Res<(Name, Vec<ParamBinder>, bool)> {
        Ok((self.member("member name")?.0, self.repeated_binders(false)?, at.kind != KwDef))
    }

    /// `(using m: Monoid[A])` or `(using Monoid[A])`. The parameters join the ones in brackets.
    fn using_params(&mut self) -> Res<Vec<ParamBinder>> {
        let mut all = Vec::new();
        while self.kind() == LParen && self.ahead(1).is(sym::USING) && self.ahead(2).kind != Colon {
            self.advance();
            self.advance();
            loop {
                let at = self.span();
                let name = if self.kind() == Ident && self.ahead(1).kind == Colon {
                    let name = self.advance().global;
                    self.advance();
                    name
                } else {
                    self.numbered("_using_", at)
                };
                let ty = self.expr()?;
                all.push(ParamBinder::new(name, Some(ty), at.to(self.at(ty))));
                if !self.eat(Comma) {
                    break;
                }
            }
            self.expect(RParen, "')'")?;
        }
        Ok(all)
    }

    /// A name that differs from place to place.
    pub(crate) fn numbered(&mut self, prefix: &str, at: Span) -> Name {
        let offset = self.text[..at.start as usize].encode_utf16().count();
        self.names.id(&format!("{prefix}{offset}"))
    }

    fn mutual(&mut self) -> Res<DeclId> {
        let start = self.advance().span;
        self.expect(LBrace, "'{' to open mutual block")?;
        let (mut defs, mut types) = (Vec::new(), Vec::new());
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let annotations = self.annotations()?;
            self.export()?;
            self.check_annotations(&annotations)?;
            match self.kind() {
                KwDef => defs.push(self.def(&annotations, false, None)?),
                KwPartial => {
                    let at = self.advance().span;
                    if self.kind() != KwDef {
                        return self.fail("P007", "Only 'def' declarations can be marked 'partial' inside 'mutual'", at);
                    }
                    defs.push(self.def(&annotations, false, Some(at))?);
                }
                KwProperty | KwSpec => defs.push(self.def(&annotations, true, None)?),
                KwEnum => types.push(self.enumeration(&annotations)?),
                KwCase => types.push(self.case_class(&annotations)?),
                _ => {
                    let message = format!("Expected 'def', 'property', 'enum' or 'case class' inside 'mutual {{ ... }}', found {}", self.found());
                    return self.fail("P008", message, self.span());
                }
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' to close mutual block")?;
        if !defs.is_empty() && !types.is_empty() {
            return self.fail("P008", "Put the types and the functions in separate 'mutual' blocks", start);
        }
        let decl = if types.is_empty() {
            Decl::MutualDecl { declarations: self.tree.list(&defs) }
        } else {
            Decl::MutualTypes { declarations: self.tree.list(&types) }
        };
        Ok(self.tree.decl(decl, start.to(end)))
    }

    /// `partial` is the place of that word before `def`.
    fn def(&mut self, annotations: &[Mark], property: bool, partial: Option<Span>) -> Res<DeclId> {
        let start = self.advance().span;
        let start = partial.unwrap_or(start);
        let anonymous = property && matches!(self.kind(), Colon | LParen | LBracket);
        let name = if anonymous {
            let before = &self.text[..start.start as usize];
            let line = before.bytes().filter(|b| *b == b'\n').count() + 1;
            let col = before[before.rfind('\n').map_or(0, |i| i + 1)..].encode_utf16().count() + 1;
            self.names.id(&format!("_anon_prop_{line}_{col}"))
        } else {
            self.ident(if property { "property name" } else { "function name" })?.0
        };
        let mut type_params = self.type_params()?;
        type_params.extend(self.using_params()?);
        let value_params = self.repeated_binders(true)?;
        self.reject_repeated(type_params.iter().chain(&value_params).map(|p| (p.name, p.span)))?;
        if let Some(p) = value_params.iter().find(|p| property && p.passing.is_some()) {
            return self.fail("P092", "A property has no run-time arguments to pass", p.span);
        }
        let result = self.optional_type()?;

        let (mut requires, mut ensures) = (Vec::new(), Vec::new());
        loop {
            if self.is(sym::REQUIRES) {
                self.advance();
                requires.extend(self.paren_exprs()?);
            } else if self.is(sym::ENSURES) {
                ensures.push(self.ensures()?);
            } else {
                break;
            }
        }

        self.expect(Eq, "'='")?;
        let body = if property {
            self.expr()?
        } else if self.kind() != LBrace {
            let message = format!(
                "Expected '{{' after '=' in def {}. Wrap the entire body in {{ ... }}, even for a single expression.",
                self.names.get(name)
            );
            return self.fail("P082", message, self.span());
        } else {
            let open = self.advance().span;
            self.block_contents(open)?
        };
        let mut end = self.last();
        let mut termination_by = None;
        if self.eat(KwTerminationBy) {
            self.expect(LBrace, "'{' after 'termination_by'")?;
            termination_by = Some(self.expr()?);
            end = self.expect(RBrace, "'}' after termination_by measure")?;
        }
        let mut decreasing_by = None;
        if self.eat(KwDecreasingBy) {
            self.expect(LBrace, "'{' after 'decreasing_by'")?;
            let tactics = self.tactics_until(RBrace)?;
            decreasing_by = Some(self.tree.list(&tactics));
            end = self.expect(RBrace, "'}' after decreasing_by tactics")?;
        }
        let span = start.to(end);
        let t = &mut self.tree;
        let def = Def {
            annotations: t.list(annotations),
            name,
            type_params: t.list(&type_params),
            value_params: t.list(&value_params),
            result,
            body,
            property,
            partial: partial.is_some(),
            termination_by,
            decreasing_by,
            requires: t.list(&requires),
            ensures: t.list(&ensures),
            anonymous,
            span,
        };
        Ok(t.decl(Decl::DefDecl { def }, span))
    }

    fn ensures(&mut self) -> Res<EnsuresClause> {
        let start = self.advance().span;
        self.expect(LParen, "'(' after 'ensures'")?;
        let mut result = sym::RESULT;
        if self.kind() == Ident && self.ahead(1).kind == FatArrow {
            result = self.advance().global;
            self.advance();
        } else if self.kind() == LParen && self.at_arrow_params() {
            let binders = self.paren_binders(false)?;
            self.expect(FatArrow, "'=>' in ensures clause")?;
            result = binders.first().map_or(result, |b| b.name);
        }
        let predicate = self.expr()?;
        let close = self.expect(RParen, "')' after ensures clause")?;
        let proof = self.optional_proof()?;
        let end = proof.map_or(close, |p| self.at(p));
        Ok(EnsuresClause { result, predicate, proof, span: start.to(end) })
    }

    /// `by { ... }` or `using p`, if it is there.
    pub(crate) fn optional_proof(&mut self) -> Res<Option<ExprId>> {
        if self.kind() == KwBy {
            self.tactic_block().map(Some)
        } else if self.is(sym::USING) {
            self.advance();
            self.comparison().map(Some)
        } else {
            Ok(None)
        }
    }

    fn val(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("val name")?;
        let ty = self.optional_type()?;
        self.expect(Eq, "'='")?;
        let value = self.expr()?;
        let span = start.to(self.at(value));
        let annotations = self.tree.list(annotations);
        Ok(self.tree.decl(Decl::ValDecl { annotations, name, ty, value }, span))
    }

    fn axiom(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("axiom name")?;
        let type_params = self.type_params()?;
        let value_params = self.repeated_binders(false)?;
        self.expect(Colon, "':' and axiom type")?;
        let ty = self.expr()?;
        let span = start.to(self.at(ty));
        let t = &mut self.tree;
        let decl = Decl::AxiomDecl {
            annotations: t.list(annotations),
            name,
            type_params: t.list(&type_params),
            value_params: t.list(&value_params),
            ty,
        };
        Ok(t.decl(decl, span))
    }

    fn machine(&mut self, annotations: &[Mark]) -> Res<DeclId> {
        let start = self.advance().span;
        let (name, _) = self.ident("machine name")?;
        self.expect(LBrace, "'{' to open machine body")?;
        let (mut fields, mut invariants, mut actions) = (Vec::new(), Vec::new(), Vec::new());
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            if self.is(sym::STATE) {
                self.advance();
                self.expect(LBrace, "'{' after 'state' in machine")?;
                self.skip_semis();
                while !matches!(self.kind(), RBrace | Eof) {
                    let (name, at) = self.ident("state field name")?;
                    self.expect(Colon, "':' after state field name")?;
                    let ty = self.expr()?;
                    self.expect(Eq, "'=' for state field initializer")?;
                    let init = self.expr()?;
                    fields.push(MachineFieldDecl { name, ty, init, span: at.to(self.at(init)) });
                    self.eat(Comma);
                    self.skip_semis();
                }
                self.expect(RBrace, "'}' closing 'state' block")?;
            } else if self.is(sym::INVARIANT) {
                self.advance();
                if self.kind() == Ident && self.ahead(1).kind == LBrace {
                    self.advance(); // The name of the invariant has no meaning.
                }
                if self.kind() == LParen {
                    invariants.push(self.single_paren_expr("invariant")?);
                } else {
                    self.expect(LBrace, "'{' or '(' after 'invariant'")?;
                    self.skip_semis();
                    while !matches!(self.kind(), RBrace | Eof) {
                        invariants.push(self.expr()?);
                        self.eat(Comma);
                        self.skip_semis();
                    }
                    self.expect(RBrace, "'}' closing 'invariant' block")?;
                }
            } else if self.is(sym::ACTION) {
                let at = self.advance().span;
                let (name, _) = self.ident("action name")?;
                let params = self.fields()?;
                let body = if self.eat(Eq) { self.expr()? } else { self.block()? };
                actions.push(MachineActionDecl { name, params: self.tree.list(&params), body, span: at.to(self.at(body)) });
            } else {
                let message =
                    format!("Expected 'state', 'invariant', or 'action' inside machine '{}', found {}", self.names.get(name), self.found());
                return self.fail("P022", message, self.span());
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' closing machine")?;
        let t = &mut self.tree;
        let decl = Decl::MachineDecl {
            annotations: t.list(annotations),
            name,
            fields: t.list(&fields),
            invariants: t.list(&invariants),
            actions: t.list(&actions),
        };
        Ok(t.decl(decl, start.to(end)))
    }

    // Parameters.

    fn bracket_binders(&mut self) -> Res<Vec<ParamBinder>> {
        self.expect(LBracket, "'['")?;
        let mut binders = Vec::new();
        while self.kind() != RBracket || !binders.is_empty() {
            let (name, at) = self.ident("type parameter")?;
            let ty = self.optional_type()?;
            binders.push(ParamBinder::new(name, ty, at.to(ty.map_or(at, |t| self.at(t)))));
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RBracket, "']'")?;
        Ok(binders)
    }

    fn repeated_binders(&mut self, passing: bool) -> Res<Vec<ParamBinder>> {
        let mut all = Vec::new();
        while self.kind() == LParen {
            all.extend(self.paren_binders(passing)?);
        }
        Ok(all)
    }

    /// `passing` allows `own`, `borrow` and `once`.
    pub(crate) fn paren_binders(&mut self, passing: bool) -> Res<Vec<ParamBinder>> {
        self.expect(LParen, "'('")?;
        if self.is(sym::USING) && self.ahead(1).kind != Colon {
            return self.fail("P093", "Put '(using ...)' right after the type parameters, before the other parameters", self.span());
        }
        let mut binders: Vec<ParamBinder> = Vec::new();
        while self.kind() != RParen {
            let modifier = |p: &mut Self, words: &[(Name, Passing)]| {
                let t = p.token();
                let found = words.iter().find(|w| passing && t.is(w.0) && p.ahead(1).kind == Ident)?;
                p.advance();
                Some(found.1)
            };
            let mut way = modifier(self, &[(sym::OWN, Passing::Own), (sym::BORROW, Passing::Borrow), (sym::ONCE, Passing::Once)]);
            if way == Some(Passing::Own) && modifier(self, &[(sym::ONCE, Passing::Once)]).is_some() {
                way = Some(Passing::OwnOnce);
            }
            let (name, at) = self.ident("parameter name")?;
            let ty = self.optional_type()?;
            let span = at.to(ty.map_or(at, |t| self.at(t)));
            binders.push(ParamBinder { passing: way, ..ParamBinder::new(name, ty, span) });
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "')'")?;
        // Without a type, `(String, String) => A` may still be a function type.
        self.reject_repeated(binders.iter().filter(|b| b.ty.is_some()).map(|b| (b.name, b.span)))?;
        Ok(binders)
    }

    pub(crate) fn paren_exprs(&mut self) -> Res<Vec<ExprId>> {
        self.expect(LParen, "'('")?;
        let mut args = Vec::new();
        while self.kind() != RParen {
            args.push(self.expr()?);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "')'")?;
        Ok(args)
    }

    pub(crate) fn bracket_exprs(&mut self) -> Res<Vec<ExprId>> {
        self.expect(LBracket, "'['")?;
        let mut args = Vec::new();
        while self.kind() != RBracket || !args.is_empty() {
            args.push(self.expr()?);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RBracket, "']'")?;
        Ok(args)
    }

    // Expressions.

    pub(crate) fn expr(&mut self) -> Res<ExprId> {
        self.expression(1, None)
    }
    /// Without the arrow of a match case.
    fn guard(&mut self) -> Res<ExprId> {
        self.expression(11, None)
    }
    /// Without the `===` between the steps of `calc`.
    pub(crate) fn comparison(&mut self) -> Res<ExprId> {
        self.expression(56, None)
    }

    /// `forall (x: A) => b`, `exists (x: A) => b` or `(x: A) => b`.
    fn binder(&mut self) -> Res<ExprId> {
        let quantifier = self.kind();
        let start = self.span();
        let mut params = Vec::new();
        if quantifier != LParen {
            self.advance();
            if quantifier == KwForall && self.kind() == LBracket {
                params = self.bracket_binders()?;
            }
            params.extend(self.repeated_binders(false)?);
            let word = if quantifier == KwForall { "forall" } else { "exists" };
            if params.is_empty() {
                return self.fail("P009", format!("Expected parameter list after '{word}'"), self.span());
            }
            if !matches!(self.kind(), FatArrow | Comma) && !(quantifier == KwForall && self.kind() == ThinArrow) {
                let arrows = if quantifier == KwForall { "'=>' or '->'" } else { "'=>'" };
                return self.fail("P010", format!("Expected {arrows} after {word} binders"), self.span());
            }
        } else {
            params = self.paren_binders(false)?;
            if params.is_empty() && self.kind() == FatArrow {
                params.push(self.unit_param(start));
            }
        }
        let pi = self.advance().kind == ThinArrow || quantifier == KwForall;
        let body = self.expr()?;
        let span = start.to(self.at(body));
        let params = self.tree.list(&params);
        Ok(self.tree.expr(if quantifier == KwExists { Expr::Exists { params, body } } else { Expr::Arrow { params, body, pi } }, span))
    }

    /// The parameter of `() => a`.
    pub(crate) fn unit_param(&mut self, at: Span) -> ParamBinder {
        let unit = self.var(sym::UNIT, at);
        ParamBinder::new(sym::UNIT_PARAM, Some(unit), at)
    }

    /// Whether `(x, y: A) =>` or `->` is next.
    pub(crate) fn at_arrow_params(&self) -> bool {
        self.arrow_params_from(self.position)
    }

    fn arrow_params_from(&self, mut i: usize) -> bool {
        let kind = |i: usize| self.tokens[i.min(self.tokens.len() - 1)].kind;
        if kind(i) != LParen {
            return false;
        }
        i += 1;
        if kind(i) != RParen {
            loop {
                if !matches!(kind(i), Ident | Underscore) {
                    return false;
                }
                i += 1;
                if kind(i) == Colon {
                    i += 1;
                    let mut depth = 0;
                    while kind(i) != Eof && !(depth == 0 && matches!(kind(i), Comma | RParen)) {
                        match kind(i) {
                            LParen | LBracket | LBrace => depth += 1,
                            RParen | RBracket | RBrace => depth -= 1,
                            _ => (),
                        }
                        i += 1;
                    }
                }
                match kind(i) {
                    Comma => i += 1,
                    RParen => break,
                    _ => return false,
                }
            }
        }
        matches!(kind(i + 1), FatArrow | ThinArrow)
    }

    /// Whether `{ x =>` or `{ (x: A) =>` is next.
    pub(crate) fn at_lambda_block(&self) -> bool {
        match self.ahead(1).kind {
            Ident | Underscore => self.ahead(2).kind == FatArrow,
            LParen => self.arrow_params_from(self.position + 1),
            _ => false,
        }
    }

    fn starts_operand(kind: Kind) -> bool {
        matches!(
            kind,
            Ident | IntLit | LargeLit | ZLit | FloatLit | StrLit | InterpStr | Hole | TypeLevel | KwTrue | KwFalse | KwProp | KwType
                | KwIf | KwForall | KwExists | LBrace | Minus | Bang | Tilde | Underscore
        )
    }

    /// An expression of operators with at least the power `min`. `parent` is the operator to its left, if that one
    /// associates to the right. It is checked too, so that a tie of a left and a right one cannot slip through.
    fn expression(&mut self, min: u8, parent: Option<Binding>) -> Res<ExprId> {
        let t = self.token();
        let next = self.ahead(1);
        let mut left = match t.kind {
            KwForall | KwExists => self.binder()?,
            LParen if min <= 10 && self.at_arrow_params() => self.binder()?,
            Ident if t.global == sym::NOT_WORD
                && (Self::starts_operand(next.kind) || (next.kind == LBracket && t.span.end < next.span.start)) =>
            {
                self.advance();
                let arg = self.expression(40, None)?;
                self.call_name(sym::NOT_WORD, t.span, &[arg], t.span.to(self.at(arg)))
            }
            Bang | Tilde | Minus => {
                self.advance();
                let operand = self.expression(90, None)?;
                let at = t.span.to(self.at(operand));
                match (t.kind, self.tree[operand]) {
                    (Minus, Expr::ZLit { value } | Expr::LargeLit { value }) => {
                        let value = self.negative(value);
                        self.tree.expr(Expr::ZLit { value }, at)
                    }
                    (kind, _) => {
                        let op = if kind == Minus { Op::Sub } else if kind == Bang { Op::Not } else { Op::Complement };
                        self.tree.expr(Expr::UnaryOp { op, operand }, at)
                    }
                }
            }
            _ => self.postfix()?,
        };
        let mut previous = parent;
        while let Some(op) = binding(self.token()).filter(|op| op.power >= min) {
            if let Some(prev) = previous.filter(|p| p.power == op.power)
                && (prev.side != op.side || op.side == Side::Neither)
            {
                let message = format!("Parenthesize '{}' and '{}' at precedence {}", prev.name, op.name, op.power);
                return self.fail("P087", message, self.span());
            }
            let t = self.advance();
            previous = Some(op);
            if t.kind == Plus && self.kind() == LParen
                && let Some((effects, end)) = self.effect_arguments()
            {
                left = self.effects(left, &effects, end);
                continue;
            }
            let right = if op.side == Side::Right { self.expression(op.power, Some(op))? } else { self.expression(op.power + 1, None)? };
            let from = self.at(left);
            let at = from.to(self.at(right));
            left = match op.means {
                _ if t.kind == Plus && self.kind() == Bang => {
                    let end = self.advance().span;
                    self.effects(left, &[right], end)
                }
                Meaning::Arrow { pi } => {
                    let param = ParamBinder { bare: !pi, ..ParamBinder::new(sym::WILD, Some(left), from) };
                    let params = self.tree.list(&[param]);
                    self.tree.expr(Expr::Arrow { params, body: right, pi }, at)
                }
                Meaning::Pipe => self.call(right, &[left], at),
                Meaning::Word(name) => self.call_name(name, t.span, &[left, right], at),
                Meaning::Op(op) => self.tree.expr(Expr::BinaryOp { op, left, right }, at),
            };
        }
        Ok(left)
    }

    fn negative(&mut self, n: BigId) -> BigId {
        let negative = -&self.tree.bigs[n.0 as usize];
        self.tree.bigs.push(negative);
        BigId(self.tree.bigs.len() as u32 - 1)
    }

    fn effects(&mut self, result: ExprId, effects: &[ExprId], end: Span) -> ExprId {
        let at = self.at(result).to(end);
        let effects = self.tree.list(effects);
        self.tree.expr(Expr::EffectType { result, effects }, at)
    }

    /// `(E, F)!` after `A +`. Otherwise nothing is read.
    fn effect_arguments(&mut self) -> Option<(Vec<ExprId>, Span)> {
        let saved = self.position;
        if let Ok(effects) = self.paren_exprs()
            && self.kind() == Bang
        {
            return Some((effects, self.advance().span));
        }
        self.position = saved;
        None
    }

    pub(crate) fn lambda_block(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        let mut params = if self.kind() == LParen {
            self.paren_binders(false)?
        } else {
            let (name, at) = self.ident("lambda parameter")?;
            vec![ParamBinder::new(name, None, at)]
        };
        self.expect(FatArrow, "'=>' after lambda parameters")?;
        let body = self.block_contents(start)?;
        if params.is_empty() {
            params.push(self.unit_param(start));
        }
        let params = self.tree.list(&params);
        Ok(self.tree.expr(Expr::Arrow { params, body, pi: false }, start.to(self.last())))
    }

    fn postfix(&mut self) -> Res<ExprId> {
        let mut e = self.atom()?;
        loop {
            let from = self.at(e);
            // A bracket or parenthesis at the start of a line begins the next expression.
            let joined = !self.token().first;
            e = match self.kind() {
                Dot => {
                    self.advance();
                    let (member, at) = self.ident("member name")?;
                    if member == sym::COPY && self.kind() == LParen {
                        self.record_copy(e)?
                    } else {
                        let or = matches!(self.tree[e], Expr::Var { name: sym::OR });
                        let member = if or { or_constructor(member) } else { member };
                        self.tree.expr(Expr::Select { receiver: e, member }, from.to(at))
                    }
                }
                LBracket if joined => {
                    let args = self.bracket_exprs()?;
                    let args = self.tree.list(&args);
                    self.tree.expr(Expr::TypeApp { callee: e, args }, from.to(self.last()))
                }
                // A value is named, so that a function called `using` can still be applied.
                LParen if joined && self.ahead(1).is(sym::USING) && self.ahead(2).kind == Ident => {
                    self.advance();
                    self.advance();
                    let mut values = vec![self.expr()?];
                    while self.eat(Comma) {
                        values.push(self.expr()?);
                    }
                    let at = from.to(self.expect(RParen, "')' after the values for 'using'")?);
                    if let Expr::TypeApp { callee, args } = self.tree[e] {
                        let mut all = self.tree.get(args).to_vec();
                        all.extend(values);
                        let args = self.tree.list(&all);
                        self.tree.expr(Expr::TypeApp { callee, args }, at)
                    } else {
                        let values = self.tree.list(&values);
                        self.tree.expr(Expr::Using { callee: e, values }, at)
                    }
                }
                LParen if joined => {
                    let args = self.paren_exprs()?;
                    self.call(e, &args, from.to(self.last()))
                }
                LBrace if self.at_lambda_block() && self.is_region(e) => self.region(e)?,
                LBrace if self.at_lambda_block() && !self.is_mapped_job(e) => {
                    let arg = self.lambda_block()?;
                    let at = from.to(self.at(arg));
                    if let Expr::Call { callee, args } = self.tree[e] {
                        let mut all = self.tree.get(args).to_vec();
                        all.push(arg);
                        self.call(callee, &all, at)
                    } else {
                        self.call(e, &[arg], at)
                    }
                }
                KwMatch => self.match_suffix(e)?,
                _ => return Ok(e),
            };
        }
    }

    fn record_copy(&mut self, receiver: ExprId) -> Res<ExprId> {
        self.advance();
        let mut updates = Vec::new();
        while self.kind() != RParen || !updates.is_empty() {
            let (field, _) = self.member("field name in .copy(...)")?;
            self.expect(Eq, "'=' after field name in .copy(...)")?;
            let value = self.expr()?;
            updates.push(Update { field, value });
            if !self.eat(Comma) {
                break;
            }
        }
        let end = self.expect(RParen, "')' closing .copy(...)")?;
        let updates = self.tree.list(&updates);
        Ok(self.tree.expr(Expr::RecordCopy { receiver, updates }, self.at(receiver).to(end)))
    }

    fn match_suffix(&mut self, scrutinee: ExprId) -> Res<ExprId> {
        self.advance();
        let motive = if self.eat(KwReturning) { Some(self.expr()?) } else { None };
        self.expect(LBrace, "'{' to open match expression")?;
        let mut cases = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let start = self.expect(KwCase, "'case'")?;
            let pattern = self.pattern()?;
            let mut variables = Vec::new();
            self.variables(pattern, &mut variables);
            self.reject_repeated(variables)?;
            let guard = if self.eat(KwIf) { Some(self.guard()?) } else { None };
            self.expect(FatArrow, "'=>' in match case")?;
            let body = self.expr()?;
            cases.push(MatchCase { pattern, body, guard, span: start.to(self.at(body)) });
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' to close match expression")?;
        let cases = self.tree.list(&cases);
        Ok(self.tree.expr(Expr::Match { scrutinee, motive, cases }, self.at(scrutinee).to(end)))
    }

    fn pattern(&mut self) -> Res<PatId> {
        let head = self.atomic_pattern()?;
        if !self.eat(ColonColon) {
            return Ok(head);
        }
        let tail = self.pattern()?;
        let at = head.span(&self.tree).to(tail.span(&self.tree));
        Ok(self.tree.pattern(Pattern::Cons { head, tail }, at))
    }

    fn atomic_pattern(&mut self) -> Res<PatId> {
        let t = self.token();
        let p = match t.kind {
            Underscore => Pattern::Wildcard,
            IntLit => Pattern::BigUIntLit { value: t.value as i32 },
            ZLit | LargeLit => Pattern::ZLit { value: BigId(t.value) },
            StrLit => Pattern::StrLit { value: t.value },
            KwTrue => Pattern::BoolLit { value: true },
            KwFalse => Pattern::BoolLit { value: false },
            Minus => {
                self.advance();
                let n = self.token();
                let value = match n.kind {
                    ZLit | LargeLit => self.negative(BigId(n.value)),
                    IntLit => {
                        self.tree.bigs.push((-(n.value as i64)).into());
                        BigId(self.tree.bigs.len() as u32 - 1)
                    }
                    _ => return self.fail("P011", format!("Expected integer literal after '-' in pattern, found {}", self.found()), self.span()),
                };
                self.advance();
                return Ok(self.tree.pattern(Pattern::ZLit { value }, t.span.to(n.span)));
            }
            LParen => {
                self.advance();
                let inner = self.pattern()?;
                self.expect(RParen, "')' in pattern")?;
                return Ok(inner);
            }
            LBracket => {
                self.advance();
                let mut elements = Vec::new();
                while self.kind() != RBracket || !elements.is_empty() {
                    elements.push(self.pattern()?);
                    if !self.eat(Comma) {
                        break;
                    }
                }
                let end = self.expect(RBracket, "']' in list pattern")?;
                let elements = self.tree.list(&elements);
                return Ok(self.tree.pattern(Pattern::ListLit { elements }, t.span.to(end)));
            }
            Ident => {
                self.advance();
                let (p, end) = if self.eat(Dot) {
                    let (name, at) = self.member("constructor name in pattern")?;
                    let (args, end) = self.pattern_args(at)?;
                    let name = if t.global == sym::OR { or_constructor(name) } else { name };
                    (Pattern::Ctor { qualifier: Some(t.global), name, args }, end)
                } else if self.kind() == LParen {
                    let (args, end) = self.pattern_args(t.span)?;
                    // `And(a, b)` has the same form as the expression.
                    let and = t.global == sym::AND;
                    (Pattern::Ctor { qualifier: and.then_some(sym::AND), name: if and { sym::INTRO } else { t.value }, args }, end)
                } else if self.names.get(t.value).starts_with(char::is_uppercase) {
                    (Pattern::Ctor { qualifier: None, name: t.value, args: Range::default() }, t.span)
                } else {
                    (Pattern::Var { name: t.global }, t.span)
                };
                return Ok(self.tree.pattern(p, t.span.to(end)));
            }
            _ => return self.fail("P011", format!("Expected pattern, found {}", self.found()), self.span()),
        };
        self.advance();
        Ok(self.tree.pattern(p, t.span))
    }

    fn pattern_args(&mut self, end: Span) -> Res<(Range<PatId>, Span)> {
        if !self.eat(LParen) {
            return Ok((Range::default(), end));
        }
        let mut args = Vec::new();
        while self.kind() != RParen {
            args.push(self.pattern()?);
            if !self.eat(Comma) {
                break;
            }
        }
        let end = self.expect(RParen, "')' in pattern arguments")?;
        Ok((self.tree.list(&args), end))
    }

    fn atom(&mut self) -> Res<ExprId> {
        let t = self.token();
        let e = match t.kind {
            KwProp => Expr::Sort { prop: true, level: 0 },
            KwType => Expr::Sort { prop: false, level: 0 },
            TypeLevel => Expr::Sort { prop: false, level: t.value as i32 },
            Ident => {
                if let Some(e) = self.word_form(t)? {
                    return Ok(e);
                }
                Expr::Var { name: t.global }
            }
            Underscore => Expr::Hole { name: None },
            Hole => Expr::Hole { name: (t.value != NONE).then_some(t.value) },
            IntLit => Expr::IntLit { value: t.value as i32 },
            ZLit => Expr::ZLit { value: BigId(t.value) },
            LargeLit => Expr::LargeLit { value: BigId(t.value) },
            StrLit => Expr::StrLit { value: t.value },
            KwTrue => Expr::BoolLit { value: true },
            KwFalse => Expr::BoolLit { value: false },
            KwSorry => Expr::Sorry,
            FloatLit => {
                self.advance();
                let digits = self.tree.expr(Expr::ZLit { value: BigId(t.value) }, t.span);
                let power = self.tree.expr(Expr::ZLit { value: BigId(t.value + 1) }, t.span);
                return Ok(self.call_name(sym::FLOAT_DECIMAL, t.span, &[digits, power], t.span));
            }
            InterpStr => {
                self.advance();
                return self.interpolated(t.span);
            }
            LParen => return self.parenthesized(),
            LBracket => {
                self.advance();
                let mut elements = Vec::new();
                while self.kind() != RBracket {
                    elements.push(self.expr()?);
                    if !self.eat(Comma) {
                        break;
                    }
                }
                let end = self.expect(RBracket, "']' closing list literal")?;
                let elements = self.tree.list(&elements);
                return Ok(self.tree.expr(Expr::ListLit { elements }, t.span.to(end)));
            }
            LBrace => return self.block(),
            KwIf => return self.if_(),
            KwBy => return self.tactic_block(),
            KwCalc => return self.calc(),
            _ => return self.fail("P012", format!("Expected expression, found {}", self.found()), self.span()),
        };
        self.advance();
        Ok(self.tree.expr(e, t.span))
    }

    /// Words that begin a form of their own only before certain tokens.
    fn word_form(&mut self, t: Token) -> Res<Option<ExprId>> {
        let (one, two, three) = (self.ahead(1), self.ahead(2), self.ahead(3));
        Ok(Some(match t.value {
            sym::AND if one.kind == LParen => {
                self.advance();
                self.select(sym::AND, sym::INTRO, t.span)
            }
            sym::JOB if one.kind == LBrace => {
                self.advance();
                self.job(t.span)?
            }
            sym::PARALLEL if one.kind == Dot && (two.is(sym::DYNAMIC) || two.is(sym::POOLED) || two.is(sym::GROUP)) => self.group_call()?,
            sym::PARALLEL
                if (one.kind == LParen && two.kind == Ident && three.kind == Eq)
                    || (one.kind == Dot && three.kind == LParen && (two.is(sym::MAP) || two.is(sym::CHECKED))) =>
            {
                self.parallel_call()?
            }
            sym::PARALLEL if one.is(sym::IN) || (one.is(sym::CHECKED) && two.is(sym::IN)) => self.named_tasks()?,
            sym::DO if one.kind == LBrace => self.do_block()?,
            sym::VERIFY if one.kind == LBrace => self.verify_block()?,
            _ => return Ok(None),
        }))
    }

    fn parenthesized(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        if self.kind() == RParen {
            let end = self.advance().span;
            let receiver = self.var(sym::UNIT, start);
            return Ok(self.tree.expr(Expr::Select { receiver, member: sym::MK }, start.to(end)));
        }
        let inner = self.expr()?;
        if self.kind() == Comma {
            let mut types = vec![inner];
            while self.eat(Comma) {
                types.push(self.expr()?);
            }
            self.expect(RParen, "')' after parameter types")?;
            self.expect(FatArrow, "'=>' after parameter types")?;
            let body = self.expr()?;
            let params: Vec<_> = types.iter().map(|t| ParamBinder::new(sym::WILD, Some(*t), self.at(*t))).collect();
            let params = self.tree.list(&params);
            return Ok(self.tree.expr(Expr::Arrow { params, body, pi: false }, start.to(self.at(body))));
        }
        let result = match self.optional_type()? {
            Some(ty) => self.tree.expr(Expr::Ascribe { expr: inner, ty }, start.to(self.at(ty))),
            None => inner,
        };
        self.expect(RParen, "')'")?;
        Ok(result)
    }

    fn if_(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        self.expect(LParen, "'(' after 'if'")?;
        let condition = self.expr()?;
        self.expect(RParen, "')' after if condition")?;
        let yes = self.expr()?;
        self.expect(KwElse, "'else'")?;
        let no = self.expr()?;
        Ok(self.tree.expr(Expr::If { condition, yes, no }, start.to(self.at(no))))
    }

    /// The parts of `s"..."`, which the lexer has found to be well formed.
    fn interpolated(&mut self, literal: Span) -> Res<ExprId> {
        let text = self.text.clone();
        let end = literal.end as usize - 1;
        let mut parts = Vec::new();
        let mut plain = String::new();
        let mut i = literal.start as usize + 2;
        while i < end {
            let c = text[i..].chars().next().expect("before the end");
            let after = text[i + c.len_utf8()..end].chars().next();
            i += c.len_utf8();
            match (c, after) {
                ('\\', Some(e)) => {
                    plain.extend(crate::lexer::unescape(e));
                    i += e.len_utf8();
                }
                ('$', Some('$')) => {
                    plain.push('$');
                    i += 1;
                }
                ('$', Some(n)) if n == '{' || n == '_' || crate::lexer::is_letter(n) => {
                    if !plain.is_empty() {
                        parts.push(Piece::Text(self.names.id(&std::mem::take(&mut plain))));
                    }
                    if n == '{' {
                        let from = i + 1;
                        let mut depth = 0;
                        let braces = text[i..end].bytes().position(|b| {
                            depth += (b == b'{') as i32 - (b == b'}') as i32;
                            depth == 0
                        });
                        i += braces.expect("closed") + 1;
                        parts.push(Piece::Value(self.inner(Span::new(from, i - 1)).map_err(|e| Box::new(Problem { span: literal, ..*e }))?));
                    } else {
                        let rest = &text[i..end];
                        let len = rest.find(|c| c != '_' && !crate::lexer::is_letter_or_digit(c)).unwrap_or(rest.len());
                        let name = self.names.id(&rest[..len]);
                        let name = self.scope.global(self.names, name);
                        parts.push(Piece::Value(self.var(name, literal)));
                        i += len;
                    }
                }
                _ => plain.push(c),
            }
        }
        if !plain.is_empty() {
            parts.push(Piece::Text(self.names.id(&plain)));
        }
        let parts = self.tree.list(&parts);
        Ok(self.tree.expr(Expr::InterpStr { parts }, literal))
    }

    /// The expression that fills a part of the file, on its own.
    fn inner(&mut self, part: Span) -> Res<ExprId> {
        let text = self.text.clone();
        let tokens = tokenize(self.names, &mut self.tree.bigs, self.file, &text, part)?;
        let tokens = self.scope.resolve(self.names, &tokens);
        let outer = (std::mem::replace(&mut self.tokens, tokens), self.position, self.job_start, self.do_depth);
        (self.position, self.job_start, self.do_depth) = (0, NONE, 0);
        let e = self.expr().and_then(|e| match self.kind() {
            Eof => Ok(e),
            _ => self.fail("P003", format!("Unexpected trailing token {}", self.found()), self.span()),
        });
        (self.tokens, self.position, self.job_start, self.do_depth) = outer;
        e
    }
}

/// `Or.Left` and `Or.Right` have other names inside.
fn or_constructor(member: Name) -> Name {
    match member {
        sym::LEFT => sym::INL,
        sym::RIGHT => sym::INR,
        other => other,
    }
}

/// The names that one block binds.
pub(crate) type Bound = Fast<Name, ()>;

/// Keeps `docs/REFERENCE.md` and the compiler in agreement.
#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// The cells of the table after the comment `table: name`, without its heading.
    fn rows(name: &str) -> Vec<Vec<String>> {
        let page = include_str!("../../../docs/REFERENCE.md");
        let table = page.split_once(&format!("<!-- table: {name} -->")).expect("a table").1;
        let rows = table.lines().skip(1).take_while(|l| l.starts_with('|')).skip(2);
        rows.map(|r| r.trim().trim_matches('|').split(" | ").map(|c| c.trim().replace("\\|", "|")).collect()).collect()
    }

    fn code(cell: &str) -> impl Iterator<Item = &str> {
        cell.split('`').skip(1).step_by(2)
    }

    fn words(table: &str, column: usize) -> BTreeSet<String> {
        rows(table).iter().flat_map(|r| code(&r[column]).map(str::to_owned).collect::<Vec<_>>()).collect()
    }

    /// The words in the patterns of the `match` that ends with `end`.
    fn patterns(source: &str, start: &str, end: &str) -> BTreeSet<String> {
        let part = source.split_once(start).expect("the start").1.split_once(end).expect("the end").0;
        let arms = part.lines().filter(|l| l.starts_with("            \"")).filter_map(|l| l.split_once('=')).map(|l| l.0);
        arms.flat_map(|p| p.split('"').skip(1).step_by(2)).map(str::to_owned).collect()
    }

    #[test]
    fn the_reference_has_the_words_of_the_grammar() {
        let keywords = sym::WORDS[..sym::KEYWORDS.len()].iter().map(|w| w.to_string()).collect();
        assert_eq!(words("reserved", 1), keywords);
        let annotations: BTreeSet<_> = words("annotations", 0).iter().map(|a| a[1..].split('(').next().unwrap().to_owned()).collect();
        assert_eq!(annotations, ANNOTATIONS.map(str::to_owned).into());
        let tactics = include_str!("tactics.rs");
        let mut known = patterns(tactics, "Option<Tactic>", "=> return None");
        known.extend(patterns(tactics, "fn named_tactic", "Unknown tactic"));
        assert_eq!(words("tactics", 1), known);
        let directives: BTreeSet<_> = words("directives", 0).iter().map(|d| d[1..].split(' ').next().unwrap().to_owned()).collect();
        assert_eq!(directives, patterns(include_str!("../../elab/src/check.rs"), "fn directive", "Unknown directive"));
    }

    #[test]
    fn the_reference_has_the_levels_of_the_operators() {
        let mut written = 0;
        for row in rows("operators") {
            for op in code(&row[1]) {
                let mut names = crate::Session::default().names;
                let tokens = crate::lexer::tokenize(&mut names, &mut vec![], 0, op, Span::new(0, op.len())).ok().expect("a token");
                let found = binding(tokens[0]).expect("an operator");
                let side = match found.side {
                    Side::Left => "left",
                    Side::Right => "right",
                    Side::Neither => "none",
                };
                assert_eq!((found.power.to_string().as_str(), side), (row[0].as_str(), row[2].as_str()), "{op}");
                written += 1;
            }
        }
        let source = include_str!("parser.rs").split_once("fn binding").unwrap().1.split_once("_ => None").unwrap().0;
        // `and` and `or` are described below the table.
        assert_eq!(written + 2, source.matches("=> op(").count() + source.matches("Some(Binding").count() - 1);
    }
}
