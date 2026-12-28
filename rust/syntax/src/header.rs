//! What a file imports, declares and exports. Bodies and signatures are skipped, so this is quick.

use crate::lexer::{Kind, Token, tokenize};
use crate::source::{FileId, Problem, Session, Span};
use crate::{Fast, Name, Res, sym};
use Kind::*;
use num_bigint::BigInt;

#[derive(Clone, Debug)]
pub struct Import {
    /// `Table`, or `csvkit.Table` for a module of a package.
    pub module: Name,
    /// The selected names, if the import lists them.
    pub only: Option<Vec<Name>>,
    pub alias: Option<Name>,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Header {
    pub module: Name,
    pub imports: Vec<Import>,
    pub declarations: Vec<Name>,
    /// The declarations with `export`.
    pub exports: Fast<Name, ()>,
    /// `export { a, b }`
    pub reexports: Vec<(Name, Span)>,
}

impl Header {
    /// The declarations that other files can name.
    pub fn offered(&self) -> impl Iterator<Item = Name> + '_ {
        self.declarations.iter().copied().filter(|n| self.exports.contains_key(n))
    }
}

/// The tokens of a file and what its header says.
pub struct Scanned {
    /// Empty if the header was known before. Each file has at least the token for its end.
    pub tokens: Vec<Token>,
    pub bigs: Vec<BigInt>,
    pub header: Header,
}

pub fn read(session: &mut Session, file: FileId) -> Result<Scanned, Box<Problem>> {
    let text = session.sources[file as usize].text.clone();
    let mut bigs = Vec::new();
    let tokens = tokenize(&mut session.names, &mut bigs, file, &text, Span::new(0, text.len()))?;
    let header = scan(session, file, &tokens)?;
    Ok(Scanned { tokens, bigs, header })
}

/// Lowercase, so that `csvkit.Table` differs from a selected name such as `List.map`.
pub fn valid_package(name: &str) -> bool {
    name.len() <= 64
        && name.starts_with(|c: char| c.is_ascii_lowercase())
        && name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// Whether `first.second` after `import` names a module of a package.
pub(crate) fn packaged(first: &str, second: &str) -> bool {
    valid_package(first) && second.starts_with(char::is_uppercase)
}

/// The name of a module by its file.
pub fn stem(path: &str) -> &str {
    let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
    name.strip_suffix(".taut").unwrap_or(name)
}

struct Scan<'a> {
    session: &'a mut Session,
    file: FileId,
    tokens: &'a [Token],
    /// The closing delimiter of each opening one, or 0.
    close: Vec<u32>,
    header: Header,
}

fn scan(session: &mut Session, file: FileId, tokens: &[Token]) -> Res<Header> {
    let stem = stem(&session.sources[file as usize].path).to_owned();
    let module = session.names.id(&stem);
    let mut s = Scan { session, file, tokens, close: vec![0; tokens.len()], header: Header { module, ..Default::default() } };
    s.delimiters()?;
    s.range(0, tokens.len() - 1)?;
    let h = &s.header;
    for imp in &h.imports {
        let Some(alias) = imp.alias else { continue };
        let taken = h.declarations.contains(&alias)
            || alias == h.module
            || h.imports.iter().any(|o| o.alias == Some(alias) && o.module != imp.module);
        if taken {
            let message = format!("The import alias '{}' already names something else in this file", s.session.names.get(alias));
            return Err(s.problem("P097", message, imp.span));
        }
    }
    Ok(s.header)
}

impl Scan<'_> {
    fn token(&self, i: usize) -> Token {
        self.tokens[i.min(self.tokens.len() - 1)]
    }
    fn kind(&self, i: usize) -> Kind {
        self.token(i).kind
    }
    fn is(&self, i: usize, word: Name) -> bool {
        self.token(i).is(word)
    }
    fn problem(&self, code: &'static str, message: impl Into<String>, span: Span) -> Box<Problem> {
        Box::new(Problem { code, message: message.into(), file: self.file, span, hint: None, warning: false })
    }
    fn error<T>(&self, i: usize, code: &'static str, message: impl Into<String>) -> Res<T> {
        Err(self.problem(code, message, self.token(i).span))
    }
    fn name(&self, i: usize) -> Res<Name> {
        if self.kind(i) == Ident { Ok(self.token(i).value) } else { self.error(i, "P083", "Expected an identifier") }
    }

    fn delimiters(&mut self) -> Res<()> {
        let mut open: Vec<(usize, Kind)> = Vec::new();
        for (i, t) in self.tokens.iter().enumerate() {
            match t.kind {
                LParen => open.push((i, RParen)),
                LBracket => open.push((i, RBracket)),
                LBrace => open.push((i, RBrace)),
                RParen | RBracket | RBrace => match open.pop() {
                    Some((from, kind)) if kind == t.kind => self.close[from] = i as u32,
                    _ => return self.error(i, "P001", "Unmatched closing delimiter"),
                },
                _ => (),
            }
        }
        match open.last() {
            Some((i, kind)) => self.error(*i, "P001", format!("Unclosed delimiter, expected {kind:?}")),
            None => Ok(()),
        }
    }

    fn closing(&self, i: usize) -> usize {
        self.close[i] as usize
    }

    fn range(&mut self, from: usize, until: usize) -> Res<()> {
        let mut i = from;
        while i < until {
            let (t, next) = (self.token(i), self.kind(i + 1));
            i = match t.kind {
                Ident if t.is(sym::MODULE) && next == Ident && self.kind(i + 2) == LBrace => {
                    return self.error(i, "P090", "The 'module' declaration was removed. Replace 'module' with 'object'.");
                }
                KwObject if self.kind(i + 2) == LBrace => {
                    self.header.module = self.name(i + 1)?;
                    self.range(i + 3, self.closing(i + 2))?;
                    self.closing(i + 2) + 1
                }
                KwMutual if next == LBrace => {
                    self.range(i + 2, self.closing(i + 1))?;
                    self.closing(i + 1) + 1
                }
                KwImport => self.import(i)?,
                Ident if (t.is(sym::PREFIX) || t.is(sym::INFIX)) && next == LParen && self.kind(self.closing(i + 1) + 1) == KwDef => {
                    let message = "A file cannot declare operators. Write a function, and call it as f(a, b) or, with '@method(f)', as a.f(b). \
                        '@method(plus)' makes '+' work for its type, and minus, times, div and mod do the same for '-', '*', '/' and '%'";
                    return self.error(i, "P083", message);
                }
                KwEnum | KwClass | KwDef | KwProperty | KwSpec | KwVal | KwAxiom if next == Ident => self.declared(i),
                Ident if matches!(t.value, sym::MACHINE | sym::TRAIT | sym::GIVEN) && next == Ident => self.declared(i),
                Ident if t.is(sym::EXPORT) && next == LBrace => {
                    for j in i + 2..self.closing(i + 1) {
                        if self.kind(j) != Comma {
                            let name = self.name(j)?;
                            self.header.reexports.push((name, self.token(j).span));
                        }
                    }
                    self.closing(i + 1) + 1
                }
                Ident if t.is(sym::FOREIGN) && next == StrLit && self.is(i + 2, sym::TYPE) => {
                    let name = self.name(i + 3)?;
                    self.declare(name, i > 0 && self.is(i - 1, sym::EXPORT));
                    i + 4
                }
                _ => self.closing(i).max(i) + 1,
            };
        }
        Ok(())
    }

    /// A declaration whose word is token `i`.
    fn declared(&mut self, i: usize) -> usize {
        // `partial`, `case` or `foreign "library"` may stand between `export` and the declaration.
        let skipped = match i.checked_sub(1).map(|j| self.kind(j)) {
            Some(KwPartial | KwCase) => 1,
            Some(StrLit) if i >= 2 && self.is(i - 2, sym::FOREIGN) => 2,
            _ => 0,
        };
        let exported = i > skipped && self.is(i - skipped - 1, sym::EXPORT);
        self.declare(self.token(i + 1).value, exported);
        i + 2
    }

    fn declare(&mut self, name: Name, exported: bool) {
        if exported {
            self.header.exports.insert(name, ());
        }
        self.header.declarations.push(name);
    }

    /// Returns the place after the import.
    fn import(&mut self, start: usize) -> Res<usize> {
        let mut i = start + 2;
        let mut module = self.name(start + 1)?;
        let names = &mut self.session.names;
        let second = self.tokens[(i + 1).min(self.tokens.len() - 1)];
        if self.tokens[i.min(self.tokens.len() - 1)].kind == Dot && second.kind == Ident && packaged(names.get(module), names.get(second.value)) {
            module = names.id(&format!("{}.{}", names.get(module), names.get(second.value)));
            i += 2;
        }
        let mut alias = None;
        let mut only = None;
        if self.is(i, sym::AS) {
            let name = self.token(i + 1);
            if name.kind != Ident || !self.session.names.get(name.value).starts_with(char::is_uppercase) {
                return self.error(i + 1, "P006", "Expected a capitalized name after 'as'");
            }
            alias = Some(name.value);
            i += 2;
        } else if self.kind(i) == Dot {
            i += 1;
            match self.kind(i) {
                Star => (),
                Ident => only = Some(vec![self.token(i).value]),
                LBrace => {
                    let stop = self.closing(i);
                    let mut names = Vec::new();
                    i += 1;
                    while i < stop {
                        names.push(self.name(i)?);
                        i += 1;
                        if self.kind(i) == Comma {
                            i += 1;
                        } else if i < stop {
                            return self.error(i, "P006", "Expected ',' in import");
                        }
                    }
                    i = stop;
                    only = Some(names);
                }
                _ => return self.error(i, "P006", "Expected import selector"),
            }
            i += 1;
        }
        self.header.imports.push(Import { module, only, alias, span: self.token(start).span });
        Ok(i)
    }
}
