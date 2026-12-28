//! Names that the standard library has changed, where a file still uses them.

use crate::lexer::{Kind, Token, tokenize};
use crate::modules::Module;
use crate::source::{Problem, Session, Span};
use crate::{Fast, Name};

impl Module {
    /// The uses in source order, with the present names.
    pub fn outdated(&self, session: &mut Session) -> Vec<(Token, Name)> {
        let former = &self.scope.former;
        if former.is_empty() {
            return vec![];
        }
        let now = |t: &Token| if t.kind == Kind::Ident { former.get(&t.value).map(|n| (*t, *n)) } else { None };
        let mut used = |session: &mut Session, tokens: &[Token]| -> Vec<(Token, Name)> {
            self.scope.resolve(&mut session.names, tokens).iter().filter_map(now).filter(|(t, name)| t.global == *name).collect()
        };
        let tokens = &self.scanned.tokens;
        let mut found = used(session, tokens);
        for (i, token) in tokens.iter().enumerate() {
            match token.kind {
                // The parser reads the names of an import as they are written.
                Kind::KwImport => {
                    let one = tokens.get(i + 2).filter(|t| t.kind == Kind::Dot).and_then(|_| tokens.get(i + 3));
                    found.extend(tokens.get(i + 1).into_iter().chain(one).filter_map(now));
                }
                Kind::InterpStr => {
                    for part in self.interpolated(session, token.span) {
                        found.extend(used(session, &part));
                    }
                }
                _ => (),
            }
        }
        found.sort_by_key(|(t, _)| t.span.start);
        found.dedup_by_key(|(t, _)| t.span.start);
        found
    }

    /// The tokens of each `${...}` in a string.
    pub fn interpolated(&self, session: &mut Session, string: Span) -> Vec<Vec<Token>> {
        let text = session.sources[self.file as usize].text.clone();
        let bytes = text.as_bytes();
        let (mut at, end) = (string.start as usize, string.end as usize);
        let mut found = vec![];
        while at < end {
            if bytes[at] == b'\\' || bytes[at..].starts_with(b"$$") {
                at += 2;
            } else if bytes[at..].starts_with(b"${") {
                let from = at + 2;
                let mut depth = 1;
                at = from;
                while at < end && depth > 0 {
                    depth += (bytes[at] == b'{') as i32 - (bytes[at] == b'}') as i32;
                    at += 1;
                }
                let part = Span::new(from, (at - 1).max(from));
                found.extend(tokenize(&mut session.names, &mut vec![], self.file, &text, part).ok());
            } else {
                at += 1;
            }
        }
        found
    }

    /// One warning for each former name, at its first use.
    pub fn warnings(&self, session: &mut Session) -> Vec<Problem> {
        let mut uses: Vec<(Token, Name, u32)> = vec![];
        let mut places: Fast<Name, usize> = Fast::default();
        for (token, now) in self.outdated(session) {
            let i = *places.entry(token.value).or_insert(uses.len());
            if i == uses.len() {
                uses.push((token, now, 0));
            }
            uses[i].2 += 1;
        }
        let text = &session.sources[self.file as usize].text;
        let warning = |(token, now, count): (Token, Name, u32)| {
            let (Span { start, end }, now) = (token.span, session.names.get(now));
            let old = &text[start as usize..end as usize];
            let more = if count == 1 { String::new() } else { format!(" The file uses the old name {count} times.") };
            Problem {
                code: "W002",
                message: format!("'{old}' is now called '{now}'"),
                file: self.file,
                span: token.span,
                hint: Some(format!("Write '{now}'.{more} A later version removes the old name")),
                warning: true,
            }
        };
        uses.into_iter().map(warning).collect()
    }
}
