//! Names that one file spells differently from the global environment.
//!
//! A declaration without `export` in an imported file, and each declaration of a package, gets a global name that no
//! source text can spell. Other files neither collide with it nor see it unless they import it.

use crate::lexer::{Kind, Token};
use crate::{Fast, Name, Names};
use Kind::*;
use std::borrow::Cow;

const HIDDEN: &str = "$private$";
const PACKAGED: &str = "$pkg$";
pub const OWN: &str = "$own$";

/// The names that a module declares, with their global names.
#[derive(Clone, Debug, Default)]
pub struct Members {
    pub key: Name,
    pub names: Fast<Name, Name>,
}

#[derive(Clone, Debug, Default)]
pub struct Scope {
    /// Other spellings of a module.
    pub aliases: Fast<Name, Name>,
    /// The package of the file, or the empty name.
    pub package: String,
    /// The global name of each visible name that differs from its spelling.
    pub renames: Fast<Name, Name>,
    /// The same for the names after `Module.`.
    pub members: Fast<Name, Members>,
    /// Names that several opened modules declare, with these modules.
    pub clashes: Fast<Name, Vec<Name>>,
    /// Names that the library has changed, with the present ones, except where the file means something else.
    pub former: Fast<Name, Name>,
    /// The global names of the declarations that only this file can name.
    pub unexported: Fast<Name, ()>,
    /// Names of the loaded modules that the file did not import, with what to write.
    pub unopened: Fast<Name, String>,
}

/// Also finds the definitions generated for a contract, a measure or a machine, such as `total_ensures`.
fn lookup(renames: &Fast<Name, Name>, names: &mut Names, name: Name) -> Option<Name> {
    if renames.is_empty() {
        return None;
    }
    if let Some(&global) = renames.get(&name) {
        return Some(global);
    }
    let text = names.get(name);
    let upper = text.starts_with(char::is_uppercase);
    let found = text.rmatch_indices('_').filter(|(i, _)| *i > 0).find_map(|(i, _)| {
        let rest = &text[i..];
        let global = renames.get(&names.find(&text[..i])?)?;
        (upper || rest == "_wf" || rest.starts_with("_ensures")).then(|| format!("{}{rest}", names.get(*global)))
    })?;
    Some(names.id(&found))
}

impl Scope {
    fn is_empty(&self) -> bool {
        self.aliases.is_empty() && self.renames.is_empty() && self.members.is_empty()
    }

    pub fn global(&self, names: &mut Names, name: Name) -> Name {
        lookup(&self.renames, names, name).unwrap_or(name)
    }

    /// Whether the file may name this global type without its module.
    pub fn sees(&self, names: &Names, name: Name) -> bool {
        !is_local(names.get(name)) || self.renames.values().any(|g| *g == name)
    }

    /// Whether an editor can suggest this global name to the file.
    pub fn offers(&self, names: &Names, name: Name) -> bool {
        self.sees(names, name) && !self.unopened.contains_key(&name)
    }

    /// The tokens with the global names of identifiers.
    pub fn resolve(&self, names: &mut Names, tokens: &[Token]) -> Vec<Token> {
        let mut out = tokens.to_vec();
        if self.is_empty() {
            return out;
        }
        let kind = |i: usize| tokens.get(i).map_or(Eof, |t| t.kind);
        // `usize::MAX`, before the first token, is `Eof` too.
        let before = |i: usize| kind(i.wrapping_sub(1));
        let fields = if self.renames.is_empty() { vec![] } else { fields(tokens) };
        let mut fields = fields.into_iter().peekable();
        // The name after `Module.`, which was found together with the module.
        let mut member = None;
        for i in 0..tokens.len() {
            let is_field = fields.next_if_eq(&i).is_some();
            if kind(i) != Ident {
                continue;
            }
            let name = tokens[i].value;
            let own = member.take_if(|(at, _)| *at == i).map(|(_, global)| global);
            let mut found = None;
            if !matches!(before(i), Dot | KwImport) && kind(i + 1) == Dot && kind(i + 2) == Ident
                && let Some(m) = self.members.get(&name)
                && let Some(global) = lookup(&m.names, names, tokens[i + 2].value)
            {
                member = Some((i + 2, global));
                found = Some(m.key);
            }
            let own_constructor = before(i) == KwCase && kind(i + 1) != Dot && self.former.contains_key(&name);
            let global = if is_field || own_constructor {
                None
            } else if let Some(global) = found.or(own) {
                Some(global)
            } else if let Some(alias) = self.aliases.get(&name).filter(|_| before(i) != Dot && kind(i + 1) == Dot) {
                Some(*alias)
            } else if (before(i) != Dot || kind(i + 1) == LParen) && !matches!(before(i), KwImport | KwObject) {
                // `x.size` may be a field of an imported type. `x.size(y)` calls a function.
                lookup(&self.renames, names, name)
            } else {
                None
            };
            out[i].global = global.unwrap_or(name);
        }
        out
    }
}

/// The places of the fields of constructors, which belong to their type and not to the module, in order.
fn fields(tokens: &[Token]) -> Vec<usize> {
    let kind = |i: usize| tokens.get(i).map_or(Eof, |t| t.kind);
    // The place after the delimiter that closes the one at `i`.
    let after = |mut i: usize, open: Kind, close: Kind| {
        let mut depth = 0;
        loop {
            depth += (kind(i) == open) as i32 - (kind(i) == close) as i32;
            i += 1;
            if depth <= 0 || kind(i) == Eof {
                return i;
            }
        }
    };
    let mut found = Vec::new();
    for i in 0..tokens.len() {
        if !matches!(kind(i), KwClass | KwCase) || kind(i + 1) != Ident {
            continue;
        }
        let mut from = i + 2;
        if kind(from) == LBracket {
            from = after(from, LBracket, RBracket);
        }
        if kind(from) != LParen {
            continue;
        }
        let part = from..after(from, LParen, RParen);
        let mut level = 0;
        let mut own: Vec<Name> = Vec::new();
        for k in part.clone() {
            match kind(k) {
                LParen | LBracket | LBrace => level += 1,
                RParen | RBracket | RBrace => level -= 1,
                Ident if level == 1 && kind(k + 1) == Colon => own.push(tokens[k].value),
                _ => (),
            }
        }
        found.extend(part.filter(|k| kind(*k) == Ident && own.contains(&tokens[*k].value) && kind(k - 1) != Dot));
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The global name of a declaration that only its file can name.
pub fn hide(name: &str, package: &str, module: &str) -> String {
    let owner = if package.is_empty() { module.to_owned() } else { format!("{package}__{module}") };
    let owner: String = owner.chars().map(|c| if crate::lexer::is_letter_or_digit(c) { c } else { '_' }).collect();
    format!("{name}{HIDDEN}{owner}")
}

/// The closing `$` keeps apart a suffix that the elaborator adds, as in `total_ensures`.
pub fn packaged(name: &str, package: &str) -> String {
    if package.is_empty() { name.to_owned() } else { format!("{name}{PACKAGED}{package}$") }
}

/// The global name of a project's declaration that the standard library also declares.
pub fn owned(name: &str) -> String {
    format!("{name}{OWN}")
}

/// These names in source spelling, in order. One that the library also declares says that it is the project's.
pub fn shown<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let mut all: Vec<String> = names.into_iter().map(|n| readable(&n.replace(OWN, " (of this project)")).into_owned()).collect();
    all.sort();
    all.dedup();
    all
}

/// Whether no source text spells the name.
pub fn is_local(name: &str) -> bool {
    name.contains(HIDDEN) || name.contains(PACKAGED)
}

/// Whether only its own file can name the declaration.
pub fn is_private(name: &str) -> bool {
    name.contains(HIDDEN)
}

/// The source spelling, also inside a longer text such as a goal.
pub fn readable(text: &str) -> Cow<'_, str> {
    if !text.contains('$') {
        return text.into();
    }
    let mut out = String::new();
    let mut rest = text;
    while let Some((at, marker)) = [HIDDEN, PACKAGED, OWN].iter().filter_map(|m| rest.find(m).map(|i| (i, *m))).min_by_key(|m| m.0) {
        out.push_str(&rest[..at]);
        rest = &rest[at + marker.len()..];
        if marker != OWN {
            rest = rest.trim_start_matches(|c| c == '_' || crate::lexer::is_letter_or_digit(c));
        }
        if marker == PACKAGED {
            rest = rest.strip_prefix('$').unwrap_or(rest);
        }
    }
    (out + rest).into()
}
