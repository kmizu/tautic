//! Tokens. White space and line breaks only separate them.

use crate::sym;
use crate::{FileId, Name, Names, Problem, Res, Span};
use num_bigint::BigInt;
use unicode_properties::{GeneralCategoryGroup, UnicodeGeneralCategory};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    KwObject, KwImport, KwEnum, KwCase, KwClass, KwDef, KwPartial, KwMutual, KwTerminationBy, KwDecreasingBy,
    KwVal, KwProperty, KwSpec, KwAxiom, KwMatch, KwIf, KwElse, KwBy, KwCalc, KwForall, KwExists, KwReturning,
    KwSorry, KwTrue, KwFalse, KwProp, KwType,
    /// `value` is the name as it is written.
    Ident,
    /// `Type1`. `value` is the level.
    TypeLevel,
    /// Digits that fit into 31 bits. `value` is the number.
    IntLit,
    /// Other digits without a suffix. `value` is the place in `bigs`.
    LargeLit,
    /// Digits with `z`. `value` is the place in `bigs`.
    ZLit,
    /// `1.25`. In `bigs`, at `value`, are 125 and -2, the power of ten.
    FloatLit,
    /// `value` is the content as a name.
    StrLit,
    /// `s"..."`. The parser reads its parts from the source.
    InterpStr,
    /// `?` or `?name`. `value` is the name or `NONE`.
    Hole,
    /// `#check`, with the name in `value`.
    Directive,
    /// `@simp`, with the name in `value`.
    Annotation,
    LParen, RParen, LBrace, RBrace, LBracket, RBracket, Comma, Semi, Dot, Colon, Underscore,
    FatArrow, ThinArrow, LeftArrow, Eq, EqEqEq, BangEqEq, EqEq, BangEq, LtEq, Lt, GtEq, Gt, LogicAnd, LogicOr,
    AmpAmp, PipePipe, PipeGt, Pipe, SeqAll, ColonColon, PlusPlus, Plus, Minus, Star, Slash, Percent, Bang, Tilde,
    Eof,
}

pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: Kind,
    /// Whether a line break comes before it.
    pub first: bool,
    pub value: u32,
    /// The global name of an identifier. It is `value`, unless the file spells the name differently.
    pub global: Name,
    pub span: Span,
}

impl Token {
    pub fn is(&self, word: Name) -> bool {
        self.kind == Kind::Ident && self.value == word
    }
}

pub(crate) fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || (!c.is_ascii() && c.general_category_group() == GeneralCategoryGroup::Letter)
}

pub(crate) fn is_letter_or_digit(c: char) -> bool {
    use unicode_properties::GeneralCategory::DecimalNumber;
    c.is_ascii_alphanumeric() || (!c.is_ascii() && (is_letter(c) || c.general_category() == DecimalNumber))
}

struct Lexer<'a> {
    names: &'a mut Names,
    bigs: &'a mut Vec<BigInt>,
    file: FileId,
    text: &'a str,
    /// The part of `text` up to the end of what is read.
    bytes: &'a [u8],
    at: usize,
    tokens: Vec<Token>,
}

/// The tokens of a part of a file, with `Eof` as the last one.
pub fn tokenize(names: &mut Names, bigs: &mut Vec<BigInt>, file: FileId, text: &str, part: Span) -> Res<Vec<Token>> {
    let (from, to) = (part.start as usize, part.end as usize);
    let tokens = Vec::with_capacity((to - from) / 4 + 1);
    let mut lexer = Lexer { names, bigs, file, text, bytes: &text.as_bytes()[..to], at: from, tokens };
    lexer.run()?;
    Ok(lexer.tokens)
}

impl Lexer<'_> {
    fn peek(&self, n: usize) -> u8 {
        self.bytes.get(self.at + n).copied().unwrap_or(0)
    }

    fn char_at(&self, at: usize) -> Option<char> {
        self.text[at..self.bytes.len()].chars().next()
    }

    #[cold]
    fn fail<T>(&self, code: &'static str, message: impl Into<String>, from: usize) -> Res<T> {
        let span = Span::new(from, self.at);
        Err(Box::new(Problem { code, message: message.into(), file: self.file, span, hint: None, warning: false }))
    }

    fn run(&mut self) -> Res<()> {
        loop {
            let first = self.skip()?;
            let from = self.at;
            let (kind, value) = if from >= self.bytes.len() { (Kind::Eof, 0) } else { self.next()? };
            self.tokens.push(Token { kind, first, value, global: value, span: Span::new(from, self.at) });
            if kind == Kind::Eof {
                return Ok(());
            }
        }
    }

    /// Skips white space and comments, and tells whether a line ended.
    fn skip(&mut self) -> Res<bool> {
        let mut line = false;
        loop {
            match self.peek(0) {
                b' ' | b'\t' | b'\r' => self.at += 1,
                b'\n' => {
                    line = true;
                    self.at += 1;
                }
                b'/' if self.peek(1) == b'/' => {
                    let rest = &self.bytes[self.at..];
                    self.at += rest.iter().position(|b| *b == b'\n').unwrap_or(rest.len());
                }
                b'/' if self.peek(1) == b'*' => {
                    let from = self.at;
                    self.at += 2;
                    let mut depth = 1;
                    while depth > 0 {
                        if self.at >= self.bytes.len() {
                            return self.fail("L001", "Unterminated block comment", from);
                        }
                        match (self.peek(0), self.peek(1)) {
                            (b'/', b'*') => (depth, self.at) = (depth + 1, self.at + 2),
                            (b'*', b'/') => (depth, self.at) = (depth - 1, self.at + 2),
                            (b, _) => {
                                line |= b == b'\n';
                                self.at += 1;
                            }
                        }
                    }
                }
                _ => return Ok(line),
            }
        }
    }

    fn next(&mut self) -> Res<(Kind, u32)> {
        use Kind::*;
        let from = self.at;
        let b = self.peek(0);
        if b.is_ascii_alphabetic() || b == b'_' {
            return if b == b's' && self.peek(1) == b'"' { self.interpolated() } else { Ok(self.word()) };
        }
        if b.is_ascii_digit() {
            return Ok(self.number());
        }
        let (kind, len) = match (b, self.peek(1), self.peek(2)) {
            (b'(', ..) => (LParen, 1),
            (b')', ..) => (RParen, 1),
            (b'{', ..) => (LBrace, 1),
            (b'}', ..) => (RBrace, 1),
            (b'[', ..) => (LBracket, 1),
            (b']', ..) => (RBracket, 1),
            (b',', ..) => (Comma, 1),
            (b';', ..) => (Semi, 1),
            (b'.', ..) => (Dot, 1),
            (b'"', ..) => return self.string(),
            (b'<', b';', b'>') => (SeqAll, 3),
            (b'=', b'=', b'=') => (EqEqEq, 3),
            (b'!', b'=', b'=') => (BangEqEq, 3),
            (b'=', b'>', _) => (FatArrow, 2),
            (b'-', b'>', _) => (ThinArrow, 2),
            (b'<', b'-', _) => (LeftArrow, 2),
            (b'=', b'=', _) => (EqEq, 2),
            (b'!', b'=', _) => (BangEq, 2),
            (b'<', b'=', _) => (LtEq, 2),
            (b'>', b'=', _) => (GtEq, 2),
            (b'/', b'\\', _) => (LogicAnd, 2),
            (b'\\', b'/', _) => (LogicOr, 2),
            (b'&', b'&', _) => (AmpAmp, 2),
            (b'|', b'|', _) => (PipePipe, 2),
            (b'|', b'>', _) => (PipeGt, 2),
            (b':', b':', _) => (ColonColon, 2),
            (b'+', b'+', _) => (PlusPlus, 2),
            (b'|', ..) => (Pipe, 1),
            (b':', ..) => (Colon, 1),
            (b'=', ..) => (Eq, 1),
            (b'<', ..) => (Lt, 1),
            (b'>', ..) => (Gt, 1),
            (b'+', ..) => (Plus, 1),
            (b'-', ..) => (Minus, 1),
            (b'*', ..) => (Star, 1),
            (b'/', ..) => (Slash, 1),
            (b'%', ..) => (Percent, 1),
            (b'!', ..) => (Bang, 1),
            (b'~', ..) => (Tilde, 1),
            (b'?' | b'#' | b'@', ..) => {
                self.at += 1;
                let named = self.char_at(self.at).is_some_and(|c| c == '_' || is_letter(c));
                if !named && b != b'?' {
                    return self.fail("P089", format!("Unknown operator '{}'", b as char), from);
                }
                let value = if named { self.identifier() } else { NONE };
                return Ok((if b == b'?' { Hole } else if b == b'#' { Directive } else { Annotation }, value));
            }
            _ => return self.other(),
        };
        self.at += len;
        Ok((kind, 0))
    }

    /// Reads letters, digits, `_` and `'`.
    fn identifier(&mut self) -> Name {
        let from = self.at;
        loop {
            let b = self.peek(0);
            if b.is_ascii_alphanumeric() || b == b'_' || b == b'\'' {
                self.at += 1;
            } else if b < 128 {
                break;
            } else {
                match self.char_at(self.at) {
                    Some(c) if is_letter_or_digit(c) => self.at += c.len_utf8(),
                    _ => break,
                }
            }
        }
        self.names.id(&self.text[from..self.at])
    }

    fn word(&mut self) -> (Kind, u32) {
        let from = self.at;
        let name = self.identifier();
        if let Some(&keyword) = sym::KEYWORDS.get(name as usize) {
            return (keyword, 0);
        }
        if name == sym::WILD {
            return (Kind::Underscore, 0);
        }
        let level = self.text[from..self.at].strip_prefix("Type").filter(|n| n.bytes().all(|b| b.is_ascii_digit()));
        match level.and_then(|n| n.parse::<i32>().ok()) {
            Some(level) => (Kind::TypeLevel, level as u32),
            None => (Kind::Ident, name),
        }
    }

    fn digits(&mut self, into: &mut String) {
        while self.peek(0).is_ascii_digit() || self.peek(0) == b'_' {
            if self.peek(0) != b'_' {
                into.push(self.peek(0) as char);
            }
            self.at += 1;
        }
    }

    fn big(&mut self, n: BigInt) -> u32 {
        self.bigs.push(n);
        self.bigs.len() as u32 - 1
    }

    fn number(&mut self) -> (Kind, u32) {
        let mut digits = String::new();
        self.digits(&mut digits);
        let parse = |digits: &str| digits.parse::<BigInt>().expect("only digits");
        if self.peek(0) == b'.' && self.peek(1).is_ascii_digit() {
            self.at += 1;
            let whole = digits.len();
            self.digits(&mut digits);
            let mut power = whole as i64 - digits.len() as i64;
            let sign = matches!(self.peek(1), b'+' | b'-') as usize;
            if self.peek(0) == b'e' && self.peek(1 + sign).is_ascii_digit() {
                let negative = self.peek(1) == b'-';
                self.at += 1 + sign;
                let from = self.at;
                while self.peek(0).is_ascii_digit() {
                    self.at += 1;
                }
                let n = self.text[from..self.at].parse::<i64>().unwrap_or(i64::MAX).min(100_000);
                power += if negative { -n } else { n };
            }
            let at = self.big(parse(&digits));
            self.big(power.into());
            return (Kind::FloatLit, at);
        }
        let ends = |c: Option<char>| !c.is_some_and(|c| c == '_' || c == '\'' || is_letter_or_digit(c));
        if matches!(self.peek(0), b'z' | b'Z') && ends(self.char_at(self.at + 1)) {
            self.at += 1;
            return (Kind::ZLit, self.big(parse(&digits)));
        }
        match digits.parse::<i32>() {
            Ok(n) => (Kind::IntLit, n as u32),
            Err(_) => (Kind::LargeLit, self.big(parse(&digits))),
        }
    }

    /// Moves over the character after a backslash and returns what the two stand for.
    fn escape(&mut self, from: usize, dollar: bool, what: &str) -> Res<char> {
        let Some(c) = self.char_at(self.at) else {
            return self.fail("L006", format!("Unterminated escape sequence in {what}"), from);
        };
        self.at += c.len_utf8();
        match unescape(c) {
            Some('$') if !dollar => self.fail("L006", "Unknown string escape '\\$'", from),
            Some(c) => Ok(c),
            None => self.fail("L006", format!("Unknown string escape '\\{c}'"), from),
        }
    }

    fn string(&mut self) -> Res<(Kind, u32)> {
        let from = self.at;
        self.at += 1;
        let mut done = String::new();
        let mut rest = self.at;
        loop {
            let b = self.peek(0);
            let ended = self.at >= self.bytes.len();
            self.at += !ended as usize;
            match b {
                _ if ended => return self.fail("L006", "Unterminated string literal", from),
                b'\n' => return self.fail("L006", "Unterminated string literal", from),
                b'"' => break,
                b'\\' => {
                    done.push_str(&self.text[rest..self.at - 1]);
                    done.push(self.escape(from, false, "string literal")?);
                    rest = self.at;
                }
                _ => (),
            }
        }
        let last = &self.text[rest..self.at - 1];
        let content = if done.is_empty() { self.names.id(last) } else { self.names.id(&(done + last)) };
        Ok((Kind::StrLit, content))
    }

    /// Finds the end of `s"..."`. Quotes inside `${...}` do not end it.
    fn interpolated(&mut self) -> Res<(Kind, u32)> {
        let from = self.at;
        self.at += 2;
        let mut depth = 0;
        loop {
            let b = self.peek(0);
            if self.at >= self.bytes.len() {
                return self.fail("L006", "Unterminated interpolated string literal", from);
            }
            self.at += 1;
            match b {
                b'{' if depth > 0 => depth += 1,
                b'}' if depth > 0 => depth -= 1,
                _ if depth > 0 => (),
                b'"' => return Ok((Kind::InterpStr, 0)),
                b'\n' => return self.fail("L006", "Unterminated interpolated string literal", from),
                b'\\' => {
                    self.escape(from, true, "interpolated string")?;
                }
                b'$' if self.peek(0) == b'$' => self.at += 1,
                b'$' if self.peek(0) == b'{' => {
                    self.at += 1;
                    depth = 1;
                }
                _ => (),
            }
        }
    }

    /// Symbols such as `∧`, words in other scripts, and everything that starts no token.
    fn other(&mut self) -> Res<(Kind, u32)> {
        use Kind::*;
        let from = self.at;
        let c = self.char_at(from).expect("not at the end");
        if is_letter(c) {
            return Ok(self.word());
        }
        self.at += c.len_utf8();
        Ok(match c {
            '∧' => (Ident, sym::AND_WORD),
            '∨' => (Ident, sym::OR_WORD),
            '¬' => (Ident, sym::NOT_WORD),
            '∀' => (KwForall, 0),
            '∃' => (KwExists, 0),
            '→' => (FatArrow, 0),
            '≤' => (LtEq, 0),
            '≥' => (GtEq, 0),
            '≠' => (BangEqEq, 0),
            _ if "$&^\\".contains(c) || (!c.is_ascii() && c.general_category_group() == GeneralCategoryGroup::Symbol) => {
                return self.fail("P089", format!("Unknown operator '{c}'"), from);
            }
            _ => return self.fail("L005", format!("Unexpected character '{c}'"), from),
        })
    }
}

/// What a backslash and `c` stand for.
pub(crate) fn unescape(c: char) -> Option<char> {
    Some(match c {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '\\' | '"' | '$' => c,
        _ => return None,
    })
}
