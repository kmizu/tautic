//! JSON, as the commands print it and as editors and AI tools send it.

use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    /// The fields in their order.
    Obj(Vec<(String, Json)>),
}

/// No number here is NaN, which JSON does not have.
impl Eq for Json {}

/// `obj! { "ok": true, "file": path }`
#[macro_export]
macro_rules! obj {
    ($($key:literal : $value:expr),* $(,)?) => {
        $crate::json::Json::Obj(vec![$(($key.to_owned(), $crate::json::Json::from($value))),*])
    };
}

impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}
impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Str(s.to_owned())
    }
}
impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Str(s)
    }
}
impl From<&String> for Json {
    fn from(s: &String) -> Json {
        Json::Str(s.clone())
    }
}
macro_rules! numbers {
    ($($t:ty)*) => { $(impl From<$t> for Json {
        fn from(n: $t) -> Json {
            Json::Num(n as f64)
        }
    })* };
}
numbers! { f64 i32 u32 i64 u64 usize }
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(items: Vec<T>) -> Json {
        items.into_iter().collect()
    }
}
/// `null` if there is nothing.
impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(item: Option<T>) -> Json {
        item.map_or(Json::Null, Into::into)
    }
}
impl<T: Into<Json>> FromIterator<T> for Json {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Json {
        Json::Arr(items.into_iter().map(Into::into).collect())
    }
}

/// A number as Java prints it: `0.95`, `1.0E-5`.
fn number(out: &mut String, n: f64) {
    let size = n.abs();
    let _ = if n.fract() == 0.0 && size <= i64::MAX as f64 {
        write!(out, "{}", n as i64)
    } else if !n.is_finite() || (1e-3..1e7).contains(&size) {
        write!(out, "{n}")
    } else {
        let text = format!("{n:E}");
        let (digits, power) = text.split_once('E').expect("an exponent");
        write!(out, "{digits}{}E{power}", if digits.contains('.') { "" } else { ".0" })
    };
}

fn string(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => _ = write!(out, "\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out.push('"');
}

impl Json {
    /// On one line.
    pub fn compact(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, None);
        out
    }

    /// With two spaces for each level.
    pub fn pretty(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, Some(0));
        out
    }

    fn write(&self, out: &mut String, depth: Option<usize>) {
        let line = |out: &mut String, more: usize| {
            if let Some(depth) = depth {
                out.push('\n');
                out.extend(std::iter::repeat_n("  ", depth + more));
            }
        };
        let inner = depth.map(|d| d + 1);
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => number(out, *n),
            Json::Str(s) => string(out, s),
            Json::Arr(items) if items.is_empty() => out.push_str("[]"),
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    line(out, 1);
                    item.write(out, inner);
                }
                line(out, 0);
                out.push(']');
            }
            Json::Obj(fields) if fields.is_empty() => out.push_str("{}"),
            Json::Obj(fields) => {
                out.push('{');
                for (i, (key, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    line(out, 1);
                    string(out, key);
                    out.push_str(if depth.is_some() { ": " } else { ":" });
                    value.write(out, inner);
                }
                line(out, 0);
                out.push('}');
            }
        }
    }

    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn str(&self) -> Option<&str> {
        if let Json::Str(s) = self { Some(s) } else { None }
    }
    pub fn int(&self) -> Option<i32> {
        if let Json::Num(n) = self { Some(*n as i32) } else { None }
    }
    pub fn bool(&self) -> Option<bool> {
        if let Json::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn arr(&self) -> Option<&[Json]> {
        if let Json::Arr(items) = self { Some(items) } else { None }
    }

    /// Adds a field at the end of an object.
    pub fn with(mut self, key: &str, value: impl Into<Json>) -> Json {
        if let Json::Obj(fields) = &mut self {
            fields.push((key.to_owned(), value.into()));
        }
        self
    }

    pub fn parse(text: &str) -> Result<Json, String> {
        let mut p = Parser { text, at: 0 };
        let value = p.value(0)?;
        p.space();
        if p.at < text.len() { Err(format!("Trailing characters at offset {}", p.offset())) } else { Ok(value) }
    }
}

/// Deeper input is refused, so that a message cannot exhaust the stack.
const DEPTH: usize = 1000;

struct Parser<'a> {
    text: &'a str,
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }
    /// In UTF-16 units, like all offsets that are shown.
    fn offset(&self) -> usize {
        self.text[..self.at].encode_utf16().count()
    }
    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }
    fn eat(&mut self, b: u8) -> bool {
        let found = self.peek() == Some(b);
        self.at += found as usize;
        found
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > DEPTH {
            return Err(format!("More than {DEPTH} levels at offset {}", self.offset()));
        }
        self.space();
        let Some(first) = self.peek() else { return Err("Unexpected end of JSON input".into()) };
        match first {
            b'{' => {
                let fields = self.items(b'}', |p| {
                    p.space();
                    let key = p.string()?;
                    p.space();
                    if !p.eat(b':') {
                        return Err(format!("Expected ':' at offset {}", p.offset()));
                    }
                    Ok((key, p.value(depth + 1)?))
                })?;
                Ok(Json::Obj(fields))
            }
            b'[' => Ok(Json::Arr(self.items(b']', |p| p.value(depth + 1))?)),
            b'"' => Ok(Json::Str(self.string()?)),
            b't' => self.literal("true", Json::Bool(true)),
            b'f' => self.literal("false", Json::Bool(false)),
            b'n' => self.literal("null", Json::Null),
            b'-' | b'0'..=b'9' => self.number(),
            _ => {
                let c = self.text[self.at..].chars().next().unwrap();
                Err(format!("Unexpected character '{c}' at offset {}", self.offset()))
            }
        }
    }

    fn items<T>(&mut self, close: u8, mut item: impl FnMut(&mut Self) -> Result<T, String>) -> Result<Vec<T>, String> {
        self.at += 1;
        let mut items = vec![];
        self.space();
        if self.eat(close) {
            return Ok(items);
        }
        loop {
            items.push(item(self)?);
            self.space();
            if self.eat(close) {
                return Ok(items);
            }
            if !self.eat(b',') {
                return Err(format!("Expected ',' or '{}' at offset {}", close as char, self.offset()));
            }
        }
    }

    fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
        if !self.text[self.at..].starts_with(word) {
            return Err(format!("Expected '{word}' at offset {}", self.offset()));
        }
        self.at += word.len();
        Ok(value)
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.eat(b'"') {
            return Err(format!("Expected '\"' at offset {}", self.offset()));
        }
        let mut out = String::new();
        loop {
            let rest = &self.text[self.at..];
            let Some(end) = rest.find(['"', '\\']) else { return Err("Unterminated string literal".into()) };
            out.push_str(&rest[..end]);
            self.at += end + 1;
            if rest.as_bytes()[end] == b'"' {
                return Ok(out);
            }
            let Some(c) = self.text[self.at..].chars().next() else { return Err("Unterminated escape sequence".into()) };
            self.at += c.len_utf8();
            out.push(match c {
                '"' | '\\' | '/' => c,
                'b' => '\u{8}',
                'f' => '\u{c}',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'u' => self.unicode()?,
                _ => return Err(format!("Invalid escape '\\{c}'")),
            });
        }
    }

    fn unit(&mut self) -> Result<u32, String> {
        let Some(hex) = self.text.get(self.at..self.at + 4) else { return Err("Incomplete unicode escape".into()) };
        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("Invalid unicode escape '\\u{hex}'"));
        }
        self.at += 4;
        Ok(u32::from_str_radix(hex, 16).unwrap())
    }

    /// Characters beyond the first 65,536 come as two escapes. Half of one becomes the replacement character.
    fn unicode(&mut self) -> Result<char, String> {
        let first = self.unit()?;
        if (0xd800..0xdc00).contains(&first) && self.text[self.at..].starts_with("\\u") {
            let before = self.at;
            self.at += 2;
            let second = self.unit()?;
            if (0xdc00..0xe000).contains(&second) {
                return Ok(char::from_u32(0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)).unwrap());
            }
            self.at = before;
        }
        Ok(char::from_u32(first).unwrap_or(char::REPLACEMENT_CHARACTER))
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.at;
        let digits = |p: &mut Self| while p.peek().is_some_and(|b| b.is_ascii_digit()) { p.at += 1 };
        self.eat(b'-');
        digits(self);
        if self.eat(b'.') {
            digits(self);
        }
        if self.eat(b'e') || self.eat(b'E') {
            let _ = self.eat(b'+') || self.eat(b'-');
            digits(self);
        }
        let raw = &self.text[start..self.at];
        raw.parse().map(Json::Num).map_err(|_| format!("Invalid number '{raw}'"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prints_and_reads() {
        let text = r#"{"a":[1,-2.5,0.95,1.0E-5,1.5E10,true,null],"b":{},"c":[],"d":"q\"\\\n\u0001漢😀"}"#;
        let read = Json::parse(text).unwrap();
        assert_eq!(read.compact(), text.replace("1.5E10", "15000000000"));
        assert_eq!(Json::parse(&read.pretty()).unwrap(), read);
        assert_eq!(obj! { "x": vec![1, 2] }.pretty(), "{\n  \"x\": [\n    1,\n    2\n  ]\n}");
        assert_eq!(Json::parse(r#""\ud83d\ude00\ud83d""#).unwrap(), Json::from("😀\u{fffd}"));
    }

    #[test]
    fn refuses_mistakes() {
        for (text, message) in [
            ("", "Unexpected end of JSON input"),
            ("[1 2]", "Expected ',' or ']' at offset 3"),
            ("\"漢\" x", "Trailing characters at offset 4"),
            ("{\"a\" 1}", "Expected ':' at offset 5"),
            ("\"\\u00", "Incomplete unicode escape"),
            ("-", "Invalid number '-'"),
        ] {
            assert_eq!(Json::parse(text), Err(message.to_owned()), "{text}");
        }
        assert!(Json::parse(&"[".repeat(100_000)).is_err());
    }
}
