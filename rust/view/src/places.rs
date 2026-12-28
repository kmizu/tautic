//! Files and positions as an editor names them.

use crate::diagnostic::At;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::Span;
use tautic_syntax::source::Source;

/// A part of a file. Lines and columns count from 1, columns in UTF-16 units.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Loc {
    pub file: Rc<str>,
    pub span: Span,
    pub start: (u32, u32),
    pub end: (u32, u32),
}

impl Loc {
    pub fn of(file: &Rc<str>, source: &Source, span: Span) -> Loc {
        Loc { file: file.clone(), span, start: source.place(span.start), end: source.place(span.end) }
    }

    pub fn range(&self) -> Json {
        range(self.start, self.end)
    }
}

pub fn position(line: u32, character: u32) -> Json {
    obj! { "line": line, "character": character }
}

/// The range between two places. An empty one gets a width, so that it can be seen.
pub fn range(start: (u32, u32), end: (u32, u32)) -> Json {
    let (line, col) = (start.0.saturating_sub(1), start.1.saturating_sub(1));
    let last = end.0.saturating_sub(1).max(line);
    let until = end.1.saturating_sub(1).max(if last == line { col + 1 } else { 0 });
    obj! { "start": position(line, col), "end": position(last, until) }
}

pub fn range_at(at: &At) -> Json {
    range((at.start.line, at.start.col), (at.end.line, at.end.col))
}

/// Line and character of a position, from 0.
pub fn cursor(json: Option<&Json>) -> (u32, u32) {
    let number = |key| json.and_then(|p| p.get(key)).and_then(Json::int).unwrap_or(0).max(0) as u32;
    (number("line"), number("character"))
}

/// Whether a range of an editor and a place from 1 have a point in common.
pub fn overlaps(range: Option<&Json>, start: (u32, u32), end: (u32, u32)) -> bool {
    let point = |key| {
        let p = range?.get(key)?;
        let (line, col) = cursor(Some(p));
        Some((line + 1, col + 1))
    };
    point("start").is_none_or(|p| p <= end) && point("end").is_none_or(|p| start <= p)
}

/// The byte offset of a position from 0. None if the line is shorter.
pub fn offset(text: &str, line: u32, character: u32) -> Option<usize> {
    let mut start = 0;
    for _ in 0..line {
        start += text[start..].find('\n')? + 1;
    }
    let mut units = 0;
    for (i, c) in text[start..].char_indices() {
        if units >= character {
            return (units == character).then_some(start + i);
        }
        if c == '\n' {
            return None;
        }
        units += c.len_utf16() as u32;
    }
    (units == character).then_some(text.len())
}

/// The path behind a `file:` address.
pub fn path_of(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file:")?;
    let rest = match rest.strip_prefix("//") {
        Some(after) => after.starts_with('/').then_some(after)?,
        None => rest,
    };
    if !rest.starts_with('/') || rest.contains([' ', '#', '?', '"', '<', '>', '\\', '^', '`', '{', '|', '}']) {
        return None;
    }
    let bytes = rest.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            out.push(u8::from_str_radix(rest.get(i + 1..i + 3)?, 16).ok()?);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    let path = String::from_utf8(out).ok()?;
    if cfg!(windows) {
        // Editors write `/c:/a`. The compiler finds the same file as `C:\a`.
        let mut path = path.trim_start_matches('/').to_owned();
        if path.as_bytes().get(1) == Some(&b':') {
            path[..1].make_ascii_uppercase();
        }
        return Some(tautic_syntax::modules::normal(Path::new(&path)));
    }
    let trimmed = path.trim_end_matches('/');
    Some(if trimmed.is_empty() { "/".into() } else { trimmed.into() })
}

pub fn uri_of(path: &Path) -> String {
    let mut path = tautic_syntax::modules::normal(path).display().to_string();
    if cfg!(windows) {
        path = format!("/{}", path.replace('\\', "/"));
    }
    let mut out = "file://".to_owned();
    for b in path.bytes() {
        if b.is_ascii_alphanumeric() || b"-_.!~*'():@&=+$,;/".contains(&b) {
            out.push(b as char);
        } else {
            out += &format!("%{b:02X}");
        }
    }
    out
}

/// The name of a document for messages: its path, or the address if it has none.
pub fn name_of(uri: &str) -> String {
    path_of(uri).map_or(uri.to_owned(), |p| p.display().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_count_utf16_units() {
        assert_eq!(offset("a\n😀b", 1, 2), Some(6));
        assert_eq!(offset("a\n😀b", 1, 3), Some(7));
        assert_eq!(offset("a\n😀b", 1, 1), None);
        assert_eq!(offset("a\nb", 0, 2), None);
        assert_eq!(offset("a\nb", 2, 0), None);
    }

    #[cfg(unix)]
    #[test]
    fn addresses_and_paths() {
        let path = Path::new("/tmp/Tautic definitions/é.taut");
        assert_eq!(uri_of(path), "file:///tmp/Tautic%20definitions/%C3%A9.taut");
        assert_eq!(path_of(&uri_of(path)).as_deref(), Some(path));
        assert_eq!(path_of("untitled:Demo"), None);
    }

    #[cfg(windows)]
    #[test]
    fn addresses_and_paths() {
        let path = Path::new(r"C:\Tautic definitions\é.taut");
        assert_eq!(uri_of(path), "file:///C:/Tautic%20definitions/%C3%A9.taut");
        assert_eq!(path_of(&uri_of(path)).as_deref(), Some(path));
        assert_eq!(name_of("file:///c%3A/Tautic%20definitions/%C3%A9.taut"), path.display().to_string());
    }
}
