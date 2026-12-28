//! Files, places in them and messages about them.

use crate::{Name, Names, sym};
use std::cell::OnceCell;
use std::sync::Arc;

/// From one byte offset up to another.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span { start: start as u32, end: end as u32 }
    }
    /// The shortest span around both.
    pub fn to(self, other: Span) -> Span {
        Span { start: self.start.min(other.start), end: self.end.max(other.end) }
    }
}

pub type FileId = u32;
/// Stands for no file.
pub const NO_FILE: FileId = 0;

pub struct Source {
    pub path: String,
    pub text: Arc<str>,
    /// Whether the text is ASCII, and where each line starts. Most files never need it.
    layout: OnceCell<(bool, Vec<u32>)>,
}

impl Source {
    pub fn new(path: String, text: Arc<str>) -> Source {
        Source { path, text, layout: OnceCell::new() }
    }

    fn layout(&self) -> &(bool, Vec<u32>) {
        self.layout.get_or_init(|| {
            let ends = self.text.bytes().enumerate().filter(|(_, b)| *b == b'\n');
            (self.text.is_ascii(), std::iter::once(0).chain(ends.map(|(i, _)| i as u32 + 1)).collect())
        })
    }

    /// Line and column of a byte offset, both from 1. A column counts UTF-16 units, as editors do.
    pub fn place(&self, offset: u32) -> (u32, u32) {
        let lines = &self.layout().1;
        let line = lines.partition_point(|&l| l <= offset);
        let from = lines[line - 1];
        (line as u32, 1 + self.units(from, offset))
    }

    /// The offset in UTF-16 units.
    pub fn offset(&self, offset: u32) -> u32 {
        self.units(0, offset)
    }

    fn units(&self, from: u32, to: u32) -> u32 {
        if self.layout().0 { to - from } else { self.text[from as usize..to as usize].chars().map(|c| c.len_utf16() as u32).sum() }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub code: &'static str,
    pub message: String,
    pub file: FileId,
    pub span: Span,
    pub hint: Option<String>,
    pub warning: bool,
}

/// What all files of one run share.
pub struct Session {
    pub names: Names,
    pub sources: Vec<Source>,
}

impl Default for Session {
    fn default() -> Session {
        let mut names = Names::default();
        for (i, word) in sym::WORDS.iter().enumerate() {
            assert_eq!(names.id(word), i as Name, "'{word}' is listed twice");
        }
        Session { names, sources: vec![Source::new(String::new(), "".into())] }
    }
}

impl Session {
    pub fn add(&mut self, path: String, text: Arc<str>) -> FileId {
        self.sources.push(Source::new(path, text));
        self.sources.len() as FileId - 1
    }
}
