//! Errors and warnings as people, scripts and AI tools read them.

use std::fmt::Write;
use tautic_elab::env::{Diag, Place};
use tautic_elab::json::Json;
use tautic_elab::{Elab, obj};
use tautic_syntax::Span;
use tautic_syntax::source::{NO_FILE, Problem, Source};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

impl Severity {
    pub fn label(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        }
    }
}

/// Line and column from 1 and the offset, in UTF-16 units.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default, Hash)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
    pub offset: u32,
}

#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub struct At {
    pub file: String,
    pub start: Pos,
    pub end: Pos,
}

impl At {
    /// For errors without a place.
    pub fn nowhere(file: &str) -> At {
        At { file: file.into(), start: Pos::default(), end: Pos::default() }
    }

    pub fn of(source: &Source, span: Span) -> At {
        let pos = |at: u32| {
            let (line, col) = source.place(at);
            Pos { line, col, offset: source.offset(at) }
        };
        At { file: source.path.clone(), start: pos(span.start), end: pos(span.end) }
    }

    pub fn place(sources: &[Source], at: Place) -> At {
        if at.file == NO_FILE { At::nowhere("<synthetic>") } else { At::of(&sources[at.file as usize], at.span) }
    }

    pub fn json(&self) -> Json {
        obj! {
            "file": &self.file,
            "startLine": self.start.line,
            "startCol": self.start.col,
            "endLine": self.end.line,
            "endCol": self.end.col,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: String,
    pub message: String,
    pub at: At,
    pub hint: Option<String>,
    pub expected: Option<String>,
    pub found: Option<String>,
    pub ai: Option<Json>,
}

impl Diagnostic {
    pub fn is_warning(&self) -> bool {
        self.severity == Severity::Warning
    }

    pub fn error(code: &str, message: String, at: At) -> Diagnostic {
        let severity = Severity::Error;
        Diagnostic { severity, code: code.into(), message, at, hint: None, expected: None, found: None, ai: None }
    }

    pub fn of_problem(sources: &[Source], p: &Problem) -> Diagnostic {
        let severity = match p.code {
            // A hole is a question, not a mistake.
            "H001" => Severity::Info,
            _ if p.warning => Severity::Warning,
            _ => Severity::Error,
        };
        let at = At::place(sources, Place { file: p.file, span: p.span });
        Diagnostic { severity, hint: p.hint.clone(), ..Diagnostic::error(p.code, p.message.clone(), at) }
    }

    pub fn of(e: &Elab, d: &Diag) -> Diagnostic {
        let (expected, found) = (d.expected.clone(), d.found.clone());
        let ai = d.ai.clone().or_else(|| {
            let c = d.conflict.as_ref()?;
            let (name, at) = c.other.as_ref().map(|(name, at)| (name.clone(), At::place(&e.sources, *at).json())).unzip();
            Some(obj! { "kind": c.kind, "task": &c.task, "otherTask": name, "otherSpan": at, "claims": c.claims.clone() })
        });
        Diagnostic { expected, found, ai, ..Diagnostic::of_problem(&e.sources, &d.problem) }
    }

    /// The error with the line of the source, if there is one.
    pub fn human(&self, source: Option<&str>) -> String {
        let (start, end) = (self.at.start, self.at.end);
        let mut out = format!("{}[{}]: {}\n", self.severity.label(), self.code, self.message);
        if start.line > 0 {
            let _ = writeln!(out, "  --> {}:{}:{}", self.at.file, start.line, start.col);
            if let Some(line) = source.and_then(|s| s.split('\n').nth(start.line as usize - 1)) {
                let line = line.strip_suffix('\r').unwrap_or(line);
                let number = start.line.to_string();
                let pad = " ".repeat(number.len());
                let from = start.col.max(1);
                let last = if end.line == start.line { end.col } else { line.encode_utf16().count() as u32 + 1 };
                let carets = "^".repeat((last.max(from + 1) - from) as usize);
                let _ = write!(out, "  {pad} |\n  {number} | {line}\n  {pad} | {}{carets}\n", " ".repeat(from as usize - 1));
            }
        }
        for (what, text) in [("expected: ", &self.expected), ("found:    ", &self.found), ("hint:     ", &self.hint)] {
            if let Some(text) = text {
                let _ = writeln!(out, "  {what}{text}");
            }
        }
        out
    }

    pub fn json(&self) -> Json {
        let mut out = obj! {
            "severity": self.severity.label(),
            "code": &self.code,
            "message": &self.message,
            "span": self.at.json(),
        };
        for (key, text) in [("expected", &self.expected), ("found", &self.found), ("hint", &self.hint)] {
            if let Some(text) = text {
                out = out.with(key, text);
            }
        }
        match &self.ai {
            Some(ai) => out.with("ai", ai.clone()),
            None => out,
        }
    }
}
