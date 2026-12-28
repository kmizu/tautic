//! How a checked document uses its run-time values.

use super::definitions::Definitions;
use super::places::{overlaps, position};
use crate::backend::ownership;
use crate::check::Policy;
use crate::diagnostic::{Diagnostic, Severity};
use std::collections::HashMap;
use tautic_elab::json::Json;
use tautic_elab::{Elab, obj};
use tautic_extracted::Passing;
use tautic_syntax::names::readable;

pub struct Ownership {
    /// Errors with a place in this document.
    pub errors: Vec<Diagnostic>,
    /// The parameters that are not simply copied, with the place of their names, unless the source says so.
    pub hints: Vec<(u32, Passing)>,
    /// How functions receive their arguments.
    passing: HashMap<String, Vec<(String, Passing)>>,
}

impl Ownership {
    /// None if the program is not complete: a hole has no code.
    pub fn of(e: &mut Elab, definitions: &Definitions) -> Option<Ownership> {
        if !e.env.holes.is_empty() {
            return None;
        }
        let checked = ownership::of(e, Policy::default(), "ExtractedTautic".into()).ok()?;
        let report = checked.report(e);
        let own: HashMap<_, _> = report.signatures.into_iter().map(|s| (s.name, s.params)).collect();
        let mut hints = vec![];
        for (function, params) in definitions.parameters() {
            let Some(known) = own.get(function) else { continue };
            for p in params.iter().filter(|p| !p.before.as_deref().is_some_and(|b| ["own", "borrow", "once"].contains(&b))) {
                let way = known.iter().find(|(name, way)| *name == p.name && *way != Passing::Copy);
                hints.extend(way.map(|(_, way)| (p.at.start, *way)));
            }
        }
        let errors = report.errors.into_iter().filter(|d| d.at.start.line > 0).collect();
        let passing = checked.signatures(e).into_iter().map(|s| (readable(&s.name).into_owned(), s.params)).collect();
        Some(Ownership { errors, hints, passing })
    }

    /// One line for the hover of a function, if it does more than copy its arguments.
    pub fn describe(&self, function: &str) -> Option<String> {
        let params: Vec<_> = self.passing.get(function)?.iter().filter(|(name, _)| name != "$unit").collect();
        let words: Vec<String> = params.iter().map(|(name, way)| format!("`{} {name}`", way.word())).collect();
        params.iter().any(|(_, way)| *way != Passing::Copy).then(|| format!("Arguments: {}", words.join(", ")))
    }
}

/// The marks in `range` of `now`, from the result for an earlier text.
pub fn inlays(own: &Ownership, before: &str, now: &str, range: Option<&Json>) -> Vec<Json> {
    let one = |&(at, way): &(u32, Passing)| {
        let at = moved(before, now, at as usize)?;
        let line = now[..at].matches('\n').count() as u32;
        let col = now[..at].rsplit('\n').next().unwrap_or("").encode_utf16().count() as u32;
        let place = (line + 1, col + 1);
        overlaps(range, place, place).then(|| {
            obj! {
                "position": position(line, col),
                "label": way.word(),
                "paddingRight": true,
                "tooltip": obj! { "kind": "markdown", "value": explain(way) },
            }
        })
    };
    own.hints.iter().filter_map(one).collect()
}

/// Follows a place through one edit. Places inside the edited part are left out.
fn moved(before: &str, now: &str, at: usize) -> Option<usize> {
    let same = |(a, b): &(char, char)| a == b;
    let start: usize = before.chars().zip(now.chars()).take_while(same).map(|(c, _)| c.len_utf8()).sum();
    if at < start {
        return Some(at);
    }
    let rest = before[start..].chars().rev().zip(now[start..].chars().rev());
    let end: usize = rest.take_while(same).map(|(c, _)| c.len_utf8()).sum();
    (at >= before.len() - end).then(|| at + now.len() - before.len())
}

fn explain(way: Passing) -> &'static str {
    match way {
        Passing::Own => {
            "**own**: the function keeps or returns this value. The caller cannot use it afterwards, unless it passes a `clone`."
        }
        Passing::OwnOnce => {
            "**own once**: the function keeps this argument and calls it at most once, so the argument may give away what it captured."
        }
        Passing::Borrow => "**borrow**: the function only reads this value. The caller keeps it.",
        Passing::Once => "**once**: the function calls this argument at most once, so the argument may give away what it captured.",
        Passing::Copy => "**copy**: a small value that is copied automatically.",
    }
}

/// Settings of the editor. `tautic run` does not need this check, so its errors are information by default.
#[derive(Clone, Copy, PartialEq)]
pub struct Settings {
    pub severity: Option<Severity>,
    pub hints: bool,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings { severity: Some(Severity::Info), hints: true }
    }
}

impl Settings {
    /// These settings with the changes in `json`.
    pub fn with(self, json: Option<&Json>) -> Settings {
        let Some(own) = json.and_then(|j| j.get("ownership")) else { return self };
        let severity = match own.get("diagnostics").and_then(Json::str) {
            None => self.severity,
            Some("off") => None,
            Some("error") => Some(Severity::Error),
            Some("warning") => Some(Severity::Warning),
            Some(_) => Some(Severity::Info),
        };
        Settings { severity, hints: own.get("hints").and_then(Json::bool).unwrap_or(self.hints) }
    }
}

#[cfg(test)]
mod tests {
    use super::moved;

    #[test]
    fn places_follow_an_edit() {
        assert_eq!(moved("a b", "a b", 2), Some(2));
        assert_eq!(moved("a b", "a xx b", 2), Some(5));
        assert_eq!(moved("a b c", "a c", 0), Some(0));
        assert_eq!(moved("a bbb c", "a c", 3), None);
        assert_eq!(moved("é b", "è b", 3), Some(3));
        assert_eq!(moved("a\nb", "a\n\nb", 2), Some(3));
    }
}
