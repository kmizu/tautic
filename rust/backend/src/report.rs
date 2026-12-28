//! Messages for the errors of [`crate::own`], and the summary of one file.

use crate::own::{Checked, Error, Signature};
use tautic_extracted::{At, Facts, Passing};
use tautic_kernel::term::{Fast, Name};
use tautic_syntax::names::readable;
use tautic_syntax::{FileId, Problem, Session};

fn problem(code: &'static str, message: String, at: At, hint: &str) -> Problem {
    Problem { code, message: readable(&message).into(), file: at.file, span: at.span, hint: Some(readable(hint).into()), warning: false }
}

pub fn problem_of(e: &Error, session: &Session, facts: &Facts) -> Problem {
    let names = &session.names;
    if e.at.is_some() {
        return problem("E120", e.message.clone(), e.at, &e.hint);
    }
    let def = names.get(e.def);
    let mut at = facts.site(names, e.def);
    at.span.end = at.span.start;
    problem("E120", format!("{} (in '{}')", e.message, readable(def.strip_suffix("_wf").unwrap_or(def))), at, &e.hint)
}

/// The errors for parameters of exported functions whose way of passing is only inferred. Callers do not depend on the
/// bodies. With `file`, only those in this file.
pub fn unwritten(checked: &Checked, session: &Session, facts: &Facts, file: Option<FileId>) -> Vec<Problem> {
    let inferred: Fast<(Name, Name), Passing> =
        checked.signatures.iter().flat_map(|s| s.params.iter().map(|(n, way)| ((s.def, *n), *way))).collect();
    let names = &session.names;
    let missing = facts.params.iter().filter(|p| {
        p.passing.is_none() && !facts.unexported.contains_key(&p.def) && file.is_none_or(|f| facts.site(names, p.def).file == f)
    });
    let missing = missing.filter_map(|p| {
        let way = inferred.get(&(p.def, p.name)).filter(|w| **w != Passing::Copy)?.word();
        let (def, name) = (readable(names.get(p.def)), names.get(p.name));
        let message = format!("The way that '{def}' receives '{name}' is not written");
        Some(problem("E121", message, p.at, &format!("Write '{way} {name}'")))
    });
    missing.collect()
}

/// What keeps a program from being compiled.
pub fn problems(checked: &Checked, session: &Session, facts: &Facts) -> Vec<Problem> {
    if checked.errors.is_empty() {
        return unwritten(checked, session, facts, None);
    }
    checked.errors.iter().map(|e| problem_of(e, session, facts)).collect()
}

/// The result for one file.
pub struct Report<'a> {
    pub errors: Vec<Problem>,
    pub signatures: Vec<&'a Signature>,
    /// The other files with errors.
    pub imported: Vec<&'a str>,
}

pub fn report<'a>(checked: &'a Checked, session: &'a Session, facts: &Facts, file: FileId) -> Report<'a> {
    let site = |def: Name| facts.site(&session.names, def).file;
    let (own, others): (Vec<_>, Vec<_>) = checked.errors.iter().partition(|e| site(e.def) == file);
    let mut errors: Vec<Problem> = own.into_iter().map(|e| problem_of(e, session, facts)).collect();
    errors.extend(unwritten(checked, session, facts, Some(file)));
    errors.sort_by_key(|e| e.span.start);
    let mut imported: Vec<&str> = others.into_iter().map(|e| session.sources[site(e.def) as usize].path.as_str()).collect();
    imported.sort_unstable();
    imported.dedup();
    Report { errors, signatures: checked.signatures.iter().filter(|s| site(s.def) == file).collect(), imported }
}
