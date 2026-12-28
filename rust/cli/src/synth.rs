//! `tautic synth`: finds proofs for the open holes of a file and puts them into its text.

use crate::check::{Input, shown, with_program};
use crate::diagnostic::{At, Diagnostic};
use tautic_elab::env::Hole;
use tautic_elab::json::Json;
use tautic_elab::refute::Counterexample;
use tautic_elab::terms::View;
use tautic_elab::{Elab, Term, obj};

/// How many variables are tried for an induction.
const INDUCTIONS: usize = 4;

pub enum Answer {
    /// What to write in place of `by { ?hole }`, and in place of `?hole` among other tactics.
    Proved { whole: String, inner: String },
    Refuted(Counterexample),
    Open(Json),
}

pub struct Found {
    pub name: String,
    pub at: At,
    /// The bytes of the hole in the text.
    place: std::ops::Range<usize>,
    pub answer: Answer,
}

impl Found {
    fn json(&self) -> Json {
        let (status, whole, inner, example, diagnosis) = match &self.answer {
            Answer::Proved { whole, inner } => ("VERIFIED", Some(whole), Some(inner), None, None),
            Answer::Refuted(example) => ("REFUTED", None, None, Some(example.json()), None),
            Answer::Open(why) => ("UNPROVED", None, None, None, Some(why.clone())),
        };
        obj! {
            "name": &self.name,
            "span": self.at.json(),
            "status": status,
            "synthesizedTactic": whole.cloned(),
            "inlineTactic": inner.cloned(),
            "counterexample": example,
            "diagnosis": diagnosis,
        }
    }
}

pub struct Report {
    pub found: Vec<Found>,
    /// The text with the proofs.
    pub patched: Option<String>,
    pub count: usize,
    /// Why the new text is not accepted.
    pub error: Option<String>,
}

impl Report {
    pub fn accepted(&self) -> bool {
        self.patched.is_some() && self.error.is_none()
    }

    pub fn json(&self) -> Json {
        obj! {
            "ok": true,
            "patchedCount": self.count,
            "verifiedAfterPatch": self.accepted(),
            "patchError": self.error.clone(),
            "results": self.found.iter().map(Found::json).collect::<Json>(),
        }
    }
}

/// Fills the holes of a program, and checks the result. A `strict` result has no axioms.
pub fn fill(input: Input, text: &str, strict: bool) -> Result<Report, Diagnostic> {
    let read = |text, collect_holes| Input { text: Some(text), collect_holes, ..input };
    let found: Vec<Found> = with_program(read(text, true), |e, result| {
        result.map_err(|mut errors| errors.swap_remove(0))?;
        let (holes, file) = (e.env.holes.clone(), e.file);
        Ok(holes.iter().filter(|h| h.at.file == file).enumerate().map(|(i, h)| fill_one(e, h, i)).collect())
    })?;
    let (patched, count) = patch(text, &found);
    if count == 0 {
        return Ok(Report { found, patched: None, count, error: None });
    }
    let open = found.iter().any(|f| !matches!(f.answer, Answer::Proved { .. }));
    let error = with_program(read(&patched, open), |e, result| {
        if let Err(errors) = result {
            return Some(format!("{}: {}", errors[0].code, errors[0].message));
        }
        let axioms = shown(e, e.env.order.iter().copied().filter(|n| e.is_axiom(*n)));
        (strict && !axioms.is_empty()).then(|| format!("Strict mode violation: axioms used: {}", axioms.join(", ")))
    });
    Ok(Report { found, patched: Some(patched), count, error })
}

fn fill_one(e: &mut Elab, h: &Hole, i: usize) -> Found {
    let name = h.name.map_or(format!("hole_{i}"), |n| e.text(n).to_owned());
    let answer = answer(e, h, &name);
    Found { name, at: At::place(&e.sources, h.at), place: h.at.span.start as usize..h.at.span.end as usize, answer }
}

fn answer(e: &mut Elab, h: &Hole, name: &str) -> Answer {
    let start = e.start(h.ctx, h.ty, name);
    let proves = |e: &mut Elab, script: &str| {
        let mark = e.mark();
        let done = e.run_script(start.clone(), script).is_ok_and(|s| s.is_solved());
        e.undo(mark);
        done
    };
    let mark = e.mark();
    let direct = e.auto_verify(h.ctx, h.ty, h.at.span).is_ok();
    e.undo(mark);
    if direct {
        return Answer::Proved { whole: "verify".into(), inner: "auto_verify".into() };
    }
    for v in inductive_variables(e, h) {
        let inner = format!("induct({v}) <;> auto_verify");
        if proves(e, &inner) {
            return Answer::Proved { whole: format!("verify {{ induct({v}) }}"), inner };
        }
    }
    if let Ok(Some(example)) = e.refuted(h.ctx, h.ty) {
        return Answer::Refuted(example);
    }
    let why = e.diagnose(start.open[0], h.known, true);
    Answer::Open(why.unwrap_or_else(|d| obj! { "status": "UNPROVED", "error": &d.problem.message }))
}

/// The variables of recursive data types, the innermost first.
fn inductive_variables(e: &mut Elab, h: &Hole) -> Vec<String> {
    let mut found: Vec<String> = vec![];
    let mut at = h.ctx;
    while let Some((entry, outer)) = e.contexts.last(at) {
        at = outer;
        let ty: Term = e.normalize(outer, entry.ty).unwrap_or(entry.ty);
        let Some(ind) = e.head_ind(ty).filter(|n| e.text(*n) != "Bool") else { continue };
        let Some(d) = e.inductive(ind) else { continue };
        let is_data = d.indices.is_empty() && d.sort != 0;
        let fields: Vec<Term> = d.ctors.iter().flat_map(|c| c.fields.iter().copied()).collect();
        let name = e.text(entry.name).to_owned();
        if is_data && fields.into_iter().any(|t| mentions(e, t, ind)) && !found.contains(&name) {
            found.push(name);
        }
    }
    found.truncate(INDUCTIONS);
    found
}

fn mentions(e: &Elab, t: Term, ind: tautic_elab::Name) -> bool {
    matches!(e.view(t), View::Ind(n) if n == ind) || e.parts(t).into_iter().any(|(t, _)| mentions(e, t, ind))
}

/// The bytes of the block `by { ... }` that has only the hole at `place`.
fn block(text: &str, place: &std::ops::Range<usize>) -> Option<std::ops::Range<usize>> {
    let before = text[..place.start].trim_end().strip_suffix('{')?.trim_end().strip_suffix("by")?;
    if before.ends_with(|c: char| c.is_alphanumeric() || c == '_') {
        return None;
    }
    let after = text[place.end..].trim_start().strip_prefix('}')?;
    Some(before.len()..text.len() - after.len())
}

fn patch(text: &str, found: &[Found]) -> (String, usize) {
    let edits = found.iter().filter_map(|f| {
        let Answer::Proved { whole, inner } = &f.answer else { return None };
        Some(match block(text, &f.place) {
            Some(block) => (block, whole),
            None => (f.place.clone(), inner),
        })
    });
    let mut edits: Vec<_> = edits.filter(|(place, _)| !place.is_empty()).collect();
    edits.sort_by_key(|(place, _)| std::cmp::Reverse(place.start));
    let (mut out, mut last, mut count) = (text.to_owned(), usize::MAX, 0);
    for (place, new) in edits {
        if place.end <= last {
            last = place.start;
            out.replace_range(place, new);
            count += 1;
        }
    }
    (out, count)
}
