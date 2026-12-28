//! The check that every value of a program can be freed at a known point, which compiled programs need.

use crate::check::{Input, Policy, with_checker};
use crate::diagnostic::{At, Diagnostic};
use tautic_backend::{own, prepare, report};
use tautic_elab::Elab;
use tautic_erase::Manifest;
use tautic_extracted::Facts;

/// A program without its proofs, after the check.
pub struct Checked {
    pub program: own::Checked,
    pub facts: Facts,
    pub manifest: Manifest,
}

pub fn options(policy: Policy, module: String) -> tautic_erase::Options {
    tautic_erase::Options { module, axiom_free: policy.strict, classical: policy.classical, total: policy.total }
}

/// Checks a program that `e` has read with `Files::keep`.
pub fn of(e: &mut Elab, policy: Policy, module: String) -> Result<Checked, Diagnostic> {
    let refused = |m| Diagnostic::error("E120", m, At::nowhere("<synthetic>"));
    let (mut module, manifest) = tautic_erase::extract(e, &options(policy, module)).map_err(refused)?;
    let facts = tautic_erase::facts::facts(e, &module);
    let program = e.reading(|session| {
        prepare::prepare(&mut module, &mut session.names, &facts);
        own::check(module, &mut session.names, &facts)
    });
    Ok(Checked { program, facts, manifest })
}

/// How a function receives its arguments.
#[derive(Clone, Debug)]
pub struct Signature {
    pub name: String,
    pub params: Vec<(String, tautic_extracted::Passing)>,
}

/// The result for one file.
pub struct Report {
    pub errors: Vec<Diagnostic>,
    pub signatures: Vec<Signature>,
    /// The other files with errors.
    pub imported: Vec<String>,
}

fn signature(e: &Elab, s: &own::Signature) -> Signature {
    let name = tautic_syntax::names::readable(e.text(s.def)).into_owned();
    Signature { name, params: s.params.iter().map(|(n, way)| (e.text(*n).to_owned(), *way)).collect() }
}

impl Checked {
    /// The result for the file that `e` has checked.
    pub fn report(&self, e: &mut Elab) -> Report {
        let file = e.file;
        let (errors, own, imported) = e.reading(|session| {
            let r = report::report(&self.program, session, &self.facts, file);
            let errors = r.errors.iter().map(|p| Diagnostic::of_problem(&session.sources, p)).collect();
            let own: Vec<_> = r.signatures.iter().map(|s| s.def).collect();
            (errors, own, r.imported.iter().map(|s| s.to_string()).collect())
        });
        let mine = self.program.signatures.iter().filter(|s| own.contains(&s.def));
        Report { errors, signatures: mine.map(|s| signature(e, s)).collect(), imported }
    }

    /// The signatures of the whole program.
    pub fn signatures(&self, e: &Elab) -> Vec<Signature> {
        self.program.signatures.iter().map(|s| signature(e, s)).collect()
    }

    /// What keeps the program from being compiled.
    pub fn problems(&self, e: &mut Elab) -> Vec<Diagnostic> {
        e.reading(|session| {
            let all = report::problems(&self.program, session, &self.facts);
            all.iter().map(|p| Diagnostic::of_problem(&session.sources, p)).collect()
        })
    }
}

/// Checks a file and gives `f` the program, or its errors.
pub fn checked<T: Send>(
    input: Input, policy: Policy, module: String, f: impl FnOnce(&mut Elab, Result<Checked, Vec<Diagnostic>>) -> T + Send,
) -> T {
    with_checker(input, |e| {
        e.files.keep = true;
        e.places.wanted = true;
        let result = crate::check::check(e, input).and_then(|()| of(e, policy, module).map_err(|d| vec![d]));
        f(e, result)
    })
}

/// The report about one file with its imports, or why it is no program.
pub fn report(input: Input) -> Result<Report, Vec<Diagnostic>> {
    checked(input, Policy::default(), "ExtractedTautic".into(), |e, result| Ok(result?.report(e)))
}
