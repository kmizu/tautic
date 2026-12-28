//! One version of a program, from its text to WebAssembly.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tautic_backend::{entry, prepare, wasm};
use tautic_elab::check::Files;
use tautic_elab::json::Json;
use tautic_elab::trace::Trace;
use tautic_elab::{Elab, obj};
use tautic_syntax::modules::{Options, normal};
use tautic_syntax::source::Source;
use tautic_view::diagnostic::{At, Diagnostic};
use tautic_view::info::{Info, Problem};
use tautic_view::places::offset;

pub struct Program {
    e: Elab,
    source: Source,
    info: Info,
    checked: bool,
}

impl Program {
    /// Checks `text` as the file `file`, with everything that it imports, and gives a report.
    pub fn check(file: &str, text: String, sources: &HashMap<PathBuf, String>, image: Option<Arc<[u8]>>) -> (Program, Json) {
        let path = Path::new(file);
        let mut e = Elab::on_stack();
        e.files.loader.overrides = sources.clone();
        e.files.loader.overrides.insert(normal(path), text.clone());
        if let Some(image) = image {
            assert!(e.use_library(image), "the library belongs to another version of the compiler");
        }
        e.now.holes_are_sorry = true;

        let mut loader = std::mem::take(&mut e.files.loader);
        let options = Options { paths: vec!["stdlib".into(), "examples".into()], ..Default::default() };
        let read = e.reading(|session| {
            let module = loader.resolve(session, path, Some(&text), &options)?;
            let (tree, problems) = module.parse(session);
            Ok((module, tree, problems))
        });
        e.files = Files { loader, paths: options.paths, ..Default::default() };

        let mut trace = Trace::new(0);
        let result = match read {
            Ok((module, tree, problems)) => {
                e.trace = Some(Trace::new(module.file));
                let result = e.check_read(module, tree, problems);
                trace = e.trace.take().unwrap_or(trace);
                result.map_err(|errors| Problem { diagnostic: Diagnostic::of(&e, &errors[0]), span: Some(errors[0].problem.span) })
            }
            Err(p) => Err(Problem { diagnostic: Diagnostic::of_problem(&e.sources, &p), span: Some(p.span) }),
        };
        let error = result.err().map(|p| Problem { span: p.span.filter(|_| p.diagnostic.at.file == file), ..p });
        let checked = error.is_none();

        let steps = trace.blocks.iter().flat_map(|b| &b.steps);
        let steps: Json = steps.map(|s| At::of(&e.sources[e.file as usize], s.at).json()).collect();
        let report = match &error {
            Some(p) => obj! { "error": p.diagnostic.json(), "steps": steps },
            None => {
                let directives = e.env.reports.iter().filter(|r| r.at.file == e.file);
                obj! {
                    "steps": steps,
                    "directives": directives.map(|r| obj! { "directive": &r.directive, "output": &r.output }).collect::<Json>(),
                    "axiomFree": !e.env.order.iter().any(|n| e.is_axiom(*n) || e.k.env.axioms(*n).iter().next().is_some()),
                    "holes": e.env.holes.iter().map(|h| At::place(&e.sources, h.at).json()).collect::<Json>(),
                }
            }
        };
        let info = Info::new(&mut e, trace, checked, error);
        (Program { e, source: Source::new(file.into(), text.into()), info, checked }, report)
    }

    /// The goals at a position, which counts from 0.
    pub fn info(&mut self, line: u32, column: u32) -> Option<Json> {
        let at = offset(&self.source.text, line, column)? as u32;
        self.info.at(&mut self.e, &self.source, at)
    }

    /// Whether the module at `path` came from the checked library. None if the program does not use it.
    pub fn library(&self, path: &str) -> Option<bool> {
        self.e.library.as_ref()?.is_used(&normal(Path::new(path)))
    }

    pub fn compile(&mut self) -> Result<Vec<u8>, String> {
        if !self.checked || !self.e.env.holes.is_empty() {
            return Err("Resolve errors and holes before running".into());
        }
        // The operations of an edited BigUInt.taut may have another meaning.
        let edited = ["stdlib/BigUInt.taut", "stdlib/WellFounded.taut"].iter().any(|m| self.library(m) == Some(false));
        let e = &mut self.e;
        let (mut module, _) = tautic_erase::extract(e, &tautic_erase::Options { axiom_free: true, ..Default::default() })?;
        let mut facts = tautic_erase::facts::facts(e, &module);
        facts.numbers &= !edited;
        e.reading(|session| {
            prepare::integers(&mut module, &mut session.names, &facts);
            if entry::uses_requests(&module, &session.names) {
                return Err("This program needs the operating system. Compile it with the tautic command.".into());
            }
            wasm::emit(&module, &session.names).map_err(|e| format!("WebAssembly compilation failed: {e}"))
        })
    }
}
