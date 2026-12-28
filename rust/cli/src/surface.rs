//! `tautic surface`: the exported declarations of a file without their bodies. Nothing is checked.

use crate::check::Input;
use crate::diagnostic::{At, Diagnostic};
use crate::packages::Store;
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::modules::{Loader, Module, Options};
use tautic_syntax::names::readable;
use tautic_syntax::tree::{Decl, DeclId, Spanned, Tree};
use tautic_syntax::{Name, Session, sym};

pub struct Signature {
    pub name: String,
    pub text: String,
    pub property: bool,
}

pub struct Surface {
    pub module: String,
    pub imports: Vec<String>,
    pub declarations: Vec<String>,
    pub signatures: Vec<Signature>,
}

impl Surface {
    pub fn json(&self) -> Json {
        obj! {
            "module": &self.module,
            "imports": self.imports.iter().collect::<Json>(),
            "declarations": self.declarations.iter().collect::<Json>(),
            "exports": self.signatures.iter().map(|s| &s.text).collect::<Json>(),
        }
    }
}

pub fn of(input: Input) -> Result<Surface, Diagnostic> {
    let read;
    let text = match input.text {
        Some(text) => text,
        None => {
            let path = input.file.display();
            let failed = |e| Diagnostic::error("E001", format!("Cannot read {path}: {e}"), At::nowhere("<synthetic>"));
            read = std::fs::read_to_string(input.file).map_err(failed)?;
            &read
        }
    };
    let mut session = Session::default();
    let options = Options { paths: input.paths.to_vec(), packages: Store::default().of(input.file), ..Default::default() };
    let module = Loader::default().resolve(&mut session, input.file, Some(text), &options);
    let module = module.map_err(|p| Diagnostic::of_problem(&session.sources, &p))?;
    let (tree, problems) = module.parse(&mut session);
    let header = &module.scanned.header;
    let texts = |names: &mut dyn Iterator<Item = Name>| names.map(|n| session.names.get(n).to_owned()).collect();
    let mut signatures = vec![];
    if problems.iter().all(|p| p.warning) {
        let read = Read { session: &session, module: &module, tree: &tree, text };
        tree.get(tree.top).iter().for_each(|d| read.declared(*d, &mut signatures));
    }
    Ok(Surface {
        module: session.names.get(header.module).to_owned(),
        imports: texts(&mut header.imports.iter().map(|i| i.module)),
        declarations: texts(&mut header.declarations.iter().copied()),
        signatures,
    })
}

struct Read<'a> {
    session: &'a Session,
    module: &'a Module,
    tree: &'a Tree,
    text: &'a str,
}

impl Read<'_> {
    fn declared(&self, d: DeclId, out: &mut Vec<Signature>) {
        let span = d.span(self.tree);
        let (name, property, until) = match self.tree[d] {
            Decl::ModuleDecl { declarations, .. } | Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
                return self.tree.get(declarations).iter().for_each(|d| self.declared(*d, out));
            }
            Decl::DefDecl { def } if !def.anonymous => (def.name, def.property, def.body.span(self.tree).start),
            Decl::ValDecl { name, value, .. } => (name, false, value.span(self.tree).start),
            Decl::EnumDecl { name, .. } => (name, false, span.end),
            Decl::CaseClassDecl { name, annotations, .. } => {
                let is_trait = self.tree.get(annotations).iter().any(|m| m.name == sym::TRAIT);
                // The span of a `case class` ends before its closing parenthesis.
                let close = || self.text[span.end as usize - 1..].find(')').map_or(span.end, |i| span.end + i as u32);
                (name, false, if is_trait { span.end } else { close() })
            }
            Decl::AxiomDecl { name, .. } => (name, true, span.end),
            _ => return,
        };
        let name = readable(self.session.names.get(name)).into_owned();
        let exports = &self.module.scanned.header.exports;
        if self.session.names.find(&name).is_some_and(|n| exports.contains_key(&n)) {
            let text = signature(&self.text[span.start as usize..until as usize]);
            out.push(Signature { name, text, property });
        }
    }
}

/// On one line, without what leads to the body.
fn signature(text: &str) -> String {
    let words: Vec<&str> = text.split_ascii_whitespace().collect();
    let line = words.join(" ").replace("( ", "(").replace(" )", ")");
    let mut rest = line.as_str();
    loop {
        rest = rest.trim_end();
        let keyword = rest.strip_suffix("do").filter(|r| !r.ends_with(|c: char| c == '_' || c.is_ascii_alphanumeric()));
        match rest.strip_suffix(['{', '=']).or(keyword) {
            Some(shorter) => rest = shorter,
            None => return rest.trim().to_owned(),
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_signature_ends_before_the_body() {
        assert_eq!(super::signature("def f(\n    x: A\n  ): AppIO[Unit] = {\n do "), "def f(x: A): AppIO[Unit]");
        assert_eq!(super::signature("def undo = "), "def undo");
    }
}
