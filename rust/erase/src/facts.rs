//! What the output needs to know besides the code.

use std::path::Path;
use tautic_elab::{Elab, Name};
use tautic_extracted::facts::Set;
use tautic_extracted::{At, Facts, Module, Param, Passing};
use tautic_syntax::names::is_private;
use tautic_syntax::tree::{Decl, DeclId, Def, Range, Spanned, Tree};
use tautic_syntax::{FileId, sym, tree};

/// The functions of Hash.taut that the runtime also has.
const FAST: [&str; 4] = ["sha256", "hmacSha256", "pbkdf2Sha256", "pbkdf2More"];

/// The facts about a checked program, whose trees `e` has kept.
pub fn facts(e: &mut Elab, m: &Module) -> Facts {
    let mut facts = Facts { traits: e.env.traits.iter().map(|(n, _)| (n, ())).collect(), ..Facts::default() };
    let mut defs = vec![];
    for (file, tree) in e.files.kept.iter().map(|(file, tree)| (*file, tree.as_ref().unwrap_or(&e.tree))) {
        let mut found = Found { tree, file, facts: &mut facts, defs: &mut defs };
        found.all(tree.top);
    }
    let hidden = |n: &Name| is_private(e.text(*n)) || e.now.scope.unexported.contains_key(n);
    facts.unexported = defs.into_iter().chain(m.defs.iter().map(|d| d.name)).filter(hidden).map(|n| (n, ())).collect::<Set>();
    facts.numbers = from_library(e, "BigUInt");
    facts.divisions = from_library(e, "WellFounded");
    if from_library(e, "Hash") {
        let fast = FAST.iter().filter_map(|f| e.k.names.find(f));
        facts.fast = fast.filter(|n| e.def(*n).is_some_and(|d| d.ground_only && d.transparent)).map(|n| (n, ())).collect();
    }
    facts
}

/// Whether a module is the one of the standard library, and no other module replaces a part of the library.
fn from_library(e: &Elab, module: &str) -> bool {
    let imported = |name: Name| e.env.modules.get(name).filter(|f| **f != e.file).map(|f| Path::new(&e.sources[*f as usize].path));
    let Some(library) = e.k.names.find(module).and_then(imported).and_then(Path::parent) else { return false };
    imported(sym::PRELUDE).and_then(Path::parent) == Some(library)
        && e.env.modules.iter().filter_map(|(n, _)| imported(n)).all(|file| {
            file.parent() == Some(library) || !file.file_name().is_some_and(|name| library.join(name).exists())
        })
}

struct Found<'a> {
    tree: &'a Tree,
    file: FileId,
    facts: &'a mut Facts,
    /// The definitions that are no properties.
    defs: &'a mut Vec<Name>,
}

impl Found<'_> {
    fn all(&mut self, decls: Range<DeclId>) {
        for &d in self.tree.get(decls) {
            let name = match self.tree[d] {
                Decl::ModuleDecl { declarations, .. } | Decl::MutualDecl { declarations } | Decl::MutualTypes { declarations } => {
                    self.all(declarations);
                    continue;
                }
                Decl::DefDecl { def } => {
                    if !def.property {
                        self.params(&def);
                    }
                    def.name
                }
                Decl::ValDecl { name, .. } | Decl::EnumDecl { name, .. } | Decl::CaseClassDecl { name, .. } => name,
                _ => continue,
            };
            self.facts.sites.insert(name, At { file: self.file, span: d.span(self.tree) });
        }
    }

    fn params(&mut self, def: &Def) {
        self.defs.push(def.name);
        for p in self.tree.get(def.value_params) {
            let passing = p.passing.map(|way| match way {
                tree::Passing::Own => Passing::Own,
                tree::Passing::Borrow => Passing::Borrow,
                tree::Passing::Once => Passing::Once,
                tree::Passing::OwnOnce => Passing::OwnOnce,
            });
            self.facts.params.push(Param { def: def.name, name: p.name, passing, at: At { file: self.file, span: p.span } });
        }
    }
}
