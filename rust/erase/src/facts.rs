//! What the output needs to know besides the code.

use std::path::Path;
use tautic_elab::{Elab, Fast, Name};
use tautic_extracted::facts::Set;
use tautic_extracted::{At, Facts, Module, Param, Passing};
use tautic_syntax::names::is_private;
use tautic_syntax::{FileId, sym, tree};

/// The functions of Hash.taut that the runtime also has.
const FAST: [&str; 4] = ["sha256", "hmacSha256", "pbkdf2Sha256", "pbkdf2More"];

/// The facts about a checked program.
pub fn facts(e: &mut Elab, m: &Module) -> Facts {
    let mut facts = Facts { traits: e.env.traits.iter().map(|(n, _)| (n, ())).collect(), ..Facts::default() };
    let mut defs = vec![];
    for (name, d) in e.env.written.iter() {
        let at = |span| At { file: d.at.file, span };
        facts.sites.insert(name, at(d.at.span));
        let Some(params) = &d.params else { continue };
        defs.push(name);
        for p in params {
            let passing = p.passing.map(|way| match way {
                tree::Passing::Own => Passing::Own,
                tree::Passing::Borrow => Passing::Borrow,
                tree::Passing::Once => Passing::Once,
                tree::Passing::OwnOnce => Passing::OwnOnce,
            });
            facts.params.push(Param { def: name, name: p.name, passing, at: at(p.span) });
        }
    }
    // The program comes first, then its imports in the order in which they were loaded.
    let order: Fast<FileId, usize> = e.env.modules.in_order().filter(|f| **f != e.file).enumerate().map(|(i, f)| (*f, i + 1)).collect();
    facts.params.sort_unstable_by_key(|p| (order.get(&p.at.file).copied().unwrap_or(0), p.at.span.start));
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
