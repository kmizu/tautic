//! `tautic doc`: what a file declares, as Markdown.

use crate::check::{Facts, shown};
use std::fmt::Write;
use tautic_elab::{Elab, Name, pretty};
use tautic_syntax::names::is_local;

/// The documentation of the file that `e` has checked. `path` is shown as its source.
pub fn markdown(e: &Elab, path: &str) -> String {
    let facts = Facts::of(e, false, false);
    let module = path.rsplit(['/', '\\']).next().unwrap_or(path);
    let trust = match (&facts.axioms[..], &facts.partial[..]) {
        ([], []) => "100% axiom-free, total".to_owned(),
        ([], partial) => format!("100% axiom-free (partial: {})", partial.join(", ")),
        (axioms, _) => format!("uses axiom(s): {}", axioms.join(", ")),
    };
    let mut names: Vec<Name> = e.env.order.iter().copied().filter(|n| !e.env.copies.has(*n)).collect();
    names.sort_by(|a, b| e.text(*a).cmp(e.text(*b)));
    names.dedup();
    let types: Vec<Name> = names.iter().copied().filter(|n| e.inductive(*n).is_some()).collect();
    let is_public = |n: &Name| !e.text(*n).starts_with('$') && !is_local(e.text(*n));
    let defs = names.iter().copied().filter(|n| e.def(*n).is_some()).filter(is_public);
    let (properties, functions): (Vec<Name>, Vec<Name>) = defs.partition(|n| e.def(*n).is_some_and(|d| d.property));

    let mut out = String::new();
    let _ = write!(
        out,
        "# Module `{}`\n\n- **Source**: `{}`\n- **Verification Status**: {trust}\n- **Summary**: {} types, {} functions, {} verified properties\n\n",
        module.strip_suffix(".taut").unwrap_or(module),
        path.replace('\\', "/"),
        types.len(),
        functions.len(),
        properties.len()
    );
    if !types.is_empty() {
        out += "## Data Types\n\n";
        types.iter().for_each(|n| data(e, &mut out, *n));
    }
    let ty = |n: Name| e.show_with(e.def(n).unwrap().ty, &[]).replace('|', "\\|");
    if !functions.is_empty() {
        out += "## Functions\n\n| Function | Signature | Totality |\n| --- | --- | --- |\n";
        for n in functions {
            let totality = if e.def(n).is_some_and(|d| d.partial) { "partial" } else { "total" };
            let _ = writeln!(out, "| `{}` | `{}` | {totality} |", e.text(n), ty(n));
        }
        out += "\n";
    }
    if !properties.is_empty() {
        out += "## Verified Properties\n\n| Property | Specification | Axioms |\n| --- | --- | --- |\n";
        for n in properties {
            let axioms = shown(e, e.k.env.axioms(n).iter().copied()).join(", ");
            let axioms = if axioms.is_empty() { "0 (axiom-free)" } else { &axioms };
            let _ = writeln!(out, "| `{}` | `{}` | {axioms} |", e.text(n), ty(n));
        }
        out += "\n";
    }
    out
}

fn data(e: &Elab, out: &mut String, name: Name) {
    let d = e.inductive(name).unwrap();
    let names = e.env.types.get(name).cloned().unwrap_or_default();
    let list = |names: &[Name], types: &[tautic_elab::Term]| {
        let one = |(i, t): (usize, &tautic_elab::Term)| format!("{}: {}", names.get(i).map_or("_", |n| e.text(*n)), e.show_with(*t, &[]));
        types.iter().enumerate().map(one).collect::<Vec<_>>().join(", ")
    };
    let params = if d.params.is_empty() { String::new() } else { format!("[{}]", list(&names.params, &d.params)) };
    let _ = write!(out, "### `{}{params} : {}`\n\n", e.text(name), pretty::sort(d.sort));
    if d.ctors.is_empty() {
        return;
    }
    *out += "```scala\n";
    for (i, c) in d.ctors.iter().enumerate() {
        let fields = names.fields.get(i).map_or(&[][..], |f| f);
        let fields = if c.fields.is_empty() { String::new() } else { format!("({})", list(fields, &c.fields)) };
        let _ = writeln!(out, "case {}{fields}", e.text(c.name));
    }
    *out += "```\n\n";
}
