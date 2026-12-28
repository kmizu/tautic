//! Finds the module of the standard library that a program did not import. Only errors use it, so it reads the text of
//! the files and does not check them.

use crate::{Elab, Name};
use std::collections::HashMap;

#[derive(Default)]
pub struct Index {
    /// For a function or type its modules.
    functions: HashMap<String, Vec<String>>,
    /// The same for the name of a type and what can follow a dot after its values.
    methods: HashMap<(String, String), Vec<String>>,
}

fn word(text: &str) -> (&str, &str) {
    text.split_at(text.find(|c: char| c != '_' && !c.is_ascii_alphanumeric()).unwrap_or(text.len()))
}

/// `(name, value)` of `@method(name, value)`
fn method(line: &str) -> Option<(&str, &str)> {
    let (name, rest) = word(line.trim().strip_prefix("@method(")?);
    let (value, rest) = word(rest.strip_prefix(',').unwrap_or(rest).trim_start());
    (rest == ")" && !name.is_empty()).then_some((name, value))
}

/// The names of the parameters with the names of their types.
fn parameters(text: &str) -> Vec<(&str, &str)> {
    let found = text.match_indices(": ").filter_map(|(i, _)| {
        let start = text[..i].rfind(|c: char| c != '_' && !c.is_ascii_alphanumeric()).map_or(0, |j| j + 1);
        let (ty, _) = word(&text[i + 2..]);
        (start < i && !ty.is_empty()).then_some((&text[start..i], ty))
    });
    found.collect()
}

impl Index {
    fn read(&mut self, module: &str, text: &str) {
        let add = |all: &mut Vec<String>| {
            if !all.iter().any(|m| m == module) {
                all.push(module.to_owned());
            }
        };
        let mut notes = vec![];
        for line in text.lines() {
            if let Some(note) = method(line) {
                notes.push(note);
                continue;
            }
            let data = ["  export case class ", "  export enum "].iter().find_map(|p| line.strip_prefix(p));
            if let Some(rest) = data {
                notes.clear();
                add(self.functions.entry(word(rest).0.to_owned()).or_default());
            } else if let Some(rest) = line.strip_prefix("  export def ") {
                let (name, rest) = word(rest);
                let types = parameters(rest);
                add(self.functions.entry(name.to_owned()).or_default());
                for (short, value) in std::iter::once((name, "")).chain(notes.drain(..)) {
                    let owner = if value.is_empty() { types.first() } else { types.iter().find(|t| t.0 == value) };
                    if let Some((_, owner)) = owner {
                        add(self.methods.entry(((*owner).to_owned(), short.to_owned())).or_default());
                    }
                }
            }
        }
    }
}

impl Elab {
    fn library_index(&mut self) -> Option<&Index> {
        if self.index.is_none() {
            let mut index = Index::default();
            let mut files: Vec<_> = std::fs::read_dir(self.library_directory()?).ok()?.flatten().map(|f| f.path()).collect();
            files.retain(|p| p.extension().is_some_and(|e| e == "taut"));
            files.sort();
            for path in files {
                if let (Some(module), Ok(text)) = (path.file_stem(), std::fs::read_to_string(&path)) {
                    index.read(&module.to_string_lossy(), &text);
                }
            }
            self.index = Some(index);
        }
        self.index.as_ref()
    }

    fn import_hint(&self, name: Name, mut modules: Vec<String>) -> Option<String> {
        modules.retain(|m| !self.k.names.find(m).is_some_and(|m| self.env.modules.has(m)));
        modules.sort();
        let all: Vec<String> = modules.iter().map(|m| format!("'import {m}.*'")).collect();
        (!all.is_empty()).then(|| format!("Add {} for '{}'", all.join(" or "), self.text(name)))
    }

    pub(crate) fn library_function_hint(&mut self, name: Name) -> Option<String> {
        let text = self.text(name).to_owned();
        let modules = self.library_index()?.functions.get(&text)?.clone();
        self.import_hint(name, modules)
    }

    pub(crate) fn library_method_hint(&mut self, owner: Option<Name>, name: Name) -> Option<String> {
        let key = (self.text(owner?).to_owned(), self.text(name).to_owned());
        let modules = self.library_index()?.methods.get(&key)?.clone();
        self.import_hint(name, modules)
    }
}
