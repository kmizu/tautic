//! The source files below the folders of the editor: their symbols, and the uses of a name in all of them.

use super::bench::World;
use super::definitions::{Definition, Definitions, Outline};
use super::places::{Loc, path_of, uri_of};
use crate::files::{Scan, scan};
use crate::packages::Store;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tautic_elab::Elab;
use tautic_elab::json::Json;
use tautic_syntax::Session;
use tautic_syntax::lexer::{Kind, tokenize};
use tautic_syntax::modules::{Loader, Options, normal};
use tautic_syntax::source::Span;

/// A file with its names, open in the editor or not.
#[derive(Clone, Copy)]
pub struct Buffer<'a> {
    pub uri: &'a str,
    pub text: &'a str,
    pub definitions: &'a Definitions,
}

/// A file that is not open.
pub struct Closed {
    pub uri: String,
    pub text: String,
    pub definitions: Definitions,
}

impl Closed {
    pub fn buffer(&self) -> Buffer<'_> {
        Buffer { uri: &self.uri, text: &self.text, definitions: &self.definitions }
    }
}

/// The symbols of a file on disk, for the text that it had.
struct Known {
    text: String,
    dependencies: Vec<PathBuf>,
    outline: Rc<[Outline]>,
}

#[derive(Default)]
pub struct Workspace {
    roots: Vec<PathBuf>,
    known: HashMap<PathBuf, Known>,
}

/// A symbol with its file and the names around it.
pub struct Symbol {
    pub uri: String,
    pub container: String,
    pub name: String,
    pub kind: u32,
    pub at: Loc,
}

fn options(path: &Path, world: &World) -> Options {
    Options { paths: paths_for(path, world.paths), packages: Store::default().of(path), ..Default::default() }
}

/// The directory of a file comes first.
pub fn paths_for(file: &Path, paths: &[PathBuf]) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = vec![];
    for p in normal(file).parent().map(Path::to_owned).into_iter().chain(paths.iter().map(|p| normal(p))) {
        if !all.contains(&p) {
            all.push(p);
        }
    }
    all
}

/// The names of a file, if it has no syntax error.
fn names(path: &Path, text: &str, world: &World) -> Option<Definitions> {
    let mut session = Session::default();
    let mut loader = Loader::default();
    loader.overrides = world.overrides.clone();
    let module = loader.resolve(&mut session, path, Some(text), &options(path, world)).ok()?;
    let (tree, problems) = module.parse(&mut session);
    let whole = problems.iter().all(|p| p.warning);
    whole.then(|| Definitions::new(&mut session, &path.display().to_string(), text, Some(&module), Some(&tree)))
}

/// Whether `name` is a word of the text. This needs no parser.
fn mentions(text: &str, name: &str) -> bool {
    if !text.contains(name) {
        return false;
    }
    let mut session = Session::default();
    let file = session.add(String::new(), text.into());
    match tokenize(&mut session.names, &mut vec![], file, text, Span::new(0, text.len())) {
        Ok(tokens) => tokens.iter().any(|t| match t.kind {
            Kind::Ident => session.names.get(t.value) == name,
            Kind::InterpStr => text[t.span.start as usize..t.span.end as usize].contains(name),
            _ => false,
        }),
        Err(_) => true,
    }
}

fn is_identifier(text: &str) -> bool {
    let mut session = Session::default();
    let file = session.add(String::new(), text.into());
    let tokens = tokenize(&mut session.names, &mut vec![], file, text, Span::new(0, text.len()));
    let is = |t: &tautic_syntax::lexer::Token| t.kind == Kind::Ident && session.names.get(t.value) == text;
    matches!(tokens.as_deref(), Ok([one, end]) if is(one) && end.kind == Kind::Eof)
}

fn matches(uri: &str, container: &str, items: &[Outline], key: &str, found: &mut Vec<Symbol>) {
    for i in items {
        let full = if container.is_empty() { i.name.clone() } else { format!("{container}.{}", i.name) };
        if full.to_lowercase().contains(key) {
            let (container, name) = (container.to_owned(), i.name.clone());
            found.push(Symbol { uri: uri.into(), container, name, kind: i.kind, at: i.selection.clone() });
        }
        matches(uri, &full, &i.children, key, found);
    }
}

impl Workspace {
    pub fn initialize(&mut self, params: &Json) {
        let folders = params.get("workspaceFolders").and_then(Json::arr).unwrap_or(&[]);
        let mut uris: Vec<&str> = folders.iter().filter_map(|f| f.get("uri")?.str()).collect();
        if uris.is_empty() {
            uris.extend(params.get("rootUri").and_then(Json::str));
        }
        self.roots.clear();
        for p in uris.into_iter().filter_map(path_of).map(|p| normal(&p)) {
            // The root of a disk is too much to read.
            if p.parent().is_some() && p.is_dir() && !self.roots.contains(&p) {
                self.roots.push(p);
            }
        }
    }

    pub fn forget(&mut self, changed: &HashSet<PathBuf>) {
        self.known.retain(|p, k| !changed.contains(p) && !k.dependencies.iter().any(|d| changed.contains(d)));
    }

    pub fn symbols(&mut self, open: &[Buffer], query: &str, world: &World) -> Vec<Symbol> {
        let key = query.trim().to_lowercase();
        let mut found = vec![];
        for b in open {
            matches(b.uri, "", &b.definitions.outline, &key, &mut found);
        }
        let mut files = scan(&self.roots, Scan { best_effort: true, links: false }).unwrap_or_default();
        files.retain(|p| !world.overrides.contains_key(p));
        let present: HashSet<&PathBuf> = files.iter().collect();
        self.known.retain(|p, _| present.contains(p));
        for p in &files {
            let Ok(text) = std::fs::read_to_string(p) else { continue };
            if self.known.get(p).is_none_or(|k| k.text != text) {
                self.known.remove(p);
                let Some(d) = names(p, &text, world) else { continue };
                self.known.insert(p.clone(), Known { text, dependencies: d.dependencies, outline: d.outline.into() });
            }
            matches(&uri_of(p), "", &self.known[p].outline, &key, &mut found);
        }
        found.sort_by_cached_key(|s| {
            let name = s.name.to_lowercase();
            let rank = if name == key { 0 } else { 2 - name.starts_with(&key) as u32 };
            (rank, name, s.uri.clone(), s.at.span.start)
        });
        found
    }

    /// Whether the editor may change a file: only below its folders, also behind links.
    pub fn editable(&self, uri: &str) -> bool {
        let Some(p) = path_of(uri).map(|p| normal(&p)) else { return false };
        let real = |p: &Path| p.canonicalize().ok();
        !p.is_symlink()
            && self.roots.iter().any(|r| p.starts_with(r) && real(&p).zip(real(r)).is_some_and(|(p, r)| p.starts_with(r)))
    }

    pub fn read(&self, uri: &str, world: &World) -> Option<Closed> {
        let path = normal(&path_of(uri)?);
        let text = std::fs::read_to_string(&path).ok()?;
        Some(Closed { uri: uri.into(), definitions: names(&path, &text, world)?, text })
    }

    /// The files that are not open and contain the name, or the one that is to replace it.
    pub fn closed(&self, target: &Definition, replacement: Option<&str>, world: &World) -> Result<Vec<Closed>, String> {
        let mut found = vec![];
        for p in scan(&self.roots, Scan::default()).map_err(|e| e.to_string())? {
            if world.overrides.contains_key(&p) {
                continue;
            }
            let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            let mentioned = mentions(&text, &target.name);
            if !mentioned && !replacement.is_some_and(|n| !n.is_empty() && mentions(&text, n)) {
                continue;
            }
            match names(&p, &text, world) {
                Some(mut definitions) => {
                    definitions.link(target);
                    found.push(Closed { uri: uri_of(&p), text, definitions });
                }
                None if replacement.is_some() && mentioned => return Err(format!("Cannot parse {}", p.display())),
                None => (),
            }
        }
        Ok(found)
    }

    /// Checks the workspace as it would be after a rename. `edits` has the places of `name` by file.
    pub fn check_rename(
        &self,
        name: &str,
        replacement: &str,
        edits: &[(Buffer, Vec<Span>)],
        buffers: &[Buffer],
        target: &Loc,
        world: &World,
    ) -> Result<(), String> {
        if !is_identifier(replacement) || replacement == "_" || replacement == name {
            return Err("Choose a different, non-reserved identifier.".into());
        }
        for b in buffers {
            if !b.definitions.parsed && mentions(b.text, name) {
                return Err(format!("Cannot safely analyze {}.", b.uri));
            }
            if b.definitions.depends_on(&target.file) && b.definitions.has_name(replacement) {
                return Err(format!("'{replacement}' already occurs in {}.", b.uri));
            }
        }
        let mut overrides = world.overrides.clone();
        let mut changed = vec![];
        for (b, places) in edits {
            if !self.editable(b.uri) {
                return Err("Rename would edit a file outside the workspace.".into());
            }
            if b.definitions.has_name(replacement) {
                return Err(format!("'{replacement}' already occurs in {}.", b.uri));
            }
            let mut places = places.clone();
            places.sort_by_key(|s| std::cmp::Reverse(s.start));
            let mut text = b.text.to_owned();
            for s in places {
                let at = s.start as usize..s.end as usize;
                if text.get(at.clone()) != Some(name) {
                    return Err("The declaration changed. Refresh the document before renaming.".into());
                }
                text.replace_range(at, replacement);
            }
            let path = normal(&path_of(b.uri).ok_or("Rename would edit a file outside the workspace.")?);
            changed.push((path.clone(), b));
            overrides.insert(path, text);
        }
        for (path, b) in changed {
            let file = path.file_name().unwrap_or_default().to_string_lossy();
            if !world.overrides.contains_key(&path) && std::fs::read_to_string(&path).ok().as_deref() != Some(b.text) {
                return Err(format!("{file} changed on disk. Retry the rename."));
            }
            let mut e = Elab::on_stack();
            let Options { paths, packages, .. } = options(&path, world);
            (e.files.paths, e.files.packages) = (paths, packages);
            e.files.loader.overrides = overrides.clone();
            e.now.holes_are_sorry = true;
            if let Err(errors) = e.check_program(&path, Some(&overrides[&path])) {
                return Err(format!("Rename would fail verification in {file}: {}", errors[0].problem.message));
            }
        }
        Ok(())
    }
}
