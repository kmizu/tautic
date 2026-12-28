//! A checker for one document. It keeps the checked imports while none of their sources change, so an edit only checks
//! the document itself.

use super::definitions::{Definitions, Index};
use crate::diagnostic::Diagnostic;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tautic_elab::{Elab, Mark};
use tautic_syntax::modules::{Module, Options, Packages};
use tautic_syntax::source::Problem;
use tautic_syntax::tree::{Decl, Range, DeclId, Tree};
use tautic_syntax::{Name, Span};

/// Sources and terms of earlier versions are only given back with the whole checker.
const VERSIONS: u32 = 300;

/// Where a document looks for modules, and the unsaved texts of other files.
pub struct World<'a> {
    pub paths: &'a [PathBuf],
    pub overrides: HashMap<PathBuf, String>,
    pub packages: Packages,
}

struct Base {
    imports: Vec<Name>,
    index: Rc<Index>,
    mark: Mark,
}

#[derive(Default)]
pub struct Bench {
    elab: Option<Elab>,
    base: Option<Base>,
    versions: u32,
    /// The start of a document whose declarations are checked, after the imports.
    earlier: Option<(String, Mark)>,
}

/// A document that was read, before its declarations are checked.
pub struct Opened {
    pub module: Result<Module, Problem>,
    pub tree: Tree,
    /// Errors and warnings of the parser.
    pub problems: Vec<Problem>,
    pub index: Rc<Index>,
    /// The files that were looked for, with the import that led there.
    pub looked: HashMap<PathBuf, Span>,
}

impl Opened {
    pub fn is_whole(&self) -> bool {
        self.module.is_ok() && self.problems.iter().all(|p| p.warning)
    }

    /// The names of the document. Without `partly` only a document without syntax errors has declarations.
    pub fn definitions(&self, e: &mut Elab, file: &str, text: &str, partly: bool) -> Definitions {
        let tree = Some(&self.tree).filter(|_| partly || self.is_whole());
        let mut found = e.reading(|s| Definitions::new(s, file, text, self.module.as_ref().ok(), tree));
        if tree.is_some() {
            found.set_imported(self.index.clone());
        }
        found
    }

    pub fn errors(&self, e: &Elab) -> Vec<Diagnostic> {
        let first = self.module.as_ref().err();
        first.into_iter().chain(self.problems.iter().filter(|p| !p.warning)).map(|p| Diagnostic::of_problem(&e.sources, p)).collect()
    }
}

impl Bench {
    /// The checker, after `open`.
    pub fn elab(&mut self) -> &mut Elab {
        self.elab.get_or_insert_with(Elab::on_stack)
    }

    /// Reads a document and checks its imports. The checker then only knows these.
    pub fn open(&mut self, path: &Path, text: &str, world: &World) -> Opened {
        self.versions += 1;
        if self.versions > VERSIONS || self.base.is_none() {
            self.reset();
        }
        let fresh = self.base.is_none();
        self.configure(world);
        if let (Some(base), Some(e)) = (&self.base, &mut self.elab) {
            e.undo(base.mark);
        }
        self.earlier = None;
        let opened = self.read(path, text);
        // A checker that has read an old version of a file starts again.
        if !fresh && !self.is_current(&opened, world) {
            self.reset();
            self.configure(world);
            let opened = self.read(path, text);
            return self.with_imports(path, text, opened, world);
        }
        if fresh { self.with_imports(path, text, opened, world) } else { self.with_index(opened) }
    }

    fn reset(&mut self) {
        *self = Bench::default();
    }

    fn configure(&mut self, world: &World) {
        let e = self.elab();
        e.files.paths = world.paths.to_vec();
        e.files.packages = world.packages.clone();
        e.files.loader.overrides = world.overrides.clone();
        e.now.holes_are_sorry = true;
        e.seen_holes.clear();
    }

    fn read(&mut self, path: &Path, text: &str) -> Opened {
        let e = self.elab();
        let files = std::mem::take(&mut e.files);
        let mut loader = files.loader;
        let options = Options { paths: files.paths, packages: files.packages, ..Default::default() };
        let (module, (tree, problems)) = e.reading(|session| {
            let module = loader.resolve(session, path, Some(text), &options);
            let parsed = module.as_ref().map(|m| m.parse(session)).unwrap_or_default();
            (module, parsed)
        });
        let looked = std::mem::take(&mut loader.looked);
        e.files = tautic_elab::check::Files { loader, paths: options.paths, packages: options.packages, ..Default::default() };
        Opened { module, tree, problems, index: Rc::default(), looked }
    }

    fn is_current(&self, opened: &Opened, world: &World) -> bool {
        let (Ok(module), Some(base), Some(e)) = (&opened.module, &self.base, &self.elab) else { return false };
        let same = |m: &Rc<tautic_syntax::modules::Loaded>| {
            let known = &*e.sources[m.file as usize].text;
            match world.overrides.get(&m.path) {
                Some(text) => text == known,
                None => std::fs::read_to_string(&m.path).is_ok_and(|text| text == known),
            }
        };
        leading(&opened.tree, opened.tree.top) == base.imports && module.dependencies.iter().all(same)
    }

    /// Imports with an error are left to the check of the document, which reports it.
    fn with_imports(&mut self, path: &Path, text: &str, mut opened: Opened, world: &World) -> Opened {
        let Ok(module) = &opened.module else { return opened };
        let mut index = Index::default();
        let e = self.elab();
        let options = Options { paths: world.paths.to_vec(), packages: world.packages.clone(), imported: true, ..Default::default() };
        let mut loader = std::mem::take(&mut e.files.loader);
        e.reading(|session| {
            for m in &module.dependencies {
                if let Ok(module) = loader.resolve(session, &m.path, None, &options) {
                    let tree = module.parse(session).0;
                    index.add(session, &module, &tree);
                }
            }
        });
        e.files.loader = loader;
        opened.index = Rc::new(index);
        let imports = leading(&opened.tree, opened.tree.top);
        if e.load_imports(path, text) {
            let mark = e.mark();
            self.base = Some(Base { imports, index: opened.index.clone(), mark });
        } else {
            let index = opened.index;
            self.reset();
            self.configure(world);
            opened = self.read(path, text);
            opened.index = index;
        }
        opened
    }

    fn with_index(&self, mut opened: Opened) -> Opened {
        if let Some(base) = &self.base {
            opened.index = base.index.clone();
        }
        opened
    }

    /// Makes `opened` the file whose declarations are checked next. `before` gives those before the place of interest,
    /// which start with `text`.
    pub fn enter(&mut self, opened: Opened, text: &str, before: impl FnOnce(&mut Elab) -> Vec<DeclId>) {
        let earlier = self.earlier.take();
        let base = self.base.as_ref().map(|b| b.mark);
        let e = self.elab();
        let Ok(module) = opened.module else { return };
        (e.tree, e.file) = (opened.tree, module.file);
        (e.now.scope, e.now.targets) = (module.scope, module.targets);
        let mark = match earlier {
            Some((known, mark)) if known == text => {
                e.undo(mark);
                mark
            }
            _ => {
                if let Some(mark) = base {
                    e.undo(mark);
                }
                let decls = before(e);
                e.check_all(&decls);
                e.mark()
            }
        };
        e.seen_holes.clear();
        self.earlier = Some((text.to_owned(), mark));
    }

    /// Like `open`, but what was checked for `enter` stays, if the imports are the same.
    pub fn reopen(&mut self, path: &Path, text: &str, world: &World) -> Opened {
        if self.base.is_some() && self.versions < VERSIONS {
            self.versions += 1;
            let opened = self.read(path, text);
            if self.is_current(&opened, world) {
                return self.with_index(opened);
            }
        }
        self.open(path, text, world)
    }
}

/// The modules that a document imports before anything else.
fn leading(tree: &Tree, decls: Range<DeclId>) -> Vec<Name> {
    let mut found = vec![];
    for d in tree.get(decls) {
        match tree[*d] {
            Decl::ImportDecl { module, .. } => found.push(module),
            Decl::ModuleDecl { declarations, .. } => {
                found.extend(leading(tree, declarations));
                break;
            }
            _ => break,
        }
    }
    found
}
