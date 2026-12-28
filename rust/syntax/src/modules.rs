//! Finds the modules that a file imports and works out what each name in the file means.

use crate::header::{Header, Import, Scanned, read, stem};
use crate::names::{Members, Scope, hide, owned, packaged, readable};
use crate::source::{FileId, NO_FILE, Problem, Session, Span};
use crate::tree::Tree;
use crate::{Fast, Name, Names, Res};
use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

/// The packages that the project of a file may use. The empty name stands for the project itself.
#[derive(Clone, Default)]
pub struct Packages {
    pub project: Option<PathBuf>,
    pub sources: HashMap<String, PathBuf>,
    pub uses: HashMap<String, Vec<String>>,
    pub problem: Option<String>,
    /// The project needs another version of Tautic. None of its files is checked then.
    pub outdated: Option<String>,
}

impl Packages {
    /// The package that owns a file, or the empty name.
    fn owner(&self, file: &Path) -> String {
        if self.sources.is_empty() {
            return String::new();
        }
        let owner = |dir: &Path| self.sources.iter().filter(|(_, d)| *d == dir).map(|(n, _)| n).min().cloned();
        file.ancestors().skip(1).take(64).find_map(owner).unwrap_or_default()
    }

    /// Where a file of `owner` looks for modules. A package never sees modules of the project that uses it.
    fn directories(&self, owner: &str, paths: &[PathBuf]) -> Vec<PathBuf> {
        if owner.is_empty() {
            return paths.to_vec();
        }
        let hidden = |p: &PathBuf| self.project.as_ref().is_some_and(|root| p.starts_with(root)) && !p.to_string_lossy().ends_with("stdlib");
        std::iter::once(self.sources[owner].clone()).chain(paths.iter().filter(|p| !hidden(p)).cloned()).collect()
    }
}

/// The types behind literals, `if`, `===` and the logical operators. A module that declares one
/// replaces that part of the library, so all its names are used as written.
const CORE: [&str; 13] =
    ["Bool", "BigUInt", "List", "Eq", "And", "Or", "Not", "True", "False", "Exists", "Subset", "Pair", "Unit"];
/// `run` and `serve-web` look for these, so they keep their names.
const ENTRIES: [&str; 3] = ["main", "app", "webApp"];

fn is_core(names: &Names, n: Name) -> bool {
    CORE.contains(&names.get(n))
}

/// The public names of all modules in the standard library, whether a program imports them or not.
///
/// A project may declare the same names. It then gets other global names, which do not depend on
/// the modules that happen to be loaded.
struct Library {
    directory: PathBuf,
    names: Fast<Name, ()>,
    modules: Fast<Name, ()>,
    /// The spellings before a rename, with the present names. They still work outside the library, with the warning `W002`.
    former: Fast<Name, Name>,
    former_modules: Fast<Name, Name>,
}

impl Library {
    /// `BigUInt` was called `Nat` up to version 0.1.12, also inside the names of functions.
    fn before(names: &mut Names, present: &Fast<Name, ()>) -> Fast<Name, Name> {
        let mut former = Fast::default();
        for &n in present.keys() {
            let text = names.get(n);
            if text.contains("BigUInt") || text.contains("bigUInt") {
                let old = text.replace("BigUInt", "Nat").replace("bigUInt", "nat");
                let old = names.id(&old);
                if !present.contains_key(&old) {
                    former.insert(old, n);
                }
            }
        }
        former
    }
}

/// A module as its importers see it.
pub struct Loaded {
    pub path: PathBuf,
    /// Identifies it in the whole build.
    pub key: Name,
    pub file: FileId,
    package: String,
    header: Header,
    /// What it declares and what it passes on, with the global names.
    exported: Fast<Name, Name>,
    declared: Fast<Name, Name>,
    library: bool,
}

impl Loaded {
    /// Whether a selector can list `name`.
    pub fn offers(&self, name: Name) -> bool {
        self.exported.contains_key(&name)
    }
}

/// An import with what it leads to. Selected names that the library has changed are the present ones.
#[derive(Clone)]
struct Link {
    import: Import,
    module: Rc<Loaded>,
}

impl Link {
    fn offers(&self, name: Name) -> bool {
        self.import.only.as_ref().is_none_or(|only| only.contains(&name))
    }
    fn available(&self) -> impl Iterator<Item = (Name, Name)> + '_ {
        self.module.exported.iter().map(|(n, g)| (*n, *g)).filter(|(n, _)| self.offers(*n))
    }
}

/// A file with the meaning of its names, ready to be parsed.
pub struct Module {
    pub file: FileId,
    pub scanned: Rc<Scanned>,
    pub scope: Scope,
    /// The module behind each import, as the import writes it.
    pub targets: Fast<Name, Rc<Loaded>>,
    /// All modules that are reached.
    pub dependencies: Vec<Rc<Loaded>>,
}

impl Module {
    /// Reads the tokens, if only the header is known.
    pub fn scan(&mut self, session: &mut Session) {
        if self.scanned.tokens.is_empty()
            && let Ok(scanned) = read(session, self.file)
        {
            self.scanned = Rc::new(scanned);
        }
    }

    /// The declarations that parse, and the first error of each of the others.
    pub fn parse(&self, session: &mut Session) -> (Tree, Vec<Problem>) {
        if self.scanned.tokens.is_empty() {
            return match read(session, self.file) {
                Ok(s) => crate::parser::parse(session, self.file, &s.tokens, s.bigs, &self.scope),
                Err(problem) => (Tree::default(), vec![*problem]),
            };
        }
        crate::parser::parse(session, self.file, &self.scanned.tokens, self.scanned.bigs.clone(), &self.scope)
    }
}

#[derive(Default)]
pub struct Options {
    pub paths: Vec<PathBuf>,
    pub packages: Packages,
    /// Names from earlier sources of the same session.
    pub earlier: Fast<Name, Name>,
    /// Another file of the program imports this one. Its declarations without `export` then get names
    /// that no other file can spell. In the main file they keep their names.
    pub imported: bool,
}

/// Headers that are known without reading the files.
pub trait Headers {
    /// The header of the file at `path`, if it is known for exactly this text.
    fn header(&mut self, names: &mut Names, path: &Path, text: &str) -> Option<Header>;
}

/// Reads each file once, however many others import it.
#[derive(Default)]
pub struct Loader {
    pub headers: Option<Box<dyn Headers>>,
    /// Sources that replace files, such as the buffers of an editor.
    pub overrides: HashMap<PathBuf, String>,
    /// Every place where a module was looked for, with the import of the main file that led there.
    pub looked: HashMap<PathBuf, Span>,
    files: HashMap<PathBuf, Result<(FileId, Rc<Scanned>), Problem>>,
    libraries: HashMap<PathBuf, Rc<Library>>,
}

/// An absolute path without `.` and `..`.
pub fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in std::path::absolute(path).unwrap_or_else(|_| path.into()).components() {
        match part {
            Component::ParentDir => _ = out.pop(),
            Component::CurDir => (),
            part => out.push(part),
        }
    }
    out
}

fn push_new(dirs: &mut Vec<PathBuf>, dir: PathBuf) {
    if !dirs.contains(&dir) {
        dirs.push(dir);
    }
}

fn synthetic(code: &'static str, message: String) -> Problem {
    Problem { code, message, file: NO_FILE, span: Span::default(), hint: None, warning: false }
}

impl Loader {
    /// Forgets the files, which can have changed since they were read.
    pub fn forget(&mut self) {
        self.looked.clear();
        self.files.clear();
        self.libraries.clear();
    }

    fn candidates<'a>(&'a self, dirs: &'a [PathBuf], module: &str) -> impl Iterator<Item = (PathBuf, bool)> + 'a {
        let name = format!("{module}.taut");
        let at = move |dir: &PathBuf| [dir.join(&name), dir.join("stdlib").join(&name)];
        let exists = |p: &PathBuf| self.overrides.contains_key(p) || p.is_file();
        dirs.iter().flat_map(at).map(move |p| normal(&p)).map(move |p| (p.clone(), exists(&p)))
    }

    fn find(&self, dirs: &[PathBuf], module: &str) -> Option<PathBuf> {
        self.candidates(dirs, module).find(|c| c.1).map(|c| c.0)
    }

    /// The same for an import. `site` is its place in the main file.
    fn look(&mut self, dirs: &[PathBuf], module: &str, site: Span) -> Option<PathBuf> {
        let mut seen = vec![];
        let found = self.candidates(dirs, module).find_map(|(path, exists)| {
            seen.push(path.clone());
            exists.then_some(path)
        });
        for path in seen {
            self.looked.entry(path).or_insert(site);
        }
        found
    }

    /// A file with its tokens and header.
    pub fn file(&mut self, session: &mut Session, path: &Path) -> Result<(FileId, Rc<Scanned>), Problem> {
        if let Some(done) = self.files.get(path) {
            return done.clone();
        }
        let text = match self.overrides.get(path) {
            Some(text) => Ok(text.clone()),
            None => std::fs::read_to_string(path),
        };
        let done = match text {
            Err(e) => Err(synthetic("E001", format!("Cannot read {}: {e}", path.display()))),
            Ok(text) => {
                let known = self.headers.as_mut().and_then(|h| h.header(&mut session.names, path, &text));
                let file = session.add(path.display().to_string(), text.into());
                let scanned = match known {
                    Some(header) => Ok(Scanned { tokens: vec![], bigs: vec![], header }),
                    None => read(session, file),
                };
                scanned.map(|s| (file, Rc::new(s))).map_err(|e| *e)
            }
        };
        self.files.insert(path.into(), done.clone());
        done
    }

    /// The library that the search paths reach first.
    fn library(&mut self, session: &mut Session, dirs: &[PathBuf]) -> Option<Rc<Library>> {
        let directory = self.find(dirs, "Prelude")?.parent()?.to_owned();
        if let Some(library) = self.libraries.get(&directory) {
            return Some(library.clone());
        }
        let mut files: Vec<PathBuf> = std::fs::read_dir(&directory).into_iter().flatten().flatten().map(|e| e.path()).collect();
        files.retain(|p| p.extension().is_some_and(|e| e == "taut"));
        if files.is_empty() {
            files = self.overrides.keys().filter(|p| p.parent() == Some(&directory)).cloned().collect();
        }
        files.sort();
        let (mut names, mut modules) = (Fast::default(), Fast::default());
        for path in files {
            modules.insert(session.names.id(stem(&path.to_string_lossy())), ());
            if let Ok((_, scanned)) = self.file(session, &path) {
                names.extend(scanned.header.offered().filter(|n| !ENTRIES.contains(&session.names.get(*n))).map(|n| (n, ())));
            }
        }
        let former = Library::before(&mut session.names, &names);
        let former_modules = Library::before(&mut session.names, &modules);
        let library = Rc::new(Library { directory: directory.clone(), names, modules, former, former_modules });
        self.libraries.insert(directory, library.clone());
        Some(library)
    }

    /// The meaning of the names in a file. `text` replaces its content on disk.
    pub fn resolve(&mut self, session: &mut Session, path: &Path, text: Option<&str>, options: &Options) -> Result<Module, Problem> {
        let here = normal(path);
        // The main file has led to its imports already.
        if !options.imported {
            self.looked.clear();
        }
        let (file, scanned) = match text {
            None => self.file(session, &here)?,
            Some(text) => {
                let file = session.add(path.display().to_string(), text.into());
                let scanned = read(session, file).map_err(|e| *e)?;
                (file, Rc::new(scanned))
            }
        };
        if let Some(why) = &options.packages.outdated {
            return Err(Problem { file, ..synthetic("E131", why.clone()) });
        }
        let mut reachable = Vec::new();
        here.parent().into_iter().map(Path::to_owned).chain(options.paths.iter().map(|p| normal(p))).for_each(|d| push_new(&mut reachable, d));
        let library = self.library(session, &reachable);
        let mut work = Work { loader: self, session, options, library, done: HashMap::new(), order: vec![] };
        work.resolve(file, scanned, here, reachable).map_err(|e| *e)
    }
}

struct Work<'a> {
    loader: &'a mut Loader,
    session: &'a mut Session,
    options: &'a Options,
    library: Option<Rc<Library>>,
    done: HashMap<PathBuf, Rc<Loaded>>,
    order: Vec<Rc<Loaded>>,
}

/// A file whose imports are followed.
struct Place<'a> {
    file: FileId,
    package: &'a str,
    dirs: &'a [PathBuf],
    /// The import of the main file that led here. Errors are shown there.
    origin: Option<(FileId, Span)>,
}

impl Work<'_> {
    fn fail<T>(&self, code: &'static str, message: String, file: FileId, span: Span) -> Res<T> {
        Err(Box::new(Problem { file, span, ..synthetic(code, message) }))
    }
    fn text(&self, n: Name) -> &str {
        self.session.names.get(n)
    }
    fn in_library(&self, path: &Path) -> bool {
        self.library.as_ref().is_some_and(|l| path.parent() == Some(&l.directory))
    }

    /// The global name of a declaration that other files can name. `shared` tells that a module of a project
    /// lives beside the library and does not replace a part of it.
    fn global(&mut self, name: Name, package: &str, shared: bool) -> Name {
        let global = if !package.is_empty() {
            packaged(self.text(name), package)
        } else if shared && self.library.as_ref().is_some_and(|l| l.names.contains_key(&name)) {
            owned(self.text(name))
        } else {
            return name;
        };
        self.session.names.id(&global)
    }

    /// The library's module of the same name stays available to the library.
    fn key(&mut self, package: &str, module: &str, path: &Path) -> Name {
        let id = self.session.names.id(module);
        if !package.is_empty() {
            self.session.names.id(&format!("{package}.{module}"))
        } else if !self.in_library(path) && self.library.as_ref().is_some_and(|l| l.modules.contains_key(&id)) {
            self.session.names.id(&owned(module))
        } else {
            id
        }
    }

    /// What `export { ... }` passes on.
    fn passed(&self, h: &Header, links: &[Link], at: &Place) -> Res<Vec<(Name, Name)>> {
        let mut passed = Vec::new();
        for &(name, span) in &h.reexports {
            let open = links.iter().filter(|l| l.import.alias.is_none() && l.offers(name));
            // A project's own names win over those of the library, and later imports over earlier ones.
            let found = open.filter_map(|l| l.module.exported.get(&name).map(|g| (!l.module.library, *g))).max_by_key(|f| f.0);
            let Some((_, global)) = found else {
                let text = self.text(name);
                let message = if h.declarations.contains(&name) {
                    format!("Write 'export' before the declaration of '{text}' instead")
                } else {
                    format!("No import of '{}' has the name '{text}'", self.text(h.module))
                };
                let (file, span) = at.origin.unwrap_or((at.file, span));
                return self.fail("E061", message, file, span);
            };
            passed.push((name, global));
        }
        Ok(passed)
    }

    fn follow(&mut self, h: &Header, at: &Place, stack: &mut Vec<Name>) -> Res<Vec<Link>> {
        h.imports.iter().map(|import| self.link(import, at, stack)).collect()
    }

    fn link(&mut self, import: &Import, at: &Place, stack: &mut Vec<Name>) -> Res<Link> {
        let module = self.text(import.module).to_owned();
        let site = at.origin.map_or(import.span, |o| o.1);
        let packages = &self.options.packages;
        let (package, path) = if let Some((package, inner)) = module.split_once('.') {
            if let Some(problem) = &packages.problem {
                return self.fail("E130", problem.clone(), at.file, import.span);
            }
            if !packages.uses.get(at.package).is_some_and(|u| u.iter().any(|p| p == package)) {
                let whose = if at.package.is_empty() { "tautic.toml".into() } else { format!("the tautic.toml of '{}'", at.package) };
                let message = format!("Unknown package '{package}'. Add it to [dependencies] in {whose}");
                return self.fail("E130", message, at.file, import.span);
            }
            let Some(path) = self.loader.look(&[packages.sources[package].clone()], inner, site) else {
                return self.fail("E002", format!("Package '{package}' has no module '{inner}'"), at.file, import.span);
            };
            (package.to_owned(), path)
        } else {
            let former = self.library.as_ref().and_then(|l| l.former_modules.get(&import.module)).map(|n| self.text(*n).to_owned());
            let found = self.loader.look(at.dirs, &module, site).or_else(|| self.loader.look(at.dirs, &former?, site));
            let Some(path) = found else {
                let dirs: Vec<_> = at.dirs.iter().map(|d| d.display().to_string()).collect();
                let message = format!("Cannot find module '{module}' in search paths: {}", dirs.join(", "));
                return self.fail("E002", message, at.file, import.span);
            };
            (packages.owner(&path), path)
        };
        let key = self.key(&package, stem(&path.to_string_lossy()), &path);
        if stack.contains(&key) {
            let names: Vec<_> = stack.iter().chain([&key]).map(|n| readable(self.text(*n)).into_owned()).collect();
            return self.fail("P086", format!("Cyclic import: {}", names.join(" -> ")), at.file, import.span);
        }
        let module = match self.done.get(&path) {
            Some(done) => done.clone(),
            None => self.load(path, key, package, import, at, stack)?,
        };
        let mut import = import.clone();
        if let Some(library) = self.library.as_ref().filter(|_| module.library) {
            for n in import.only.iter_mut().flatten() {
                if !module.exported.contains_key(n) {
                    *n = library.former.get(n).copied().unwrap_or(*n);
                }
            }
        }
        Ok(Link { import, module })
    }

    fn load(&mut self, path: PathBuf, key: Name, package: String, import: &Import, at: &Place, stack: &mut Vec<Name>) -> Res<Rc<Loaded>> {
        let (file, scanned) = self.loader.file(self.session, &path).map_err(|e| {
            let unread = e.file == NO_FILE;
            Box::new(if unread { Problem { file: at.file, span: import.span, ..e } } else { e })
        })?;
        let next = if package == at.package { at.dirs.to_vec() } else { self.options.packages.directories(&package, at.dirs) };
        let mut dirs = Vec::new();
        path.parent().map(Path::to_owned).into_iter().chain(next).for_each(|d| push_new(&mut dirs, d));
        let origin = Some(at.origin.unwrap_or((at.file, import.span)));
        let inner = Place { file, package: &package, dirs: &dirs, origin };
        stack.push(key);
        let links = self.follow(&scanned.header, &inner, stack)?;
        stack.pop();
        let library = self.in_library(&path);
        let h = &scanned.header;
        let shared = !library && !h.offered().any(|n| is_core(&self.session.names, n));
        let declared: Fast<Name, Name> = h.offered().collect::<Vec<_>>().into_iter().map(|n| (n, self.global(n, &package, shared))).collect();
        let mut exported: Fast<Name, Name> = self.passed(h, &links, &inner)?.into_iter().collect();
        exported.extend(&declared);
        let loaded = Rc::new(Loaded { path: path.clone(), key, file, package, header: h.clone(), exported, declared, library });
        self.done.insert(path, loaded.clone());
        self.order.push(loaded.clone());
        Ok(loaded)
    }

    fn resolve(&mut self, file: FileId, scanned: Rc<Scanned>, here: PathBuf, reachable: Vec<PathBuf>) -> Result<Module, Box<Problem>> {
        let own = &scanned.header;
        let package = self.options.packages.owner(&here);
        let dirs = self.options.packages.directories(&package, &reachable);
        let module = self.text(own.module).to_owned();
        let key = self.key(&package, &module, &here);
        let place = Place { file, package: &package, dirs: &dirs, origin: None };
        let links = self.follow(own, &place, &mut vec![key])?;
        self.passed(own, &links, &place)?;
        let library = self.library.clone();
        let library = library.as_deref();
        let here_in_library = self.in_library(&here);
        let earlier = &self.options.earlier;
        let mut own_names: Fast<Name, ()> = own.declarations.iter().map(|n| (*n, ())).collect();

        // The file's own declarations.
        let shared = !here_in_library && !own.declarations.iter().any(|n| is_core(&self.session.names, *n));
        let mut taken: Fast<Name, ()> = Fast::default();
        if own.offered().count() != own.declarations.len() {
            taken.extend(self.order.iter().flat_map(|m| m.declared.values()).map(|n| (*n, ())));
        }
        let mut mine: Fast<Name, Name> = Fast::default();
        for &n in &own.declarations {
            let name = self.global(n, &package, shared);
            let visible = own.exports.contains_key(&n) || is_core(&self.session.names, n) || (!self.options.imported && !taken.contains_key(&name));
            let name = if visible { name } else { self.session.names.id(&hide(self.text(n), &package, &module)) };
            mine.insert(n, name);
        }

        // A name of two packages needs a module in front. The file's own declarations come first, and those
        // of the standard library last, so that a new library function changes no program.
        let opened = || links.iter().filter(|l| l.import.alias.is_none());
        let mut open: Fast<Name, ()> = Fast::default();
        let mut offered: Fast<Name, ()> = Fast::default();
        let mut foreign = false;
        for (n, g) in opened().flat_map(Link::available) {
            foreign |= n != g;
            open.insert(n, ());
            offered.insert(g, ());
        }
        let mut meanings: Fast<Name, Vec<(Name, Name)>> = Fast::default();
        if foreign {
            for link in opened() {
                for (n, g) in link.available().filter(|(n, _)| !own_names.contains_key(n)) {
                    let all = meanings.entry(n).or_default();
                    if !all.iter().any(|m| m.0 == g) {
                        all.push((g, link.import.module));
                    }
                }
            }
            for all in meanings.values_mut() {
                let of_library = |m: &(Name, Name)| library.is_some_and(|l| l.names.contains_key(&m.0));
                if !all.iter().all(of_library) {
                    all.retain(|m| !of_library(m));
                }
            }
        }

        // A former name means the present one, unless the file or one of its imports declares it.
        let known = |n: &Name| own_names.contains_key(n) || open.contains_key(n) || earlier.contains_key(n);
        let mut former: Fast<Name, Name> = Fast::default();
        if let Some(library) = library.filter(|_| !here_in_library) {
            former.extend(library.former_modules.iter().chain(&library.former).filter(|(n, _)| !known(n)));
            for link in &links {
                let import = &link.import;
                if stem(&link.module.path.to_string_lossy()) == self.text(import.module) {
                    former.remove(&import.module);
                }
                import.alias.map(|a| former.remove(&a));
            }
        }

        let mut unopened: Fast<Name, String> = Fast::default();
        // An import does not bring in what the imported module imports.
        let mut beyond = self.order.clone();
        beyond.sort_by(|a, b| (a.library, self.text(a.key)).cmp(&(b.library, self.text(b.key))));
        for m in &beyond {
            let text = format!("import {}.*", readable(self.text(m.key)));
            unopened.extend(m.declared.keys().filter(|n| !known(n)).map(|n| (*n, text.clone())));
        }
        for l in opened() {
            let text = stem(&l.module.path.to_string_lossy()).to_owned();
            unopened.extend(l.module.exported.keys().filter(|n| !l.offers(**n) && !known(n)).map(|n| (*n, text.clone())));
        }
        for l in &links {
            if let Some(alias) = l.import.alias {
                let text = self.text(alias).to_owned();
                unopened.extend(l.module.exported.keys().filter(|n| !known(n)).map(|n| (*n, text.clone())));
            }
        }

        let mut renames: Fast<Name, Name> = earlier.iter().filter(|(n, _)| !own_names.contains_key(n)).map(|(n, g)| (*n, *g)).collect();
        renames.extend(former.iter().filter(|(_, g)| offered.contains_key(g)));
        let mut clashes: Fast<Name, Vec<Name>> = Fast::default();
        for (n, all) in &meanings {
            match all[..] {
                [(g, _)] if g != *n => _ = renames.insert(*n, g),
                [_] => (),
                _ => _ = clashes.insert(*n, all.iter().map(|m| m.1).collect()),
            }
        }
        renames.extend(mine.iter().filter(|(n, g)| n != g));

        // `Util.name` is unclear if two opened modules are called Util.
        let mut members: Fast<Name, Members> = Fast::default();
        let inside = |m: &Loaded| {
            let mut names = m.exported.clone();
            if m.library {
                names.extend(former.iter().filter(|(_, g)| m.exported.contains_key(g)));
            }
            names
        };
        let words: Vec<Name> =
            links.iter().map(|l| l.import.alias.unwrap_or_else(|| self.session.names.id(stem(&l.module.path.to_string_lossy())))).collect();
        for (link, word) in links.iter().zip(&words) {
            let m = &link.module;
            if words.iter().filter(|w| *w == word).count() == 1 {
                let names = inside(m);
                if !m.package.is_empty() || m.key != *word || names.iter().any(|(n, g)| n != g || renames.contains_key(n)) {
                    members.insert(*word, Members { key: m.key, names });
                }
            }
        }
        for link in &links {
            let (import, m) = (&link.import, &link.module);
            if import.alias.is_none() && former.get(&import.module) == Some(&m.key) {
                members.insert(import.module, Members { key: m.key, names: inside(m) });
            }
        }
        if key != own.module || mine.iter().any(|(n, g)| n != g) {
            members.insert(own.module, Members { key, names: mine.clone() });
        }
        own_names.retain(|n, _| !own.exports.contains_key(n));
        let scope = Scope {
            aliases: links.iter().filter_map(|l| Some((l.import.alias?, l.module.key))).collect(),
            package,
            renames,
            members,
            clashes,
            former,
            unexported: own_names.keys().map(|n| (mine[n], ())).collect(),
            unopened,
        };
        let targets = links.iter().map(|l| (l.import.module, l.module.clone())).collect();
        Ok(Module { file, scanned: scanned.clone(), scope, targets, dependencies: std::mem::take(&mut self.order) })
    }
}

impl Loaded {
    pub fn header(&self) -> &Header {
        &self.header
    }
}
