//! The checked standard library in one file, so that a program does not check it again.
//!
//! `tautic_kernel::pack` has the form of the terms. Next to the declarations, a module in an image has what the elaborator
//! knows about them. It counts only while its source and the sources of all its imports are the same as when the image was
//! made. Otherwise the module is checked as always.

use crate::env::{Place, Written, WrittenParam};
use crate::methods::Method;
use crate::terms::TypeNames;
use crate::{Elab, Fast, Name, Span, Term};
use std::collections::HashMap;
use std::hash::Hasher;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use tautic_kernel::pack::{Image, Reader, Writer};
use tautic_kernel::term::{Mix, Names};
use tautic_syntax::header::{Header, Import, Scanned, stem};
use tautic_syntax::modules::{Headers, normal};
use tautic_syntax::tree::Passing;

/// The first bytes of an image. The number changes with the form.
const HEAD: &[u8] = concat!("tautic library 1 ", env!("CARGO_PKG_VERSION"), "\n").as_bytes();

/// How an image has a value. Names and numbers have the same type, so the value alone does not tell.
pub(crate) trait Form {
    type Value;
    fn pack(e: &mut Elab, w: &mut Writer, value: &Self::Value);
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Self::Value;
    /// The value for a key that had `old`.
    fn after(value: Self::Value, _old: Option<&Self::Value>) -> Self::Value {
        value
    }
}

pub(crate) struct Unpacker<'a> {
    image: &'a mut Image,
    at: Reader,
}

impl Unpacker<'_> {
    pub(crate) fn word(&mut self) -> u32 {
        self.image.word(&mut self.at)
    }
    fn name(&mut self, e: &mut Elab) -> Name {
        self.image.name(&mut e.k.names, &mut self.at)
    }
}

pub(crate) struct Nothing;
pub(crate) struct Named;
pub(crate) struct Number;
pub(crate) struct List<F>(PhantomData<F>);
pub(crate) struct Both<F, G>(PhantomData<(F, G)>);
/// [`TypeNames`]
pub(crate) struct Fields;

impl Form for Nothing {
    type Value = ();
    fn pack(_: &mut Elab, _: &mut Writer, _: &()) {}
    fn unpack(_: &mut Elab, _: &mut Unpacker) {}
}

impl Form for Named {
    type Value = Name;
    fn pack(e: &mut Elab, w: &mut Writer, n: &Name) {
        w.name(&e.k, *n);
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Name {
        r.name(e)
    }
}

impl Form for Number {
    type Value = u32;
    fn pack(_: &mut Elab, w: &mut Writer, n: &u32) {
        w.word(*n);
    }
    fn unpack(_: &mut Elab, r: &mut Unpacker) -> u32 {
        r.word()
    }
}

impl<F: Form<Value: Clone + PartialEq>> Form for List<F> {
    type Value = Vec<F::Value>;
    fn pack(e: &mut Elab, w: &mut Writer, all: &Vec<F::Value>) {
        w.word(all.len() as u32);
        all.iter().for_each(|x| F::pack(e, w, x));
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Vec<F::Value> {
        (0..r.word()).map(|_| F::unpack(e, r)).collect()
    }
    /// Modules add to a list, for example to the types that have a constructor of some name.
    fn after(all: Vec<F::Value>, old: Option<&Vec<F::Value>>) -> Vec<F::Value> {
        let Some(old) = old else { return all };
        let new = all.into_iter().filter(|x| !old.contains(x));
        old.iter().cloned().chain(new).collect()
    }
}

impl<F: Form, G: Form> Form for Both<F, G> {
    type Value = (F::Value, G::Value);
    fn pack(e: &mut Elab, w: &mut Writer, (a, b): &Self::Value) {
        F::pack(e, w, a);
        G::pack(e, w, b);
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Self::Value {
        (F::unpack(e, r), G::unpack(e, r))
    }
}

impl Form for Fields {
    type Value = TypeNames;
    fn pack(e: &mut Elab, w: &mut Writer, t: &TypeNames) {
        List::<Named>::pack(e, w, &t.params);
        List::<Named>::pack(e, w, &t.indices);
        List::<List<Named>>::pack(e, w, &t.fields);
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> TypeNames {
        let (params, indices) = (List::<Named>::unpack(e, r), List::<Named>::unpack(e, r));
        TypeNames { params, indices, fields: List::<List<Named>>::unpack(e, r) }
    }
}

impl Form for Method {
    type Value = Method;
    fn pack(e: &mut Elab, w: &mut Writer, m: &Method) {
        w.name(&e.k, m.function);
        w.word(m.receiver);
        w.word(m.standard as u32);
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Method {
        Method { function: r.name(e), receiver: r.word(), standard: r.word() == 1 }
    }
}

/// The file is the name of its module.
impl Form for Place {
    type Value = Place;
    fn pack(e: &mut Elab, w: &mut Writer, at: &Place) {
        w.string(stem(&e.sources[at.file as usize].path));
        w.word(at.span.start);
        w.word(at.span.end - at.span.start);
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Place {
        let module = r.name(e);
        let (start, length) = (r.word(), r.word());
        Place { file: *e.env.modules.get(module).expect("a loaded module"), span: Span { start, end: start + length } }
    }
}

const PASSINGS: [Option<Passing>; 5] =
    [None, Some(Passing::Own), Some(Passing::Borrow), Some(Passing::Once), Some(Passing::OwnOnce)];

impl Form for Written {
    type Value = Written;
    fn pack(e: &mut Elab, w: &mut Writer, d: &Written) {
        Place::pack(e, w, &d.at);
        w.word(d.params.as_ref().map_or(0, |all| all.len() as u32 + 1));
        for p in d.params.iter().flatten() {
            w.name(&e.k, p.name);
            w.word(PASSINGS.iter().position(|x| *x == p.passing).expect("a way to pass") as u32);
            w.word(p.span.start - d.at.span.start);
            w.word(p.span.end - p.span.start);
        }
    }
    fn unpack(e: &mut Elab, r: &mut Unpacker) -> Written {
        let at = Place::unpack(e, r);
        let count = r.word();
        let param = |_| {
            let (name, passing) = (r.name(e), PASSINGS[r.word() as usize]);
            let start = at.span.start + r.word();
            WrittenParam { name, passing, span: Span { start, end: start + r.word() } }
        };
        Written { at, params: count.checked_sub(1).map(|n| (0..n).map(param).collect()) }
    }
}

/// An image that is in use.
pub struct Library {
    image: Image,
    modules: Vec<Module>,
    numbers: HashMap<String, usize>,
    /// Whether the files are those of the image.
    current: HashMap<PathBuf, bool>,
    /// The properties whose proofs were not read yet, with their module and number there.
    proofs: Fast<Name, (usize, u32)>,
}

struct Module {
    name: String,
    hash: u64,
    imports: Vec<usize>,
}

fn hash(text: &str) -> u64 {
    let mut h = Mix::default();
    h.write(text.as_bytes());
    h.write_u64(text.len() as u64);
    h.finish()
}

impl Library {
    fn new(data: Arc<[u8]>) -> Option<Library> {
        if !data.starts_with(HEAD) {
            return None;
        }
        let image = Image::new(data, HEAD.len());
        let mut library =
            Library { image, modules: vec![], numbers: HashMap::new(), current: HashMap::new(), proofs: Fast::default() };
        let image = &library.image;
        library.modules = modules(image);
        library.numbers = library.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect();
        Some(library)
    }

    /// Whether `path` is as it was when the image was made. None if nothing has asked for it.
    pub fn is_used(&self, path: &Path) -> Option<bool> {
        self.current.get(path).copied()
    }
}

/// The list of modules, which is the last part.
fn modules(image: &Image) -> Vec<Module> {
    let r = &mut image.parts.last().expect("a list of modules").clone();
    (0..image.word(r))
        .map(|_| {
            let name = image.string(r).to_owned();
            let hash = image.word(r) as u64 | (image.word(r) as u64) << 32;
            Module { name, hash, imports: (0..image.word(r)).map(|_| image.word(r) as usize).collect() }
        })
        .collect()
}

/// The headers of the modules, so that their files are not read token by token. They have an image of their own, because
/// files are read while the other one is in use.
struct Known {
    image: Image,
    modules: HashMap<String, (usize, u64)>,
}

impl Headers for Known {
    fn header(&mut self, names: &mut Names, path: &Path, text: &str) -> Option<Header> {
        let &(number, wanted) = self.modules.get(stem(&path.to_string_lossy()))?;
        if hash(text) != wanted {
            return None;
        }
        // The headers come after the modules.
        let r = &mut self.image.parts[self.modules.len() + number].clone();
        let image = &mut self.image;
        let span = |image: &Image, r: &mut Reader| {
            let start = image.word(r);
            Span { start, end: start + image.word(r) }
        };
        let module = image.name(names, r);
        let mut header = Header { module, ..Default::default() };
        for _ in 0..image.word(r) {
            let module = image.name(names, r);
            let only = (image.word(r) == 1).then(|| image.names(names, r));
            let alias = (image.word(r) == 1).then(|| image.name(names, r));
            header.imports.push(Import { module, only, alias, span: span(image, r) });
        }
        header.declarations = image.names(names, r);
        header.exports = image.names(names, r).into_iter().map(|n| (n, ())).collect();
        for _ in 0..image.word(r) {
            let name = image.name(names, r);
            header.reexports.push((name, span(image, r)));
        }
        Some(header)
    }
}

fn pack_header(e: &mut Elab, w: &mut Writer, h: &Header) {
    let names = |e: &mut Elab, w: &mut Writer, all: &[Name]| {
        w.word(all.len() as u32);
        all.iter().for_each(|n| w.name(&e.k, *n));
    };
    let span = |w: &mut Writer, at: Span| [at.start, at.end - at.start].into_iter().for_each(|n| w.word(n));
    w.name(&e.k, h.module);
    w.word(h.imports.len() as u32);
    for i in &h.imports {
        w.name(&e.k, i.module);
        w.word(i.only.is_some() as u32);
        i.only.iter().for_each(|only| names(e, w, only));
        w.word(i.alias.is_some() as u32);
        i.alias.iter().for_each(|a| w.name(&e.k, *a));
        span(w, i.span);
    }
    names(e, w, &h.declarations);
    let mut exports: Vec<Name> = h.exports.keys().copied().collect();
    exports.sort_unstable();
    names(e, w, &exports);
    w.word(h.reexports.len() as u32);
    for (n, at) in &h.reexports {
        w.name(&e.k, *n);
        span(w, *at);
    }
    w.end_part(&mut e.k);
}

impl Elab {
    /// Take modules of the library from `data` if they are the same. False if another version has made the image.
    pub fn use_library(&mut self, data: Arc<[u8]>) -> bool {
        self.library = Library::new(data.clone());
        if self.library.is_some() {
            let image = Image::new(data, HEAD.len());
            let modules = modules(&image).into_iter().enumerate().map(|(i, m)| (m.name, (i, m.hash))).collect();
            self.files.loader.headers = Some(Box::new(Known { image, modules }));
        }
        self.library.is_some()
    }

    /// Whether `path` and the files that it imports are as they were when the image was made.
    fn is_current(&mut self, library: &mut Library, path: &Path) -> bool {
        if let Some(&known) = library.current.get(path) {
            return known;
        }
        let number = library.numbers.get(stem(&path.to_string_lossy())).copied();
        let current = number.is_some_and(|i| {
            let file = self.library_file(path);
            file.is_some_and(|f| hash(&self.sources[f as usize].text) == library.modules[i].hash)
                && library.modules[i].imports.clone().into_iter().all(|m| {
                    let other = path.with_file_name(format!("{}.taut", library.modules[m].name));
                    self.is_current(library, &other)
                })
        });
        library.current.insert(path.into(), current);
        current
    }

    /// The file at `path`, with the text of an editor if there is one.
    fn library_file(&mut self, path: &Path) -> Option<crate::FileId> {
        let mut loader = std::mem::take(&mut self.files.loader);
        let file = self.reading(|s| loader.file(s, path).ok()).map(|f| f.0);
        self.files.loader = loader;
        file
    }

    /// Take the module `key` in `path` from the image, if there is one that has it.
    pub(crate) fn load_checked(&mut self, key: Name, path: &Path) -> bool {
        let Some(mut library) = self.library.take() else { return false };
        // A module of a project can have the name of one in the library. Its key is different then.
        let done = self.text(key) == stem(&path.to_string_lossy()) && self.is_current(&mut library, path) && self.load(&mut library, path);
        self.library = Some(library);
        done
    }

    fn load(&mut self, library: &mut Library, path: &Path) -> bool {
        let number = library.numbers[stem(&path.to_string_lossy())];
        for i in library.modules[number].imports.clone() {
            let name = library.modules[i].name.clone();
            let key = self.name(&name);
            if self.env.modules.has(key) {
                continue;
            }
            let path = path.with_file_name(format!("{name}.taut"));
            let Some(file) = self.library_file(&path) else { return false };
            self.env.modules.set(key, file);
            if !self.load(library, &path) {
                return false;
            }
        }
        let at = library.image.parts[number].clone();
        let mut r = Unpacker { image: &mut library.image, at };
        let copies = List::<Named>::unpack(self, &mut r);
        let names = List::<Named>::unpack(self, &mut r);
        // Another module may have made the same copy for a larger universe.
        let skipped: Vec<Name> = names.iter().copied().filter(|n| self.declared(*n)).collect();
        if skipped.iter().any(|n| !copies.contains(n)) {
            return false;
        }
        for &name in &names {
            let (entry, proof) = r.image.declaration(&mut self.k, &mut r.at, name);
            if skipped.contains(&name) {
                continue;
            }
            self.k.trust(name, entry);
            if let Some(proof) = proof {
                library.proofs.insert(name, (number, proof));
            }
        }
        let own = self.name(&library.modules[number].name);
        let file = *self.env.modules.get(own).expect("the module");
        for name in List::<Named>::unpack(self, &mut r) {
            self.env.modules.set(name, file);
        }
        self.unpack_known(&mut r, &skipped);
        let at = r.at;
        library.image.parts[number] = at;
        true
    }

    /// The body of the property `name`, if it comes from an image. The environment has only the name itself there.
    pub(crate) fn packed_proof(&mut self, name: Name) -> Option<Term> {
        let library = self.library.as_mut()?;
        let &(module, number) = library.proofs.get(&name)?;
        let own = self.k.terms.constant(name);
        // The image may be from before an undo.
        (self.k.env.def(name)?.body == own).then(|| library.image.hidden(&mut self.k, module, number))
    }
}

/// Check all modules in `directory` and make an image of them. The errors of a module come with its name.
pub fn make(directory: &Path) -> Result<Vec<u8>, String> {
    let files = std::fs::read_dir(directory).map_err(|e| e.to_string())?.flatten().map(|f| f.path());
    let mut names: Vec<String> =
        files.filter(|p| p.extension().is_some_and(|e| e == "taut")).map(|p| stem(&p.to_string_lossy()).to_owned()).collect();
    names.sort();
    let mut w = Writer::default();
    let mut modules = vec![];
    for name in &names {
        let (imports, hash);
        (w, imports, hash) = Elab::run(|e| e.pack_module(w, directory, name))?;
        modules.push((hash, imports));
    }
    for name in &names {
        w = Elab::run(|e| {
            let header = &e.scan_library(&library_path(directory, name))?.header;
            pack_header(e, &mut w, header);
            Ok::<_, String>(w)
        })?;
    }
    w.word(names.len() as u32);
    for (name, (hash, imports)) in names.iter().zip(modules) {
        w.string(name);
        w.word(hash as u32);
        w.word((hash >> 32) as u32);
        w.word(imports.len() as u32);
        for i in imports {
            w.word(names.iter().position(|n| *n == i).ok_or(format!("{name} imports {i}, which is not in the library"))? as u32);
        }
    }
    Elab::run(|e| w.end_part(&mut e.k));
    Ok([HEAD, &w.finish()].concat())
}

fn library_path(directory: &Path, name: &str) -> PathBuf {
    normal(&directory.join(format!("{name}.taut")))
}

impl Elab {
    fn pack_module(&mut self, mut w: Writer, directory: &Path, name: &str) -> Result<(Writer, Vec<String>, u64), String> {
        self.files.paths = vec![directory.into()];
        let path = |name: &str| library_path(directory, name);
        let scanned = self.scan_library(&path(name))?;
        let file = self.library_file(&path(name)).expect("a file that was read");
        let imports: Vec<String> = scanned.header.imports.iter().map(|i| self.text(i.module).to_owned()).collect();
        // The imports come first, so that everything after them belongs to the module.
        for import in &imports {
            self.check_library(&path(import))?;
        }
        let start = self.mark();
        self.check_library(&path(name))?;
        if self.env.has_findings(start) {
            return Err(format!("{name} has warnings, holes or answers"));
        }
        let copies = self.env.copies.since(start.copies);
        List::<Named>::pack(self, &mut w, &copies);
        let new = self.k.env.since(start.kernel);
        List::<Named>::pack(self, &mut w, &new);
        for n in new {
            w.declaration(&mut self.k, n);
        }
        let own = self.name(name);
        let inner = self.env.modules.since(start.modules).into_iter().filter(|m| *m != own).collect();
        List::<Named>::pack(self, &mut w, &inner);
        self.pack_known(&mut w, start);
        w.end_part(&mut self.k);
        let text = &self.sources[file as usize].text;
        Ok((w, imports, hash(text)))
    }

    fn scan_library(&mut self, path: &Path) -> Result<Rc<Scanned>, String> {
        let mut loader = std::mem::take(&mut self.files.loader);
        let scanned = self.reading(|s| loader.file(s, path));
        self.files.loader = loader;
        scanned.map(|s| s.1).map_err(|p| p.message)
    }

    /// Check a module as if a program had imported it.
    fn check_library(&mut self, path: &Path) -> Result<(), String> {
        let key = self.name(stem(&path.to_string_lossy()));
        if self.env.modules.has(key) {
            return Ok(());
        }
        let file = self.library_file(path).ok_or(format!("{} cannot be read", path.display()))?;
        self.env.modules.set(key, file);
        match self.check_file(path, None, true) {
            Ok(()) => Ok(()),
            Err(_) => {
                let first = self.log.errors.first().map_or("", |d| &d.problem.message);
                Err(format!("{}: {first}", path.display()))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_changed_module_is_checked_again() {
        let dir = std::env::temp_dir().join(format!("tautic-image-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, text: &str| std::fs::write(library_path(&dir, name), text).unwrap();
        let first = "object First {\n  export enum Unit: Type {\n    case Mk\n  }\n  export def same(u: Unit): Unit = { u }\n}\n";
        write("First", first);
        write("Second", "import First.*\nobject Second {\n  export def twice(u: Unit): Unit = { same(same(u)) }\n}\n");
        let image: Arc<[u8]> = make(&dir).unwrap().into();
        let program = "import Second.*\nimport First.*\ndef main(u: Unit): Unit = { twice(u) }\n";
        let check = || {
            Elab::run(|e| {
                assert!(e.use_library(image.clone()));
                e.files.paths = vec![dir.clone()];
                let result = e.check_program(&dir.join("Program.taut"), Some(program));
                let mut current: Vec<(String, bool)> =
                    e.library.as_ref().unwrap().current.iter().map(|(p, c)| (stem(&p.to_string_lossy()).to_owned(), *c)).collect();
                current.sort();
                (result.map_err(|errors| errors[0].problem.message.clone()), current)
            })
        };
        assert_eq!(check(), (Ok(()), vec![("First".into(), true), ("Second".into(), true)]));
        // `Second` has not changed, but what it was checked against has.
        write("First", &first.replace("(u: Unit)", "(u: Unit, v: Unit)"));
        let (result, current) = check();
        assert!(result.is_err());
        assert_eq!(current, [("First".into(), false), ("Second".into(), false)]);
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(!Elab::run(|e| e.use_library(b"tautic library 0"[..].into())));
    }
}
