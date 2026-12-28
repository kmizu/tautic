//! The modules that a file can import, with the names that each one offers.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::time::SystemTime;
use tautic_syntax::modules::{Packages, normal};
use tautic_syntax::{Session, header};

/// The public names of a file.
fn offered(path: &Path, text: String) -> Option<Vec<String>> {
    let mut session = Session::default();
    let file = session.add(path.display().to_string(), text.into());
    let scanned = header::read(&mut session, file).ok()?;
    let mut names: Vec<String> = vec![];
    for n in scanned.header.offered() {
        let name = session.names.get(n);
        if !names.iter().any(|m| m == name) {
            names.push(name.into());
        }
    }
    Some(names)
}

/// The names that files on disk offered when they were read.
#[derive(Default)]
pub struct Headers(HashMap<PathBuf, (SystemTime, u64, Option<Vec<String>>)>);

impl Headers {
    fn get(&mut self, path: &Path) -> Option<Vec<String>> {
        let data = path.metadata().ok()?;
        let (time, size) = (data.modified().ok()?, data.len());
        if let Some((t, s, names)) = self.0.get(path)
            && (*t, *s) == (time, size)
        {
            return names.clone();
        }
        let names = offered(path, std::fs::read_to_string(path).ok()?);
        self.0.insert(path.into(), (time, size, names.clone()));
        names
    }
}

pub struct Modules<'a> {
    files: BTreeMap<String, PathBuf>,
    overrides: &'a HashMap<PathBuf, String>,
    headers: &'a mut Headers,
}

fn files(paths: &[PathBuf]) -> BTreeMap<String, PathBuf> {
    let mut found = BTreeMap::new();
    for dir in paths.iter().flat_map(|p| [p.clone(), p.join("stdlib")]) {
        for entry in dir.read_dir().into_iter().flatten().flatten() {
            if let Some(name) = entry.file_name().to_str().and_then(|n| n.strip_suffix(".taut")) {
                found.entry(name.to_owned()).or_insert_with(|| normal(&entry.path()));
            }
        }
    }
    found
}

impl<'a> Modules<'a> {
    pub fn new(paths: &[PathBuf], packages: &Packages, overrides: &'a HashMap<PathBuf, String>, headers: &'a mut Headers) -> Modules<'a> {
        let mut all = files(paths);
        for name in packages.uses.get("").into_iter().flatten() {
            let own = packages.sources.get(name).cloned();
            all.extend(files(own.as_slice()).into_iter().map(|(m, p)| (format!("{name}.{m}"), p)));
        }
        Modules { files: all, overrides, headers }
    }

    pub fn names(&self) -> Vec<String> {
        self.files.keys().cloned().collect()
    }

    pub fn text(&self, module: &str) -> Option<String> {
        let path = self.files.get(module)?;
        self.overrides.get(path).cloned().or_else(|| std::fs::read_to_string(path).ok())
    }

    /// The public names of a module, if its header can be read.
    pub fn offered(&mut self, module: &str) -> Option<Vec<String>> {
        let path = self.files.get(module)?;
        match self.overrides.get(path) {
            Some(text) => offered(path, text.clone()),
            None => self.headers.get(path),
        }
    }
}
