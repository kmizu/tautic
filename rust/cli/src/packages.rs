//! Dependencies of a project: the `[dependencies]` of `tautic.toml`, their exact versions in `tautic.lock`, and the
//! downloaded sources. Only `fetch` and `add` use the network.

use crate::config::{Config, MANIFEST, read};
use crate::VERSION;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime};
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::header::valid_package;
use tautic_syntax::modules::{Packages, normal};

const LOCK: &str = "tautic.lock";

/// Where a dependency comes from, as written in `tautic.toml`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Source {
    Local(String),
    Tag { git: String, tag: String },
    Commit { git: String, rev: String },
}

impl Source {
    fn spelling(&self) -> String {
        match self {
            Source::Local(path) => format!("{{ path = \"{path}\" }}"),
            Source::Tag { git, tag } => format!("{{ git = \"{git}\", tag = \"{tag}\" }}"),
            Source::Commit { git, rev } => format!("{{ git = \"{git}\", rev = \"{rev}\" }}"),
        }
    }
}

/// One package in `tautic.lock`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Locked {
    pub name: String,
    pub git: String,
    pub tag: Option<String>,
    pub commit: String,
    pub sha256: String,
}

impl Locked {
    pub fn json(&self) -> Json {
        let mut out = obj! { "name": &self.name, "git": &self.git };
        if let Some(tag) = &self.tag {
            out = out.with("tag", tag);
        }
        out.with("commit", &self.commit).with("sha256", &self.sha256)
    }

    pub fn label(&self) -> String {
        format!("{} {}", self.name, self.tag.as_deref().unwrap_or(&self.commit[..12]))
    }
}

/// Why something with packages did not work, for people.
#[derive(Debug, PartialEq, Eq)]
pub struct Problem(pub String);
type Res<T> = Result<T, Problem>;

impl From<io::Error> for Problem {
    fn from(e: io::Error) -> Problem {
        Problem(e.to_string())
    }
}

fn fail<T>(message: impl Into<String>) -> Res<T> {
    Err(Problem(message.into()))
}

// The manifest.

type Dependencies = Vec<(String, Source)>;

/// The dependencies of a manifest. Unlike the other sections, unknown text is an error.
fn dependencies(manifest: &str) -> Res<Dependencies> {
    let mut inside = false;
    let mut found: Dependencies = vec![];
    for (i, raw) in manifest.lines().enumerate() {
        let line = strip_comment(raw).trim();
        let bad = |why: String| Problem(format!("{MANIFEST}:{}: {why}", i + 1));
        if let Some(rest) = line.strip_prefix('[') {
            inside = rest.strip_suffix(']').unwrap_or(rest).trim() == "dependencies";
        } else if inside && !line.is_empty() {
            let Some((name, value)) = line.split_once('=') else {
                return Err(bad("Expected name = { git = \"...\", tag = \"...\" }".into()));
            };
            let name = name.trim();
            check_name(name).map_err(bad)?;
            if found.iter().any(|(n, _)| n == name) {
                return Err(bad(format!("Duplicate dependency '{name}'")));
            }
            found.push((name.into(), source(value.trim()).map_err(bad)?));
        }
    }
    Ok(found)
}

fn check_name(name: &str) -> Result<(), String> {
    if valid_package(name) {
        return Ok(());
    }
    Err(format!("Package name '{name}' must start with a lowercase letter and contain only a-z, 0-9 and _"))
}

/// The parts of `text` between the `separator`s outside of quotes.
fn split(text: &str, separator: char) -> Vec<&str> {
    let mut quote = None;
    let mut is_end = |c: char| match quote {
        Some(q) => {
            if c == q {
                quote = None;
            }
            false
        }
        None => {
            if c == '"' || c == '\'' {
                quote = Some(c);
            }
            c == separator
        }
    };
    text.split(|c| is_end(c)).collect()
}

fn strip_comment(line: &str) -> &str {
    split(line, '#')[0]
}

/// `name = "value"`
fn field(text: &str) -> Option<(&str, &str)> {
    let (key, value) = text.split_once('=')?;
    let (key, value) = (key.trim(), value.trim());
    let double = value.strip_prefix('"').and_then(|v| v.strip_suffix('"')).filter(|v| !v.contains(['"', '\\']));
    let value = double.or_else(|| value.strip_prefix('\'')?.strip_suffix('\'').filter(|v| !v.contains('\'')))?;
    (!key.is_empty() && key.bytes().all(|b| b.is_ascii_lowercase())).then_some((key, value))
}

fn source(text: &str) -> Result<Source, String> {
    let Some(inner) = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')) else {
        return Err("Expected { git = \"...\", tag = \"...\" }, { git = \"...\", rev = \"...\" } or { path = \"...\" }".into());
    };
    let mut parts = split(inner, ',');
    parts.pop_if(|p| p.trim().is_empty());
    let mut fields = BTreeMap::new();
    for part in parts {
        let Some((key, value)) = field(part) else { return Err(format!("Cannot read '{}'", part.trim())) };
        if fields.insert(key, value).is_some() {
            return Err("Duplicate field".into());
        }
    }
    let fields: Vec<(&str, &str)> = fields.into_iter().collect();
    match fields[..] {
        [("path", path)] => Ok(Source::Local(path.into())),
        [("git", git), ("tag", tag)] => {
            check_url(git)?;
            if version(tag).is_none() {
                return Err(format!("Tag '{tag}' is not a version such as v1.2.0. Use rev for other commits"));
            }
            Ok(Source::Tag { git: git.into(), tag: tag.into() })
        }
        [("git", git), ("rev", rev)] => {
            check_url(git)?;
            if !is_hash(rev, 40) {
                return Err("rev must be a full commit hash of 40 characters".into());
            }
            Ok(Source::Commit { git: git.into(), rev: rev.into() })
        }
        _ => Err("Expected git with tag, git with rev, or path".into()),
    }
}

fn is_hash(text: &str, len: usize) -> bool {
    text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Git also accepts `ext::` commands and options as an address.
fn check_url(url: &str) -> Result<(), String> {
    let plain = |s: &str| !s.is_empty() && !s.contains(|c: char| c.is_whitespace() || c == '"' || c == '\\');
    let only = |s: &str, more: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || more.contains(c));
    let with_scheme = ["https://", "ssh://", "file://"].iter().any(|s| url.strip_prefix(s).is_some_and(plain));
    let with_host = url.split_once('@').is_some_and(|(user, rest)| {
        only(user, "_.") && rest.split_once(':').is_some_and(|(host, path)| only(host, ".-") && plain(path))
    });
    if with_scheme || with_host {
        return Ok(());
    }
    Err(format!("Unsupported address '{url}'. Use https://, ssh://, git@host:path or file://"))
}

type Version = (u32, u32, u32);

/// `v1.2.3` as numbers.
fn version(tag: &str) -> Option<Version> {
    let mut parts = tag.strip_prefix('v').unwrap_or(tag).splitn(3, '.');
    let mut next = || parts.next()?.parse::<i32>().ok()?.try_into().ok();
    Some((next()?, next()?, next()?))
}

/// Versions with the same first number are compatible. Before 1.0, the second number counts too.
fn compatible(a: Version, b: Version) -> bool {
    a.0 == b.0 && (a.0 > 0 || a.1 == b.1)
}

// The lock file.

fn read_lock(root: &Path) -> Res<Vec<Locked>> {
    let file = root.join(LOCK);
    if !file.is_file() {
        return Ok(vec![]);
    }
    parse_lock(&read(&file)?)
        .map_err(|why| Problem(format!("Cannot read {}: {why}. Run tautic fetch after restoring or deleting it", file.display())))
}

fn parse_lock(text: &str) -> Result<Vec<Locked>, String> {
    let json = Json::parse(text)?;
    if json.get("version").and_then(Json::int) != Some(1) {
        return Err("written by a newer version of Tautic, or damaged".into());
    }
    let one = |p: &Json| {
        let text = |key: &str| p.get(key).and_then(Json::str).map(str::to_owned);
        let (name, git, commit, sha256) = (text("name")?, text("git")?, text("commit")?, text("sha256")?);
        let ok = valid_package(&name) && is_hash(&commit, 40) && is_hash(&sha256, 64) && check_url(&git).is_ok();
        ok.then(|| Locked { name, git, tag: text("tag"), commit, sha256 })
    };
    let packages = json.get("packages").and_then(Json::arr).unwrap_or_default();
    packages.iter().map(one).collect::<Option<_>>().ok_or("damaged".into())
}

/// `locked` is sorted by name.
fn write_lock(root: &Path, locked: &[Locked]) -> Res<()> {
    let file = root.join(LOCK);
    let packages: Vec<Json> = locked.iter().map(Locked::json).collect();
    let text = obj! { "version": 1, "packages": packages }.pretty() + "\n";
    if !locked.is_empty() {
        if !std::fs::read_to_string(&file).is_ok_and(|old| old == text) {
            replace(&file, &text)?;
        }
    } else if file.exists() {
        std::fs::remove_file(&file)?;
    }
    Ok(())
}

/// Other processes see the old text or the new one.
fn replace(file: &Path, text: &str) -> Res<()> {
    let temp = tempfile::Builder::new().prefix(".tautic-").tempfile_in(file.parent().expect("a file in a directory"))?;
    std::fs::write(temp.path(), text)?;
    if let Ok(old) = file.metadata() {
        std::fs::set_permissions(temp.path(), old.permissions())?;
    } else {
        #[cfg(unix)]
        std::fs::set_permissions(temp.path(), std::os::unix::fs::PermissionsExt::from_mode(0o644))?;
    }
    temp.persist(file).map_err(|e| e.error)?;
    Ok(())
}

// Sources.

/// What a package consists of: its manifest and the `.taut` files of its source directory.
fn contents(root: &Path) -> Res<BTreeMap<String, PathBuf>> {
    let src = source_dir(root)?;
    let inside = |p: &Path| p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/");
    if !src.is_dir() {
        return fail(format!("{} has no source directory '{}'", root.display(), inside(&src)));
    }
    // A link could lead out of the package.
    let plain = |p: &Path| p.symlink_metadata().is_ok_and(|m| m.is_file());
    let mut files = BTreeMap::new();
    for entry in src.read_dir()? {
        let path = entry?.path();
        if path.to_string_lossy().ends_with(".taut") && plain(&path) {
            files.insert(inside(&path), path);
        }
    }
    let manifest = root.join(MANIFEST);
    if plain(&manifest) {
        files.insert(MANIFEST.into(), manifest);
    }
    Ok(files)
}

fn source_dir(root: &Path) -> Res<PathBuf> {
    let src = normal(&root.join(Config::load(root)?.src));
    if src.starts_with(root) { Ok(src) } else { fail(format!("The source directory of {} lies outside the package", root.display())) }
}

fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Hash of the names and contents of the files that a build reads.
fn digest(root: &Path) -> Res<String> {
    let mut all = String::new();
    for (name, path) in contents(root)? {
        all += &format!("{}  {name}\n", sha256(&std::fs::read(path)?));
    }
    Ok(sha256(all.as_bytes()))
}

fn manifest_of(root: &Path) -> Res<Dependencies> {
    if let Some(why) = outdated(&Config::load(root)?, root, VERSION) {
        return fail(why);
    }
    let file = root.join(MANIFEST);
    if !file.is_file() {
        return Ok(vec![]);
    }
    dependencies(&read(&file)?).map_err(|e| Problem(format!("{}: {}", root.display(), e.0)))
}

/// Why this version of Tautic cannot check the project or package in `root`.
fn outdated(config: &Config, root: &Path, current: &str) -> Option<String> {
    let wanted = config.tautic.as_ref()?;
    let Some(least) = version(wanted) else {
        let file = root.join(MANIFEST);
        return Some(format!("{}: tautic must be a version such as \"0.2.0\", found '{wanted}'", file.display()));
    };
    // A version under development, such as 0.2.0-SNAPSHOT, already has what its release will have.
    let own = version(current.split('-').next().unwrap_or(current))?;
    (own < least).then(|| {
        let (name, root) = (&config.name, root.display());
        format!("'{name}' in {root} needs Tautic {wanted} or later, and this is {current}. Install a newer version")
    })
}

// Use in a build.

#[derive(Clone, PartialEq, Eq)]
struct Stamp {
    times: [Option<SystemTime>; 2],
    /// The manifests of local packages with their text.
    locals: Vec<(PathBuf, String)>,
}

/// The downloaded packages, and what is known about the projects of this run.
pub struct Store {
    home: PathBuf,
    known: HashMap<PathBuf, (Stamp, Packages)>,
}

impl Default for Store {
    /// `~/.tautic/packages`. `TAUTIC_PACKAGES` moves the directory.
    fn default() -> Store {
        let moved = std::env::var_os("TAUTIC_PACKAGES").filter(|v| !v.is_empty()).map(PathBuf::from);
        Store::at(&moved.unwrap_or_else(|| std::env::home_dir().unwrap_or_default().join(".tautic").join("packages")))
    }
}

/// A dependency with the directory from which its path counts, and the package that asks for it.
type Choice = (Source, PathBuf, String);

/// What `Store::load` has found so far.
struct Loading<'a> {
    project: &'a Path,
    direct: Dependencies,
    locked: Vec<Locked>,
    found: Packages,
    roots: HashMap<String, PathBuf>,
    locals: Vec<(PathBuf, String)>,
}

impl Store {
    pub fn at(home: &Path) -> Store {
        Store { home: normal(home), known: HashMap::new() }
    }

    fn stored(&self, l: &Locked) -> PathBuf {
        self.home.join(format!("{}-{}", l.name, &l.sha256[..16]))
    }

    /// The packages that a file may use.
    pub fn of(&mut self, file: &Path) -> Packages {
        let here = normal(file);
        let Some(root) = here.ancestors().skip(1).find(|d| d.join(MANIFEST).is_file()) else { return Packages::default() };
        let times = [MANIFEST, LOCK].map(|name| root.join(name).metadata().and_then(|m| m.modified()).ok());
        if let Some((stamp, packages)) = self.known.get(root)
            && stamp.times == times
            && stamp.locals.iter().all(|(p, text)| std::fs::read_to_string(p).is_ok_and(|now| now == *text))
        {
            return packages.clone();
        }
        match self.load(root) {
            Ok((packages, locals)) => {
                self.known.insert(root.into(), (Stamp { times, locals }, packages.clone()));
                packages
            }
            // Not remembered, since `tautic fetch` in another process may repair it.
            Err(Problem(why)) => {
                let outdated = Config::load(root).ok().and_then(|c| outdated(&c, root, VERSION));
                Packages { project: Some(root.into()), problem: Some(why), outdated, ..Default::default() }
            }
        }
    }

    /// Follows the manifests without the network, and checks every download against the lock file.
    fn load(&self, project: &Path) -> Res<(Packages, Vec<(PathBuf, String)>)> {
        let direct = manifest_of(project)?;
        let found = Packages { project: Some(project.into()), ..Default::default() };
        if direct.is_empty() {
            return Ok((found, vec![]));
        }
        let locked = read_lock(project)?;
        let mut l = Loading { project, direct: direct.clone(), locked, found, roots: HashMap::new(), locals: vec![] };
        self.follow(&mut l, "", direct, project)?;
        for (name, dir) in &l.roots {
            l.found.sources.insert(name.clone(), source_dir(dir)?);
        }
        Ok((l.found, l.locals))
    }

    fn follow(&self, l: &mut Loading, of: &str, needs: Dependencies, base: &Path) -> Res<()> {
        l.found.uses.insert(of.into(), needs.iter().map(|d| d.0.clone()).collect());
        for (name, source) in needs {
            // The project decides where a package comes from. See `fetch`.
            let own = l.direct.iter().find(|(n, s)| *n == name && !matches!(s, Source::Tag { .. }));
            let (chosen, from) = own.map_or((source, base), |(_, s)| (s.clone(), l.project));
            let known = l.roots.get(&name);
            let dir = if let Source::Local(path) = &chosen {
                self.local_dir(&name, path, from)?
            } else {
                let Some(locked) = l.locked.iter().find(|l| l.name == name && satisfies(l, &chosen)) else {
                    return fail(format!("{LOCK} has no version of '{name}' that fits {MANIFEST}. Run tautic fetch"));
                };
                let (dir, label) = (self.stored(locked), locked.label());
                if known.is_none() {
                    if !dir.is_dir() {
                        return fail(format!("Package {label} is not downloaded. Run tautic fetch"));
                    }
                    if digest(&dir)? != locked.sha256 {
                        return fail(format!("The files of {label} in {} were changed. Run tautic fetch to restore them", dir.display()));
                    }
                }
                dir
            };
            if let Some(other) = known {
                if *other != dir {
                    let (a, b) = (other.display(), dir.display());
                    return fail(format!("Package '{name}' is both {a} and {b}. Add it to the project's [dependencies] to choose one"));
                }
                continue;
            }
            l.roots.insert(name.clone(), dir.clone());
            let manifest = dir.join(MANIFEST);
            if matches!(chosen, Source::Local(_)) && manifest.is_file() {
                let text = read(&manifest)?;
                l.locals.push((manifest, text));
            }
            let inner = manifest_of(&dir)?;
            self.follow(l, &name, inner, &dir)?;
        }
        Ok(())
    }

    fn local_dir(&self, name: &str, path: &str, base: &Path) -> Res<PathBuf> {
        // A download must not read other directories of this computer.
        if base.starts_with(&self.home) {
            let base = base.display();
            return fail(format!(
                "The downloaded package in {base} asks for '{name}' by path. Add '{name}' to the project's [dependencies]"
            ));
        }
        let dir = normal(&base.join(path));
        if dir.is_dir() { Ok(dir) } else { fail(format!("Package '{name}' does not exist at {}", dir.display())) }
    }
}

fn satisfies(l: &Locked, wanted: &Source) -> bool {
    match wanted {
        Source::Tag { git, tag } => {
            let own = l.tag.as_deref().and_then(version);
            l.git == *git && own.zip(version(tag)).is_some_and(|(own, least)| compatible(own, least) && own >= least)
        }
        Source::Commit { git, rev } => l.git == *git && l.commit == *rev,
        Source::Local(_) => true,
    }
}

// Download.

struct Fetching<'a> {
    known: Vec<Locked>,
    done: HashMap<(String, Source), Locked>,
    chosen: HashMap<String, Choice>,
    next: HashMap<String, Choice>,
    report: &'a mut dyn FnMut(String),
}

impl Store {
    /// Chooses versions, downloads what is missing and writes `tautic.lock`.
    ///
    /// Of the versions that the manifests name, the highest is used, so a new release never changes a build by itself.
    /// A `path` or `rev` in the project itself wins over its dependencies.
    pub fn fetch(&mut self, root: &Path, report: &mut dyn FnMut(String)) -> Res<Vec<Locked>> {
        let project = normal(root);
        if !project.join(MANIFEST).is_file() {
            return fail(format!("No {MANIFEST} in '{}'. Run tautic init first", project.display()));
        }
        let direct = manifest_of(&project)?;
        let known = read_lock(&project)?;
        let mut f = Fetching { known, done: HashMap::new(), chosen: HashMap::new(), next: HashMap::new(), report };
        // Raise versions until no manifest asks for a higher one.
        loop {
            f.next.clear();
            self.choose(&mut f, direct.clone(), &project, "")?;
            if f.next == f.chosen {
                break;
            }
            f.chosen = std::mem::take(&mut f.next);
        }
        let mut locked = vec![];
        for (name, (source, ..)) in std::mem::take(&mut f.chosen) {
            if !matches!(source, Source::Local(_)) {
                locked.push(self.download(&mut f, &name, &source)?);
            }
        }
        locked.sort_by(|a, b| a.name.cmp(&b.name));
        write_lock(&project, &locked)?;
        self.known.remove(&project);
        self.load(&project)?;
        Ok(locked)
    }

    fn choose(&self, f: &mut Fetching, needs: Dependencies, base: &Path, from: &str) -> Res<()> {
        for (name, source) in needs {
            let own = (source, base.to_owned(), from.to_owned());
            let pick = match f.next.get(&name).or_else(|| f.chosen.get(&name)) {
                None => own,
                Some(old) => prefer(&name, old, &own)?.clone(),
            };
            if f.next.get(&name) == Some(&pick) {
                continue;
            }
            f.next.insert(name.clone(), pick.clone());
            let dir = match &pick.0 {
                Source::Local(path) => self.local_dir(&name, path, &pick.1)?,
                source => self.stored(&self.download(f, &name, source)?),
            };
            self.choose(f, manifest_of(&dir)?, &dir, &name)?;
        }
        Ok(())
    }

    fn download(&self, f: &mut Fetching, name: &str, source: &Source) -> Res<Locked> {
        let key = (name.to_owned(), source.clone());
        if let Some(done) = f.done.get(&key) {
            return Ok(done.clone());
        }
        let done = self.obtain(f, name, source)?;
        f.done.insert(key, done.clone());
        Ok(done)
    }

    fn obtain(&self, f: &mut Fetching, name: &str, source: &Source) -> Res<Locked> {
        let (git, tag, wanted) = match source {
            Source::Tag { git, tag } => (git, Some(tag), format!("refs/tags/{tag}")),
            Source::Commit { git, rev } => (git, None, rev.clone()),
            Source::Local(_) => unreachable!("a local package is not downloaded"),
        };
        let rev = if tag.is_none() { Some(&wanted) } else { None };
        let is_it = |l: &&Locked| l.name == name && l.git == *git && l.tag.as_ref() == tag && rev.is_none_or(|r| *r == l.commit);
        let before = f.known.iter().find(is_it);
        if let Some(l) = before {
            let dir = self.stored(l);
            if dir.is_dir() && digest(&dir)? == l.sha256 {
                return Ok(l.clone());
            }
        }
        (f.report)(format!("Downloading {name} {} from {git}", tag.map_or(&wanted[..12.min(wanted.len())], |t| t)));
        let temp = tempfile::Builder::new().prefix("tautic-package-").tempdir()?;
        let work = normal(temp.path()).join("checkout");
        std::fs::create_dir(&work)?;
        run_git(&work, &["init", "--quiet"])?;
        run_git(&work, &["fetch", "--quiet", "--depth", "1", "--no-tags", "--", git, &wanted])?;
        run_git(&work, &["checkout", "--quiet", "--detach", "FETCH_HEAD"])?;
        let commit = run_git(&work, &["rev-parse", "HEAD"])?.trim().to_owned();
        if let Some(rev) = rev.filter(|r| **r != commit) {
            return fail(format!("{git} returned commit {commit} instead of {rev}"));
        }
        let locked = Locked { name: name.into(), git: git.clone(), tag: tag.cloned(), commit, sha256: digest(&work)? };
        if let Some(l) = before.filter(|l| l.commit != locked.commit || l.sha256 != locked.sha256) {
            let (tag, old, new) = (l.tag.as_deref().unwrap_or(""), &l.commit, &locked.commit);
            return fail(format!(
                "The tag {tag} of {name} moved from commit {old} to {new}. \
                 If that is expected, remove {name} from {LOCK} and run tautic fetch again"
            ));
        }
        let files = contents(&work)?;
        if files.keys().all(|name| name == MANIFEST) {
            let src = source_dir(&work)?;
            return fail(format!("{git} contains no .taut files in {}", src.strip_prefix(&work).unwrap_or(&src).display()));
        }
        self.install(files, &self.stored(&locked))?;
        Ok(locked)
    }

    fn install(&self, files: BTreeMap<String, PathBuf>, to: &Path) -> Res<()> {
        std::fs::create_dir_all(&self.home)?;
        let temp = tempfile::Builder::new().prefix(".new-").tempdir_in(&self.home)?;
        for (name, path) in files {
            let out = temp.path().join(name);
            std::fs::create_dir_all(out.parent().expect("a directory"))?;
            std::fs::write(out, std::fs::read(path)?)?;
        }
        if to.exists() {
            std::fs::remove_dir_all(to)?;
        }
        match std::fs::rename(temp.path(), to) {
            Ok(()) => _ = temp.keep(),
            // Another process installed it.
            Err(_) if to.is_dir() => (),
            Err(e) => return Err(e.into()),
        }
        Ok(())
    }
}

fn prefer<'a>(name: &str, a: &'a Choice, b: &'a Choice) -> Res<&'a Choice> {
    let place = |c: &Choice| if let Source::Local(p) = &c.0 { Some(normal(&c.1.join(p))) } else { None };
    let decides = |c: &Choice| c.2.is_empty() && !matches!(c.0, Source::Tag { .. });
    if (a.0 == b.0 && place(a) == place(b)) || decides(a) {
        return Ok(a);
    }
    if decides(b) {
        return Ok(b);
    }
    if let (Source::Tag { git, tag }, Source::Tag { git: other, tag: later }) = (&a.0, &b.0)
        && git == other
        && let (Some(v), Some(w)) = (version(tag), version(later))
        && compatible(v, w)
    {
        return Ok(if v >= w { a } else { b });
    }
    if place(a).is_some() && place(a) == place(b) {
        return Ok(a);
    }
    let by = |c: &Choice| if c.2.is_empty() { "this project".into() } else { format!("'{}'", c.2) };
    fail(format!(
        "Package '{name}': {} needs {}, {} needs {}. Add it to the project's [dependencies] with path or rev to choose one",
        by(a),
        a.0.spelling(),
        by(b),
        b.0.spelling()
    ))
}

fn run_git(dir: &Path, args: &[&str]) -> Res<String> {
    // Every computer must get the same bytes, whatever its line endings. A link becomes a plain file.
    const SETTINGS: [&str; 6] = ["-c", "core.autocrlf=false", "-c", "core.eol=lf", "-c", "core.symlinks=false"];
    const LIMIT: Duration = Duration::from_secs(300);
    let log = tempfile::NamedTempFile::new()?;
    let mut command = Command::new("git");
    command.args(SETTINGS).args(args).current_dir(dir);
    ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].iter().for_each(|v| _ = command.env_remove(v));
    command.env("GIT_TERMINAL_PROMPT", "0").env("GIT_ALLOW_PROTOCOL", "https:ssh:file").env("LC_ALL", "C");
    command.stdin(Stdio::null()).stdout(log.reopen()?).stderr(log.reopen()?);
    let Ok(mut process) = command.spawn() else {
        return fail("Git is required to download packages. Install git and try again");
    };
    let started = Instant::now();
    let status = loop {
        if let Some(status) = process.try_wait()? {
            break status;
        }
        if started.elapsed() > LIMIT {
            let _ = process.kill();
            let _ = process.wait();
            return fail(format!("git {} took longer than 5 minutes", args[0]));
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let out = String::from_utf8_lossy(&std::fs::read(log.path())?).into_owned();
    if !status.success() {
        let lines: Vec<&str> = out.trim().lines().collect();
        return fail(format!("git {} failed: {}", args[0], lines[lines.len().saturating_sub(3)..].join(" ")));
    }
    Ok(out)
}

// Editing the manifest.

/// The newest release of a repository.
fn newest(git: &str) -> Res<String> {
    let found = run_git(Path::new("."), &["ls-remote", "--tags", "--refs", "--", git])?;
    let tags = found.lines().filter_map(|l| l.split("refs/tags/").nth(1)).filter(|t| version(t).is_some());
    let Some(tag) = tags.rev().max_by_key(|t| version(t)) else {
        return fail(format!("{git} has no version tag such as v1.0.0. Pass --rev with a full commit hash"));
    };
    Ok(tag.into())
}

/// What `tautic add` was asked for.
pub struct Wanted<'a> {
    pub address: &'a str,
    pub name: Option<&'a str>,
    pub tag: Option<&'a str>,
    pub rev: Option<&'a str>,
}

impl Store {
    /// Adds or replaces a dependency and fetches it. The manifest is restored if that fails.
    pub fn add(&mut self, root: &Path, wanted: &Wanted, report: &mut dyn FnMut(String)) -> Res<Vec<Locked>> {
        let project = normal(root);
        let file = project.join(MANIFEST);
        if !file.is_file() {
            return fail(format!("No {MANIFEST} in '{}'. Run tautic init first", project.display()));
        }
        let address = wanted.address;
        let slashed = address.replace('\\', "/");
        let source = match check_url(address) {
            Err(_) if project.join(address).is_dir() => Source::Local(slashed.clone()),
            Err(why) => return fail(why),
            Ok(()) => match (wanted.rev, wanted.tag) {
                (Some(rev), _) => Source::Commit { git: address.into(), rev: rev.into() },
                (None, Some(tag)) => Source::Tag { git: address.into(), tag: tag.into() },
                (None, None) => Source::Tag { git: address.into(), tag: newest(address)? },
            },
        };
        let name = match wanted.name {
            Some(name) => name.to_owned(),
            None => {
                let end = slashed.strip_suffix('/').unwrap_or(&slashed);
                let end = end.strip_suffix(".git").unwrap_or(end);
                let last = end.rsplit(['/', ':']).next().unwrap_or(end).to_lowercase();
                let guess = last.strip_prefix("tautic-").unwrap_or(&last).replace('-', "_");
                if !valid_package(&guess) {
                    return fail(format!("Cannot derive a package name from '{address}'. Pass --name"));
                }
                guess
            }
        };
        check_name(&name).map_err(Problem)?;
        let before = read(&file)?;
        let after = edit(&before, &name, &source.spelling());
        dependencies(&after)?;
        replace(&file, &after)?;
        self.fetch(&project, report).or_else(|e| {
            replace(&file, &before)?;
            Err(e)
        })
    }
}

fn edit(manifest: &str, name: &str, spelling: &str) -> String {
    let mut lines: Vec<&str> = manifest.lines().collect();
    let entry = format!("{name} = {spelling}");
    match lines.iter().position(|l| strip_comment(l).trim() == "[dependencies]") {
        None => {
            while lines.pop_if(|l| l.trim().is_empty()).is_some() {}
            lines.extend(["", "[dependencies]", &entry]);
        }
        Some(header) => {
            let after = |l: &&str| l.trim().starts_with('[');
            let end = lines[header + 1..].iter().position(after).map_or(lines.len(), |i| header + 1 + i);
            let is_it = |l: &&str| l.split_once('=').is_some_and(|(key, _)| key.trim() == name);
            match lines[header + 1..end].iter().position(is_it) {
                Some(i) => lines[header + 1 + i] = &entry,
                None => {
                    let last = lines[header..end].iter().rposition(|l| !l.trim().is_empty()).expect("the header");
                    lines.insert(header + last + 1, &entry);
                }
            }
        }
    }
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn dependencies_are_read_strictly() {
        let read = |line: &str| dependencies(&format!("[project]\nname = \"x\"\n[dependencies]\n{line}\n[build]\nout = \"y\""));
        let tag = Source::Tag { git: "https://example.com/a#b".into(), tag: "v1.2.3".into() };
        assert_eq!(read("a = { git = \"https://example.com/a#b\", tag = 'v1.2.3' } # note"), Ok(vec![("a".into(), tag)]));
        let rev = "0123456789".repeat(4);
        let commit = Source::Commit { git: "git@example.com:a/b".into(), rev: rev.clone() };
        assert_eq!(read(&format!("a = {{ rev = \"{rev}\", git = \"git@example.com:a/b\" }}")), Ok(vec![("a".into(), commit)]));
        for (line, part) in [
            ("A = { path = \"a\" }", "must start with a lowercase letter"),
            ("a = \"1.0\"", "Expected {"),
            ("a = { git = \"https://x/a\" }", "Expected git with tag"),
            ("a = { git = \"https://x/a\", tag = \"main\" }", "is not a version"),
            ("a = { git = \"https://x/a\", rev = \"abc\" }", "full commit hash"),
            ("a = { git = \"ext::sh -c id\", tag = \"v1.0.0\" }", "Unsupported address"),
            ("a = { git = \"--upload-pack=id\", tag = \"v1.0.0\" }", "Unsupported address"),
            ("a = { path = \"a\" }\na = { path = \"b\" }", "Duplicate dependency"),
            ("a = { path = \"a\", path = \"b\" }", "Duplicate field"),
            ("a = { path = a }", "Cannot read"),
        ] {
            let Err(Problem(why)) = read(line) else { panic!("{line}") };
            assert!(why.contains(part) && why.starts_with("tautic.toml:"), "{why}");
        }
    }

    #[test]
    fn versions_are_compared_as_numbers() {
        let outdated = |wanted: &str, current: &str| {
            let config = Config { tautic: Some(wanted.into()), ..Default::default() };
            super::outdated(&config, Path::new("p"), current).is_some()
        };
        assert!(!outdated("0.9.0", "0.10.0"));
        assert!(outdated("0.10.0", "0.9.9"));
        assert!(!outdated("0.2.0", "0.2.0-SNAPSHOT"));
        assert!(!outdated("0.2.0", "1.0.0"));
        assert!(outdated("newest", "1.0.0"));
    }

    fn project(root: &Path, manifest: &str, file: &str, text: &str) {
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join(MANIFEST), format!("[project]\nname = \"p\"\n{manifest}\n")).unwrap();
        fs::write(root.join("src").join(file), text).unwrap();
    }

    fn git(at: &Path, args: &[&str]) {
        let settings = ["user.name=t", "user.email=t@example.com", "commit.gpgsign=false", "tag.gpgsign=false"];
        let mut command = Command::new("git");
        settings.iter().for_each(|s| _ = command.args(["-c", s]));
        assert!(command.args(args).current_dir(at).status().unwrap().success());
    }

    fn release(root: &Path, tag: &str) {
        if !root.join(".git").exists() {
            git(root, &["init", "--quiet"]);
        }
        git(root, &["add", "-A"]);
        git(root, &["commit", "--quiet", "-m", tag]);
        git(root, &["tag", tag]);
    }

    fn url(p: &Path) -> String {
        let path = p.to_string_lossy().replace('\\', "/");
        format!("file://{}{path}", if path.starts_with('/') { "" } else { "/" })
    }

    fn answer(n: i32) -> String {
        format!("export def answer: BigInt = {{ {n}z }}")
    }

    /// A directory whose path has no links.
    fn temp() -> (tempfile::TempDir, PathBuf) {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().canonicalize().unwrap().to_string_lossy().replace("\\\\?\\", "");
        (temp, path.into())
    }

    fn add(store: &mut Store, root: &Path, address: &str, tag: Option<&str>) -> Result<Vec<String>, String> {
        let wanted = Wanted { address, name: None, tag, rev: None };
        store.add(root, &wanted, &mut |_| ()).map(|l| l.iter().map(Locked::label).collect()).map_err(|e| e.0)
    }

    #[test]
    fn fetch_chooses_versions_locks_them_and_detects_changes() {
        let (_temp, d) = temp();
        let mut store = Store::at(&d.join("store"));
        let (base, wrap, root) = (d.join("base"), d.join("wrap"), d.join("app"));
        for (n, tag) in [(1, "v1.0.0"), (2, "v1.1.0"), (3, "v2.0.0")] {
            project(&base, "", "Api.taut", &answer(n));
            release(&base, tag);
        }
        let needs = format!("[dependencies]\nbase = {{ git = \"{}\", tag = \"v1.1.0\" }}", url(&base));
        project(&wrap, &needs, "Wrap.taut", "def wrapped: BigInt = { 0z }");
        release(&wrap, "v0.3.0");
        project(&root, "", "Main.taut", "");
        let main = root.join("src/Main.taut");
        let value = |store: &mut Store| {
            let packages = store.of(&main);
            assert_eq!(packages.problem, None);
            fs::read_to_string(packages.sources["base"].join("Api.taut")).unwrap()
        };
        assert_eq!(add(&mut store, &root, &url(&base), Some("v1.0.0")).unwrap(), ["base v1.0.0"]);
        assert_eq!(value(&mut store), answer(1));
        // The dependency asks for a higher version.
        assert_eq!(add(&mut store, &root, &url(&wrap), None).unwrap(), ["base v1.1.0", "wrap v0.3.0"]);
        assert_eq!(value(&mut store), answer(2));
        let lock = fs::read_to_string(root.join(LOCK)).unwrap();
        let locked = store.fetch(&root, &mut |_| ()).unwrap();
        assert_eq!(fs::read_to_string(root.join(LOCK)).unwrap(), lock);

        let manifest = fs::read_to_string(root.join(MANIFEST)).unwrap();
        assert!(add(&mut store, &root, &url(&base), Some("v2.0.0")).unwrap_err().contains("this project needs"));
        assert_eq!(fs::read_to_string(root.join(MANIFEST)).unwrap(), manifest);

        // A changed download is an error, and fetch restores it.
        let copy = store.stored(&locked[0]);
        fs::write(copy.join("src/Api.taut"), answer(7)).unwrap();
        let mut store = Store::at(&d.join("store"));
        assert!(store.of(&main).problem.unwrap().contains("were changed"));
        store.fetch(&root, &mut |_| ()).unwrap();
        assert_eq!(value(&mut store), answer(2));

        // The tag now names another commit.
        fs::remove_dir_all(&copy).unwrap();
        let mut store = Store::at(&d.join("store"));
        assert!(store.of(&main).problem.unwrap().contains("Run tautic fetch"));
        git(&base, &["tag", "--force", "v1.1.0", "v2.0.0"]);
        assert!(store.fetch(&root, &mut |_| ()).unwrap_err().0.contains("moved from commit"));

        // The project can replace a package by a directory.
        assert_eq!(add(&mut store, &root, "../base", None).unwrap(), ["wrap v0.3.0"]);
        assert_eq!(value(&mut store), answer(3));
        assert!(add(&mut store, &root, &url(&d.join("none")), Some("v1.0.0")).unwrap_err().contains("git fetch failed"));
    }

    #[test]
    fn a_download_keeps_its_bytes_and_cannot_name_directories_of_this_computer() {
        let (_temp, d) = temp();
        let mut store = Store::at(&d.join("store"));
        let (p, root) = (d.join("p"), d.join("app"));
        project(&p, "", "Api.taut", &answer(1));
        fs::write(p.join(".gitattributes"), "* text=auto\n").unwrap();
        release(&p, "v1.0.0");
        project(&root, "", "Main.taut", "");
        // Git for Windows converts line endings unless it is told not to.
        add(&mut store, &root, &url(&p), None).unwrap();
        assert_eq!(read_lock(&root).unwrap()[0].sha256, digest(&p).unwrap());

        project(&d.join("secret"), "", "Api.taut", &answer(1));
        project(&p, "[dependencies]\nsecret = { path = \"../../secret\" }", "Api.taut", &answer(2));
        release(&p, "v1.1.0");
        assert!(add(&mut store, &root, &url(&p), None).unwrap_err().contains("by path"));
    }

    #[test]
    fn a_project_or_package_can_need_a_newer_tautic() {
        let (_temp, d) = temp();
        let mut store = Store::at(&d.join("store"));
        project(&d.join("newer"), "tautic = \"999.0.0\"", "Main.taut", "");
        let found = store.of(&d.join("newer/src/Main.taut"));
        assert!(found.outdated.unwrap().contains("needs Tautic 999.0.0 or later"));
        project(&d.join("user"), "[dependencies]\nnewer = { path = \"../newer\" }", "Main.taut", "");
        let found = store.of(&d.join("user/src/Main.taut"));
        assert!(found.outdated.is_none() && found.problem.unwrap().contains("needs Tautic 999.0.0"));
        assert!(store.of(&d.join("Main.taut")).project.is_none());
    }
}
