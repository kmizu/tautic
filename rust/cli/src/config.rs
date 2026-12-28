//! `tautic.toml` without its dependencies, and where a project looks for modules.

use std::sync::Arc;
use std::path::{Path, PathBuf};
use tautic_syntax::modules::normal;

pub const MANIFEST: &str = "tautic.toml";

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Config {
    pub name: String,
    pub src: String,
    pub strict: bool,
    pub total: bool,
    pub out: String,
    pub paths: Vec<String>,
    /// Let a strict check accept the axioms of `Classical`.
    pub classical: bool,
    /// The oldest version of Tautic that can check the project.
    pub tautic: Option<String>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            name: "tautic-project".into(),
            src: "src".into(),
            strict: true,
            total: true,
            out: "dist".into(),
            paths: vec![],
            classical: false,
            tautic: None,
        }
    }
}

fn unquote(s: &str) -> String {
    let inner = ['"', '\''].iter().find_map(|q| s.strip_prefix(*q)?.strip_suffix(*q));
    inner.unwrap_or(s).to_owned()
}

impl Config {
    pub fn parse(text: &str) -> Config {
        let mut c = Config::default();
        let mut section = String::new();
        for line in text.lines() {
            let line = line.split('#').next().unwrap_or("").trim();
            if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
                section = name.trim().to_lowercase();
                continue;
            }
            let Some((key, value)) = line.split_once('=') else { continue };
            let (key, value) = (key.trim().to_lowercase(), value.trim());
            let is = |word: &str| value.eq_ignore_ascii_case(word);
            match (section.as_str(), key.as_str()) {
                ("project" | "", "name") => c.name = unquote(value),
                ("project" | "", "src") => c.src = unquote(value),
                // Only an explicit false may relax verification.
                ("project" | "", "strict") => c.strict = !is("false"),
                ("project" | "", "total") => c.total = !is("false"),
                ("project" | "", "classical") => c.classical = is("true"),
                ("project" | "", "tautic") => c.tautic = Some(unquote(value)),
                ("project" | "", "paths") => {
                    let items = value.strip_prefix('[').and_then(|v| v.strip_suffix(']')).map_or(vec![value], |v| v.split(',').collect());
                    c.paths = items.into_iter().map(|p| unquote(p.trim())).filter(|p| !p.is_empty()).collect();
                }
                ("build", "out_dir" | "out") => c.out = unquote(value),
                _ => (),
            }
        }
        c
    }

    pub fn load(project: &Path) -> std::io::Result<Config> {
        let manifest = project.join(MANIFEST);
        if manifest.exists() {
            return Ok(Config::parse(&read(&manifest)?));
        }
        let name = normal(project).file_name().map(|n| n.to_string_lossy().into_owned());
        Ok(Config { name: name.unwrap_or(Config::default().name), ..Config::default() })
    }
}

/// The text of a file. The error names the file.
pub fn read(path: &Path) -> std::io::Result<String> {
    std::fs::read_to_string(path).map_err(|e| std::io::Error::new(e.kind(), format!("{}: {e}", path.display())))
}

/// The running program, with links resolved. Windows then answers `\\?\C:\...`, which many tools and people cannot read.
fn program() -> Option<PathBuf> {
    let path = std::env::current_exe().and_then(|p| p.canonicalize()).ok()?;
    let plain = path.to_str().and_then(|p| p.strip_prefix(r"\\?\")).filter(|p| p.as_bytes().get(1) == Some(&b':'));
    Some(plain.map(PathBuf::from).unwrap_or(path))
}

/// The directory of TAUTIC_STDLIB, or else the library of the installation, which has the program in `bin`.
pub fn stdlib_variable() -> Option<PathBuf> {
    let value = std::env::var("TAUTIC_STDLIB").unwrap_or_default();
    if !value.trim().is_empty() {
        return Some(value.trim().into());
    }
    let program = program()?;
    let bin = program.parent().filter(|d| d.ends_with("bin"))?;
    Some(bin.with_file_name("stdlib")).filter(|d| d.is_dir())
}

/// Where modules are: in the explicit library, that of TAUTIC_STDLIB or the installation, the project, the working directory, `extra`, and
/// beside the running program.
pub fn search_paths(project: &Path, stdlib: Option<&Path>, extra: &[PathBuf]) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = stdlib.map(Path::to_owned).into_iter().chain(stdlib_variable()).collect();
    all.extend([project.to_owned(), project.join("src"), project.join("stdlib"), ".".into(), "stdlib".into()]);
    all.extend_from_slice(extra);
    if let Some(program) = program() {
        all.extend(program.ancestors().skip(1).take(5).map(|d| d.join("stdlib")).filter(|d| d.is_dir()));
    }
    let mut found = vec![];
    for path in all.iter().map(|p| normal(p)) {
        if !found.contains(&path) && path.exists() {
            found.push(path);
        }
    }
    found
}

/// The checked standard library beside the running program. Nothing checks it again, so it never comes from a project.
pub fn library_image() -> Option<Arc<[u8]>> {
    let program = program()?;
    let mut places = program.ancestors().skip(1).take(5).map(|d| d.join("stdlib.image"));
    Some(std::fs::read(places.find(|p| p.is_file())?).ok()?.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typos_cannot_disable_checks() {
        let c = Config::parse("strict = ture\ntotal = 0");
        assert!(c.strict && c.total);
        let c = Config::parse("[project]\nstrict = false # why\ntotal = FALSE\npaths = [\"a\", 'b' ,]\n[build]\nout = \"x\"\nname = 'y'");
        assert!(!c.strict && !c.total && c.name == "tautic-project");
        assert_eq!((c.paths, c.out), (vec!["a".to_owned(), "b".into()], "x".into()));
    }
}
