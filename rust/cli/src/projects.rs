//! Projects: starting one, and what `build`, `run`, `test` and `compile` read of one.

use crate::VERSION;
use crate::backend::{self, Compiled, Options};
use crate::check::{Input, Outcome, Policy};
use crate::config::{Config, MANIFEST, search_paths};
use crate::files::{Scan, scan};
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::modules::normal;

/// The source files of a project or directory. Nothing if it does not exist.
pub fn sources(dir: &Path) -> io::Result<Vec<PathBuf>> {
    if dir.exists() { scan(&[dir.into()], Scan { links: true, ..Scan::default() }) } else { Ok(vec![]) }
}

/// Writes the files of a new project and tells which ones.
pub fn init(dir: &Path, name: Option<&str>) -> Result<Vec<PathBuf>, String> {
    let dir = normal(dir);
    let own = dir.file_name().map(|n| n.to_string_lossy().into_owned());
    let name = name.map(String::from).or(own).filter(|n| !n.is_empty()).unwrap_or("tautic-app".into());
    let manifest = dir.join(MANIFEST);
    if manifest.exists() {
        return Err(format!("Project already initialized: '{}' already exists", manifest.display()));
    }
    let version = VERSION.split('-').next().unwrap();
    let settings = format!(
        "[project]\nname = \"{name}\"\nsrc = \"src\"\ntautic = \"{version}\"\nstrict = true\ntotal = true\n\n[build]\nout_dir = \"dist\"\n"
    );
    let source = dir.join("src");
    let workflows = dir.join(".github").join("workflows");
    let files = [
        (manifest, settings),
        (source.join("Main.taut"), include_str!("../template/Main.txt").into()),
        (source.join("Main.test.json"), include_str!("../template/scenarios.json").into()),
        (workflows.join("tautic.yml"), include_str!("../template/workflow.yml").replace("@version@", VERSION)),
    ];
    if let Some((path, _)) = files.iter().find(|(p, _)| p.symlink_metadata().is_ok()) {
        return Err(format!("Refusing to overwrite '{}'", path.display()));
    }
    let write = |path: &Path, text: &str| -> io::Result<()> {
        fs::create_dir_all(path.parent().unwrap())?;
        OpenOptions::new().write(true).create_new(true).open(path)?.write_all(text.replace("\r\n", "\n").as_bytes())
    };
    for (path, text) in &files {
        write(path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(files.into_iter().map(|f| f.0).collect())
}

/// A program to run or compile, with the settings of its project.
pub struct Program {
    pub file: PathBuf,
    pub paths: Vec<PathBuf>,
    pub policy: Policy,
    pub output: PathBuf,
}

impl Program {
    /// `input` is a file, or the directory of a project. `asked` adds to what the project asks for.
    pub fn find(input: Option<&str>, stdlib: Option<&Path>, asked: Policy) -> Result<Program, String> {
        let input = Path::new(input.unwrap_or("."));
        if !input.is_dir() {
            if !input.is_file() {
                return Err(format!("Missing source file '{}'", input.display()));
            }
            let name = input.file_name().unwrap().to_string_lossy();
            let output = ["target", "tautic-bin", name.strip_suffix(".taut").unwrap_or(&name)].iter().collect();
            return Ok(Program { file: input.into(), paths: search_paths(Path::new("."), stdlib, &[]), policy: asked, output });
        }
        let root = normal(input);
        if !root.join(MANIFEST).is_file() {
            return Err(format!("No tautic.toml in '{}'. Run tautic init or specify a .taut file.", root.display()));
        }
        let config = Config::load(&root).map_err(|e| e.to_string())?;
        let file = root.join(&config.src).join("Main.taut");
        if !file.is_file() {
            return Err(format!("Missing project entry point '{}'", file.display()));
        }
        let policy = Policy {
            strict: asked.strict || config.strict,
            total: asked.total || config.total,
            classical: asked.classical || config.classical,
        };
        Ok(Program { file, paths: paths_of(&root, &config, stdlib), policy, output: root.join(&config.out).join("Main") })
    }
}

fn paths_of(root: &Path, config: &Config, stdlib: Option<&Path>) -> Vec<PathBuf> {
    let extra: Vec<PathBuf> = std::iter::once(&config.src).chain(&config.paths).map(|p| root.join(p)).collect();
    search_paths(root, stdlib, &extra)
}

pub struct Build {
    pub config: Config,
    pub outcomes: Vec<Outcome>,
    /// The compiled program with its source.
    pub compiled: Option<(PathBuf, Compiled)>,
    pub ok: bool,
    /// Why the program did not compile, although every file is verified.
    pub error: Option<String>,
}

/// Checks all files of a project and compiles the `main` of `Main.taut`, if there is one.
pub fn build(dir: &Path, stdlib: Option<&Path>) -> io::Result<Build> {
    let root = normal(dir);
    let config = Config::load(&root)?;
    let paths = paths_of(&root, &config, stdlib);
    let source = root.join(&config.src);
    let input = if source.exists() { &source } else { &root };
    let files = sources(input)?;
    if files.is_empty() {
        return Ok(Build { outcomes: vec![Outcome::no_sources(input)], config, compiled: None, ok: false, error: None });
    }
    let policy = Policy { strict: config.strict, total: config.total, classical: config.classical };
    let outcomes: Vec<Outcome> = files.iter().map(|f| Outcome::of(Input::new(f, &paths), policy, false)).collect();
    let mut result = Build { ok: outcomes.iter().all(|o| o.ok), config, outcomes, compiled: None, error: None };
    let entry = source.join("Main.taut");
    let has_main = files.iter().zip(&result.outcomes).any(|(f, o)| *f == entry && o.has_main);
    if result.ok && has_main {
        let output = root.join(&result.config.out).join("Main");
        let program = Program { file: entry.clone(), paths, policy, output };
        match backend::compile(&program, &program.output, Options::default()) {
            Ok(compiled) => result.compiled = Some((entry, compiled)),
            Err(message) => (result.ok, result.error) = (false, Some(message)),
        }
    }
    Ok(result)
}

impl Build {
    pub fn json(&self) -> Json {
        let file = |o: &Outcome| {
            o.with_errors(obj! {
                "file": &o.file,
                "ok": o.ok,
                "properties": o.properties,
                "isAxiomFree": o.axiom_free,
                "isTotal": o.total,
                "elapsedMs": o.ms,
            })
        };
        let artifact = |(source, c): &(PathBuf, Compiled)| {
            obj! { "source": source.display().to_string(), "target": c.backend, "output": c.output.display().to_string() }
        };
        let out = obj! {
            "ok": self.ok,
            "project": &self.config.name,
            "files": self.outcomes.iter().map(file).collect::<Json>(),
            "artifacts": self.compiled.iter().map(artifact).collect::<Json>(),
        };
        match &self.error {
            Some(error) => out.with("error", error),
            None => out,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_new_project_never_replaces_files() {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path().join("shop");
        let files = init(&dir, None).unwrap();
        assert_eq!(files.len(), 4);
        assert!(fs::read_to_string(&files[0]).unwrap().contains("name = \"shop\""));
        assert!(!fs::read_to_string(&files[3]).unwrap().contains("@version@"));
        assert!(init(&dir, None).unwrap_err().starts_with("Project already initialized"));
        fs::remove_file(&files[0]).unwrap();
        assert!(init(&dir, None).unwrap_err().starts_with("Refusing to overwrite"));
        assert!(!files[0].exists());
    }

    #[test]
    fn a_project_adds_its_settings() {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path().to_str().unwrap();
        assert!(Program::find(Some(dir), None, Policy::default()).err().unwrap().starts_with("No tautic.toml"));
        fs::write(temp.path().join(MANIFEST), "src = \"app\"\nstrict = false\n[build]\nout = \"bin\"\n").unwrap();
        assert!(Program::find(Some(dir), None, Policy::default()).err().unwrap().starts_with("Missing project entry point"));
        fs::create_dir(temp.path().join("app")).unwrap();
        fs::write(temp.path().join("app/Main.taut"), "").unwrap();
        let p = Program::find(Some(dir), None, Policy::default()).unwrap();
        assert!(!p.policy.strict && p.policy.total && p.output.ends_with("bin/Main"));
        assert!(p.paths.iter().any(|p| p.ends_with("app")));
        assert!(Program::find(Some(dir), None, Policy { strict: true, ..Policy::default() }).unwrap().policy.strict);
        assert_eq!(Program::find(Some("none.taut"), None, Policy::default()).err().unwrap(), "Missing source file 'none.taut'");
    }
}
