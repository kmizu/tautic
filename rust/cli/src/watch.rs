//! `tautic watch`: checks files again when they or their imports change.

use crate::check::{Input, Outcome, Policy};
use crate::{projects, say_outcome};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// When a file was changed and its size, or that there is none.
type Stamp = Option<(SystemTime, u64)>;

struct Watch<'a> {
    dir: &'a Path,
    paths: &'a [PathBuf],
    policy: Policy,
    stamps: HashMap<PathBuf, Stamp>,
    /// Where each file looks for its imports. A module that is missing can appear there.
    looked: HashMap<PathBuf, HashSet<PathBuf>>,
    failed: HashSet<PathBuf>,
    started: bool,
}

fn stamp(path: &Path) -> std::io::Result<Stamp> {
    match path.metadata() {
        Ok(m) => Ok(if m.is_file() { Some((m.modified()?, m.len())) } else { None }),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(std::io::Error::new(e.kind(), format!("{}: {e}", path.display()))),
    }
}

impl Watch<'_> {
    /// Checks what has changed. Gives the results and the number of all files, or nothing without a change.
    fn poll(&mut self) -> std::io::Result<Option<(Vec<Outcome>, usize)>> {
        let files = projects::sources(self.dir)?;
        let mut now: HashMap<PathBuf, Stamp> = HashMap::new();
        for path in files.iter().chain(self.looked.values().flatten()) {
            if !now.contains_key(path) {
                now.insert(path.clone(), stamp(path)?);
            }
        }
        let changed = |p: &PathBuf| self.stamps.get(p) != now.get(p);
        let is_dirty = |f: &&PathBuf| self.looked.get(*f).is_none_or(|l| changed(f) || l.iter().any(changed));
        let dirty: Vec<PathBuf> = files.iter().filter(is_dirty).cloned().collect();
        if self.started && dirty.is_empty() && files.len() == self.looked.len() {
            return Ok(None);
        }
        // Only a complete round counts, so that a file that is being replaced is tried again.
        let mut results = vec![];
        for file in &dirty {
            let (outcome, looked) = Outcome::with_lookups(Input::new(file, self.paths), self.policy, true);
            for path in &looked {
                if !now.contains_key(path) {
                    now.insert(path.clone(), stamp(path)?);
                }
            }
            results.push((outcome, looked));
        }
        self.looked.retain(|f, _| files.contains(f));
        self.failed.retain(|f| files.contains(f));
        let mut outcomes = vec![];
        for (file, (outcome, looked)) in dirty.into_iter().zip(results) {
            if outcome.ok { self.failed.remove(&file) } else { self.failed.insert(file.clone()) };
            self.looked.insert(file, looked);
            outcomes.push(outcome);
        }
        self.stamps = now;
        self.started = true;
        Ok(Some((outcomes, files.len())))
    }
}

pub fn run(dir: &Path, paths: &[PathBuf], policy: Policy) -> ! {
    let (stamps, looked, failed) = Default::default();
    let mut watch = Watch { dir, paths, policy, stamps, looked, failed, started: false };
    loop {
        match watch.poll() {
            Err(e) => eprintln!("Watch will retry: {e}"),
            Ok(None) => {}
            Ok(Some((outcomes, total))) => {
                let time = chrono::Local::now().format("%H:%M:%S");
                say!("[{time}] Rechecked {} file(s).", outcomes.len());
                outcomes.iter().for_each(|o| say_outcome(o, 4));
                let status = match watch.failed.len() {
                    _ if total == 0 => format!("No .taut sources under {}.", dir.display()),
                    0 => format!("All {total} file(s) verified."),
                    n => format!("{n} of {total} file(s) failed."),
                };
                say!("[{time}] {status} Watching for changes (Ctrl+C to stop)...");
            }
        }
        std::thread::sleep(Duration::from_millis(300));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn a_changed_import_checks_its_users_again() {
        let temp = tempfile::tempdir().unwrap();
        let (dir, lib) = (temp.path().join("src"), temp.path().join("lib"));
        [&dir, &lib].into_iter().for_each(|d| fs::create_dir(d).unwrap());
        fs::write(dir.join("A.taut"), "import Other.*\n").unwrap();
        fs::write(dir.join("B.taut"), "").unwrap();
        let (paths, policy) = ([lib.clone()], Policy::default());
        let (stamps, looked, failed) = Default::default();
        let mut watch = Watch { dir: &dir, paths: &paths, policy, stamps, looked, failed, started: false };
        let mut poll = || {
            let found = watch.poll().unwrap();
            found.map(|(outcomes, total)| (outcomes.iter().map(|o| o.ok).collect::<Vec<_>>(), total))
        };
        assert_eq!(poll(), Some((vec![false, true], 2)));
        assert_eq!(poll(), None);
        fs::write(lib.join("Other.taut"), "").unwrap();
        assert_eq!(poll(), Some((vec![true], 2)));
        fs::write(lib.join("Other.taut"), "import Last.*\n").unwrap();
        fs::write(lib.join("Last.taut"), "").unwrap();
        assert_eq!(poll(), Some((vec![true], 2)));
        assert_eq!(poll(), None);
        fs::write(lib.join("Last.taut"), "wrong").unwrap();
        assert_eq!(poll(), Some((vec![false], 2)));
        fs::remove_file(dir.join("B.taut")).unwrap();
        assert_eq!(poll(), Some((vec![], 1)));
        assert_eq!(poll(), None);
    }
}
