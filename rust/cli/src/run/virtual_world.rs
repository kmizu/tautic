//! Runs a program without side effects. It can read real files, but its writes stay in memory.

use super::{Stopped, World};
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};
use std::time::{SystemTime, UNIX_EPOCH};
use tautic_runtime::{Data, Reply, Scan};
use tautic_syntax::modules::normal;

pub struct VirtualWorld {
    args: Vec<String>,
    /// How many characters the program may print.
    limit: usize,
    state: Mutex<State>,
}

struct State {
    input: VecDeque<String>,
    output: String,
    printed: usize,
    files: BTreeMap<PathBuf, String>,
}

impl VirtualWorld {
    pub fn new(args: Vec<String>, stdin: &str, limit: usize) -> VirtualWorld {
        let state = State { input: stdin.lines().map(str::to_owned).collect(), output: String::new(), printed: 0, files: BTreeMap::new() };
        VirtualWorld { args, limit, state: Mutex::new(state) }
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// What the program printed, and the files that it wrote.
    pub fn done(self) -> (String, BTreeMap<PathBuf, String>) {
        let state = self.state.into_inner().unwrap_or_else(|e| e.into_inner());
        (state.output, state.files)
    }
}

impl State {
    fn read(&self, name: &str) -> Option<String> {
        let path = normal(Path::new(name));
        match self.files.get(&path) {
            Some(text) => Some(text.clone()),
            None if path.is_file() => std::fs::read_to_string(path).ok(),
            None => None,
        }
    }

    fn write(&mut self, name: &str, text: String) -> bool {
        let path = normal(Path::new(name));
        if name.contains('\0') || path.is_dir() {
            return false;
        }
        self.files.insert(path, text);
        true
    }
}

impl World for VirtualWorld {
    fn args(&self) -> &[String] {
        &self.args
    }

    fn print(&self, text: &str, line: bool) -> Result<(), Stopped> {
        let mut state = self.state();
        for c in text.chars().chain(line.then_some('\n')) {
            if state.printed == self.limit {
                return Err(Stopped(format!("Stopped after {} characters of output", self.limit)));
            }
            state.printed += 1;
            state.output.push(c);
        }
        Ok(())
    }

    fn read_line(&self) -> Option<String> {
        self.state().input.pop_front()
    }

    fn read_file(&self, path: &str) -> Option<String> {
        self.state().read(path)
    }

    fn write_file(&self, path: &str, text: &str) -> bool {
        self.state().write(path, text.into())
    }

    fn replace_file(&self, path: &str, text: &str) -> bool {
        self.write_file(path, text)
    }

    fn compare_replace(&self, path: &str, expected: &str, text: &str) -> Option<bool> {
        let mut state = self.state();
        Some(state.read(path)? == expected && state.write(path, text.into()))
    }

    fn lines(&self, path: &str, _in_group: bool, each: &mut dyn FnMut(&str) -> bool) -> Scan {
        let Some(text) = self.read_file(path) else { return Scan::Unreadable };
        if text.lines().all(each) { Scan::Done } else { Scan::Stopped }
    }

    fn request(&self, op: &str, args: &[Data]) -> Result<Reply, Stopped> {
        Ok(match (op, args) {
            ("PrintError", [Data::Text(text)]) => {
                self.print(text, true)?;
                Reply::Texts(vec![])
            }
            ("SetExitCode", [Data::Number(code)]) => Reply::when(code.parse::<u8>().is_ok()),
            ("Now", _) => {
                let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
                Reply::Texts(vec![now.as_millis().to_string()])
            }
            ("AppendFile", [Data::Text(name), Data::Text(text)]) => {
                let mut state = self.state();
                let all = state.read(name).unwrap_or_default() + text;
                Reply::when(state.write(name, all))
            }
            _ => Reply::failed("unavailable"),
        })
    }
}
