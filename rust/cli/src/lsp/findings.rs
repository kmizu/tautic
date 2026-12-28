//! Works out what the properties of a document miss on a thread of its own, so that no request waits for it. Only the newest
//! text counts: a later edit ends the search for an earlier one.

use super::bench::{Bench, World};
use crate::explain::Report;
use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Duration;
use tautic_syntax::modules::Packages;

/// How long the text has to stay the same first.
const PAUSE: Duration = Duration::from_millis(300);

struct Job {
    uri: String,
    file: String,
    text: String,
    paths: Vec<PathBuf>,
    overrides: HashMap<PathBuf, String>,
    packages: Packages,
}

#[derive(Default)]
struct State {
    next: Option<Job>,
    /// The document of the present search.
    now: String,
    /// The texts whose search has ended.
    done: HashMap<String, (String, Option<Report>)>,
}

#[derive(Default)]
struct Shared {
    state: Mutex<State>,
    signal: Condvar,
    /// Counts the requests, so that a search sees that it is out of date.
    newest: AtomicU64,
}

impl Shared {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

#[derive(Default)]
pub struct Findings {
    shared: Arc<Shared>,
    started: bool,
}

impl Findings {
    pub fn request(&mut self, uri: &str, file: &str, text: &str, world: &World) {
        let mut state = self.shared.state();
        if state.done.get(uri).is_some_and(|d| d.0 == text) {
            return;
        }
        state.next = Some(Job {
            uri: uri.into(),
            file: file.into(),
            text: text.into(),
            paths: world.paths.to_vec(),
            overrides: world.overrides.clone(),
            packages: world.packages.clone(),
        });
        self.shared.newest.fetch_add(1, SeqCst);
        drop(state);
        self.shared.signal.notify_one();
        if !self.started {
            self.started = true;
            let shared = self.shared.clone();
            // It ends with the process.
            std::thread::spawn(move || tautic_kernel::on_stack(|| work(&shared)));
        }
    }

    pub fn remove(&mut self, uri: &str) {
        let mut state = self.shared.state();
        state.done.remove(uri);
        if state.next.take_if(|j| j.uri == uri).is_some() || state.now == uri {
            self.shared.newest.fetch_add(1, SeqCst);
        }
    }

    /// What `f` tells of the report for a text. None while the search goes on.
    pub fn of<T>(&self, uri: &str, text: &str, f: impl FnOnce(Option<&Report>) -> T) -> Option<T> {
        self.shared.state().done.get(uri).filter(|d| d.0 == text).map(|d| f(d.1.as_ref()))
    }
}

fn work(shared: &Shared) {
    let mut bench = Bench::default();
    loop {
        let mut state = shared.state();
        while state.next.is_none() {
            state = shared.signal.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
        drop(state);
        std::thread::sleep(PAUSE);
        let (job, turn) = {
            let mut state = shared.state();
            let job = state.next.take();
            state.now = job.as_ref().map_or(String::new(), |j| j.uri.clone());
            (job, shared.newest.load(SeqCst))
        };
        let Some(job) = job else { continue };
        let is_old = || shared.newest.load(SeqCst) != turn;
        let report = catch_unwind(AssertUnwindSafe(|| report(&mut bench, &job, &is_old))).unwrap_or_else(|_| {
            bench = Bench::default();
            None
        });
        let mut state = shared.state();
        state.now.clear();
        if !is_old() {
            state.done.insert(job.uri, (job.text, report));
        }
    }
}

fn report(bench: &mut Bench, job: &Job, is_old: &dyn Fn() -> bool) -> Option<Report> {
    let world = World { paths: &job.paths, overrides: job.overrides.clone(), packages: job.packages.clone() };
    let opened = bench.open(Path::new(&job.file), &job.text, &world);
    if !opened.is_whole() {
        return None;
    }
    let e = bench.elab();
    e.check_read(opened.module.ok()?, opened.tree, opened.problems).ok()?;
    Report::of(e, is_old)
}
