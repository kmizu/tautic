//! Paths of fields inside a value, with a number for each path.

use tautic_kernel::term::Fast;

/// The empty path.
pub const HERE: u32 = 0;

#[derive(Clone, Copy)]
struct Step {
    parent: u32,
    depth: u32,
}

pub struct Paths {
    steps: Vec<Step>,
    ids: Fast<(u32, u32, u32), u32>,
}

impl Default for Paths {
    fn default() -> Paths {
        Paths { steps: vec![Step { parent: HERE, depth: 0 }], ids: Fast::default() }
    }
}

impl Paths {
    /// The path to field `i` of the constructor `ctor` at `path`.
    pub fn field(&mut self, path: u32, ctor: u32, i: u32) -> u32 {
        let steps = &mut self.steps;
        *self.ids.entry((path, ctor, i)).or_insert_with(|| {
            steps.push(Step { parent: path, depth: steps[path as usize].depth + 1 });
            steps.len() as u32 - 1
        })
    }
    /// Whether `path` is `start` or goes on from there.
    pub fn starts_with(&self, mut path: u32, start: u32) -> bool {
        // A longer path has a larger number.
        while path > start {
            path = self.steps[path as usize].parent;
        }
        path == start
    }
    pub fn overlap(&self, a: u32, b: u32) -> bool {
        if self.steps[a as usize].depth < self.steps[b as usize].depth { self.starts_with(b, a) } else { self.starts_with(a, b) }
    }
}
