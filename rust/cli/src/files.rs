//! Which source files belong to a project, for all commands and the editor.

use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};

const IGNORED: [&str; 7] = [".git", ".bloop", ".metals", ".idea", "target", "dist", "node_modules"];

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Scan {
    /// Leave out what cannot be read, instead of failing.
    pub best_effort: bool,
    /// Take links to files too.
    pub links: bool,
}

/// The `.taut` files below `roots`. Generated directories are left out below a root, but a root may lie in one.
pub fn scan(roots: &[PathBuf], how: Scan) -> io::Result<Vec<PathBuf>> {
    let mut found = BTreeSet::new();
    let mut open: Vec<(PathBuf, bool)> = roots.iter().map(|r| (r.clone(), true)).collect();
    while let Some((path, is_root)) = open.pop() {
        match visit(&path, is_root, how, &mut open) {
            Ok(true) => _ = found.insert(path.into_os_string()),
            Err(e) if !how.best_effort => return Err(io::Error::new(e.kind(), format!("{}: {e}", path.display()))),
            _ => (),
        }
    }
    Ok(found.into_iter().map(PathBuf::from).collect())
}

/// Whether `path` is a source file. What a directory contains is put into `open`.
fn visit(path: &Path, is_root: bool, how: Scan, open: &mut Vec<(PathBuf, bool)>) -> io::Result<bool> {
    let kind = path.symlink_metadata()?.file_type();
    if kind.is_dir() {
        if is_root || !path.file_name().is_some_and(|n| IGNORED.iter().any(|i| n == *i)) {
            for entry in path.read_dir()? {
                open.push((entry?.path(), false));
            }
        }
        return Ok(false);
    }
    let named = path.to_string_lossy().ends_with(".taut");
    Ok(named && (kind.is_file() || (how.links && kind.is_symlink() && path.is_file())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn leaves_out_generated_directories_but_not_roots() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("target");
        for name in IGNORED {
            fs::create_dir_all(root.join(name)).unwrap();
            fs::write(root.join(name).join("Copy.taut"), "invalid").unwrap();
        }
        let scan = |p: &Path| super::scan(&[p.into(), p.into()], Scan::default()).unwrap();
        assert!(scan(temp.path()).is_empty());
        let own = root.join("Original.taut");
        fs::write(&own, "").unwrap();
        assert_eq!(scan(&root), [own.clone()]);
        assert_eq!(scan(&own), [own]);
        assert_eq!(scan(&root.join("dist")), [root.join("dist/Copy.taut")]);
        assert!(super::scan(&[temp.path().join("none")], Scan::default()).is_err());
    }
}
