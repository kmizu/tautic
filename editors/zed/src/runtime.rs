use std::{
    fs,
    path::{Path, PathBuf},
};

fn present(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0)
}

/// The compiler in an unpacked release.
pub fn program(root: &Path) -> PathBuf {
    let windows = root.join("bin/tautic.exe");
    if windows.is_file() { windows } else { root.join("bin/tautic") }
}

fn complete(root: &Path) -> bool {
    [program(root), root.join("stdlib/Prelude.taut"), root.join("stdlib.image")].iter().all(|p| present(p))
}

fn ready(root: &Path, version: &str) -> bool {
    fs::read_to_string(root.join(".ready")).is_ok_and(|s| s.trim() == version)
        && complete(root)
}

// Keep the existing installation until the replacement has passed validation.
pub fn ensure(
    base: &Path,
    version: &str,
    download: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let cache = base.join(format!("runtime-{version}"));
    if ready(&cache, version) {
        return Ok(cache);
    }
    let staging = base.join(format!("download-{version}"));
    let err = |e: std::io::Error| format!("Cannot prepare Tautic {version}: {e}");
    if staging.exists() {
        fs::remove_dir_all(&staging).map_err(err)?;
    }
    download(&staging)?;
    let source = staging.join(format!("tautic-{version}"));
    if !complete(&source) {
        return Err(format!(
            "Incomplete Tautic {version} download. Restart the language server to retry."
        ));
    }
    fs::write(source.join(".ready"), version).map_err(err)?;
    let previous = staging.join("previous");
    if cache.exists() {
        fs::rename(&cache, &previous).map_err(err)?;
    }
    if let Err(e) = fs::rename(&source, &cache) {
        if previous.exists() {
            fs::rename(&previous, &cache).map_err(err)?;
        }
        return Err(err(e));
    }
    let _ = fs::remove_dir_all(staging);
    Ok(cache)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires an unpacked release CLI"]
    fn release_layout() {
        let root = std::env::var_os("TAUTIC_TEST_CLI").expect("unpacked CLI directory");
        assert!(
            complete(Path::new(&root)),
            "missing runtime files in {root:?}"
        );
    }

    fn install(staging: &Path) -> Result<(), String> {
        let root = staging.join("tautic-1");
        fs::create_dir_all(root.join("bin")).unwrap();
        fs::create_dir_all(root.join("stdlib")).unwrap();
        for file in [
            "bin/tautic",
            "stdlib.image",
            "stdlib/Prelude.taut",
        ] {
            fs::write(root.join(file), "ok").unwrap();
        }
        Ok(())
    }

    #[test]
    fn reuse_then_repair() {
        let base = std::env::temp_dir().join(format!(
            "tautic-cache-{}-{:?}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let cache = ensure(&base, "1", install).unwrap();
        ensure(&base, "1", |_| panic!("unexpected download")).unwrap();
        fs::remove_file(cache.join("bin/tautic")).unwrap();
        assert!(ensure(&base, "1", |_| Err("offline".into())).is_err());
        assert!(ensure(&base, "1", |_| Ok(())).is_err());
        assert!(cache.join("stdlib/Prelude.taut").exists());
        ensure(&base, "1", install).unwrap();
        for file in [
            "stdlib.image",
            "stdlib/Prelude.taut",
            ".ready",
        ] {
            fs::write(cache.join(file), "").unwrap();
            assert!(!ready(&cache, "1"));
            ensure(&base, "1", install).unwrap();
            assert!(ready(&cache, "1"));
        }
        fs::remove_dir_all(base).unwrap();
    }
}
