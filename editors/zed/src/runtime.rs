use std::{
    fs,
    path::{Path, PathBuf},
};

fn present(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0)
}

fn complete(root: &Path, version: &str) -> bool {
    let lib = root.join("lib");
    present(&lib.join(format!("tautic_3-{version}.jar")))
        && present(&lib.join(format!("tautic-kernel_3-{version}.jar")))
        && present(&root.join("stdlib/Prelude.taut"))
        && fs::read_dir(lib).is_ok_and(|entries| {
            entries.flatten().any(|e| {
                let name = e.file_name();
                let name = name.to_string_lossy();
                name.starts_with("scala-library-") && name.ends_with(".jar") && present(&e.path())
            })
        })
}

fn ready(root: &Path, version: &str) -> bool {
    fs::read_to_string(root.join(".ready")).is_ok_and(|s| s.trim() == version)
        && complete(root, version)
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
    if !complete(&source, version) {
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
        let version = std::env::var("VERSION").expect("release version");
        assert!(
            complete(Path::new(&root), &version),
            "missing runtime files in {root:?}"
        );
    }

    fn install(staging: &Path) -> Result<(), String> {
        let root = staging.join("tautic-1");
        fs::create_dir_all(root.join("lib")).unwrap();
        fs::create_dir_all(root.join("stdlib")).unwrap();
        for file in [
            "lib/tautic_3-1.jar",
            "lib/tautic-kernel_3-1.jar",
            "lib/scala-library-3.jar",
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
        fs::remove_file(cache.join("lib/tautic_3-1.jar")).unwrap();
        assert!(ensure(&base, "1", |_| Err("offline".into())).is_err());
        assert!(ensure(&base, "1", |_| Ok(())).is_err());
        assert!(cache.join("stdlib/Prelude.taut").exists());
        ensure(&base, "1", install).unwrap();
        for file in [
            "lib/tautic-kernel_3-1.jar",
            "lib/scala-library-3.jar",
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
