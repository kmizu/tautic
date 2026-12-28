//! A C compiler with LLVM that Tautic downloads for itself, for computers without clang.
//!
//! Zig ships clang together with the C libraries of every supported system, so that no SDK, Visual Studio or package
//! manager is needed. The archives are the official wheels on PyPI.

use sha2::{Digest, Sha256};
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use tautic_backend::native::Clang;

const VERSION: &str = "0.17.1";
const HOST: &str = "files.pythonhosted.org";

struct Archive {
    platform: &'static str,
    path: &'static str,
    wheel: &'static str,
    sha256: &'static str,
    bytes: u64,
}

const ARCHIVES: [Archive; 5] = [
    Archive {
        platform: "linux-x64",
        path: "59/e3/2a34676370a11c36b7cd04ffb2439c1089c0530cf4b01408c77cf7f8d9c3",
        wheel: "manylinux_2_12_x86_64.manylinux2010_x86_64.musllinux_1_1_x86_64",
        sha256: "ea6cc5d87b033cf0aedfbc8f9549a908cae6c50ac31f1698188fa48a74524b54",
        bytes: 101083562,
    },
    Archive {
        platform: "linux-arm64",
        path: "91/72/bb7c4f098ba3e535fa2ebefd9f26327ba63fb0672562959255cb5dd37aff",
        wheel: "manylinux_2_17_aarch64.manylinux2014_aarch64.musllinux_1_1_aarch64",
        sha256: "b7c5f02fccd40f89b999ee16a1f5ddced56e6182370f8affe494bcf8a28cf07e",
        bytes: 98063064,
    },
    Archive {
        platform: "macos-x64",
        path: "17/f6/f4dfc8cf0e510980fda251a8edf99823b9446f5d7a2a6a24801e55e09c28",
        wheel: "macosx_13_0_x86_64",
        sha256: "4e0b4b9c02b8d0d220e9948010f860b62ff11d96abb39762eca5fa2ef3f7bc97",
        bytes: 104485232,
    },
    Archive {
        platform: "macos-arm64",
        path: "ea/e1/4a9a97324fcf2d292c14a2e0121ea0df86c01d0c307ea24fa35aebaccd15",
        wheel: "macosx_13_0_arm64",
        sha256: "09953b6af7f64168b915180a42774f520f92d86ef6331b28e33915c7e1f0bb23",
        bytes: 100390379,
    },
    Archive {
        platform: "windows-x64",
        path: "c8/6c/2013114fa780f0cf490cdc98bdd5bf7dce706a5dbd86e50ec4132cf7d4b1",
        wheel: "win_amd64",
        sha256: "69c3dfc3aff6a297ec4017aa904782c0e450eb988982d7f675d83edce27526fb",
        bytes: 101924940,
    },
];

impl Archive {
    fn url(&self) -> String {
        format!("https://{HOST}/packages/{}/ziglang-{VERSION}-py3-none-{}.whl", self.path, self.wheel)
    }
}

fn platform() -> String {
    let machine = match std::env::consts::ARCH {
        "x86_64" => "x64",
        "aarch64" => "arm64",
        other => other,
    };
    format!("{}-{machine}", std::env::consts::OS)
}

/// `~/.tautic/toolchain`, next to the versions that the installer manages. It reads the same variables.
fn home() -> PathBuf {
    in_tautic("toolchain")
}

fn in_tautic(name: &str) -> PathBuf {
    let set = std::env::var_os("TAUTIC_HOME").filter(|v| !v.is_empty()).map(PathBuf::from);
    let path = set.unwrap_or_else(|| std::env::home_dir().unwrap_or_default().join(".tautic")).join(name);
    std::path::absolute(&path).unwrap_or(path)
}

/// The compiled C runtime for the toolchain.
pub fn prepared() -> PathBuf {
    home().join("runtime")
}

/// The compiled C runtime for other compilers.
pub fn cache() -> PathBuf {
    in_tautic("runtime")
}

fn directory(home: &Path) -> PathBuf {
    home.join(format!("zig-{VERSION}"))
}

/// The compiler, if the toolchain is installed.
pub fn command() -> Option<Vec<String>> {
    command_in(&home())
}

fn command_in(home: &Path) -> Option<Vec<String>> {
    let zig = directory(home).join(if cfg!(windows) { "zig.exe" } else { "zig" });
    // Programs must also run on other computers than this one, and must not depend on whether Visual Studio is installed.
    let target: &[&str] = if cfg!(windows) { &["-target", "x86_64-windows-gnu"] } else { &[] };
    let zig = zig.is_file().then(|| zig.display().to_string())?;
    Some([zig.as_str(), "cc", "-mcpu=baseline"].iter().chain(target).map(|s| s.to_string()).collect())
}

pub fn install(log: impl Fn(String)) -> Result<PathBuf, String> {
    let platform = platform();
    let archive = ARCHIVES.iter().find(|a| a.platform == platform);
    let archive = archive.ok_or(format!("No toolchain is available for {platform}. Install clang 15 or later instead."))?;
    let home = home();
    if command_in(&home).is_none() {
        log(format!("Downloading zig {VERSION} ({} MB) from {HOST}", archive.bytes / 1_000_000));
        install_in(&home, &archive.url(), archive.sha256, &log)?;
    }
    let command = command_in(&home).ok_or("Cannot install the toolchain: it has no compiler")?;
    let clang = Clang { command: &command, flags: &[], prepared: None, cache: &cache() };
    if !clang.is_prepared(&prepared())? {
        log("Compiling the runtime".into());
        clang.prepare(&prepared())?;
    }
    Ok(directory(&home))
}

fn install_in(home: &Path, url: &str, sha256: &str, log: impl Fn(String)) -> Result<PathBuf, String> {
    let failed = |e: io::Error| format!("Cannot install the toolchain: {e}");
    fs::create_dir_all(home).map_err(failed)?;
    // Unpacked next to the final place, so that an interrupted run never looks complete.
    let work = tempfile::Builder::new().prefix("download-").tempdir_in(home).map_err(failed)?;
    let file = work.path().join("zig.zip");
    download(url, &file).map_err(failed)?;
    let mut hash = Sha256::new();
    io::copy(&mut File::open(&file).map_err(failed)?, &mut hash).map_err(failed)?;
    let actual = format!("{:x}", hash.finalize());
    if actual != sha256 {
        return Err(format!("Checksum mismatch for {url}: expected {sha256}, got {actual}"));
    }
    let target = directory(home);
    log(format!("Unpacking to {}", target.display()));
    let unpacked = work.path().join("unpacked");
    unpack(&file, &unpacked).map_err(failed)?;
    if target.exists() {
        fs::remove_dir_all(&target).map_err(failed)?;
    }
    fs::rename(&unpacked, &target).map_err(failed)?;
    Ok(target)
}

/// With curl, which the systems have and which knows their proxies and certificates.
fn download(url: &str, file: &Path) -> io::Result<()> {
    let limits = ["--connect-timeout", "30", "--speed-limit", "1", "--speed-time", "60"];
    let done = Command::new("curl").args(["-fsSL"]).args(limits).arg("-o").arg(file).arg("--").arg(url).output();
    let done = done.map_err(|e| io::Error::new(e.kind(), format!("curl: {e}")))?;
    if done.status.success() { Ok(()) } else { Err(io::Error::other(String::from_utf8_lossy(&done.stderr).trim().to_owned())) }
}

/// Takes the directory `ziglang` out of the archive.
fn unpack(file: &Path, target: &Path) -> io::Result<()> {
    let mut archive = zip::ZipArchive::new(File::open(file)?)?;
    for i in 0..archive.len() {
        let mut entry = archive.by_index(i)?;
        let name = entry.name()?.into_owned();
        if entry.is_dir() || !name.starts_with("ziglang/") {
            continue;
        }
        let unsafe_path = || io::Error::other(format!("unsafe path in archive: {name}"));
        let path = entry.enclosed_name().ok_or_else(unsafe_path)?;
        let path = target.join(path.strip_prefix("ziglang").map_err(|_| unsafe_path())?);
        fs::create_dir_all(path.parent().unwrap_or(target))?;
        io::copy(&mut entry, &mut File::create(&path)?)?;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(target.join("zig"), fs::Permissions::from_mode(0o755))?;
    }
    Ok(())
}

/// Deletes the toolchain. False if there was none.
pub fn remove() -> io::Result<bool> {
    let home = home();
    let found = home.is_dir();
    if found {
        fs::remove_dir_all(home)?;
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn archive(at: &Path, names: &[&str]) -> (String, String) {
        let mut zip = zip::ZipWriter::new(File::create(at).unwrap());
        for name in names {
            zip.start_file(*name, zip::write::SimpleFileOptions::default()).unwrap();
            zip.write_all(name.as_bytes()).unwrap();
        }
        zip.finish().unwrap();
        let hash = format!("{:x}", Sha256::digest(fs::read(at).unwrap()));
        let path = at.display().to_string().replace('\\', "/");
        (format!("file:///{}", path.trim_start_matches('/')), hash)
    }

    #[test]
    fn installs_only_the_expected_archive() {
        let temp = tempfile::tempdir().unwrap();
        let home = temp.path().join("home");
        let zig = if cfg!(windows) { "ziglang/zig.exe" } else { "ziglang/zig" };
        // Unix needs the name without an ending for the permissions.
        let (url, hash) = archive(&temp.path().join("a.zip"), &[zig, "ziglang/lib/c.h", "other/file"]);
        assert!(install_in(&home, &url, "00", |_| ()).unwrap_err().starts_with("Checksum mismatch"));
        assert_eq!(command_in(&home), None);
        let target = install_in(&home, &url, &hash, |_| ()).unwrap();
        assert!(target.join("lib/c.h").is_file() && !target.join("file").exists() && !home.join("other").exists());
        assert!(command_in(&home).unwrap()[0].starts_with(&target.display().to_string()));
        assert_eq!(fs::read_dir(&home).unwrap().count(), 1);
    }

    #[test]
    fn refuses_paths_outside() {
        let temp = tempfile::tempdir().unwrap();
        let (url, hash) = archive(&temp.path().join("a.zip"), &["ziglang/zig", "ziglang/../../x"]);
        assert!(install_in(&temp.path().join("home"), &url, &hash, |_| ()).unwrap_err().contains("unsafe path"));
    }
}
