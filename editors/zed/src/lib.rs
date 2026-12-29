mod runtime;
use runtime::program;
use std::{env, path::Path};
use zed::settings::LspSettings;
use zed_extension_api as zed;

struct Tautic;

impl zed::Extension for Tautic {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        id: &zed::LanguageServerId,
        worktree: &zed::Worktree,
    ) -> zed::Result<zed::Command> {
        let settings = LspSettings::for_worktree(id.as_ref(), worktree)?;
        if let Some(command) = settings
            .binary
            .and_then(|b| b.path)
            .filter(|p| !p.is_empty())
            .or_else(|| worktree.which("tautic.cmd"))
            .or_else(|| worktree.which("tautic"))
        {
            return Ok(zed::Command {
                command,
                args: vec!["lsp".into()],
                env: Default::default(),
            });
        }

        let version = option_env!("TAUTIC_CLI_VERSION").unwrap_or("0.2.1");
        let cache = runtime::ensure(Path::new(""), version, |staging| {
            zed::set_language_server_installation_status(
                id,
                &zed::LanguageServerInstallationStatus::Downloading,
            );
            let (os, arch) = zed::current_platform();
            let (package, kind) = match (os, arch) {
                // Windows on Arm runs the x64 package under emulation.
                (zed::Os::Windows, _) => ("windows-x64.zip", zed::DownloadedFileType::Zip),
                (zed::Os::Mac, zed::Architecture::Aarch64) => ("macos-arm64.tar.gz", zed::DownloadedFileType::GzipTar),
                (zed::Os::Mac, _) => ("macos-x64.tar.gz", zed::DownloadedFileType::GzipTar),
                (zed::Os::Linux, zed::Architecture::Aarch64) => ("linux-arm64.tar.gz", zed::DownloadedFileType::GzipTar),
                (zed::Os::Linux, _) => ("linux-x64.tar.gz", zed::DownloadedFileType::GzipTar),
            };
            let url = format!("https://github.com/tautic-lang/tautic/releases/download/v{version}/tautic-{version}-{package}");
            zed::download_file(&url, &staging.to_string_lossy(), kind)
        })?;
        // The sandbox finds files by their relative path. On Windows it does not know the absolute one.
        let command = env::current_dir().map_err(|e| e.to_string())?.join(program(&cache));
        Ok(zed::Command {
            command: command.to_string_lossy().into_owned(),
            args: vec!["lsp".into()],
            env: Default::default(),
        })
    }
}

zed::register_extension!(Tautic);
