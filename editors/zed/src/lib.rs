mod runtime;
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

        let java = worktree
            .which("java")
            .or_else(|| worktree.which("java.exe"))
            .ok_or("Install JDK 25 on PATH and restart Zed")?;
        let version = option_env!("TAUTIC_CLI_VERSION").unwrap_or("0.1.12");
        let cache = runtime::ensure(Path::new(""), version, |staging| {
            zed::set_language_server_installation_status(
                id,
                &zed::LanguageServerInstallationStatus::Downloading,
            );
            let url = format!("https://github.com/tautic-lang/tautic/releases/download/v{version}/tautic-cli-{version}.zip");
            zed::download_file(
                &url,
                &staging.to_string_lossy(),
                zed::DownloadedFileType::Zip,
            )
        })?;
        let root = env::current_dir().map_err(|e| e.to_string())?.join(cache);
        Ok(zed::Command {
            command: java,
            args: vec![
                "-Dstdout.encoding=UTF-8".into(),
                "-Dstderr.encoding=UTF-8".into(),
                "-cp".into(),
                root.join("lib/*").to_string_lossy().into_owned(),
                "tautic.Main".into(),
                "lsp".into(),
            ],
            env: vec![(
                "TAUTIC_STDLIB".into(),
                root.join("stdlib").to_string_lossy().into_owned(),
            )],
        })
    }
}

zed::register_extension!(Tautic);
