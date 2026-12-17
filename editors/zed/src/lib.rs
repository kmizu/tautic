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
        let command = settings
            .binary
            .and_then(|b| b.path)
            .or_else(|| worktree.which("tautic.cmd"))
            .or_else(|| worktree.which("tautic"))
            .ok_or("Set lsp.tautic.binary.path to the Tautic launcher or add it to PATH")?;
        Ok(zed::Command {
            command,
            args: vec!["lsp".into()],
            env: Default::default(),
        })
    }
}

zed::register_extension!(Tautic);
