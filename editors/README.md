# Building the Tautic editor extensions

See [installation](../docs/EDITORS.md) or [日本語](../docs/ja/EDITORS.md). Run the commands below from the checkout root. Zed caches a CLI downloaded on first use. To test syntax changes in Zed before the next release, set `lsp.tautic.binary.path` to the absolute path of the checkout launcher.

## VS Code

Use a recent Node.js (tested with Node 26) and npm. On PowerShell set the two variables with `$env:VERSION = "local"` before the commands and use npm.cmd if script execution is restricted. The package has the name of your system, such as `linux-x64.tar.gz`.

```sh
export VERSION=local TAUTIC_VERSION=local
cargo build --release --locked --manifest-path rust/Cargo.toml --bin tautic --bin tautic-elab
python release/package.py
python editors/bundle-cli.py dist/tautic-local-linux-x64.tar.gz
npm --prefix editors/vscode ci
npm --prefix editors/vscode run package -- -o ../../target/tautic.vsix
```

To test the packaged VSIX on Windows, point the runner at the desktop executable in a VS Code installation. Use Python 3.10 or later.

```powershell
python release/smoke_vscode.py "$env:LOCALAPPDATA\Programs\Microsoft VS Code\Code.exe" target/tautic.vsix
```

The Windows release job runs this check before publication. The runner installs the VSIX in a temporary profile, removes external Tautic launchers from PATH and checks the installed extension. A second run loads the same installed files in test mode to inspect InfoView rendering and pinning. Both runs must produce fresh PASS reports.

For a development checkout, create an empty directory at `target/vscode-smoke/work`, then run the following from the root in a POSIX shell. Each run creates a fresh session directory for edits and program execution.

```sh
code --user-data-dir="$PWD/target/vscode-smoke/data" --extensions-dir="$PWD/target/vscode-smoke/ext" --disable-workspace-trust --extensionDevelopmentPath="$PWD/editors/vscode" --extensionTestsPath="$PWD/editors/vscode/integration.js" "$PWD/target/vscode-smoke/work"
```

Check `target/vscode-smoke.txt` for workspace symbol search, live import updates, rename, definition, run, completion, hover and diagnostics results.

## Zed

Use Python 3, Git and Rust installed via rustup. See [Zed development extensions](https://zed.dev/docs/extensions/developing-extensions) and [language grammars](https://zed.dev/docs/extensions/languages).

```sh
rustup target add wasm32-wasip2
python editors/prepare-zed.py
```

The script snapshots the grammar in a separate local Git repository under target/tree-sitter-tautic and writes editors/zed/extension.toml with its file URI and revision. Re-run after moving the checkout or changing the grammar. Select editors/zed in Zed's **install dev extension** action.

For a local installed-layout ZIP, also put Zig on PATH. The build uses rust-lld from the Rust toolchain. The archive includes both Wasm modules and a manifest that points to the grammar at the current Git revision. Build release archives from a clean checkout.

```sh
python editors/package-zed.py
node editors/vscode/test.js
```

The test uses the npm dependencies from the VS Code build and target/tautic.wasm from the ZIP build. It checks TextMate scopes, Tree-sitter queries and all files in examples and stdlib. After editing grammar.js, regenerate the checked-in parser from editors/tree-sitter-tautic with `../vscode/node_modules/.bin/tree-sitter generate --abi 14` before rebuilding.

For a release build, set `VERSION` and `TAUTIC_CLI_VERSION` to the same version as the package of `release/package.py` before packaging the extension. In a Python environment with `wasmtime==51.0.0`, run `python release/smoke_zed.py`. The test runs the archived extension component with a temporary filesystem. A minimal host supplies settings, executable lookup and the local CLI archive in place of a network download. It verifies the requested release URL, cache reuse and repair, starts the returned language server and checks a signature over stdio. It also runs the platform task from the ZIP with a filename containing spaces. This covers the extension boundary without opening Zed or modifying a user profile. The release workflow runs it on tagged builds.
