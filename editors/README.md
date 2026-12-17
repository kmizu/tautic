# Building the Tautic editor extensions

See [installation](../docs/EDITORS.md) or [日本語](../docs/ja/EDITORS.md). Run the commands below from the checkout root. Install JDK 25 once. Zed caches a CLI downloaded on first use. To test syntax changes in Zed before the next release, set `lsp.tautic.binary.path` to the absolute path of the checkout launcher.

## VS Code

Use a recent Node.js (tested with Node 26) and npm. On PowerShell set `$env:VERSION = "local"` before running `python release/package_cli.py` and use npm.cmd if script execution is restricted.

```sh
sbt stageCli
VERSION=local python release/package_cli.py
python editors/bundle-cli.py dist/tautic-cli-local.zip
npm --prefix editors/vscode ci
npm --prefix editors/vscode run package
```

Install `target/tautic.vsix`. To exercise the extension host, put the checkout's bin on PATH, copy examples/ScalaStyle.taut to target/vscode-smoke/work/Example.taut, then run the following from the root in a POSIX shell. Use a disposable workspace because the test inserts an error into the buffer.

```sh
code --user-data-dir="$PWD/target/vscode-smoke/data" --extensions-dir="$PWD/target/vscode-smoke/ext" --disable-workspace-trust --extensionDevelopmentPath="$PWD/editors/vscode" --extensionTestsPath="$PWD/editors/vscode/integration.js" "$PWD/target/vscode-smoke/work"
```

Check `target/vscode-smoke.txt` for the symbols, completion, hover and diagnostics result.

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
