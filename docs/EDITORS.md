# Zed and VS Code

Both extensions recognize `.taut` and launch `tautic lsp` over stdio. Install the CLI separately. For a source checkout, install JDK 25 and sbt and warm up the launcher from the repository root.

```sh
bin/tautic check examples/ScalaStyle.taut
```

On Windows run `.\bin\tautic.cmd check examples\ScalaStyle.taut`. The first run may compile the project. Add the checkout's `bin` to PATH and restart the editor, or configure an absolute path below.

## VS Code

Choose **Extensions: Install from VSIX...** and select `target/tautic.vsix`. In a trusted folder open a Tautic file. If needed, set the user setting `tautic.executablePath` to the launcher path without arguments or surrounding quotes and run **Tautic: Restart Language Server**. The extension includes TextMate highlighting and snippets for `def`, `property`, `do` and `infix`.

## Zed

On Windows exit Zed and extract the `tautic` directory in `target/tautic-zed.zip` into `%LOCALAPPDATA%\Zed\extensions\installed\`. Back up any previous copy first. Check that `installed\tautic\extension.toml` exists and restart Zed.

Alternatively, run `python editors/prepare-zed.py` and select `editors/zed` in **zed: install dev extension**. See [build prerequisites](../editors/README.md). Use one installation method at a time.

To override PATH, merge this example into user settings with your own launcher path.

```json
{ "lsp": { "tautic": { "binary": { "path": "C:\\dev\\tautic\\bin\\tautic.cmd", "arguments": ["lsp"] } } } }
```

Tree-sitter provides highlighting, brackets and indentation. Tautic checks precedence and proofs. [Restricted Mode](https://zed.dev/docs/worktree-trust) prevents language server startup. Only trust projects you have reviewed.

## Check the connection

Open [ScalaStyle.taut](../examples/ScalaStyle.taut). Find `abs` in the outline, hover over it for the signature and invoke completion. Delete a closing brace to trigger a diagnostic, then undo the edit. If only colors appear, check the CLI command above, the editor log, PATH and workspace trust.

In [Symbols.taut](../examples/Symbols.taut), `<+>` and its mandatory alphabetic alias `plus` refer to one definition. Inspect the syntax interface with `tautic surface examples/Symbols.taut --json`.
