# Zed and VS Code

Both extensions recognize `.taut` and launch `tautic lsp` over stdio. Install JDK 25 once and restart your editors with java on PATH. The new VSIX bundles the CLI. Zed downloads it from GitHub on first use and caches it per version. An explicit launcher or a CLI on PATH takes priority. Older standalone packages require a separate CLI. For a source checkout, install JDK 25 and sbt and warm up the launcher from the repository root.

```sh
bin/tautic check examples/ScalaStyle.taut
```

On Windows run `.\bin\tautic.cmd check examples\ScalaStyle.taut`. The first run may compile the project. Add the checkout's `bin` to PATH and restart the editor, or configure an absolute path below.

## Run a program

Open [HelloApp.taut](../examples/HelloApp.taut) in a trusted project. In VS Code click ▶ or choose **Tautic: Run Current File**. In Zed use the gutter next to `def main` or **task: spawn** and select **Tautic: Run Current File** for Windows or Linux/macOS. The task saves the current file, runs `tautic run` and opens an interactive terminal at the project root. Running a program can perform real I/O.

Zed tasks use a CLI on PATH or the CLI downloaded by the language server in Zed's default data directory. For a custom data directory or a custom LSP launcher, add the launcher's bin directory to PATH. Wait for the first download to complete before running.

## VS Code

Choose **Extensions: Install from VSIX...** and select `target/tautic.vsix`. In a trusted folder open a Tautic file. If needed, set the user setting `tautic.executablePath` to the launcher path without arguments or surrounding quotes and run **Tautic: Restart Language Server**. The extension includes TextMate highlighting and snippets for `object`, `def`, `property`, `do` and `infix`.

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

## Following a proof with InfoView

Use the CLI built from this checkout. Release v0.1.1 and earlier lack the InfoView protocol. Update the VS Code extension as well.

```tautic
import Prelude.*

property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
  exact(hp)
}
```

On a tactic, inspect the state before execution. In the whitespace immediately after it, inspect the result. After `split` the goals are `Q` and `P`. After the first `exact` only `P` remains.

- **VS Code** — Click the preview icon or run **Tautic: Open InfoView**. Expand individual goals and normalized targets. **Tautic: Pin or Unpin InfoView** freezes a snapshot or resumes following the cursor.
- **Zed** — Hover over tactics and holes for context, goals and suggested steps. Enable [inlay hints](https://zed.dev/docs/reference/all-settings#inlay-hints) to see the remaining count and focused target inline.
- **Studio** — The InfoView follows the editor cursor. Click a suggested tactic to copy it.

```json
{ "languages": { "Tautic": { "inlay_hints": { "enabled": true } } } }
```

In either editor replace `exact(hq)` with `?todo` and use a code action to try a suggestion. Suggestions still require checking. Failed tactics show their input goals and diagnostic. A state closed via a hole or `sorry` is provisional. Syntax errors and earlier failed declarations can prevent the checker from reaching the cursor.
