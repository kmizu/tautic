# Zed and VS Code

Both extensions recognize `.taut` and launch `tautic lsp` over stdio. Install Tautic with the [one-command installer](GETTING_STARTED.md), or install JDK 25 with java on PATH, and restart your editors. The new VSIX bundles the CLI. Zed downloads it from GitHub on first use and caches it per version. An explicit launcher or a CLI on PATH takes priority. Older standalone packages require a separate CLI. For a source checkout, install JDK 25 and sbt and warm up the launcher from the repository root.

```sh
bin/tautic check examples/ScalaStyle.taut
```

On Windows run `.\bin\tautic.cmd check examples\ScalaStyle.taut`. The first run may compile the project. Add the checkout's `bin` to PATH and restart the editor, or configure an absolute path below.

## Run a program

Open [HelloApp.taut](../examples/HelloApp.taut) in a trusted project. In VS Code click ▶ or choose **Tautic: Run Current File**. In Zed use the gutter next to `def main` or **task: spawn** and select **Tautic: Run Current File** for Windows or Linux/macOS. The task saves the current file, runs `tautic run` and opens an interactive terminal at the project root. Running a program can perform real I/O.

Zed tasks use a CLI on PATH or the CLI downloaded by the language server in Zed's default data directory. For a custom data directory or a custom LSP launcher, add the launcher's bin directory to PATH. Wait for the first download to complete before running.

## Debugging

Open a program with `def main` in VS Code, click beside a line number to set a breakpoint and press F5. You can also run **Tautic: Debug Current File**. The editor compiles the program to native code without optimization and stops at the breakpoint. Variables appear as in the source, such as `[User("a", 10)]`, and lists and records can be expanded.

- This needs clang 15 or later and LLDB 18 or later with its `lldb-dap` program. On Ubuntu, install `clang` and `lldb`. On macOS, the Xcode command line tools have both. Set `tautic.lldbDapPath` if `lldb-dap` is not found.
- The program must pass the [ownership check](OWNERSHIP.md). A variable whose value was moved, or that is not set yet, shows `<moved or not set>`.
- A program that fails at run time stops at that place. Set `"stopOnPanic": false` in `launch.json` to turn this off.
- The program cannot read what you type in the Debug Console. Set `"stdin": "input.txt"` in `launch.json` to give it a file as standard input.
- Tail calls remove the caller from the call stack.

The debugger has been tested on Linux. It has not been tried on macOS and Windows yet. Without VS Code, use [LLDB directly](NATIVE_AND_MODEL_CHECKING.md#debug-information).

## Go to Definition

Open [ScalaStyle.taut](../examples/ScalaStyle.taut) and use **Go to Definition** on `abs` in the proof of `magnitude`. The editor selects the name in `def abs`. The language server also locates arguments, local values, imported declarations and operator aliases. A comment or a string literal has no target.

**Find All References** searches open buffers and closed `.taut` files below the workspace roots. It skips generated directories such as `target` and `dist`. **Document Highlight** works within the current file. Open the project folder to include closed files.

Use **Rename Symbol** on a workspace function, property, type, constructor, parameter or local value to preview edits across files. Names inside `${...}` in strings change too. Save new files first. The server checks the proposed sources in memory before returning edits. It refuses operator aliases, external libraries and potentially conflicting names. It never writes the source files itself.

## Completion

Completion follows the types at the cursor. After a dot it lists the fields and methods of the value, including methods that take the value as their first argument. In other places, names that fit the expected type come first. Each entry shows its signature and the comment above its declaration.

- Completion works while the rest of the declaration is unfinished. An unbalanced bracket earlier in the file can prevent it.
- Names from modules that are not imported are offered as well. Accepting one adds the `import`.
- After `case` it lists the constructors that the `match` does not cover yet, and one entry that adds all of them.
- In a proof it lists tactics and the hypotheses in scope.

## Ownership

Native programs have no garbage collector, so every value has [one owner](OWNERSHIP.md). The editor shows what the checker found.

- **Parameters** are marked `own`, `borrow` or `once`. A parameter without a mark is copied. The marks are inlay hints and not part of the file. They stay while the file has errors and are updated when it checks again.
- **Hover** on a function shows how it takes each argument.
- **Diagnostics** report a value that is used after it was moved. The quick fix **Pass a copy** inserts `.clone` at a place where the file then checks with fewer errors.

These errors only prevent native builds, so they appear as information by default. Two VS Code settings change this.

| Setting | Values |
| --- | --- |
| `tautic.ownership.diagnostics` | `information` (default), `warning`, `error`, `off` |
| `tautic.ownership.hints` | `true` (default), `false` |

In Zed, enable inlay hints and pass the same settings to the language server.

```json
{ "lsp": { "tautic": { "initialization_options": { "ownership": { "diagnostics": "warning", "hints": true } } } } }
```

## Parameter hints

Type `(` or `,` in a call to request signature help. For example, after `pick[BigInt](pick(1z, 2z), ` the editor highlights the second argument of the outer call. Labels use the names and types in the source declaration. An omitted return type stays omitted.

The server can also show hints before you close the call, including for functions in unsaved imports. It temporarily closes the expression for lookup only. A hint does not mean the call type-checks. Ambiguous declarations and earlier syntax errors can prevent hints.

## Workspace symbols and live imports

Open a project folder and use **Go to Symbol in Workspace** in VS Code or **project symbols** in Zed. Search for a function, property, enum case or record field by name. The server also accepts qualified queries such as `Shapes.Color.Green`. An open buffer takes precedence over its saved copy.

When you change an imported file, the language server rechecks open dependents, even through intermediate imports. Diagnostics, completions and operator syntax follow unsaved edits. Closing a buffer without saving restores the disk version. VS Code also watches external changes to `.taut` files. **Run Current File** runs the saved program, so save edited dependencies first.

When an imported file fails to check, the diagnostic marks the relevant `import` and includes the original file and line. In VS Code, expand the entry in **Problems** and select the related location to open the failing expression, even when it is several imports away.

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

Run **Format Document** in VS Code or **format buffer** in Zed to apply the same layout as [`tautic fmt`](TOOLING.md). This needs a CLI built from this checkout.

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

In either editor replace `exact(hq)` with `?todo` and open quick fixes at that hole. **Fill hole with …** is the preferred edit when the server has rechecked the modified file in memory and confirmed that only the selected hole disappeared. **Try …** offers other tactics, which can leave goals open. The check uses unsaved imports and does not save files.

Failed tactics show their input goals and diagnostic. Other holes and `sorry` still make a proof provisional. Syntax errors and earlier failed declarations can prevent the checker from reaching the cursor.
