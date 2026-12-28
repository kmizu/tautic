# Tautic for VS Code

[Tautic](https://github.com/tautic-lang/tautic) is a language for programs and for proofs about them. This extension checks both while you type.

![Completion after a dot](https://raw.githubusercontent.com/tautic-lang/tautic/main/docs/assets/vscode-completion.png)

- **Completion** that knows the type before a dot, puts names of the expected type first and adds missing imports.
- **Diagnostics** for types, proofs and contracts, linked to the place that caused them, even in another file.
- **Go to Definition, Find All References and Rename Symbol** across the workspace, including names inside `${...}` in strings.
- **Ownership** marks on parameters, and a quick fix for a value that is used after it was moved.
- **InfoView**, which shows the goals and the proof tree at the cursor.
- **Debugger** with breakpoints, steps and variables shown as in the source.
- **Run, Test and Format** for the current file.

![Ownership marks and a quick fix](https://raw.githubusercontent.com/tautic-lang/tautic/main/docs/assets/vscode-ownership.png)

## Install

Install Tautic with the [one-command installer](https://github.com/tautic-lang/tautic#install), or install [JDK 25](https://adoptium.net/temurin/releases/?version=25) and make sure `java -version` works on PATH. Restart VS Code after installation. The extension includes the Tautic CLI and the standard library, so nothing else is needed.

Open a `.taut` file in a trusted folder. If something does not work, run **Tautic: Check Installation**. It shows which launcher, Java version and standard library the extension uses. A compiler (clang) is optional for editor features and for running programs.

## Run and test

Click ▶ or run **Tautic: Run Current File** to save and run a program with `def main` in the terminal. Only run code that you trust.

**Tautic: Test Current File** runs the cases in the `.test.json` file next to the program. See [scenario tests](https://github.com/tautic-lang/tautic/blob/main/docs/TOOLING.md).

## Debug

Set a breakpoint and press F5. This needs clang 15 or later and LLDB 18 or later. It has been tested on Linux. See [Debugging](https://github.com/tautic-lang/tautic/blob/main/docs/EDITORS.md#debugging).

![A program stopped at a breakpoint](https://raw.githubusercontent.com/tautic-lang/tautic/main/docs/assets/vscode-debugger.png)

## Follow a proof

Run **Tautic: Open InfoView** to see the goals beside the editor. The proof tree shows premises above conclusions. Select a formula to jump to its tactic, use the arrows to step through the proof, or choose **After** to see the result. **Tautic: Pin or Unpin InfoView** keeps a snapshot while you move the cursor.

Hover over a tactic to see its input state. On a hole such as `?todo`, Quick Fix offers steps. The preferred one has already been checked.

## Settings

| Setting | Meaning |
| --- | --- |
| `tautic.executablePath` | Absolute path of a `tautic` launcher. If empty, a CLI on PATH is used, then the bundled one. Run **Tautic: Restart Language Server** after a change. |
| `tautic.lldbDapPath` | Absolute path of `lldb-dap` for the debugger. If empty, PATH and the usual places are searched. |
| `tautic.ownership.diagnostics` | How ownership errors appear: `information` (default), `warning`, `error` or `off`. They only prevent native builds. |
| `tautic.ownership.hints` | Shows `own`, `borrow` and `once` before parameters. On by default. |

The [editor guide](https://github.com/tautic-lang/tautic/blob/main/docs/EDITORS.md) describes every feature. It is also available in [Japanese](https://github.com/tautic-lang/tautic/blob/main/docs/ja/EDITORS.md).

The extension is under the MIT license. The libraries of the bundled CLI have separate notices under `dist/runtime/notices`.
