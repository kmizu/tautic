# Tautic for VS Code

Install Tautic with the [one-command installer](https://github.com/kmizu/tautic#install), or install [JDK 25](https://adoptium.net/temurin/releases/?version=25) and make sure `java -version` works on PATH. Restart VS Code after installation. The packaged extension includes the [Tautic CLI](https://github.com/kmizu/tautic/releases) and standard library. No sbt or Scala installation is needed.

Open a `.taut` file in a trusted folder. A CLI on PATH takes precedence over the bundled version. To override both, set `tautic.executablePath` to the absolute launcher path if Tautic is outside PATH. Run **Tautic: Restart Language Server** after changing it.

Run **Tautic: Check Installation** to see which launcher, Java version and Prelude the extension uses in the **Tautic Doctor** output channel. A C compiler is optional for editor features and running programs.

The extension uses `tautic lsp` for diagnostics, hover, completions, parameter hints, workspace symbols, references and rename. Syntax highlighting and the object, def, property, do and infix snippets work locally.

Click ▶ or run **Tautic: Run Current File** to save and execute a program with `def main` in the integrated terminal. Only run trusted code.

Run **Tautic: Open InfoView** to follow proof goals beside the editor. Pin a snapshot with **Tautic: Pin or Unpin InfoView**. Hover over a tactic to inspect its input state or use Quick Fix on a hole to try a suggestion. Requires an InfoView-capable CLI.

With a CLI that reports derivations, the proof tree shows premises above conclusions. Select a formula to jump to its tactic, use the arrows to step through the proof, or choose **After** to inspect the result. Expand the tree to read long formulas. A pinned view is a snapshot and does not move the source cursor.

The MIT license covers the editor extension. Bundled CLI dependencies have separate notices under dist/runtime/notices.

## Test a program

Choose **Tautic: Test Current File** from the Command Palette to run sibling `.test.json` cases against the saved file. This requires a CLI with `tautic test` support. See [scenario tests](https://github.com/kmizu/tautic/blob/main/docs/TOOLING.md).
