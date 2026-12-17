# Tautic for VS Code

Install [JDK 25](https://adoptium.net/temurin/releases/?version=25) once and make sure `java -version` works on PATH. Restart VS Code after installation. The packaged extension includes the [Tautic CLI](https://github.com/kmizu/tautic/releases) and standard library. No sbt or Scala installation is needed.

Open a `.taut` file in a trusted folder. A CLI on PATH takes precedence over the bundled version. To override both, set `tautic.executablePath` to the absolute launcher path if Tautic is outside PATH. Run **Tautic: Restart Language Server** after changing it.

The extension uses `tautic lsp` for diagnostics, hover, completions and document symbols. Syntax highlighting and the object, def, property, do and infix snippets work locally.

Click ▶ or run **Tautic: Run Current File** to save and execute a program with `def main` in the integrated terminal. Only run trusted code.

Run **Tautic: Open InfoView** to follow proof goals beside the editor. Pin a snapshot with **Tautic: Pin or Unpin InfoView**. Hover over a tactic to inspect its input state or use Quick Fix on a hole to try a suggestion. Requires an InfoView-capable CLI.

The MIT license covers the editor extension. Bundled CLI dependencies have separate notices under dist/runtime/notices.
