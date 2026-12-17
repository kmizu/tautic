# Tautic for VS Code

Open a `.taut` file in a trusted folder. Set `tautic.executablePath` to the absolute launcher path if Tautic is outside PATH. Run **Tautic: Restart Language Server** after changing it.

The extension uses `tautic lsp` for diagnostics, hover, completions and document symbols. Syntax highlighting and the def, property, do and infix snippets work locally.

Run **Tautic: Open InfoView** to follow proof goals beside the editor. Pin a snapshot with **Tautic: Pin or Unpin InfoView**. Hover over a tactic to inspect its input state or use Quick Fix on a hole to try a suggestion. Requires an InfoView-capable CLI.
