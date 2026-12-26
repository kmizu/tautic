# Changelog

## 0.1.10

- Completion, hover and Go to Definition know the libraries that a project uses from other Git repositories (`tautic add`).
- The debugger shows the elements of arrays and dictionaries.
- The proof view returns the moves of a step, which rebuild the proof without tactics.
- The bundled Tautic adds traits (`trait`, `given`, `using`), arrays, dictionaries, mutual and nested data types, faster integers in LLVM output, `tautic mcp` for AI agents and `tautic toolchain install`, which downloads a compiler for native programs.

## 0.1.9

- Debugger: press F5 to stop at breakpoints, step through a program and see its variables as in the source. It needs clang and LLDB 18 or later.
- Completion knows the expression before a dot and the expected type at the cursor. It works while the code is incomplete and can add a missing import.
- `match` can be completed with all remaining cases.
- Rename Symbol also covers types, constructors, `val` definitions and names inside `${...}` in strings.
- Parameters show how a function takes them: `own`, `borrow` or `once`. A value that is used after it was moved is reported, with a quick fix that inserts `.clone`.
- The extension finds a Tautic installed with the one-command installer, which includes Java.
- New settings `tautic.ownership.diagnostics` and `tautic.ownership.hints`.
- Diagnostics follow typing faster, because unchanged imports are not checked again.

Earlier versions are described in the [GitHub releases](https://github.com/kmizu/tautic/releases).
