# Changelog

## 0.2.1

- The bundled Tautic is a native program for each system. It needs no Java and answers much faster.
- Hovering over a property says in words what it means. A report lists mistakes in a function that its properties would miss.
- The language has changed: a file only sees declarations with `export`, and definitions need written types. The errors name the fix, and [Compatibility](https://github.com/tautic-lang/tautic/blob/v0.2.1/docs/COMPATIBILITY.md#changes-in-earlier-versions) lists every change.
- `Nat` is called `BigUInt` now. The old names still work, with a Quick Fix.

## 0.1.12

- Completion offers the methods of lists, texts, dictionaries, arrays and options.
- A `case` that no value can reach is shown as a warning.
- An error about an unknown function or method names the import that is missing.
- The bundled Tautic adds an example server for Redis clients, HTTPS servers on macOS and Windows, and much faster arrays, dictionaries and bytes in JARs.

## 0.1.11

- Security fix in the bundled library: `Web.taut` did not escape the values of attributes, page titles and the labels of `postButton`. A text of a user in these places could add a script to the page. The JSON errors of `badRequest` and `unauthorized` did not escape their message either. Rebuild web applications with this version. If a program escaped these values itself, remove that, or they appear escaped twice.
- The debugger shows `Float64` and `Bytes` values.
- Completion, hover and diagnostics understand projects that reuse names of the standard library.
- The bundled Tautic adds HTTP and HTTPS servers and clients, SQLite and PostgreSQL, TLS, regular expressions, floating point numbers, dates and calls to C functions. `tautic compile` uses LLVM when clang is available.
- Unknown annotations, repeated names and imports of names that a module lacks are now errors.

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

Earlier versions are described in the [GitHub releases](https://github.com/tautic-lang/tautic/releases).
