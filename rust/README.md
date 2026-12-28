# The compiler in Rust

Tautic's compiler is being rewritten in Rust, one part after the other. The compiler does not use these parts yet.

- `kernel` checks the same declarations as the Scala kernel in `kernel/`, by the same rules. `control.rs` and `policy.rs` are generated from Lean, and Lean also compares the text of the functions that call them. After a change to those, follow [these steps](../verification/lean/README.md).
- `lean` asks the kernel and the ownership check for the answers that `verification/verify.sh` compares with the models in Lean.
- `syntax` reads files, finds their imports and works out what each name means, like `src/main/scala/tautic/syntax`.
- `elab` turns syntax trees into declarations for the kernel, like `src/main/scala/tautic/elab`. It has the tactics, the search for proofs, and the decision procedures `arith`, `omega`, `ring` and `cc`.
- `cli` is the `tautic` command: arguments, output, exit codes, projects, packages and the formatter. It also has the
  language server (`lsp`), the MCP server (`mcp`), runs programs (`run`) and their scenarios (`test`),
  and has the sessions for tools and people (`serve`, `repl`, `synth`, `watch`) and the web pages (`serve-web`, `serve-machine`, `studio`).
- `view` has what people see of a check: errors, goals and proofs in words. The command and the playground use it.
- `web` is the compiler of the [playground](../web/README.md) as a WebAssembly module.
- `runtime` is the C runtime of native programs, for programs that `run` starts. Building it needs a C compiler, and on Windows clang.
- `extracted` has the types for a program without its proofs. `erase` makes it, and `backend` reads it.
- `erase` leaves out proofs and types, like `src/main/scala/tautic/extract`.
- `backend` checks the ownership of values, like `src/main/scala/tautic/own`, and writes LLVM IR and WebAssembly, like
  `src/main/scala/tautic/backend`.

## Layout

- A term is a record of 16 bytes in one array and refers to its parts by 32-bit numbers. Equal terms are stored once, so comparing two terms compares two numbers. The name of a bound variable is a label next to the tag. Each term also has the number of the same term without labels, and the kernel compares those.
- A value lives in arrays that are emptied after each declaration. Arguments are computed when they are needed, and at most once.
- Types are values while a term is checked. The Scala kernel turns them into terms and back at each application.

## The checked standard library

`tautic-elab --pack` checks the standard library and writes the result to one file of about 0.7 MB, the image. With
`--library`, a program takes the modules that it imports from there and does not check them again.

```bash
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-elab -- --pack stdlib target/stdlib.image
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-elab -- --library target/stdlib.image examples/NoteServer.taut
```

- Terms are packed bits without pointers: the kinds of their nodes in the order of a walk, and numbers of earlier nodes for
  parts that occur again. Proofs of properties are read only when something needs them.
- A module is used only if its text and the texts of all its imports are the same as when the image was made. Otherwise it is
  checked as usual. An image of another version of the compiler is refused.
- The kernel trusts what is in the image, so the file belongs to the compiler like its program does. To check everything
  again, leave out `--library`.

## Comparing it with the Scala kernel

The Scala side writes questions and answers to a file, and the Rust kernel answers them again.
A difference in acceptance, inferred type, normal form or axioms is an error.

```bash
# What the tests of the Scala kernel ask
TAUTIC_KERNEL_TRACE=target/kernel-traces sbt kernel/test
# Every declaration of some files, and 8 wrong copies of each definition
sbt "Test/runMain tautic.kernel.KernelExport target/kernel-traces/stdlib.trace 8 $(echo stdlib/*.taut)"

cargo run --release --manifest-path rust/Cargo.toml --bin tautic-kernel -- --times target/kernel-traces/*.trace
```

With `--labels`, each bound variable gets an arbitrary name, and the answers must stay the same.

CI does both for each pull request. A new rule needs a test in `kernel/src/test` that imports `Recorded.TypeChecker`, so that both kernels answer it.

Three differences are intended:

- The kernels may give different error codes for a term with more than one mistake.
- The Rust kernel ignores names of bound variables everywhere. The Scala kernel compares them in the parameters of types that are declared together, and when `==` compares two strings that are not known.
- Steps are counted differently. A trace shows how often the Scala kernel gave up, and it is an error if only the Rust kernel does.

## Comparing the parser with the one in Scala

The Scala side reads each file as it is and with random small mistakes. It writes the errors, the meaning of the names
and hashes of the syntax trees with their places. The programs in the Scala tests are read too.

```bash
sbt "Test/runMain tautic.syntax.SyntaxExport target/syntax-traces/files.trace 12 $(git ls-files '*.taut' | xargs)"
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-syntax -- target/syntax-traces/*.trace

# How long it takes
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-syntax -- --times stdlib/*.taut
```

A difference is shown with the arguments for `SyntaxExport --show`, which prints the tree of the Scala side.
Intended differences:

- Places inside a string with escapes are exact. The Scala parser shifts them, so they are not compared.
- In `s"$${x}"`, a quote after `$${` ends the string.
- A number begins with an ASCII digit, and letters outside of the first 65,536 characters of Unicode are letters.

## Comparing the elaborator with the one in Scala

`tautic-elab` checks files. With a trace of the Scala kernel, it compares each declaration that it makes: types, data and
bodies have to be the same terms, except for the proofs in them.

```bash
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-elab -- --against target/kernel-traces/stdlib.trace stdlib/*.taut
```

With `--places`, the bodies of definitions remember where each part was written, as errors of ownership and the debugger need
it. The kernel gets the bodies without places, so the answers have to be the same.

## Comparing the commands with those in Scala

```bash
sbt launcherClasspath
cargo build --release --manifest-path rust/Cargo.toml
python3 rust/cli/compare.py          # or with a part of a command, such as "check Two"
```

It runs about 370 commands with both versions in the same directory and compares output, errors, exit codes and written files.
The answers of the Scala version are kept in `target/compare`.
Compiled programs run, and what they do is compared.
Intended differences:

- `doctor` does not look for Java.
- The reason why a file cannot be read is in the words of the system.

`cli/compare_lsp.py` does the same for the answers of `tautic lsp`, `cli/compare_mcp.py` for those of `tautic mcp`,
and `cli/compare_serve.py` for `serve`, `repl` and the commands with a web page.

## Comparing the search for counterexamples and the model checker

`SearchExport` asks for a counterexample of each property in some files, of its opposite, and of the property without one
of its conditions. It also explores each machine within several limits, replays the traces, and computes each constant.
`tautic-search` asks the same and compares the text and the JSON of the answers.

```bash
sbt "Test/runMain tautic.verify.SearchExport target/search/stdlib.jsonl $(echo stdlib/*.taut)"
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-search -- --times target/search/stdlib.jsonl
```

Intended differences:

- Limits count steps and never time, so an answer does not depend on the computer. The export gives the Scala side more
  steps and time than the compiler does, because it computes arguments before they are needed.
- `#eval` may take 1,000,000 steps, not 50,000.
- A `let` before the goal keeps its value. The Scala search tries other values for it.

## Comparing errors and answers

`ErrorExport` checks programs with the Scala elaborator: files, copies of them with one mistake each, and all programs in the
Scala tests. It writes the errors, or the answers of the directives in a program without errors. `tautic-elab --errors`
checks the same programs. Codes, places, messages and hints have to be the same. The kernel in Rust has its own words, so
only the codes and places of its errors are compared.

```bash
sbt "Test/runMain tautic.elab.ErrorExport target/errors/stdlib.trace 3 $(echo stdlib/*.taut)"
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-elab -- --errors target/errors/stdlib.trace
```

## Comparing the decision procedures

`TacticExport` writes goals from the proofs in each file, wrong copies of them, and random ones, with what the Scala side
proves. `tautic-elab --goals` tries them again. The kernel has to accept each proof, and it is an error if only the Scala
side finds one.

```bash
sbt "Test/runMain tautic.tactic.TacticExport target/goals 1500 rust/elab/tests/Everything.taut"
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-elab -- --goals target/goals rust/elab/tests/Everything.taut
```

The number is how many random goals to make.

## Comparing erasure with the one in Scala

`tautic-erase` checks the programs in a trace of `BackendExport` (see below) from their sources, erases them, and
compares every type and definition with the trace. It also compares what the backend has to know besides the code: the
places of declarations, the ways in which parameters are passed, and which definitions other files can name. The names of
variables have to be the same, too. The places in expressions are compared, too, except
where the Scala compiler lost one because it used the same term twice.

```bash
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-erase -- target/backend-traces/*.trace
```

With `--library target/stdlib.image` before the traces, the standard library comes from its image. The image has no
expression places, so in this mode only those of the other files are compared.

## Comparing the ownership check and the output

The Scala side writes each program without its proofs, and then copies of it with one to three wrong definitions. For
each it writes the errors, how definitions take their arguments, and hashes of the LLVM IR and the WebAssembly module.
The Rust side has to make the same text and the same bytes, also for debug builds and for `narrow`, in which almost
every number counts as large.

```bash
sbt "Test/runMain tautic.own.BackendExport target/backend-traces/stdlib.trace 6 $(echo stdlib/*.taut)"
cargo run --release --manifest-path rust/Cargo.toml --bin tautic-backend -- --times target/backend-traces/*.trace
```

To see a difference, set `TAUTIC_TEXTS=DIR` for `BackendExport` and give `--texts DIR` to `tautic-backend`. The files in
both directories have the same names.

One difference is intended: where the Scala compiler fails without a message for the user, the Rust compiler may say why.

## Making executables

`rust/backend/src/native` runs clang on the LLVM IR:

- `Clang::prepare` compiles the C runtime into a directory. It belongs into the installation of a toolchain, so that already
  the first program of a user is fast. For another clang or other flags, the runtime is compiled for the first program
  and kept in `cache`.
- For an optimized program, clang gets copies of the small functions of the runtime, to inline them.
- Large programs are divided along their calls, and the parts are compiled at the same time. A function with one caller stays
  with it, and small functions are copied to where they are used.

A test in `rust/erase/tests/native.rs` compiles and runs a program. `TAUTIC_CLANG` names the clang for it, such as
`TAUTIC_CLANG="zig cc"`.
