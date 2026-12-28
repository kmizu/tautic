# The compiler in Rust

- `kernel` checks declarations: every definition and every proof. `control.rs` and `policy.rs` are generated from Lean, and Lean also compares the text of the functions that call them. After a change to those, follow [these steps](../verification/lean/README.md).
- `lean` asks the kernel and the ownership check for the answers that `verification/verify.sh` compares with the models in Lean.
- `syntax` reads files, finds their imports and works out what each name means.
- `elab` turns syntax trees into declarations for the kernel. It has the tactics, the search for proofs, and the decision procedures `arith`, `omega`, `ring` and `cc`.
- `cli` is the `tautic` command: arguments, output, exit codes, projects, packages and the formatter. It also has the
  language server (`lsp`), the MCP server (`mcp`), runs programs (`run`) and their scenarios (`test`),
  and has the sessions for tools and people (`serve`, `repl`, `synth`, `watch`) and the web pages (`serve-web`, `serve-machine`, `studio`).
- `view` has what people see of a check: errors, goals and proofs in words. The command and the playground use it.
- `web` is the compiler of the [playground](../web/README.md) as a WebAssembly module.
- `runtime` is the C runtime of native programs, for programs that `run` starts. Building it needs a C compiler, and on Windows clang.
- `extracted` has the types for a program without its proofs. `erase` makes it, and `backend` reads it.
- `erase` leaves out proofs and types.
- `backend` checks the ownership of values, and writes LLVM IR and WebAssembly.

## Layout

- A term is a record of 16 bytes in one array and refers to its parts by 32-bit numbers. Equal terms are stored once, so comparing two terms compares two numbers. The name of a bound variable is a label next to the tag. Each term also has the number of the same term without labels, and the kernel compares those.
- A value lives in arrays that are emptied after each declaration. Arguments are computed when they are needed, and at most once.
- Types are values while a term is checked.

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

## Testing

```bash
cargo build --release --manifest-path rust/Cargo.toml
rust/target/release/tautic-elab --pack stdlib rust/target/release/stdlib.image

cargo test --release --manifest-path rust/Cargo.toml
for test in recorded sources commands lsp mcp serve programs; do python3 tests/$test.py; done
python3 -m unittest discover -s tests       # or with -k WORD
python3 bench/automation/run.py             # what `verify` proves without help
```

- `tests/recorded.py` asks the kernel about 43,000 questions again that another kernel, written in Scala, has answered: every
  declaration of the standard library and the examples of December 2026, each also in wrong copies. More than half have to
  be refused. A change of the kernel must not change these answers. With `--labels`, each bound variable gets an arbitrary
  name, and the answers must stay the same.
- `tests/sources.py` checks and runs the programs in `tests/sources.txt`, one for each rule or error.
- `tests/commands.py`, `lsp.py`, `mcp.py` and `serve.py` compare what the command and its servers answer.
- `tests/programs.py` runs larger programs with the evaluator and as native code, and compares the two.
- The files `tests/test_*.py` are for programs that talk to others: the network, databases, other programs, libraries of C,
  scenarios, and the debugger.

The answers are in `tests/answers`. If a change is intended, run the test with `--write` and read the difference in Git. A
word after the name of a test selects the questions with that word.

A new rule or error needs a program in `tests/sources.txt`. A new rule of the kernel also needs a unit test in `rust/kernel`.

`TAUTIC_REQUIRE_NATIVE=true` makes a test fail that needs PostgreSQL or LLDB, if they are not installed. With
`TAUTIC_SANITIZE=true`, native programs also stop at a wrong access to memory.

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
