# Working on Tautic itself

This page is for changing the compiler, the kernel or the standard library. To write programs in Tautic, start with [Getting Started](GETTING_STARTED.md).

## Build and test

Building from a checkout needs [Rust](https://rustup.rs) and a C compiler, which has to be clang on Windows. The tests need Python 3.13.

```bash
cargo build --release --manifest-path rust/Cargo.toml
export PATH="$PWD/rust/target/release:$PATH"

cargo test --release --manifest-path rust/Cargo.toml  # the parts of the compiler
python3 tests/sources.py                              # one program for each rule or error
tautic verify-project . --strict --classical          # every .taut file
verification/verify.sh                                # compare the kernel with its Lean 4 model
```

The [notes on the compiler](../rust/README.md) list the other tests and explain how to add one.

## Where things are

A name without a path is a directory in `rust/`. `kernel` depends on no other of them. [Trusted Kernel Architecture](KERNEL.md) explains why.

| Directory | Contents |
| --- | --- |
| `kernel` | The trusted kernel: terms, environment, normalization, positivity, termination and type checking |
| `syntax` | Lexer, syntax tree, parser and names |
| `elab` | Elaborator, unification, tactics, proof search, counterexamples and the model checker |
| `erase` | Erasure of proofs |
| `backend` | The [ownership check](OWNERSHIP.md) and the output for LLVM and WebAssembly |
| `runtime` | The C runtime of native programs, which `tautic run` uses too |
| `cli` | The `tautic` command, the language server, the MCP and proof servers for AI agents, the REPL and Tautic Studio |
| `web` | The compiler of the browser playground |
| `lean` | The questions for the comparison with the Lean models |
| `/stdlib/`, `/examples/` | The standard library and the [examples](EXAMPLES.md) |
| `/editors/` | The VS Code and Zed extensions |
| `/plugins/` | The [plugin for AI agents](AI_AGENT_GUIDE.md) |
| `/web/` | The browser playground and the [WebAssembly tools](../web/README.md) |
| `/docs/` | This site and its [translations](TRANSLATING.md) |

## Measurements and plans

- [Benchmarks against Go and Rust](../benchmarks/README.md)
- [How well AI agents write Tautic](../bench/ai/README.md)
- [What `verify` proves without help](../bench/automation/README.md)
- [Lean 4 checks of the kernel](../verification/lean/README.md)
- [Development roadmap (Japanese)](../ROADMAP.md)
