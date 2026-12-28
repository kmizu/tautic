# Working on Tautic itself

This page is for changing the compiler, the kernel or the standard library. To write programs in Tautic, start with [Getting Started](GETTING_STARTED.md).

## Build and test

Building from a checkout needs JDK 25 and sbt.

```bash
sbt test                             # all tests, kernel included
sbt kernel/test                      # soundness tests of the kernel alone
sbt "run verify-project . --strict --classical"  # every .taut file
verification/verify.sh               # compare the kernel with its Lean 4 model
```

`./bin/tautic` (`.\bin\tautic.cmd` on Windows) runs the tool from the checkout. `sbt kernel/package` builds the kernel as a separate JAR.

## Where things are

The sbt project `root` depends on `kernel`. The kernel compiles against the Scala standard library alone, so it cannot use the parser, the elaborator or a backend. [Trusted Kernel Architecture](KERNEL.md) explains why. In the table, a name without a path is a directory in `src/main/scala/tautic/`.

| Directory | Contents |
| --- | --- |
| `/kernel/` (sbt project) | The trusted kernel: terms, environment, normalization, positivity, termination and type checking |
| `syntax` | Lexer, syntax tree and parser |
| `elab` | Elaborator, unification and the pattern match compiler |
| `tactic` | Tactics and proof search |
| `own` | The [ownership check](OWNERSHIP.md) |
| `backend` | Output for LLVM and WebAssembly |
| `extract` | Erasure of proofs |
| `lsp` | The language server |
| `ai`, `ui` | The MCP and proof servers for AI agents, the REPL and Tautic Studio |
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
