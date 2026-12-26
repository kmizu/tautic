# <img src="docs/favicon.svg" alt="" width="28" height="28" align="absmiddle" /> Tautic

**Write programs. Prove they are correct.**

[Documentation](https://kmizu.github.io/tautic/) · [Playground](https://kmizu.github.io/tautic/playground/) · [日本語](README.ja.md)

Tautic is a programming language with a proof checker built in. State what your code must guarantee, and Tautic checks it for every possible input, not just the ones you tested.

```scala
import Prelude.*

def withdraw(balance: BigInt, amount: BigInt): BigInt = { balance - amount }

property neverNegative(balance: BigInt, amount: BigInt, funded: 0z <= balance):
  (0z <= withdraw(balance, amount)) === true = verify
```

This property is wrong, and Tautic shows why:

```text
error[E090]: Property refuted by concrete counterexample:
  balance = 0z
  amount = 1z
  evaluates to: false === true
```

Replace `funded: 0z <= balance` with `enough: amount <= balance`, and the proof goes through.

## Why Tautic

- **Proofs you can trust.** A small kernel checks every proof again. The standard library uses no axioms, except in the optional modules for classical logic.
- **Programs you can ship.** Compile to a native executable, a JAR or WebAssembly, or generate Scala, TypeScript, JavaScript, Haskell or OCaml. Proofs are erased and cost nothing at run time.
- **Tools you expect.** Extensions for VS Code and Zed, a debugger, a formatter, a test runner and a browser playground.
- **Made for AI agents, too.** An MCP server and plugins for Claude Code, Codex and Antigravity give short, structured answers. The kernel rejects a wrong proof, whoever wrote it.

## Install

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

Java is included. Open a new terminal and run your first program:

```bash
tautic init hello
cd hello
tautic run
```

## Learn more

- [Beginner's tour](https://kmizu.github.io/tautic/#en/TUTORIAL.md), 15 minutes, in eight languages
- [Editor setup](https://kmizu.github.io/tautic/#en/EDITORS.md)
- [Examples](https://kmizu.github.io/tautic/#en/EXAMPLES.md)
- [For AI agents](https://kmizu.github.io/tautic/#en/AI_AGENT_GUIDE.md)
- [For Lean users](https://kmizu.github.io/tautic/#en/MATHEMATICS.md)
- [Working on Tautic itself](https://kmizu.github.io/tautic/#en/DEVELOPMENT.md)

[MIT License](LICENSE)
