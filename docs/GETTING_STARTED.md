# Getting Started

> **New to Tautic?** Start with the [Beginner's Tour (Your First 15 Minutes)](TUTORIAL.md) to run `examples/BeginnerTour.taut`, write `@ground` contracts and `machine` state systems, and serve a live HTTP API before diving into the full reference below.

**Tautic** is a dependently-typed program verifier using whitespace-insensitive **Scala 3 brace syntax**. You write functional programs, prove properties checked by a small **Trusted Kernel**, and extract proof-erased **Scala 3**, **TypeScript**, **JavaScript**, **Haskell**, or **OCaml** code with zero proof overhead at runtime.

Basic familiarity with Scala, TypeScript, Rust, or Haskell is enough to get started.

## 1. Setup, Fast CLI, and Tautic Studio

One command installs Tautic for the current user. Java is included, so nothing else has to be installed first.

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

Open a new terminal and create your first program:

```bash
tautic init hello
cd hello
tautic run
```

| To | Do this |
| --- | --- |
| Update | Run the same command again |
| Choose a version | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`, or set `$env:TAUTIC_VERSION` before the PowerShell command |
| Uninstall on macOS / Linux | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| Uninstall on Windows | Delete `%USERPROFILE%\.tautic` and its `bin` entry in the user PATH |
| Use Scoop | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

Files go to `~/.tautic`, and its `bin` directory is added to PATH. The installer checks the SHA-256 digest of the download. Packages exist for Linux (x64, arm64, glibc), macOS (Apple silicon, Intel) and Windows (x64). On other systems, such as Alpine Linux, install JDK 25 and use `tautic-cli` from the [releases page](https://github.com/kmizu/tautic/releases). `tautic doctor` checks an installation. Native executables also need a C compiler: `tautic toolchain install` downloads one (about 100 MB, from version 0.1.10).

### Build from source

Building Tautic from source requires JDK 25 and `sbt`. Verify your setup with:

```bash
sbt test
```

For fast day-to-day verification and execution, use the bundled launchers (`./bin/tautic` on macOS/Linux, `.\bin\tautic.cmd` on Windows):

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

To explore interactively, start the built-in local Web IDE (Tautic Studio):

```bash
sbt "run studio"
```

Open `http://localhost:8080` in your browser. Studio provides:

- A Scala 3 brace syntax editor with live kernel verification (`Ctrl+Enter`)
- Axiom-usage reporting (zero-axiom strict verification status)
- Proof hole (`?hole`) inspection with goal views and tactic suggestions
- A branching Interactive Proof Tree for stepping and backtracking
- A Code Extraction panel for Scala 3, TypeScript, JavaScript, Haskell, and OCaml

## 2. Data Types and Functions

Define `enum` data types and `def` functions using explicit `{ ... }` blocks:

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` evaluates the expression inside the kernel's normalizer (NbE: Normalization by Evaluation) and prints `6`.

## 3. Proof Styles

In Tautic, a `property` is not a separate mathematical language: it is an ordinary pure function whose return type is a specification (`Prop`), and a `by { ... }` tactic block is a helper that builds that function body step by step before the kernel type-checks the result. For side-by-side comparisons of the exact same proof written directly as a `def` vs. with tactics, see [Proofs, Tactics & Ordinary Code](PROOFS_FOR_PROGRAMMERS.md).

Tautic supports several proof styles depending on the property.

### Computation and Automation (`refl`, `decide`, `arith`, `auto`)

```scala
import Prelude.*
import BigUInt.*

property twoPlusTwo: 2 + 2 === 4 = by {
  refl
}

property rearrange(first: BigUInt, second: BigUInt, third: BigUInt):
  (first + second) + (third + 0) === third + (second + first) = by {
  arith
}
```

### Equational Reasoning (`calc { ... }`)

Use `calc` when you want each intermediate algebraic step to remain explicit and readable:

```scala
import Prelude.*
import BigUInt.*
import List.*

property lengthThreeWay[Element](first: List[Element], second: List[Element], third: List[Element]):
  length((first ++ second) ++ third) === length(third) + (length(first) + length(second)) = {
  calc {
    length((first ++ second) ++ third)
    === (length(first) + length(second)) + length(third) by { simp }
    === length(third) + (length(first) + length(second)) by { arith }
  }
}
```

### Structural Induction (`induction`)

```scala
import Prelude.*
import BigUInt.*

property addZeroRightDemo(value: BigUInt): value + 0 === value = by {
  induction(value) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      rewrite(ih)
      refl
    }
  }
}
```

## 4. Inspecting Goals with `?hole`

Place a named hole such as `?todo` wherever a proof is incomplete:

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

Run `sbt "run goals yourfile.taut"` (or press `Ctrl+Enter` in Studio) to inspect the local hypotheses, normalized goal `⊢ ...`, and candidate tactics.

## 5. Extracting Verified Code

Everything in `Prop` (properties, `===`, `Sorted`, `Le`, `And`, `Or`) is compile-time evidence and is erased completely during extraction:

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

The `--strict` flag ensures that zero axioms and zero `sorry` placeholders appear anywhere in the dependency chain.

## Next Steps

- Read [Proofs, Tactics & Ordinary Code](PROOFS_FOR_PROGRAMMERS.md) to see how every tactic maps to ordinary `match`, recursion, and casts, and how proofs connect to runnable code.
- See the [language guide](LANGUAGE.md) for syntax, operators, `mutual`, `termination_by`, `partial def`, and tactic listings, and the [specification](REFERENCE.md) for the exact rules.
- Use the [Tactic Cookbook](TACTICS_COOKBOOK.md) to look up tactics by goal shape.
- Consult the [Kernel & Type Error Guide](TROUBLESHOOTING.md) when the kernel rejects a definition or proof.
- Run `sbt "run verify-project . --strict --classical"` to verify all standard library and example files.
