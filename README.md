# <img src="docs/favicon.svg" alt="" width="28" height="28" align="absmiddle" /> Tautic (`tautic`)

[English](README.md) | [日本語](README.ja.md) | [简体中文](docs/zh-CN/TUTORIAL.md) | [한국어](docs/ko/TUTORIAL.md) | [Español](docs/es/TUTORIAL.md) | [Français](docs/fr/TUTORIAL.md) | [Deutsch](docs/de/TUTORIAL.md) | [Português (Brasil)](docs/pt-BR/TUTORIAL.md) | [Documentation (GitHub Pages)](https://kmizu.github.io/tautic/)

[Open the Tautic Playground](https://kmizu.github.io/tautic/playground/) to edit proofs, inspect goals and run WebAssembly in your browser. [WebAssembly CLI and browser guide](web/README.md)

**Coming from Lean?** [Build the two-element field](https://kmizu.github.io/tautic/playground/?file=examples/BinaryField.taut) and step through its proof tree. [Explore the proofs](https://kmizu.github.io/tautic/playground/?file=examples/Mathematics.taut) that six divides the product of three consecutive naturals and that no sequence lists all binary streams. [Mathematical proofs for Lean users](docs/MATHEMATICS.md) · [Algebra](stdlib/Algebra.taut)

[Set up Zed or VS Code](docs/EDITORS.md) for `.taut` highlighting, diagnostics, hover, completion and document symbols via `tautic lsp`.

A dependently-typed program verifier in Scala-style brace syntax, with a small trusted kernel and sound proof-erasing code extraction to Scala 3, TypeScript, JavaScript, Haskell, and OCaml.

[Development roadmap (Japanese)](ROADMAP.md) · [Scoped parallel reads](examples/ParallelRead.taut) · [Lifecycle model](examples/ScopeLifecycle.taut) · [Async streams](examples/AsyncStreams.taut) · [Parallel effects and ownership contracts](examples/ParallelEffects.taut) · [Typed resource ownership](examples/OwnedFiles.taut) · [Runtime-checked task lists](examples/CheckedCopies.taut) · [Bounded nested groups](examples/NestedWorkers.taut) · [Generic ownership and callbacks](examples/GenericOwnership.taut) · [Pooled log analysis](examples/LogPeaks.taut) · [Dynamic scheduling](examples/ShardAudit.taut) · [Isolated mutable storage](examples/PrivateMemory.taut)

Start with [list literals and trailing lambdas](examples/ScalaStyle.taut) and the [language guide](docs/LANGUAGE.md). Try [effect inference](examples/QuickEffects.taut), [parallel jobs and sequential steps](examples/QuickTasks.taut) and [own / borrow parameters](examples/QuickOwnership.taut). The [AI protocol](docs/AI_PROTOCOL.md) provides the same templates as the editor and checks drafts without registering them.

Try [prefix and infix functions](examples/Logic.taut) or [symbolic operators with alphabetic aliases](examples/Symbols.taut). Run `tautic surface examples/Logic.taut --json` to inspect the operators in scope.

Use braces even for single expressions, as in `def id[A](x: A): A = { x }`. The signed arbitrary-precision integer type is `BigInt`. See [ProofValues](examples/ProofValues.taut) for constructing and matching proofs of `A and B` and `A or B`.

Run [streaming aggregation](examples/StreamSum.taut) and [concurrent updates](examples/ConcurrentCounter.taut) with the interpreter, JVM or C. See [effects](docs/EFFECTS.md) for cancellation and retry semantics.

---

## Overview

- **Scala-style braces with explicit list literals**
  `object`, `enum`, `case class`, `def`, `mutual`, `termination_by` / `decreasing_by`, isolated `partial def`, `val`, `property`, `[1, 2, 3]` list literals, `match { case ... => ... }`, `if (...) { ... } else { ... }`, `calc { ... }` equational reasoning, dot projections (`pair.first`), UFCS (`items.length`), and `by { ... }` tactic blocks. Every block uses explicit `{ ... }` braces.
- **Small Trusted Kernel (`tautic.kernel`)**
  - De Bruijn-indexed Martin-Löf / CIC core following the de Bruijn criterion (elaborator, tactics, `arith`, `auto`, and AI sessions are untrusted and re-checked from scratch by the kernel)
  - Stratified universe hierarchy (`Prop : Type0 : Type1 : ...`)
  - NbE-normalized strict positivity checker
  - Structural decreasing & mutual recursion termination checker, 0-axiom `Acc`-based well-founded recursion (`termination_by`), and sound kernel isolation for `partial def` (`K030` / `K031`)
  - Subsingleton & index-forced `Prop` elimination and definitional proof irrelevance (`False`, `Eq`, and `Acc` into `Type`; `Or` and `Exists` rejected)
  - Transitive axiom and `sorry` tracking (`--strict` enforces zero axioms; `--total` enforces zero `partial def`)
- **Verified Code Extraction (`tautic.extract`)**
  - Soundly erases `Prop` types, properties, `Subset` proof fields, and provably unreachable indexed branches (`Vec.Nil` in `vecHead`)
  - Emits standalone Scala 3 (brace syntax), TypeScript, JavaScript (ES module), Haskell (`NoImplicitPrelude`), and OCaml (with SCC `let rec ... and ...`) along with a JSON `ExtractionManifest`
- **Local Web IDE & AI Proof Server (`tautic.ui`, `tautic.ai`)**
  - **Tautic Studio** (`sbt "run studio"`): local Web IDE with live kernel infoview, `?hole` inspection, branching Interactive Proof Tree, code extractor, and bilingual docs
  - **MCP server and plugins** (`tautic mcp`): [set up Claude Code, Codex or Antigravity](docs/AI_AGENT_GUIDE.md#plugins-and-the-mcp-server)
  - **NDJSON Proof Server** (`sbt "run serve"`): low-token folded goals, immutable branching/backtracking (`stateId`), `proveGoal`, `batchStep`, `inspectHoles`, `listSymbols`, and `getProofTrace`

---

## Install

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

[Other ways to install, updating and uninstalling](docs/GETTING_STARTED.md#1-setup-fast-cli-and-tautic-studio)

---

## Quick Start from Source

Building from a checkout needs JDK 25 and sbt.

```bash
# Run the test suite
sbt test

# Verify every .taut file in the repository (zero axioms)
sbt "run verify-project . --strict"

# Launch the local Web IDE at http://localhost:8080
sbt "run studio"
```

### Create a verified application (development CLI)

Both the interpreter and the standalone JAR print `Alice: 5000`.

```bash
tautic init my-verified-app
cd my-verified-app
tautic run -- Alice
tautic test
tautic build
tautic compile --backend jvm
java -jar dist/Main.jar Alice
```

### Verify and run a stateful CLI

[VerifiedQuota](examples/VerifiedQuota.taut) proves a quota invariant, checks transitions with bounded search, and specifies the success and failure paths of a file write. See [effect contracts](docs/EFFECTS.md) and [model checking](docs/NATIVE_AND_MODEL_CHECKING.md).

```bash
sbt "run check examples/VerifiedQuota.taut --strict --total"
sbt "run compile examples/VerifiedQuota.taut --strict --backend jvm -o target/quota.jar"
echo 42 | java -jar target/quota.jar target/quota.txt
```

### Additional CLI Commands

```bash
# Check and evaluate a file
sbt "run check examples/Showcase.taut --strict"

# Inspect open ?holes with folded goals and tactic suggestions
sbt "run goals draft.taut --json"

# Search verified definitions and properties
sbt "run search stdlib/Sorting.taut sort"

# Extract verified Insertion Sort to Scala 3, TypeScript, JavaScript, Haskell, or OCaml
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
sbt "run extract stdlib/Sorting.taut --target ts --strict"
sbt "run extract stdlib/Sorting.taut --target js --strict"
sbt "run extract stdlib/Sorting.taut --target haskell --module VerifiedSorting --strict"
sbt "run extract stdlib/Sorting.taut --target ocaml --module VerifiedSorting --strict"

# Interactive REPL or NDJSON proof server
sbt "run repl"
sbt "run serve"
```

---

## Documentation

Browse online at https://kmizu.github.io/tautic/ or read directly under `docs/` (`docs/ja/` for Japanese). The beginner's tour and Getting Started are available in eight languages. [How translations are maintained](docs/TRANSLATING.md)

- [Getting Started](docs/GETTING_STARTED.md) / [はじめに](docs/ja/GETTING_STARTED.md)
- [CSV reports, JSON decoding, dates and exact decimals](docs/DATA_LIBRARY.md) / [実用データ処理の標準ライブラリ](docs/ja/DATA_LIBRARY.md)
- [Proofs, Tactics & Ordinary Code](docs/PROOFS_FOR_PROGRAMMERS.md) / [証明・タクティクと通常コードの関係](docs/ja/PROOFS_FOR_PROGRAMMERS.md)
- [Language Reference](docs/LANGUAGE.md) / [言語リファレンス](docs/ja/LANGUAGE.md)
- [Tactic Cookbook](docs/TACTICS_COOKBOOK.md) / [タクティク・クックブック](docs/ja/TACTICS_COOKBOOK.md)
- [Contracts, Refinements & Machine Ints](docs/CONTRACTS.md) / [契約・篩型・マシン整数](docs/ja/CONTRACTS.md)
- [Additive Algebraic Effects (`T + E!`)](docs/EFFECTS.md) / [加算的代数的エフェクト（`T + E!`）](docs/ja/EFFECTS.md)
- [Verified Web Apps & Temporal Logic](docs/WEB_APPS.md) / [検証済み Web アプリと時相論理](docs/ja/WEB_APPS.md)
- [CLI, Project Workflow, LSP & CI/CD](docs/TOOLING.md) / [実用 CLI・プロジェクト管理・LSP・CI/CD](docs/ja/TOOLING.md)
- [Verified Code Extraction](docs/EXTRACTION.md) / [検証済みコード抽出](docs/ja/EXTRACTION.md)
- [Verifying Effectful & IO Programs](docs/IO_VERIFICATION.md) / [IO・副作用プログラムの形式検証](docs/ja/IO_VERIFICATION.md)
- [Kernel & Type Error Guide](docs/TROUBLESHOOTING.md) / [カーネル・型エラー解決ガイド](docs/ja/TROUBLESHOOTING.md)
- [CoC & CIC: Inside the Program Verifier](docs/COC_CIC.md) / [CoC / CIC 入門：プログラム検証器の正体](docs/ja/COC_CIC.md)
- [Ownership of run-time values](docs/OWNERSHIP.md) / [実行時の値の所有権](docs/ja/OWNERSHIP.md)
- [Benchmarks against Go and Rust](benchmarks/README.md) / [GoとRustとの速度比較](benchmarks/README.ja.md)
- [Trusted Kernel Architecture](docs/KERNEL.md) / [信頼カーネルのアーキテクチャ](docs/ja/KERNEL.md)
- [Lean 4 kernel checks](verification/lean/README.md) (`sbt verifyLean`)
- [AI Agent Guide](docs/AI_AGENT_GUIDE.md) / [AI エージェント連携ガイド](docs/ja/AI_AGENT_GUIDE.md)
- [JSON-RPC Protocol Reference](docs/AI_PROTOCOL.md) / [JSON-RPC プロトコル仕様](docs/ja/AI_PROTOCOL.md)

---

## Project Structure

The sbt project `root` (CLI, parser, elaborator, tactics and backends) depends on `kernel`. The kernel compiles against only the Scala standard library. Run `sbt kernel/test` for standalone soundness tests, `sbt test` for both modules including integration tests, or `sbt kernel/package` to build the `tautic-kernel` JAR.

- `kernel/src/main/scala/tautic/kernel/` — Trusted Computing Base (`Term`, `Env`, `NbE`, `Positivity`, `Termination`, `TypeChecker`, `ZFarkasVerifier`, `Pretty`)
- `src/main/scala/tautic/syntax/` — Whitespace-insensitive Scala 3 brace lexer, AST, and parser
- `src/main/scala/tautic/elab/` — Bidirectional elaborator, metavariable unification, pattern matrix compiler, `calc` & `termination_by` elaboration
- `src/main/scala/tautic/tactic/` — LCF-style tactics & combinators (`<;>`, `in hyp`, `obtain`, `by_cases`, `tauto`), proof-producing `ArithTactic` (`arith`/`ring`), `OmegaTactic` (`omega`/`lia`), `CongruenceClosure` (`cc`), `ProofSearch` (`auto`, `suggest`)
- `src/main/scala/tautic/extract/` — `Prop`/type erasure IR and code emitters (`Scala3Emitter`, `TsEmitter`, `JsEmitter`, `HaskellEmitter`, `OCamlEmitter`)
- `src/main/scala/tautic/ui/` & `src/main/resources/studio/` — Embedded HTTP server and Tautic Studio Web IDE
- `src/main/scala/tautic/ai/` — Branching NDJSON proof server (`ProofSessionServer`) and multi-line REPL
- `stdlib/` — Zero-axiom verified standard library (`Prelude`, `Nat`, `Int`, `Map`, `List`, `Vec`, `Tree`, `Option`, `Queue`, `Sorting`, `WellFounded`, `IO`)
- `examples/` — Runnable examples (`HelloProof`, `VerifiedSort`, `SafeVec`, `Showcase`, `AdvancedRecursion`, `PracticalProving`, `TacticGallery`, `TacticFreeProofs`, `VerifiedContracts`, `VerifiedIO`)
- `docs/` — English documentation, translations (`docs/<language>/`) and GitHub Pages site

## License

[MIT](LICENSE)
