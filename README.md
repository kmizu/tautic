# <img src="docs/favicon.svg" alt="" width="28" height="28" align="absmiddle" /> Tautic (`tautic`)

[English](README.md) | [日本語](README.ja.md) | [Documentation (GitHub Pages)](https://kmizu.github.io/tautic/)

A dependently-typed program verifier in whitespace-insensitive Scala 3 brace syntax, with a small trusted kernel and sound proof-erasing code extraction to Scala 3, TypeScript, JavaScript, Haskell, and OCaml.

---

## Overview

- **Scala 3 Brace Syntax (Whitespace-Insensitive)**
  `enum`, `case class`, `def`, `mutual`, `termination_by` / `decreasing_by`, isolated `partial def`, `val`, `property`, `[1, 2, 3]` list literals, `match { case ... => ... }`, `if (...) { ... } else { ... }`, `calc { ... }` equational reasoning, dot projections (`pair.first`), UFCS (`items.length`), and `by { ... }` tactic blocks. Every block uses explicit `{ ... }` braces.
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
  - **NDJSON Proof Server** (`sbt "run serve"`): low-token folded goals, immutable branching/backtracking (`stateId`), `proveGoal`, `batchStep`, `inspectHoles`, `listSymbols`, and `getProofTrace`

---

## Quick Start

```bash
# Run the test suite
sbt test

# Verify every .taut file in the repository (zero axioms)
sbt "run verify-project . --strict"

# Launch the local Web IDE at http://localhost:8080
sbt "run studio"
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

Browse online (English / 日本語) at https://kmizu.github.io/tautic/ or read directly under `docs/` (`docs/ja/` for Japanese):

- [Getting Started](docs/GETTING_STARTED.md) / [はじめに](docs/ja/GETTING_STARTED.md)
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
- [Trusted Kernel Architecture](docs/KERNEL.md) / [信頼カーネルのアーキテクチャ](docs/ja/KERNEL.md)
- [AI Agent Guide](docs/AI_AGENT_GUIDE.md) / [AI エージェント連携ガイド](docs/ja/AI_AGENT_GUIDE.md)
- [JSON-RPC Protocol Reference](docs/AI_PROTOCOL.md) / [JSON-RPC プロトコル仕様](docs/ja/AI_PROTOCOL.md)

---

## Project Structure

- `src/main/scala/tautic/kernel/` — Trusted Computing Base (`Term`, `Env`, `NbE`, `Positivity`, `Termination`, `TypeChecker`, `Pretty`)
- `src/main/scala/tautic/syntax/` — Whitespace-insensitive Scala 3 brace lexer, AST, and parser
- `src/main/scala/tautic/elab/` — Bidirectional elaborator, metavariable unification, pattern matrix compiler, `calc` & `termination_by` elaboration
- `src/main/scala/tautic/tactic/` — LCF-style tactics & combinators (`<;>`, `in hyp`, `obtain`, `by_cases`, `tauto`), proof-producing `ArithTactic` (`arith`/`ring`), `OmegaTactic` (`omega`/`lia`), `CongruenceClosure` (`cc`), `ProofSearch` (`auto`, `suggest`)
- `src/main/scala/tautic/extract/` — `Prop`/type erasure IR and code emitters (`Scala3Emitter`, `TsEmitter`, `JsEmitter`, `HaskellEmitter`, `OCamlEmitter`)
- `src/main/scala/tautic/ui/` & `src/main/resources/studio/` — Embedded HTTP server and Tautic Studio Web IDE
- `src/main/scala/tautic/ai/` — Branching NDJSON proof server (`ProofSessionServer`) and multi-line REPL
- `stdlib/` — Zero-axiom verified standard library (`Prelude`, `Nat`, `Int`, `Map`, `List`, `Vec`, `Tree`, `Option`, `Queue`, `Sorting`, `WellFounded`, `IO`)
- `examples/` — Runnable examples (`HelloProof`, `VerifiedSort`, `SafeVec`, `Showcase`, `AdvancedRecursion`, `PracticalProving`, `TacticGallery`, `TacticFreeProofs`, `VerifiedContracts`, `VerifiedIO`)
- `docs/` — English and Japanese (`docs/ja/`) documentation and GitHub Pages site
