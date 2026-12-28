# AI Agent & Automated Verifier Guide

Tautic is engineered from day one to be an **AI-native program verifier** — compact token usage, zero-cost immutable branching/backtracking, structured diagnostics, and a small Trusted Kernel that guarantees no hallucinated proof can ever be accepted.

## Plugins and the MCP server

The plugin in [`plugins/tautic`](../plugins/tautic) teaches an agent the language and connects it to the verifier. It starts `tautic mcp`, so `tautic` has to be on the PATH.

| Tool | Install |
| --- | --- |
| Claude Code | `/plugin marketplace add kmizu/tautic`, then `/plugin install tautic@tautic` |
| Codex | `codex plugin marketplace add kmizu/tautic`, then `codex plugin add tautic@tautic` |
| Antigravity | `agy plugin install <path to plugins/tautic>` in a clone of this repository |
| Another MCP client | A stdio server with the command `tautic` and the argument `mcp` |

The server has five tools. None of them changes a file.

| Tool | Answer |
| --- | --- |
| `check` | All independent errors of a file or draft, open goals with tactics that fit, `#eval` results, and with `native` the ownership check |
| `prove` | The first of several proof attempts that the kernel accepts, or where each one stopped. Without attempts it looks for a proof or a counterexample |
| `run` | The output of `main`. Written files stay in memory and are shown |
| `search` | Names, signatures and imports from the library and the project |
| `guide` | One page on the language, proofs, programs, services such as HTTP and databases, ownership or errors |

Answers are short plain text, and the five definitions take under 4,500 characters of context. The same pages are printed by `tautic guide <page>`. The server speaks the MCP revision 2026-07-28 and the revisions with an `initialize` handshake before it.

[`bench/ai`](../bench/ai) measures how often agents solve a fixed set of tasks, and with how many turns and tokens.

Use the NDJSON server below instead when you write a proof search of your own.

## Why AI Agents Excel with Tautic

1. **Low-Token Folded Goals**: Stuck recursive functions (`add`, `append`, `insertionSort`) render cleanly as `a + b`, `xs ++ ys`, and `[0, 1, 2]` — never dumping raw 2,000-character `fix` ASTs into an LLM context window.
2. **Zero-Cost Branching & Backtracking**: Every `step(stateId, tactic)` returns a new immutable `stateId` without mutating the parent, ideal for MCTS, beam search, and LLM tree-of-thought.
3. **One-Shot Refinement (`proveGoal`)**: Test a complete candidate tactic script in one round-trip and receive either `kernelVerified: true` OR the exact `failedAtStep`, `goalShape`, folded `remainingGoals`, and ranked `suggestions`.
4. **Whole-File Hole Inspection (`inspectHoles` / `tautic goals --json`)**: Write proof skeletons with `?hole1`, `?hole2` and inspect every hole in the entire file in one pass.
5. **Symbol Grounding (`listSymbols`)**: Query exact inductive constructors, function types, and `@simp` rules before generating tactics.

## Recommended LLM Agent Workflow

### Step 1: Start the NDJSON Server
```bash
sbt "run serve"
```
Send one JSON object per line on `stdin`; read one JSON object per line from `stdout`.

### Step 2: Load Context & Ground Symbols
```json
{"id": 1, "method": "loadFile", "params": {"path": "stdlib/List.taut"}}
{"id": 2, "method": "listSymbols"}
```

### Step 3: Fast One-Shot Proof Verification (`proveGoal`)
```json
{
  "id": 3,
  "method": "proveGoal",
  "params": {
    "name": "aiHelper property",
    "statement": "forall (a: BigUInt, b: BigUInt) => (a + b) + 0 === b + a",
    "tactics": ["intros(a, b)", "arith"]
  }
}
```
Response:
```json
{
  "id": 3,
  "ok": true,
  "result": {
    "verified": true,
    "kernelVerified": true,
    "propertyName": "aiHelper property",
    "axiomsUsed": [],
    "isAxiomFree": true
  }
}
```

### Step 4: Beam Search / MCTS with `batchStep` & `getProofTrace`
1. `startProof` → returns root `stateId` + initial `suggestions`.
2. `batchStep` → evaluate multiple candidate tactics on `stateId` in a single round-trip:
   ```json
   {"id": 4, "method": "batchStep", "params": {"stateId": 1, "tactics": ["refl", "intro(n)", "auto(5)"]}}
   ```
3. `getProofTrace` → once a leaf `stateId` reaches `isSolved: true`, extract a clean, pasteable Scala 3 `by { ... }` block:
   ```json
   {"id": 5, "method": "getProofTrace", "params": {"stateId": 7}}
   ```

### Step 5: Verified Code Extraction Gate
```json
{"id": 6, "method": "extract", "params": {"target": "scala3", "moduleName": "VerifiedApp", "requireAxiomFree": true}}
```

## CLI `--json` & AI-Native Commands for Shell-Based Agents
```bash
tautic check examples/AiNativeShowcase.taut --strict --format ai
tautic synth draft.taut --json
sbt "run check examples/Showcase.taut --strict --json"
sbt "run goals draft.taut --json"
sbt "run search stdlib/Sorting.taut sort --json"
sbt "run verify-project . --strict --classical --json"
```

> See [AI-Native Verification Language Design](AI_NATIVE.md) for `@ground` + `ensures` auto-propagation, `CounterexampleFinder` (`E090`), `verify { ... }`, `machine` state systems, and ProofSession `falsify` / `autoVerify` / `diagnose` RPC.
