# Tautic AI Protocol (`tautic serve`)

Tautic provides an AI-native, stateful, branching NDJSON JSON-RPC server over `stdin`/`stdout` (`sbt "run serve"`), designed specifically for LLM provers, tree-search / MCTS agents, and autonomous coding agents.

## Key Properties

1. **Zero-Cost Immutable Branching & Backtracking**: Every `step(stateId, tactic)` creates a new immutable `stateId` without mutating `stateId`. Agents can explore multiple tactic branches from the same parent state and backtrack instantaneously.
2. **Kernel-Guaranteed Soundness**: No tactic or AI action can bypass the Trusted Kernel. When all goals close, the server reconstructs the explicit De Bruijn proof term, verifies it from scratch through `tautic.kernel.TypeChecker`, and returns `kernelVerified: true` along with `axiomsUsed` and `isAxiomFree`.
3. **Structured Goal Contexts & Suggestions**: Every state response includes typed local hypotheses, raw and NbE-normalized goal types, and ranked `suggestions` with confidence scores.

## Methods

### `loadFile` / `loadSource`
```json
{"id": 1, "method": "loadFile", "params": {"path": "stdlib/Nat.taut"}}
```
```json
{"id": 2, "method": "loadSource", "params": {"file": "demo.taut", "source": "def id[A](x: A): A = x"}}
```

### `startProof`
```json
{"id": 3, "method": "startProof", "params": {"name": "myProperty", "statement": "forall (n: Nat) => n + 0 === n"}}
```

### `proveGoal` (One-Shot AI Proof Refinement)
Test a full candidate tactic script against the Trusted Kernel in a single RPC round-trip:
```json
{
  "id": 4,
  "method": "proveGoal",
  "params": {
    "name": "rearrange",
    "statement": "forall (a: Nat, b: Nat) => (a + b) + 0 === b + a",
    "tactics": ["intros(a, b)", "arith"]
  }
}
```
If a step fails, the response pinpoints `failedAtStep`, `failedTactic`, clean folded `remainingGoals` (with `goalShape`), and ranked `suggestions` for the next refinement turn.

### `listSymbols`
Returns a compact JSON catalog of all loaded inductives, constructors, functions, properties, and `@simp` rules so AI agents stay grounded in exact symbol names and types.

### `step` / `batchStep` / `autoSolve` / `getProofTrace`
```json
{"id": 4, "method": "step", "params": {"stateId": 1, "tactic": "intro(n)"}}
```
Apply multiple candidate tactics to a single parent state in one round-trip (beam search / MCTS):
```json
{"id": 5, "method": "batchStep", "params": {"stateId": 1, "tactics": ["refl", "intro(n)"]}}
```
Invoke built-in automated search on a state:
```json
{"id": 6, "method": "autoSolve", "params": {"stateId": 1, "maxDepth": 6}}
```
Reconstruct a clean, pasteable Scala 3 `by { ... }` tactic script from any solved `stateId`:
```json
{"id": 7, "method": "getProofTrace", "params": {"stateId": 5}}
```

### `inspectHoles`
```json
{"id": 8, "method": "inspectHoles", "params": {"file": "draft.taut", "source": "..."}}
```

### `suggest`
```json
{"id": 9, "method": "suggest", "params": {"stateId": 2}}
```

### `searchRules`
- By keyword:
  ```json
  {"id": 10, "method": "searchRules", "params": {"query": "addComm", "limit": 10}}
  ```
- By type unification against a proof state's current goal:
  ```json
  {"id": 11, "method": "searchRules", "params": {"stateId": 2, "limit": 10}}
  ```

### `modelCheck` / `modelReplay`

Load the source defining the machine into the session first. The default `modelCheck` mode is `safety`. Modes `reach` and `always` accept the name of a predicate defined in the loaded source. The respective defaults for `maxDepth`, `maxStates`, and `maxArgumentTuples` are 5, 200, and 8.

```json
{"id":20,"method":"modelCheck","params":{"machine":"BatchQueue","maxDepth":4}}
```

An RPC response with `ok: true` means the request returned a report. Inspect `result.status` for violations, absence of a witness, or incomplete results. `loadSource` includes successful embedded directives in `directives` and failed reports in `error.ai`. [Bounded-search outcomes](NATIVE_AND_MODEL_CHECKING.md)

Pass `witnessSteps` or `violationSteps` from a report as `steps` to reproduce the final state.

```json
{"id":21,"method":"modelReplay","params":{"machine":"BatchQueue","steps":[{"action":"enqueue","args":["1z"]}]}}
```

### `extract`
```json
{"id": 12, "method": "extract", "params": {"target": "scala3", "moduleName": "VerifiedApp", "requireAxiomFree": true}}
```
Supports `"scala3"`, `"ts"`, and `"js"` targets, returning generated code plus a structured `manifest` (`extractedTypes`, `extractedFunctions`, `erasedPropositions`, `verifiedProperties`, `axiomsUsed`, `isAxiomFree`).
