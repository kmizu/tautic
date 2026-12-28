# Designing a Verification Language for an AI Programmer

Tautic was originally built as a human-ergonomic Scala 3-flavored program verifier backed by a tiny Calculus of Inductive Constructions (CIC) Trusted Kernel. That design still powers every soundness guarantee — zero axioms, strict positivity, structural/well-founded termination, proof erasure — yet analyzing how an **AI** writes, breaks, repairs, and verifies software exposes six recurring failure modes that human-oriented proof tools ignore:

1. **Goal Explosion & Abstraction Collapse**: Unfolding helper functions in symbolic goals fills context windows with megabytes of `match` / `fix` AST noise, while marking them `@opaque` hides their verified `ensures` contracts unless the author manually invokes and transports helper spec names.
2. **Wasted Proof Search on False Specifications**: When a candidate property or postcondition has an off-by-one bug, standard verifiers keep attempting tactics until hitting a timeout or opaque error, forcing the AI to guess why the spec is unprovable.
3. **Verbose Type Argument Scaffolding**: Requiring explicit type arguments like `Result.Ok[String, BigInt](n)` or `Option.None[BigInt]` inside branches wastes tokens and creates distracting syntactic mismatch noise.
4. **Fragmented Verification Vocabulary**: Splitting automation across `by { refl }`, `by { omega }`, `by { simp; auto_cases <;> omega }`, and `by { revert(...); induction(...) { ... } }` forces the AI to predict exact tactic choreography upfront instead of stating high-level proof intent.
5. **Boilerplate State-Machine Verification**: Encoding stateful services with `case class` + `Inv` + action functions + per-action preservation specs + `step` + `run` + LTL safety `Always(...)` requires hundreds of lines of repetitive glue.
6. **Giant Pretty-Printed Error Walls**: Dumping entire normalized goal terms on type mismatch or `T030` obscures the exact divergent subterm and stuck `match` scrutinee.

Tautic solves all six natively while keeping its Trusted Kernel small and 100% axiom-free.

---

## 1. `@ground` Functions & Automatic `ensures` Registry

Standard `@opaque` prevents unfolding in both symbolic specs and concrete tests (`refl` / `#eval`). Tautic introduces **`@ground`**:

- On **concrete ground values** (`200z`, `"ok"`, `Option.Some(42z)`), NbE unfolds the body in $O(1)$ so `by { refl }`, `#eval`, and `tautic run` execute cleanly.
- On **symbolic arguments** (`amount`, `rate`), the body stays **folded**, keeping caller goals tiny.
- Meanwhile, verifying the definition's `ensures` clauses **automatically registers** `<defName>_ensures` in `contractPostconditions`. Whenever `verify` or `auto_verify` sees a symbolic call to `computeFee(...)` in the goal or hypotheses, it automatically injects `computeFee_ensures(...)` into the local context — zero manual helper calls required.

```tautic
@ground
def computeFee(amount: BigInt, ratePct: BigInt): BigInt
  requires (0z <= amount)
  requires (0z <= ratePct)
  requires (ratePct <= 10z)
  ensures  (fee => (0z <= fee) and (fee <= amount)) = {
  val raw = (amount * ratePct) / 100z
  if (amount <= raw) amount else if (raw < 0z) 0z else raw
}

// Symbolic verification succeeds without unfolding `computeFee`:
property netAmountNonNeg(
  amount: BigInt,
  rate: BigInt,
  hAmt: 0z <= amount,
  hRate0: 0z <= rate,
  hRate10: rate <= 10z
): (0z <= amount - computeFee(amount, rate, hAmt, hRate0, hRate10)) === true = verify

// Concrete execution still reduces `@ground` via `refl`:
property concreteFeeSpec: computeFee(1000z, 5z, by { refl }, by { refl }, by { refl }) === 50z = by {
  refl
}
```

---

## 2. Immediate Counterexample Falsifier (`E090`) & Compact Structural Diffs

Before failing with a vague unproved-goal message (`T030`), `auto_verify`, `verify`, `ensures` checking, and `machine` invariant verification automatically run `CounterexampleFinder.falsify(...)`.

Using boundary literals from the goal (`0`, `+/-1`, and neighboring values `c - 1`, `c`, `c + 1`), string samples, and bounded constructor values up to depth 2, it evaluates the proposition in the Trusted Kernel's NbE while honoring `Prop` preconditions. If any concrete assignment makes the goal evaluate to `False` / `false === true`, Tautic emits **`E090`** with exact counterexample witnesses:

```text
error[E090]: Property refuted by concrete counterexample:
  state = Counter.Mk(0z, 0z)
  value = 0z
  cap = 0z
  delta = 1z
  evaluates to: false === true
```

When `--format ai` is passed, diagnostics also include a compact `ai` JSON payload containing:
- `diff.expectedSubterm` and `diff.foundSubterm` (`E042` pinpoints the exact diverging subterm via `AiDiagnostics.minimalDiff`),
- `stuckOn` (blocked `match` scrutinees and folded `@ground` / `@opaque` contract calls),
- `counterexample` bindings (for `E090` / `T030`), and
- ranked next-step `suggestions`.

---

## 3. Bidirectional Constructor Inference

Constructor applications and zero-arity constructors infer implicit type parameters directly from the surrounding expected type (`if`, `match`, `def`, `property`):

```tautic
def parsePositiveLimit(raw: String): Result[String, BigInt] = {
  parseBigInt(raw) match {
    case Option.None => Err("not an integer")
    case Option.Some(n) =>
      if (0z < n) Ok(n) else Err("must be positive")
  }
}

def optHead(xs: List[BigInt]): Option[BigInt] = {
  xs match {
    case List.Nil => None
    case List.Cons(h, _) => Some(h)
  }
}
```

Supported out of the box for parameterized constructors (`Ok`, `Err`, `Some`, `None`, `Nil`, `Cons`, `Pair`, `Left`, `Right`, `StepOut`, etc.) whenever the expected type provides the type arguments.

---

## 4. Unified Verification: `= verify` & `verify { ... }`

Rather than choosing between low-level tactics manually, Tautic provides a unified verification mode:

- **Zero-boilerplate form (`= verify`)**: Searches for a proof of the whole property. [What the search does](#what-verify-tries) is below.
- **Declarative structured form (`verify { ... }`)**: Combines explicit proof hints with automatic completion on all subgoals (`AllGoals(auto_verify)`):
  - `use(spec1, spec2)` — inject additional verified facts into the goal context
  - `claim(hName: Prop)` — establish an intermediate fact (`claim(h: P) { ... }` or auto-verified `claim(h: P)`)
  - `induct(x)` — **Smart Induction**, which reverts *only* hypotheses mentioning `x`, performs induction, and re-introduces hypotheses under their **original names**
  - `split_on(expr)` — case-split on any branching condition or ADT scrutinee

```tautic
def countPositive(xs: List[BigInt]): BigInt = {
  xs match {
    case List.Nil => 0z
    case List.Cons(h, t) => if (0z < h) 1z + countPositive(t) else countPositive(t)
  }
}

property countPositiveNonNeg(xs: List[BigInt]): (0z <= countPositive(xs)) === true = verify {
  claim(hZero: (0z <= 0z) === true)
  induct(xs)
}
```

### What `verify` Tries

`verify` first makes every step that cannot lose anything: it introduces variables, takes hypotheses apart, computes, and rewrites with `@simp` rules and with equations among the hypotheses. It closes a goal with linear arithmetic, polynomial arithmetic, the laws of a ring, or congruence. If a goal is left, it tries these in order:

1. Split into cases where a test or a `match` holds up the computation.
2. Choose a side of `or`, and find the value for `exists` from equations and hypotheses.
3. Use proved properties and hypotheses about the same functions. Every property without an axiom that stands above or that an imported file exports can be used. It needs no annotation, so a lemma helps as soon as it is stated.
4. Do an induction, at most two inside each other. Other variables that the recursive call changes, such as an accumulator, are part of the induction hypothesis.

The search counts steps, not time, so a proof that is found on one computer is found on all of them.

It does not invent lemmas. If a proof needs a fact about a helper function that you have not stated, state it as a property above. The error `T030` shows the case that is left.

`bench/automation` holds properties that people and AI agents wrote and the result that `verify` should give for each.

---

## 5. First-Class Verified State Machines (`machine`)

`machine` turns state-invariant verification into a single cohesive language construct:

```tautic
machine Vault {
  state {
    balance: BigInt = 1000z
    reserved: BigInt = 0z
    locked: Bool = false
  }

  invariant {
    0z <= balance
    0z <= reserved
    1000z <= balance + reserved
  }

  action deposit(amount: BigInt) {
    if (!locked && (0z < amount)) {
      state.copy(balance = balance + amount)
    } else {
      state
    }
  }

  action unlock {
    state.copy(locked = false)
  }
}
```

Inside `machine Vault`, actions automatically bind `state` plus every state field locally (`balance`, `reserved`, `locked`), and the compiler synthesizes and verifies **zero-axiom** artifacts:
- `case class Vault(...)`, `Vault_init`, and `Vault_Inv(state): Prop`
- `Vault_init_valid: Vault_Inv(Vault_init)`
- For each action `act`: `Vault_<act>` and `Vault_<act>_preserves`
- `enum Vault_Action`, `Vault_step(action, state)`, `Vault_step_preserves`
- `Vault_run(actions, state)`, `Vault_run_preserves`, and **LTL safety** `Vault_always_valid` (any finite trace of actions starting from `Vault_init` satisfies `Vault_Inv` at every reachable state)

All `_Inv`, `_init_valid`, `_preserves`, and `_always_valid` definitions live in `Prop` or `property` declarations and are **erased** from the compiled program.

---

## 6. AI-Native CLI, Live Machine Server, `#refute`, and NDJSON RPC

### Relevance-Guided Spec Retrieval & Fuzzy `E061` Grounding

- **`SpecRetriever`**: Ranks the verified, axiom-free equality properties in scope by the symbols that they share with a goal. `verify` has its own index of such properties.
- **Fuzzy `E061` (`didYouMean`)**: Undefined identifiers automatically report Levenshtein nearest-neighbor symbols and their compact signatures in both human hints and `aiPayload.didYouMean`.

### Executable Negative Specs & Vacuity Checks (`#refute`)

Use `#refute` directly inside `.taut` files to confirm a buggy claim is falsifiable or to verify an invariant is **non-vacuous** (satisfiable):

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
#refute forall (v: Vault) -> Vault_Inv(v) => False
```

If no counterexample is found, `#refute` fails with **`E091`**.

### CLI Commands

```bash
# Compact AI diagnostic JSON (minimal AST diffs, stuck terms, E090 counterexamples, E061 didYouMean)
tautic check examples/AiNativeShowcase.taut --strict --format ai

# Hole synthesizer: report or safely patch `?holes` in-place (re-verified through the kernel!)
tautic synth draft.taut --write --strict --json

# Serve ANY verified `machine` as a live HTTP JSON API + interactive dashboard
tautic serve-machine examples/AiNativeShowcase.taut Vault --port 8080 --strict
```

`tautic serve-machine` exposes `GET /` (dashboard), `GET /state`, `GET /spec`, and `POST /action/<name>` backed directly by the kernel-verified NbE transitions.

### ProofSession RPC Additions

In addition to `loadFile`, `loadSource`, `startProof`, `step`, `batchStep`, `proveGoal`, and `suggest`, `tautic serve` exposes:

- `falsify`: `{ "statement": "..." }` or `{ "stateId": 1 }` — returns `{"refuted": true, "counterexample": ...}` in milliseconds when falsifiable.
- `autoVerify`: `{ "stateId": 1 }` — runs `tacticAutoVerify` on the active proof state and kernel-checks the reconstructed proof term immediately.
- `diagnose`: `{ "stateId": 1 }` — returns structured `AiDiagnostics.diagnoseGoal` JSON (goal shape, stuck terms, counterexample probe, and top tactics).
- `eval`: `{ "expr": "20z + 22z" }` — evaluates any expression directly in the loaded environment without editing files.
- `findSpecs`: `{ "query": "reverse" }` or `{ "stateId": 1 }` — searches verified, axiom-free properties by query or goal relevance.
- `synthHoles`: `{ "source": "...", "strict": true }` — synthesizes `?holes` and returns the kernel-verified `patchedSource`.

For a complete runnable example showcasing every feature together, see [examples/AiNativeShowcase.taut](../examples/AiNativeShowcase.taut).
