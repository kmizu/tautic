# Design-by-Contract, Refinement Types & Verified Stdlib

Tautic is built as a **program verifier** first. Rather than forcing you to separate every function from its specification, Tautic supports **Design-by-Contract (`requires` / `ensures`)**, **inline `assert(...)`**, **refinement types (`{ x: T | P(x) }` + `refine`)**, and practical verified standard libraries (`Int`, `Map`) — all compiled down to **0-axiom kernel-checked terms** and **erased to 0 bytes** during code extraction.

---

## 1. Preconditions (`requires`) & Postconditions (`ensures`)

Attach preconditions and postconditions directly to any `def`:

```scala
import Prelude.*
import Nat.*
import WellFounded.*

// Postcondition verified automatically (zero proof script needed!)
def clamp(x: Nat, cap: Nat): Nat
  ensures (res => Le(res, cap)) = {
  if (x <= cap) { x } else { cap }
}

// Precondition + Postcondition
def addBonus(score: Nat, bonus: Nat): Nat
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  score + bonus
}
```

### How It Works Under the Hood (0 Axioms, 0-Byte Runtime Cost)
- **Preconditions (`requires`)**: appended as `Prop` arguments to the core function. At every call site (`addBonus(score, bonus + 1)`), Tautic **automatically verifies the precondition** via its 0-axiom solvers (`prove`). If a caller violates the precondition (e.g., `addBonus(10, 0)`), compilation fails immediately with **`E066`**.
- **Postconditions (`ensures`)**: Tautic automatically synthesizes and kernel-verifies a `<fn>_ensures` property (splitting automatically on top-level `if` branches when needed). If a postcondition is complex and needs induction, attach an explicit `by { ... }` or `using expr` right after `ensures (...)`. If false, compilation fails with **`E069`**.
- **Zero-byte extraction**: When extracted to Scala 3, TypeScript, JavaScript, Haskell, or OCaml, all `requires` parameters and `<fn>_ensures` properties vanish completely — `addBonus(score, bonus)` has a clean 2-argument runtime signature!

---

## 2. Inline Assertions (`assert`)

Place `assert(prop)` inside any `{ ... }` block to check an intermediate invariant and bring it into scope for subsequent expressions, `refine(...)`, and `requires` call-site checks:

```scala
def applyDoubleBonus(score: Nat, bonus: Nat): Nat
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  assert(Le(1, bonus + 1))
  addBonus(score, bonus + 1)
}
```

- By default, `assert(P)` is proved automatically (reporting **`E067`** if unprovable).
- You can also write `assert(P) by { ... }` or `assert(P) using proofExpr`.
- Every `assert` lives in `Prop` and is **completely erased (0 bytes)** at code extraction.

---

## 3. Refinement Types (`{ x: T | P(x) }`) & `refine(...)`

Write Liquid Haskell / F* style refinement types directly:

```scala
def makePositive(n: Nat): { x: Nat | Lt(0, x) } = {
  refine(n + 1)
}

def boundedValue(x: Nat, cap: Nat): { y: Nat | Le(y, cap) } = {
  if (x <= cap) {
    refine(x)
  } else {
    refine(cap)
  }
}
```

- `{ x: T | P(x) }` desugars cleanly to `Subset[T, (x: T) => P(x)]`.
- `refine(v)` automatically proves `P(v)` (or `refine(v, proof)` accepts an explicit proof), failing with **`E068`** if the predicate cannot be proved.
- Flow-sensitive `if` automatically supplies `cond === true` / `cond === false` inside refinement-typed branches.
- At extraction, the `Prop` proof field of `Subset` is erased completely.

---

## 4. Verified Signed Integers (`stdlib/Int.taut`) & Key-Value Maps (`stdlib/Map.taut`)

### `stdlib/Int.taut`
Canonical signed integers (`Int.Pos(n)` for `+n`, `Int.NegSucc(n)` for `-(n + 1)` — unique representation with no `-0` ambiguity), with total operations (`intAdd`, `intSub`, `intMul`, `intNeg`, `intAbs`, `intEq`, `intLe`) and 0-axiom algebraic properties (`intAddComm`, `intAddNegSelf`, `intSubSelf`, `intNegNeg`, `intAbsNeg`, `intLeRefl`).

### `stdlib/Map.taut`
Key-value map (`Map[V]`) with `mapEmpty`, `mapPut`, `mapGet`, `mapRemove`, `mapContains`, `mapGetOrElse`, and 0-axiom McCarthy select-update properties (`mapGetPutSame`, `mapGetPutOther`, `mapGetRemoveSame`, `mapGetRemoveOther`).

```scala
def setAccount(ledger: Map[Nat], accountId: Nat, balance: Nat): Map[Nat]
  ensures (updated => mapGet[Nat](updated, accountId) === Option.Some[Nat](balance)) = {
  mapPut[Nat](ledger, accountId, balance)
}
```

---

## Verification & Extraction Commands

```bash
sbt "run check examples/VerifiedContracts.taut --strict"
sbt "run extract examples/VerifiedContracts.taut --target scala3 --module ExtractedContracts --strict --total"
```
