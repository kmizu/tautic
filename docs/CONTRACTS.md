# Design-by-Contract, Refinement Types & Verified Stdlib

Tautic is built as a **program verifier** first. Rather than forcing you to separate every function from its specification, Tautic supports **Design-by-Contract (`requires` / `ensures`)**, **inline `assert(...)`**, **refinement types (`{ x: T | P(x) }` + `refine`)**, and practical verified standard libraries (`Int`, `Map`) — all compiled down to **0-axiom kernel-checked terms** and **erased to 0 bytes** during code extraction.

---

## 1. Preconditions (`requires`) & Postconditions (`ensures`)

Attach preconditions and postconditions directly to any `def`:

```scala
import Prelude.*
import BigUInt.*
import WellFounded.*

// Postcondition verified automatically (zero proof script needed!)
def clamp(x: BigUInt, cap: BigUInt): BigUInt
  ensures (res => Le(res, cap)) = {
  if (x <= cap) { x } else { cap }
}

// Precondition + Postcondition
def addBonus(score: BigUInt, bonus: BigUInt): BigUInt
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  score + bonus
}
```

### How It Works Under the Hood (0 Axioms, 0-Byte Runtime Cost)
- **Preconditions (`requires`)**: appended as `Prop` arguments to the core function. At every call site (`addBonus(score, bonus + 1)`), Tautic **automatically verifies the precondition** via its 0-axiom solvers (`prove`). If a caller violates the precondition (e.g., `addBonus(10, 0)`), compilation fails immediately with **`E066`**.
- **Postconditions (`ensures`)**: Tautic automatically synthesizes and kernel-verifies a `<fn>_ensures` property (splitting automatically on top-level `if` branches when needed). If a postcondition is complex and needs induction, attach an explicit `by { ... }` or `using expr` right after `ensures (...)`. If false, compilation fails with **`E069`**.
- **Hidden bodies (`@opaque`)**: write `@opaque` above a `def` to keep its body out of later proofs, which then only know its `ensures`. Goals stay short, and checking stays fast. `quotient` in [Quotient.taut](../stdlib/Quotient.taut) is an example.
- **Zero-byte extraction**: When extracted to Scala 3, TypeScript, JavaScript, Haskell, or OCaml, all `requires` parameters and `<fn>_ensures` properties vanish completely — `addBonus(score, bonus)` has a clean 2-argument runtime signature!

---

## 2. Inline Assertions (`assert`)

Place `assert(prop)` inside any `{ ... }` block to check an intermediate invariant and bring it into scope for subsequent expressions, `refine(...)`, and `requires` call-site checks:

```scala
def applyDoubleBonus(score: BigUInt, bonus: BigUInt): BigUInt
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
def makePositive(n: BigUInt): { x: BigUInt | Lt(0, x) } = {
  refine(n + 1)
}

def boundedValue(x: BigUInt, cap: BigUInt): { y: BigUInt | Le(y, cap) } = {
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
def setAccount(ledger: Map[BigUInt], accountId: BigUInt, balance: BigUInt): Map[BigUInt]
  ensures (updated => mapGet[BigUInt](updated, accountId) === Option.Some[BigUInt](balance)) = {
  mapPut[BigUInt](ledger, accountId, balance)
}
```

---

## Verification & Extraction Commands

```bash
sbt "run check examples/VerifiedContracts.taut --strict"
sbt "run extract examples/VerifiedContracts.taut --target scala3 --module ExtractedContracts --strict --total"
```

---

## 5. Real-World Machine Integers (`BigInt`, `Int32`, `Int64`, `UInt32`, `UInt64`)

Real production programs use fixed-width machine integers (`Int32`, `Int64`, `UInt32`, `UInt64`) where silent overflow, underflow, division by zero, and unsafe narrowing casts are major sources of bugs.

Tautic supports them with **Approach B (Minimal Kernel `BigInt` + Zero-Axiom `stdlib/MachineInt.taut`)**:

1. **Primitive arbitrary-precision integer `BigInt`**: O(1) kernel evaluation (`BigInt`), signed literals with `_` separators (`2_147_483_647z`, `-2_147_483_648z`), unary `-`, `+`, `-`, `*`, `/`, `%`, `bigIntMod`, and comparisons (`<=`, `<`, `>=`, `>`, `==`, `!=`).
2. **Sound Farkas Certificate Verifier (`ZFarkasVerifier`)**: `omega` proves equalities and inequalities of `BigInt` polynomials. It multiplies both sides out and combines the hypotheses, or products of two of them, linearly. The trusted kernel verifies the exact combination with **0 axioms** (forged certificates are rejected with `K035`).
3. **Bounded Machine Integer Library (`stdlib/MachineInt.taut`)**:
   - `Int32` (`[-2^31, 2^31 - 1]`), `Int64` (`[-2^63, 2^63 - 1]`), `UInt32` (`[0, 2^32 - 1]`), `UInt64` (`[0, 2^64 - 1]`)
   - Overflow-free contract ops: `i32Add`, `i32Sub`, `i32Mul`, `i32Div`, `i64Add`, `i64Sub`, `i64Div`, `u32Add`, `u32Sub`, `u64Add`, `u64Sub` (overflow or division by zero is rejected at compile time with `E066`)
   - Explicit overflow policies: `i32CheckedAdd` (`Option[Int32]`), `i32SaturatingAdd`, `i32WrappingAdd` (exact two's-complement wrap-around mod `2^32`, 0 axioms)
   - Safe conversions: free widening (`i32ToI64`, `u32ToI64`, `u32ToU64`) and checked narrowing (`i64ToI32`, `i64TryToI32`)

```scala
import Prelude.*
import MachineInt.*

// Compile-time overflow-free Int32 business logic (0 axioms, 0-byte proof erasure!)
def addPrices(priceA: Int32, priceB: Int32): Int32
  requires (0z <= priceA.value)
  requires (priceA.value <= 1_000_000z)
  requires (0z <= priceB.value)
  requires (priceB.value <= 1_000_000z)
  ensures  (total => total.value === priceA.value + priceB.value) = {
  i32Add(priceA, priceB)
}

// ANY two Int32 values widen to Int64 and add without ever overflowing!
def sumI32AsI64(a: Int32, b: Int32): Int64
  ensures (total => total.value === a.value + b.value) = {
  i64Add(i32ToI64(a), i32ToI64(b))
}
```

During code extraction, every `InInt32`/`InInt64`/`InUInt32`/`InUInt64` invariant, `requires` argument, and Farkas certificate is erased to **0 bytes**, and `BigInt` extracts cleanly to `scala.BigInt` (Scala 3), `bigint` (TypeScript/JavaScript), `P.Integer` (Haskell), and `Stdlib.Int64.t` (OCaml).

Run the runnable showcase in [examples/VerifiedMachineInt.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedMachineInt.taut):

```bash
sbt "run check examples/VerifiedMachineInt.taut --strict"
sbt "run extract examples/VerifiedMachineInt.taut --target scala3 --module ExtractedMachineInt --strict --total"
```

---

## 6. Practical Ergonomics & Automated Verification (`s"..."`, `.copy(...)`, `auto_cases`, `stdlib/Verify.taut`)

To make everyday verified application code as readable as mainstream Scala while keeping proofs short and 100% axiom-free, Tautic provides four composable building blocks with zero kernel bloat:

1. **String Interpolation (`s"..."`)**:
   - Interpolate identifiers (`$name`) and arbitrary expressions (`${ledger.totalPaid}`), with `$$` for a literal `$`.
   - Automatically formats `String`, `BigInt`, `Bool`, and bounded machine integers (`Int32` / `Int64` / `UInt32` / `UInt64`) — unsupported types fail at compile time with `E074`.
2. **Functional Record Updates (`record.copy(field = val, ...)`)**:
   - Update any subset of fields on a `case class` (including generic records) without repeating unchanged fields; unknown field names are rejected with `E073`.
3. **Goal-Directed Case Splitting (`auto_cases` / `auto_cases(depth)`)**:
   - Automatically introduces binders, splits conjunctions, unpacks stuck record projections, and case-splits nested `if` / `Bool` / `enum` scrutinees (recording equality hypotheses for `omega`), discharging all branches with **0 axioms**.
4. **Verified Loop & Collection Combinators (`stdlib/Verify.taut`)**:
   - `foldLeft`, `ForallList`, `foldInvariant`, `foldInvariantSimple`, `sumBigInt`, `sumBigIntNonNeg`, `forallListMap`, `forallListFilter`, and `forallListAppend` — all 100% axiom-free.

```scala
import Prelude.*
import Verify.*

def processEntry(ledger: PayrollLedger, entry: PayEntry): PayrollLedger = {
  if (entry.approved) {
    if (0z < entry.amount) {
      if (entry.amount <= ledger.treasury) {
        ledger.copy(
          treasury = ledger.treasury - entry.amount,
          totalPaid = ledger.totalPaid + entry.amount,
          processedCount = ledger.processedCount + 1z
        )
      } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
    } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
  } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
}

def formatReport(company: String, ledger: PayrollLedger): String = {
  s"[${company}] treasury=${ledger.treasury}, paid=${ledger.totalPaid}, processed=${ledger.processedCount}, skipped=${ledger.skippedCount}"
}

property processEntryPreservesInv(budget: BigInt, ledger: PayrollLedger, entry: PayEntry, hInv: LedgerInv(budget, ledger)):
  LedgerInv(budget, processEntry(ledger, entry)) = by {
  auto_cases
}
```

Run the full verified batch payroll showcase in [examples/VerifiedPayroll.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedPayroll.taut):

```bash
tautic run examples/VerifiedPayroll.taut --strict
```

---

## 7. Real-World Pipelines, Guards, Destructuring, `Result`, `StrMap` & `Json`

Tautic provides ergonomic, zero-kernel-bloat constructs and a zero-axiom standard library tailored for real-world backend, CLI, and Web applications:

1. **Pipeline Operator (`|>`)**:
   - `x |> f |> g` desugars left-associatively to `g(f(x))` with no extra overhead.
2. **Match Guards (`case pat if cond => ...`)**:
   - Guard both primitive (`String` / `BigInt`) and inductive (`enum` / `case class`) match branches while preserving compile-time exhaustiveness checking (`E071`).
3. **Pair Destructuring (`val (a, b) = expr`)**:
   - Unpack `Pair[A, B]` directly inside `{ ... }` and `do { ... }` blocks (wildcards `_` supported).
4. **Real-World Standard Library Additions (100% Axiom-Free)**:
   - [stdlib/String.taut](https://github.com/kmizu/tautic/blob/main/stdlib/String.taut): `strIndexOf`, `strReplace`, `strTrim`, `strStartsWith`, `strEndsWith`, `strStripPrefix`, `strSplit`, `strSplitOnce`, `htmlEscape`, `jsonEscape`, plus symbolic reflexivity `strEqRefl`.
   - [stdlib/Result.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Result.taut): `Result[E, A]` (`Ok` / `Err`) with `resMap`, `resFlatMap`, `resGetOrElse`, `resFromOption`, `resEnsure`, and verified monad laws.
   - [stdlib/StrMap.taut](https://github.com/kmizu/tautic/blob/main/stdlib/StrMap.taut): `StrMap[V]` with McCarthy select-update specifications.
   - [stdlib/Json.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Json.taut): Total JSON AST, RFC 8259 encoder (`jsonEncode`), field accessors (`jGetStr`, `jGetInt`, `jGetBool`), and total parser (`jsonParse`).
