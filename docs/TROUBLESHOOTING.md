# Kernel & Type Error Guide

When Tautic rejects a definition or proof, the check is enforcing logical soundness (preventing proofs of `False` and ensuring that proofs can be erased safely). Below are common error codes, their causes, and fixes.

## `K020` — Termination Error (Structural Recursion Guard)

**Cause:** Allowing non-terminating functions such as `def loop(n: BigUInt): False = { loop(n) }` would make the logic inconsistent. Every recursive `def` must pass a structurally strictly smaller subterm obtained from pattern matching on a decreasing parameter.

**Rejected example (reconstructing a value instead of passing the subterm):**

```scala
// Rejected by K020: List.Cons(nextHead, rest) is reconstructed, not a direct subterm
case List.Cons(head, tail) =>
  tail match {
    case List.Cons(nextHead, rest) => isSortedBool(List.Cons(nextHead, rest))
  }
```

**Fix (pass the pattern-matched `tail` directly):**

```scala
case List.Cons(head, tail) =>
  tail match {
    case List.Cons(nextHead, _) => isSortedBool(tail)
  }
```

## `K006` — Strict Positivity Violation

**Cause:** Allowing an inductive type `Bad` to appear on the left side of `=>` inside its own constructor (`case Mk(fn: Bad => False)`) enables Curry's paradox.

**Fix:** Do not place the inductive type in function argument positions (`Bad => ...`). Recursive occurrences in function return positions (such as `case Lim(step: BigUInt => Ord)`) are strictly positive and permitted.

A type may also occur inside another type, as in `case Node(children: List[Rose[A]])`. The other type must use its parameter strictly positively, so `List`, `Option` and `Pair` work, but a type with a field `run: A => BigUInt` does not. Types that refer to each other go in one `mutual` block, and the rule covers the whole block.

## `K037` — Types in one `mutual` block differ

**Cause:** The types of one `mutual` block must have the same type parameters, with the same types, and the same sort.

**Fix:** Give each type the same parameter list, also where a type does not use every parameter.

## `K025` — Illegal Elimination of `Prop` into `Type`

**Cause:** `Prop` terms are erased by the compiler. If a computational function inspects `Or[P, Q]` or `Exists[A, P]` to decide which value to return, the erased program would lack the runtime branch information.

**Fix:**
- Use `Either[A, B]` (in `Type`) instead of `Or[P, Q]` when runtime branching is needed.
- Use `Subset[A, P]` (in `Type`) instead of `Exists[A, P]` when extracting a witness `value: A` while erasing `proof: P(value)`.
- `False` and `Eq` are subsingletons, so eliminating `False` (`absurd`) and `Eq` (`rewrite` / `subst`) into `Type` is permitted.

## `K005` — Universe Level Exceeded (`Type0` vs `Type1`)

**Cause:** A `Type` (`Type0`) inductive cannot store arbitrary `Type0` types inside a field, as that would violate predicativity and allow Girard's paradox.

**Fix:** Leave out the universe, so that the compiler picks the lowest one that works, or write a larger one: `enum TypeBox: Type1 { case Mk(inner: Type) }`. A message with a name such as `List^1` is about a [copy for a larger universe](LANGUAGE.md#types-as-values-universes).

## `K026` / `E071` — Non-Exhaustive `match`

**Cause:** Omitting a constructor creates a partial function that can crash at runtime and break soundness.

**Fix:** Handle every constructor of the matched `enum`, or add a fallback `case _ => ...`. For indexed families such as `Vec[A](BigUInt.Succ(n))`, provably unreachable constructors like `Vec.Nil` are discharged automatically by the elaborator.

## `K030` / `K031` — Partial Function Soundness & Isolation

**Cause:**
- `K030`: A `partial def` attempted to return a `Prop` type (which would let a diverging loop inhabit `False`).
- `K031`: A total `def` or `property` referenced a `partial def` (which could leak non-termination into the logical fragment).

**Fix:**
- If the function actually terminates by a `BigUInt` measure (such as division, GCD, or Quicksort), use `import WellFounded.*` with a `termination_by { ... }` clause instead of `partial def`.
- Keep `partial def` at the computational boundary returning `Type`, and call it only from other `partial def`s or from `main`.

## `E034` — Checking Limit Reached

**Cause:** Checking this declaration ran out of evaluation steps or nested too deeply. This usually means that a proof makes the checker compute a large value, as in `property slow: sum(fill(1000000, [])) === 1000000z = by { refl }`. A `val` bound to a closed computation in a body is evaluated too. An ordinary function call is not, because its argument is evaluated only when the result type mentions it.

**Fix:** State a lemma about any size and prove it by induction, or move the large computation into the program, where these limits do not apply.

## Several errors at once

`check`, `build`, `verify-project`, CI reports and editors list every independent error in a file. After an error, declarations that mention the broken name are skipped, so their errors appear only once the first is fixed. Checking stops at a failed import, `object` or `machine`, and at a failed `@simp`, hint or well-founded declaration, because later proofs may depend on it.

## `E061` — A Name Is Private or Needs an Alias

`'x' is in 'M' without 'export'` means that only `M.taut` can use `x`. Write `export` before its declaration, or use an exported function of `M`. `Add 'import M.*'` means that `M` exports the name, but this file does not import `M`. `Write 'L.x'` means that the module was imported with `import Module as L`. Write the prefix, or add `import Module.*`.

## `E122` / `E125` — A `using` value is missing or does not fit

**Cause:** A call left out a `using` parameter, and no parameter in scope has its type (`E122`). Or the call names more or fewer values than there are `using` parameters (`E125`).

**Fix:** Name the value at the call, as in `concat(using sum)(items)`. The hint lists the `given`s that fit. In a function that works for every type, add a `(using ...)` parameter instead.

## `E120` — Ownership Error

`tautic own` found a value that is used after it was moved, or a function that gives away a captured value and may run again. The hint names the value to `clone`. See [Ownership](OWNERSHIP.md).

## `T010` — Reflexivity (`refl`) Failed

**Cause:** `refl` closes `lhs === rhs` only when both sides reduce to the exact same normal form by computation.

**Fix:**
- For `BigUInt` semiring equalities (`+`, `*`, `0`, `Succ`), use `arith`.
- To unfold definitions and apply `@simp` rules, use `simp` or `simp(*)`.
- To inspect the remaining difference between both sides, replace `refl` with `?check`.

## `T015` — Rewrite Target Not Found

**Cause:** The goal either has not unfolded the relevant definition yet, or the equality points in the opposite direction.

**Fix:**
1. Run `simp` before `rewrite(helper property)`.
2. Try `rewriteRev(helper property)` (right-to-left) or `subst(helper property)`.
3. If the variable to rewrite appears in a hypothesis introduced before `cases(x)`, call `revert(hypName)` before `cases(x)`.
