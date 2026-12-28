# Mathematical proofs for Lean users

[Open Mathematics.taut in the Playground](https://tautic-lang.github.io/tautic/playground/?file=examples/Mathematics.taut). Select a proof step to see the goal before and after it. The examples work over arbitrary inputs. No external prover or Lean installation is required.

## Construct a quotient

Why is the product of three consecutive natural numbers divisible by six? Count the points in a tetrahedron. Layer (k) contains the triangular number (1 + … + k) of points. Adding one layer gives the induction step. The result supplies the witness for divisibility.

```tautic
property threeConsecutive(n: BigUInt): 6 divides (n * (n + 1) * (n + 2)) = by {
  exists(tetrahedral(n))
  symmetry
  exact(tetrahedralFormula(n))
}
```

Try changing 6 to 7. The final equality no longer matches. At n = 1 the product is 6. Restore the example, then follow the proof backwards from `tetrahedralFormula` through `sixTriangles` to `gauss`. The factor of two in Gauss's identity avoids truncated division on naturals.

## Diagonalization

[Diagonal.taut](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Diagonal.taut) has two formulations. In `lawvere`, suppose every function from A to B occurs as a row of a table, pointwise. For an endomorphism f of B, choose a row a representing the function x ↦ f(rows(x,x)). Reading column a gives a fixed point. Take B = Bool and f = notBool to rule out any enumeration of binary sequences. See `uncountableCantorSpace` in the example.

In `cantor`, a subset is a predicate A → Prop. Agreement means implication in both directions at every input. The predicate x ↦ ¬rows(x,x) differs from each row at its own index. This constructive proof needs neither excluded middle nor function or propositional extensionality.

## Finding familiar ideas

| Lean notation or idea | Tautic |
| --- | --- |
| `Finset.range n` with a sum in ℕ | [sumRange(f, n)](https://tautic-lang.github.io/tautic/playground/?file=stdlib/FiniteSum.taut) includes 0 and excludes n |
| `∑` distributes over addition and scalar multiplication | `sumRangeAdd`, `sumRangeScale` |
| Telescoping sums | `sumRangeSteps` sums increments from a supplied recurrence |
| `d ∣ n` | [divides(d, n)](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Divisibility.taut) means ∃ k, n = d * k |
| `obtain ⟨k, hk⟩ := h` | `obtain(k, hk) = h` |
| `rw [ih]` | `rewrite(ih)` |
| Polynomial identities over ℕ | `arith` after explicit rewrites |

The modules specialize sums and divisibility to BigUInt. They do not implement the full algebraic hierarchy of mathlib. The source of each proof is available from the sample selector, including the sum of odds, sums of squares and cubes, and divisibility of linear combinations.

From a checkout, run `bin/tautic check examples/Mathematics.taut --strict --total`. The three `#axioms` queries report dependencies. The final `#eval tetrahedral(4)` computes 20.

## From monoids to fields

[Algebra.taut](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Algebra.taut) uses unbundled laws. Fix a carrier A, specify the operations and pass a proof of the laws. The same carrier may have several monoids. The additive group of a ring is commutative. Multiplication has an identity and need not commute until CommRing. A field also requires distinct zero and one and a reciprocal law for nonzero elements only. No law fixes the reciprocal of zero.

```text
Monoid ── Group ── AbelianGroup ──┐ addition
                                  ├─ Ring ── CommRing ── Field
Monoid ───────────────────────────┘ multiplication
```

Both distributive laws connect the two operations. Follow `fieldZeroProduct` back to `fieldCancel` and `ringMulZero`. The former uses cancellation with a supplied left inverse in a monoid. The latter uses cancellation in the additive group. The hypothesis that the first factor is nonzero allows this argument without excluded middle.

[BinaryField.taut](https://tautic-lang.github.io/tautic/playground/?file=examples/BinaryField.taut) constructs the two-element field with XOR and AND. Its final proof specializes the abstract zero-product lemma. Try changing the else branch of XOR to x. The identity law fails before the field can be constructed.

## Rings and `ring`

[Ring.taut](../stdlib/Ring.taut) declares `CommRing[A]`, a trait for addition and multiplication that follow the usual laws, with a `given` for `BigInt`. The tactic `ring` proves every equation that follows from these laws, for any type with a `CommRing`:

```scala
import Ring.*

property twoSquares[A](using r: CommRing[A])(a: A, b: A, c: A, d: A):
  a.times(a).plus(b.times(b)).times(c.times(c).plus(d.times(d))) ===
    a.times(c).plus(b.times(d).negate).times(a.times(c).plus(b.times(d).negate))
      .plus(a.times(d).plus(b.times(c)).times(a.times(d).plus(b.times(c)))) = by {
  ring
}
```

The library proves that the comparison behind `ring` is correct (`byRing`), so the tactic adds nothing to trust. On `BigInt`, `omega` also proves inequalities between polynomials, such as `0 <= x * y` from `0 <= x` and `0 <= y`.

[Field.taut](../stdlib/Field.taut) builds on it with the traits `TotalOrder`, `OrderedRing`, `Field` and `OrderedField`. [Algebra.taut](../stdlib/Algebra.taut) above states the same laws as propositions about given operations. Use the traits for new work, because `ring` and method calls such as `x.plus(y)` depend on them.

## Numbers and matrices

| Module | Contents | Axioms |
| --- | --- | --- |
| [NumberTheory.taut](../stdlib/NumberTheory.taut) | Prime divisors, infinitely many primes, Bézout, Euclid's lemma, irrational square roots of primes. All on `BigUInt` | none |
| [LinearAlgebra.taut](../stdlib/LinearAlgebra.taut) | Finite sums, products of matrices of any size and their associativity, 2×2 and 3×3 determinants, Cayley–Hamilton and inverses for 2×2, vector spaces, linear maps | none |
| [Rational.taut](../stdlib/Rational.taut) | The rational numbers as an ordered field | the three classical ones |

A `Fraction` has a `BigInt` numerator and a positive denominator, and programs compute with it. `Rational` is the quotient that makes 1/2 equal to 2/4, and only proofs use it. `rational(x)` goes from one to the other, and `plusOf`, `timesOf`, `inverseOf` and `atMostOf` say what the operations do to fractions. The inverse of zero is zero.

[Numbers.taut](../examples/Numbers.taut) has short examples for all three.

## Classical logic and quotients

[Classical.taut](../stdlib/Classical.taut) declares three axioms. In the standard library, only [Quotient.taut](../stdlib/Quotient.taut) and [Rational.taut](../stdlib/Rational.taut) use them.

| Axiom | Statement |
| --- | --- |
| `funext` | Functions that agree everywhere are equal |
| `propext` | Propositions that imply each other are equal |
| `choice` | A value can be chosen when one is known to exist |

Excluded middle is a theorem here, as in Lean: `excludedMiddle(P)` proves `P \/ ~P`. `byContradiction`, `notForall` and `choiceFunction` follow from it.

A quotient makes related values equal. State the relation as a `Setoid`:

- `quotient(s, a)` is the value that stands for `a`.
- `quotientEqual` turns related values into equal ones, and `quotientExact` goes back.
- `lift(s, f, respects, q)` applies a function that gives related values the same result. `liftOf` says that it computes `f`.

[ClassicalLogic.taut](../examples/ClassicalLogic.taut) defines unordered pairs this way and proves the drinker paradox.

`--strict` rejects these axioms. Add `--classical` to accept exactly these three, or write `classical = true` under `[project]` in `tautic.toml`. `#axioms(name)` prints the ones that a theorem uses. Proofs may use them freely, but a program cannot compute with them: when `main` needs a chosen value, `run` and `compile` report an error. The kernel has no rule for quotients, so `liftOf` is an equation to rewrite with and not a computation.

## Reading a proof tree

In the Playground or VS Code InfoView, select `split` in `swapProof` in [Welcome.taut](https://tautic-lang.github.io/tautic/playground/?file=Welcome.taut&step=6). Read upwards from the conclusion to the two premises. Select a formula to jump to its tactic. The arrows step within a proof and After shows the resulting state. Zoom or expand the diagram to inspect longer formulas. Brackets show new local assumptions. A check marks a tactic already passed at the cursor, not certification of the whole theorem. Failed and provisional steps are marked separately.

These are tactic derivations. A composite tactic such as `arith` appears as one inference. The full kernel proof term is not expanded. Zed and other LSP clients get the immediate inference on hover.
