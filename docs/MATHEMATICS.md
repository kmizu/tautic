# Mathematical proofs for Lean users

[Open Mathematics.taut in the Playground](https://kmizu.github.io/tautic/playground/?file=examples/Mathematics.taut). Select a proof step to see the goal before and after it. The examples work over arbitrary inputs. No external prover or Lean installation is required.

## Construct a quotient

Why is the product of three consecutive natural numbers divisible by six? Count the points in a tetrahedron. Layer (k) contains the triangular number (1 + … + k) of points. Adding one layer gives the induction step. The result supplies the witness for divisibility.

```tautic
property threeConsecutive(n: Nat): 6 divides (n * (n + 1) * (n + 2)) = by {
  exists(tetrahedral(n))
  symmetry
  exact(tetrahedralFormula(n))
}
```

Try changing 6 to 7. The final equality no longer matches. At n = 1 the product is 6. Restore the example, then follow the proof backwards from `tetrahedralFormula` through `sixTriangles` to `gauss`. The factor of two in Gauss's identity avoids truncated division on naturals.

## Diagonalization

[Diagonal.taut](https://kmizu.github.io/tautic/playground/?file=stdlib/Diagonal.taut) has two formulations. In `lawvere`, suppose every function from A to B occurs as a row of a table, pointwise. For an endomorphism f of B, choose a row a representing the function x ↦ f(rows(x,x)). Reading column a gives a fixed point. Take B = Bool and f = notBool to rule out any enumeration of binary sequences. See `uncountableCantorSpace` in the example.

In `cantor`, a subset is a predicate A → Prop. Agreement means implication in both directions at every input. The predicate x ↦ ¬rows(x,x) differs from each row at its own index. This constructive proof needs neither excluded middle nor function or propositional extensionality.

## Finding familiar ideas

| Lean notation or idea | Tautic |
| --- | --- |
| `Finset.range n` with a sum in ℕ | [sumRange(f, n)](https://kmizu.github.io/tautic/playground/?file=stdlib/FiniteSum.taut) includes 0 and excludes n |
| `∑` distributes over addition and scalar multiplication | `sumRangeAdd`, `sumRangeScale` |
| Telescoping sums | `sumRangeSteps` sums increments from a supplied recurrence |
| `d ∣ n` | [d divides n](https://kmizu.github.io/tautic/playground/?file=stdlib/Divisibility.taut) means ∃ k, n = d * k |
| `obtain ⟨k, hk⟩ := h` | `obtain(k, hk) = h` |
| `rw [ih]` | `rewrite(ih)` |
| Polynomial identities over ℕ | `arith` after explicit rewrites |

The modules specialize sums and divisibility to Nat. They do not implement the full algebraic hierarchy of mathlib. The source of each proof is available from the sample selector, including the sum of odds, sums of squares and cubes, and divisibility of linear combinations.

From a checkout, run `bin/tautic check examples/Mathematics.taut --strict --total`. The three `#axioms` queries report dependencies. The final `#eval tetrahedral(4)` computes 20.
