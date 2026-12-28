# Tactic Cookbook

Look up tactics by the shape of your current goal rather than memorizing an alphabetical list.

Every tactic below generates an ordinary kernel-checked function term (lambdas, `match` expressions, constructor calls, recursive calls, or type-safe equality casts). See **How Proofs & Tactics Relate to Ordinary Programs** (Chapter 02) for side-by-side comparisons of direct `def` proofs vs. `by { ... }` tactic scripts.

[Operational Semantics of Tactics](TACTIC_SEMANTICS.md) defines precisely what a tactic does to a proof.

## Reference by Goal Shape

| Current Goal / Context | First Tactic to Try | Programming Equivalent | Behavior |
|---|---|---|---|
| `a === b` (concrete values, e.g. `2 + 3 === 5`) | `refl` or `decide` | `Eq.Refl` (compile-time eval) | Normalizes both sides and closes if equal |
| `a === b` (`BigUInt` with `+`, `*`, `0`, `Succ`) | `arith` (or `ring`) | Verified boilerplate generator | Proves commutative semiring `BigUInt` identities with 0 axioms |
| `Le` / `Lt` / `ble` / `blt` / `beq` / linear `BigUInt` arithmetic & inequalities | `omega` (or `lia`) | Verified linear solver | Proves `BigUInt` ordering chains, cancellation, antisymmetry, and contradictions with 0 axioms |
| Chained equalities, congruence `f(a) === f(b)`, injectivity, disjointness | `cc` | Verified E-graph / congruence closure | Closes multi-hop equalities & constructor contradictions automatically (0 axioms) |
| Intuitionistic propositional logic (`=>`, `and`, `or`, `~`, `Iff`) | `tauto` | Verified propositional solver | Complete intuitionistic tautology solver (0 axioms) |
| `a === b` (with `@simp` rules or definitions) | `simp` / `simp(*)` / `simp in h` | Verified boilerplate generator | Unfolds definitions and rewrites goal, hypothesis `h`, or `*` |
| `f(a) === f(b)` | `congr` | `congrArg(f, ...)` | Reduces to proving `a === b` |
| `a === c` (via an intermediate expression `b`) | `trans(b)` or `calc { ... }` | Chained equality casts | Splits into `a === b` and `b === c` |
| `a === b` (have hypothesis `h: b === a`) | `symmetry` | `eqSym(...)` | Flips the goal to `b === a` |
| `forall (x: A) => ...` or `P => Q` | `intro(x)` / `intros(x, y)` | `(x, y) => ...` | Moves binders or premises into local hypotheses |
| `P and Q` | `split` | `And(?, ?)` (2-tuple) | Splits into two subgoals: `P` and `Q` |
| `P or Q` | `left` or `right` | `Or.Left(?)` / `Or.Right(?)` (`Either`) | Selects which side of the disjunction to prove |
| `exists (x: A) => P(x)` | `exists(witness)` | `Exists.Intro(w, ?)` (value + proof pair) | Supplies a concrete witness |
| Propositional logic (`=>`, `and`, `or`, `~`) | `auto` (or `tautic`) | Verified boilerplate generator | Performs bounded search and synthesizes a kernel-checked term |
| Conflicting constructor equality `h: 0 === BigUInt.Succ(n)` or `true === false` | `discriminate(h)` | Unreachable branch (`Nothing`) | Closes any goal by constructor disjointness |
| Same-constructor equality `h: BigUInt.Succ(a) === BigUInt.Succ(b)` | `injection(h, eqAB)` | Constructor field extraction | Extracts `eqAB : a === b` into hypotheses |
| `h: False` or both `P` and `not P` in hypotheses | `contradiction` | Exhaustive match on `False` | Closes any goal immediately |
| Proving the goal by deriving a contradiction | `exfalso` | `absurd(falseProof)` | Replaces the goal with `False` |

## Pattern 1: Chained Rewriting (`rewrite` and `rewriteRev`)

Multiple rewrites can be chained in one call:

```scala
import Prelude.*
import BigUInt.*

property chainRewrites(first: BigUInt, second: BigUInt, third: BigUInt, eq1: first === second, eq2: second === third):
  first + 1 === third + 1 = by {
  rewrite(eq1, eq2)
  refl
}
```

Use `rewriteRev(helper property)` to rewrite right-to-left (`rhs` -> `lhs`), or `subst(eqHyp)` to attempt either direction automatically.

## Pattern 2: Case Splitting While Keeping the Branch Equation (`cases(expr, eqHyp)`)

When reasoning about functions containing `if (ble(x, y))`, you often need an equality hypothesis recording whether `ble(x, y)` evaluated to `true` or `false` inside each branch. Pass a second argument to `cases`:

```scala
cases(ble(element, head), cmpEq) {
  case True => {
    // cmpEq : ble(element, head) === true is in scope
  }
  case False => {
    // cmpEq : ble(element, head) === false is in scope
  }
}
```

This is compiled into a pure `Eq.Refl` motive and requires zero axioms.

## Pattern 3: Generalizing Before Induction (`revert`)

If an induction hypothesis must hold for all values of a second variable `right` rather than one fixed value, call `revert(right)` immediately before `induction(left)`:

```scala
import Prelude.*
import BigUInt.*

property bleTotalExample(left: BigUInt, right: BigUInt):
  (ble(left, right) === true) or (ble(right, left) === true) = by {
  revert(right)
  exact(bleTotal(left))
}
```

## Pattern 4: Forward Reasoning with `have` and `specialize`

Introduce named intermediate facts with `have(name: Type) { ... }`:

```scala
import Prelude.*
import BigUInt.*

property forwardReasoning(left: BigUInt, right: BigUInt, eqLR: left === right):
  BigUInt.Succ(left) === BigUInt.Succ(right) = by {
  have(step: left + 1 === right + 1) {
    rewrite(eqLR)
    refl
  }
  rewrite(eqLR)
  refl
}
```

### Writing part of the proof with `refine`

`refine(term)` solves the goal with a term, and each `?` or `?name` in it becomes a new goal. `exact` is the case with no holes, and `apply` adds the holes for you:

```scala
import Prelude.*
import BigUInt.*

property viaMiddle(a: BigUInt, b: BigUInt, c: BigUInt, first: a === b, second: b === c): a === c = by {
  refine(eqTrans(a, b, c, ?left, ?right))
  exact(first)
  exact(second)
}

property hasEqual(n: BigUInt): exists (m: BigUInt) => m === n = by {
  refine(Exists.Intro(?witness, ?proof))
  exact(n)
  refl
}
```

A later goal can name an earlier one. In `hasEqual`, the second goal is `?witness === n` until `exact(n)` gives the witness, and then it reads `n === n`.

## Pattern 5: Induction on Recursive Data Types (`BigUInt`, `List`, `Tree`)

`induction(x)` works on any non-indexed inductive type and generates one induction hypothesis per recursive field (for example, `ihLeft` and `ihRight` on a binary `Tree.Node`):

```scala
import Prelude.*
import Tree.*

property mirrorTwice[Element](tree: Tree[Element]): mirror(mirror(tree)) === tree = by {
  induction(tree) {
    case Leaf => { refl }
    case Node(left, value, right, ihLeft, ihRight) => {
      simp
      rewrite(ihLeft, ihRight)
      refl
    }
  }
}
```

## Pattern 6: Practical Automation (`omega`, `cc`, `tauto`) and Combinators (`<;>`, `in hyp`, `obtain`, `by_cases`)

Combine proof-producing decision procedures with goal combinators to keep real-world proofs short and readable:

```scala
import Prelude.*
import BigUInt.*
import WellFounded.*

// Linear BigUInt inequalities, cancellation, antisymmetry, and constructive contradiction
property strictFromNeq(a: BigUInt, b: BigUInt, hLe: Le(a, b), hNeq: a !== b): Lt(a, b) = by {
  omega
}

// Multi-hop equality & function congruence
property congruenceChain[A](f: A => A, g: A => A, a: A, b: A, c: A, h1: a === b, h2: f(b) === c):
  g(f(a)) === g(c) = by {
  cc
}

// Rewriting and simplifying inside hypotheses (`in h` or `in *`)
property rewriteHyp(a: BigUInt, b: BigUInt, c: BigUInt, hEq: a === b, hLe: Le(a + 1, c)): Le(b, c) = by {
  rewrite(hEq) in hLe
  omega
}

// Flat destructuring (`obtain`) and multi-subgoal chaining (`<;>`, `by_cases`, `first`, `try`, `all`)
property totalOrder(a: BigUInt, b: BigUInt): (ble(a, b) === true) or (ble(b, a) === true) = by {
  by_cases(ble(a, b), cmp) <;> first { { left; omega } | { right; omega } }
}
```


## Pattern 7: Worked Examples, One Tactic at a Time

Every proof below is taken verbatim from [`examples/TacticGallery.taut`](https://github.com/tautic-lang/tautic/blob/main/examples/TacticGallery.taut), which is verified axiom-free by the test suite (`sbt "run check examples/TacticGallery.taut --strict"`). The comment above each one says which ordinary program the tactic is building.

### Logic is programming: `intros`, `obtain`, `left`, `split`, `exists`

```scala
// A proof of `P => Q => R` is a curried function; swapping arguments is a proof.
property swapArgs(P: Prop, Q: Prop, R: Prop): (P => Q => R) => (Q => P => R) = by {
  intros(f, q, p)
  exact(f(p, q))
}

// `and` is a pair (`obtain` unpacks it); `or` is Either (`left` picks `Inl`).
property andImpliesOr(P: Prop, Q: Prop): (P and Q) => (P or Q) = by {
  intro(h)
  obtain(hp, hq) = h
  left
  exact(hp)
}

// Building a pair means supplying both components.
property andFromBoth(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
  exact(hp)
}

// An existential is a (witness, proof) pair: `Exists.Intro(Succ(n), Eq.Refl)`.
property hasSuccessor(n: BigUInt): exists (m: BigUInt) => m === BigUInt.Succ(n) = by {
  exists(BigUInt.Succ(n))
  refl
}
```

### Computation and constructors: `refl`, `decide`, `discriminate`, `injection`, `contradiction`

```scala
property sixTimesSeven: 6 * 7 === 42 = by { refl }       // closed by running the program
property threeIsNotTen: not Le(10, 3) = by { decide }       // decidable, so evaluate it

// Different constructors never collide; the same constructor is injective.
property succIsNotZero(n: BigUInt, h: BigUInt.Succ(n) === 0): False = by {
  discriminate(h)
}

property succCancel(a: BigUInt, b: BigUInt, h: BigUInt.Succ(a) === BigUInt.Succ(b)): a === b = by {
  injection(h, eq)
  exact(eq)
}

// `P` and `not P` together prove any goal.
property fromContradiction(P: Prop, hp: P, hnp: not P): 1 === 2 = by {
  contradiction
}
```

### Equational reasoning: `symmetry`, `trans`, `calc`, `simp in h`

```scala
property meetInTheMiddle(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: c === b): a === c = by {
  trans(b)
  exact(h1)
  symmetry
  exact(h2)
}

property calcExample(a: BigUInt, b: BigUInt): (a + b) + 0 === b + a = {
  calc {
    (a + b) + 0
    === a + b by { simp }
    === b + a by { arith }
  }
}

property simplifyHypothesis(a: BigUInt, b: BigUInt, h: (a + 0) === (b + 0)): a === b = by {
  simp in h
  exact(h)
}
```

### Automation: `arith`, `omega`, `cc`, `tauto`, `auto`

```scala
property squareOfSum(a: BigUInt, b: BigUInt): (a + b) * (a + b) === a * a + 2 * (a * b) + b * b = by {
  arith
}

property windowBound(x: BigUInt, lo: Le(10, x), hi: Le(x, 20)): Le(x, 25) = by {
  omega
}

// On `BigInt`, `omega` also multiplies out and uses products of two inequalities.
property scaled(rate: BigInt, low: BigInt, high: BigInt, positive: 0 <= rate, order: low <= high): rate * low <= rate * high = by {
  omega
}

property congruenceChain(f: BigUInt => BigUInt, a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: f(b) === c):
  f(f(a)) === f(c) = by {
  cc
}

property distribute(P: Prop, Q: Prop, R: Prop): (P and (Q or R)) => ((P and Q) or (P and R)) = by {
  tauto
}
```

### Proving things about your own functions: `induction`, `by_cases`

```scala
def double(n: BigUInt): BigUInt = {
  n match {
    case BigUInt.Zero => 0
    case BigUInt.Succ(pred) => BigUInt.Succ(BigUInt.Succ(double(pred)))
  }
}

// The induction hypothesis `ih` is just the recursive call on `pred`.
property doubleIsAddSelf(n: BigUInt): double(n) === n + n = by {
  induction(n) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      simp
      rewrite(ih)
      refl
    }
  }
}

def total(items: List[BigUInt]): BigUInt = {
  items match {
    case List.Nil => 0
    case List.Cons(head, tail) => head + total(tail)
  }
}

property totalOfAppend(first: List[BigUInt], second: List[BigUInt]):
  total(first ++ second) === total(first) + total(second) = by {
  induction(first) {
    case Nil => { simp }
    case Cons(head, tail, ih) => {
      simp
      rewrite(ih)
      arith
    }
  }
}

// Branch on the Bool test inside the function, then let `omega` finish each branch.
def clamp(x: BigUInt, cap: BigUInt): BigUInt = {
  if (x <= cap) { x } else { cap }
}

property clampStaysBelowCap(x: BigUInt, cap: BigUInt): Le(clamp(x, cap), cap) = by {
  unfold(clamp)
  by_cases(ble(x, cap), cmp) <;> { simp; omega }
}
```
