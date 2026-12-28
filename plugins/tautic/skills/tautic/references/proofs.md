# Proofs

Start with `= verify`. It computes, splits into cases, does arithmetic, finds values for `exists`, uses the properties above it and does inductions. It reports a counterexample when the statement is false. A `Bool` can stand for a proposition: `h: 0 < n and isSorted(xs)`.

If `verify` fails, it is usually missing a fact about a helper function. State that fact as a property above, also `= verify`, and the first one finds it by itself. Write tactics only after that.

```tautic
import Prelude.*
import BigUInt.*
import List.*
import WellFounded.*

def sum(xs: List[BigUInt]): BigUInt = {
  xs match {
    case [] => 0
    case x :: rest => x + sum(rest)
  }
}

property concrete: sum([1, 2, 3]) === 6 = by { refl }

property lengthTwice(xs: List[BigUInt]): length(xs ++ xs) === length(xs) + length(xs) = verify

property sumAppend(xs: List[BigUInt], ys: List[BigUInt]): sum(xs ++ ys) === sum(xs) + sum(ys) = by {
  induction(xs) {
    case Nil => { refl }
    case Cons(head, tail, ih) => {
      simp
      rewrite(ih)
      arith
    }
  }
}
```

`verify { induct(xs) }` does an induction and finishes each case. `verify { use(sumAppend(xs, ys)) }` adds a known fact, `claim(h: a === b)` proves a step first, and `split_on(e)` splits on a condition.

## Method

1. Write `?name` where you do not know the proof and call `check`. It shows the hypotheses, the goal and tactics worth trying.
2. Send several scripts at once to `prove`. A failure shows the goal in front of the failing step.
3. When an induction gets stuck on `f(g(x))`, state a separate property about `f` and `g`. `verify` uses it without being told. In a tactic script, `rewrite` with it.
4. If the induction hypothesis is too weak because another variable changes, call `revert(y)` before `induction(x)`.

## Tactic by goal

| Goal or hypothesis | Tactic |
|---|---|
| Both sides compute to the same value | `refl` |
| `forall`, `P => Q` | `intros(x, h)` |
| Linear facts on `BigUInt`, including `Le`, `Lt`, `a - b` and `~(a === b)` | `omega` |
| Polynomial equality or `<=`, `<` on `BigInt` | `omega`. For `0 <= x * x`, first `cases(0 <= x, h)` |
| Polynomial equality on `BigUInt`, or on a type with a `CommRing` (`import Ring.*`) | `arith`, `ring` |
| Unfold and apply `@simp` rules | `simp`, `simp(rule)`, `simp(*)`, `unfold(f)`, `simp in h` |
| Replace by an equality | `rewrite(h)`, `rewriteRev(h)`, `rewrite(h) in k` |
| Equalities between calls | `cc` |
| Propositional logic | `tauto` |
| `P and Q` as goal, as hypothesis | `split`, `obtain(p, q) = h` |
| `P or Q` as goal, as hypothesis | `left` or `right`, `cases(h) { case Inl(p) => { ... } case Inr(q) => { ... } }` |
| `exists (x: A) => P(x)` as goal, as hypothesis | `exists(value)`, `obtain(x, p) = h` |
| `if (c)` or `match` in the goal | `by_cases(c, eq)`, `cases(e, eq) { ... }` |
| Contradiction in the hypotheses | `contradiction`, `discriminate(h)`, `omega` |
| A known fact ends or reduces the goal | `exact(fact(a, b))`, `apply(fact)` |
| Intermediate fact | `have(h: P) { ... }` |

Tactics are separated by new lines or `;`. `t <;> u` runs `u` on every goal that `t` leaves. `first { a | b }`, `try { a }` and `repeat { a }` combine tactics.

```tautic
import Prelude.*
import BigUInt.*

def spend(balance: BigInt, price: BigInt): BigInt = { if (price <= balance) balance - price else balance }

property neverNegative(balance: BigInt, price: BigInt, h: 0z <= balance): 0z <= spend(balance, price) = by {
  unfold(spend)
  by_cases(price <= balance, enough) <;> { simp; omega }
}

property swap(P: Prop, Q: Prop, h: P or Q): Q or P = by {
  cases(h) {
    case Inl(p) => { right; exact(p) }
    case Inr(q) => { left; exact(q) }
  }
}
```

## Contracts

`requires` is proved at each call and `ensures` once at the definition. A caller of a `@ground` function reasons from its `ensures` only.

```tautic
import Prelude.*

def withdraw(balance: BigInt, amount: BigInt): BigInt
  requires (0z <= amount)
  requires (amount <= balance)
  ensures (left => (0z <= left) and (left <= balance)) = {
  balance - amount
}

def tryWithdraw(balance: BigInt, amount: BigInt): Option[BigInt]
  requires (0z <= amount) = {
  if (amount <= balance) Some(withdraw(balance, amount)) else None
}
```

An `if` makes its condition available to `requires` in the branches only when the result is a proposition, an `Option`, a refinement type `{ x: T | P }` or a machine integer. So return `Option` from a function that tests a precondition.

## Limits to know

- There is no automatic proof of facts about `/` and `%`. `BigInt` has no induction, so use `BigUInt` for a proof by induction.
- Give a closing tactic every variable and premise first: `intros(a, b, h)` when the statement starts with `forall`.
- `sorry` and `axiom` make `check` answer "not fully proved". They are placeholders, never a result. Do not weaken a statement to make it provable without saying so.
