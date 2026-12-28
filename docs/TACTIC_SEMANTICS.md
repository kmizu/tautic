# Operational Semantics of Tactics

A tactic script is a program that builds a proof term. This page defines what each step of that program does, so that a proof can be read, replayed and checked without knowing how a tactic is implemented.

The semantics has two layers:

- **Moves** change the proof. A move solves one goal with a term that may open new goals.
- **The machine** decides which move comes next. Choice, repetition and failure live here, and they never change a proof by themselves.

The trusted kernel is not part of this definition. It checks the finished term again, so a mistake in a tactic cannot make a false statement provable. See [Trusted Kernel Architecture](KERNEL.md).

## States

```text
e, A, B  ::=  core terms, which may contain holes
?i[ā]         the hole of goal i, with a term for each variable of Γ
Γ             a context: x : A,  or  x : A := e
G             a goal: ?i : Γ ⊢ A
Δ             the global environment of checked declarations
S  =  ⟨G₀ ; M ; φ⟩
              G₀   the goal to prove
              M    the moves so far, oldest first
              φ    the open goals, in order; the first one is in focus
```

A goal `?i : Γ ⊢ A` asks for a term of type `A` that uses the variables of `Γ`. Its hole `?i[ā]` stands for that term until the goal is solved. Goals can name the holes of other goals, so a state is a list of goals that may depend on each other and not only a tree. The first state for a statement `A₀` is `⟨?0 : Γ₀ ⊢ A₀ ; ε ; ?0⟩`.

Filling replaces a hole with a term and puts the arguments of the hole in place of the variables of its context:

```text
?i[ā]{?i := e}  =  e[Γᵢ := ā]          where the goal is  ?i : Γᵢ ⊢ Aᵢ
?j[ā]{?i := e}  =  ?j[ā{?i := e}]      when j ≠ i
```

The other cases go into the parts of a term. The proof so far is:

```text
proof(⟨G₀ ; M ; φ⟩)  =  ?0 with the term of every move in M filled in
```

A state is **valid** when every way to solve its open goals gives a proof of `G₀`. An unknown solution is modelled by a constant `cᵢ` that can be anything of the right type:

```text
Δ* = Δ, cᵢ : ΠΓᵢ. Aᵢ   for every goal  ?i : Γᵢ ⊢ Aᵢ  in φ, in dependency order
Δ* ; Γ₀ ⊢ proof(S){?i := cᵢ Γᵢ} : A₀
──────────────────────────────────────────────────────────────────────  (Valid)
Δ ⊢ ⟨?0 : Γ₀ ⊢ A₀ ; M ; φ⟩ valid
```

Here `ΠΓᵢ. Aᵢ` is the function type from the variables of `Γᵢ` to `Aᵢ`, and `cᵢ Γᵢ` is the constant applied to them. A variable with a value becomes a `let` in the type and is not an argument. With no open goals, the rule says that `proof(S)` is a proof of `A₀`.

## Moves

There is one rule that changes a proof:

```text
(?i : Γ ⊢ A) ∈ φ        ψ = ?j₁ : Γ₁ ⊢ A₁, …, ?jₙ : Γₙ ⊢ Aₙ
j₁, …, jₙ are new and distinct
the holes that ψ names do not depend on one another in a cycle
Δ, constants for ψ and for the goals of φ except ?i ; Γ ⊢ e : A
───────────────────────────────────────────────────────────────────────  (Move)
Δ ⊢ ⟨G₀ ; M ; φ⟩  ──(?i := e ⊳ ψ)──▶  ⟨G₀ ; M, (?i := e ⊳ ψ) ; φ′⟩

φ′  =  φ{?i := e}  with ψ in the place of ?i
```

The substitution in `φ{?i := e}` is how a value reaches the other goals: when the witness of an existential is given, the goal that names it changes too.

## The machine

```text
C  ::=  ⟨K | S | H⟩         running
     |  done S              finished
     |  error               failed

K  ::=  ε  |  k · K         instructions that remain
H  ::=  ε  |  (K, S) :: H   alternatives to return to

t  ::=  a tactic of the source language
k  ::=  t                   run a tactic
     |  on i K              run K on goal i alone
     |  leave i S           the end of on
     |  each I K            run K on every open goal that is not in I
     |  choose [K₁ | … | Kₙ] else K   ordered choice
     |  commit              the choice has succeeded
     |  progress S          fail if nothing changed since S
     |  loop n K            repeat K at most n times
     |  solved              fail if a goal is open
     |  fail
```

A configuration has the instructions that remain, the state, and the alternatives. Each alternative keeps the state to return to, so failure undoes every move made since the choice.

```text
⟨ε | S | H⟩                    ⟶  done S
⟨fail · K | S | (K′, S′) :: H⟩ ⟶  ⟨K′ | S′ | H⟩
⟨fail · K | S | ε⟩             ⟶  error

⟨choose [K₁ | K₂ | …] else L · K | S | H⟩
    ⟶  ⟨K₁ · commit · K | S | (choose [K₂ | …] else L · K, S) :: H⟩
⟨choose [] else L · K | S | H⟩ ⟶  ⟨L · K | S | H⟩
⟨commit · K | S | h :: H⟩      ⟶  ⟨K | S | H⟩

⟨on i L · K | S | H⟩           ⟶  ⟨L · leave i S · K | S↾i | H⟩
                                  if i is open in S
                               ⟶  ⟨K | S | H⟩   otherwise
⟨leave i S′ · K | S | H⟩       ⟶  ⟨K | S′ ⊕ᵢ S | H⟩
⟨each I L · K | S | H⟩         ⟶  ⟨on i₁ L · … · on iₙ L · K | S | H⟩
                                  i₁, …, iₙ are open in S and not in I

⟨loop n L · K | S | H⟩         ⟶  ⟨K | S | H⟩
                                  if n = 0 or S has no open goal
                               ⟶  ⟨choose [R] else ε · K | S | H⟩   otherwise
    R = on i L · progress S · loop (n−1) L,  where ?i is in focus in S
⟨progress S′ · K | S | H⟩      ⟶  ⟨fail · K | S | H⟩   if S ≈ S′
                               ⟶  ⟨K | S | H⟩          otherwise
⟨solved · K | S | H⟩           ⟶  ⟨K | S | H⟩          if S has no open goal
                               ⟶  ⟨fail · K | S | H⟩   otherwise
```

`S ≈ S′` means that both states have the same number of open goals and the same goal in focus: the same context and the same target.

`on` runs instructions on a state that has a single goal, and `leave` puts the result back:

```text
S↾i      =  ⟨?i : Γ ⊢ A ; ε ; ?i : Γ ⊢ A⟩
⟨G₀ ; M ; φ⟩ ⊕ᵢ S   =  ⟨G₀ ; M, M_S ; φ′⟩      where S = ⟨?i : Γ ⊢ A ; M_S ; ψ⟩
φ′  =  φ{?i := proof(S)}  with ψ in the place of ?i
```

A tactic inside `on` cannot see the other goals. Their holes can still occur in `Γ` and `A`, and there they count as constants, as in the rule Valid. Goals that it leaves open take the place of the goal it started from, so the order of the goals is kept.

`first` is an ordered choice like the one of parsing expression grammars. The first alternative that succeeds is final, and a later failure does not come back to try the next one.

### Combinators

A combinator is replaced by the instructions that define it. `?i` is the goal in focus in the current state `S`, `L` is a list of tactics, `?jₖ` is the goal of case `Cₖ`, and `?j` is the goal for `T`. Without a number, `repeat` uses 32:

```text
{ t₁; …; tₙ }               ⟹  t₁ · … · tₙ
first { L₁ | … | Lₙ }       ⟹  choose [on i L₁ | … | on i Lₙ] else fail
try { L }                   ⟹  choose [on i L] else ε
repeat(n) { L }             ⟹  loop n L
all { L }                   ⟹  each ∅ L
t₁ <;> t₂                   ⟹  t₁ · each (open goals of S except ?i) t₂
cases(e) { case Cₖ => Lₖ }  ⟹  cases(e) · on j₁ (L₁ · solved) · …
have(h: T) { L }            ⟹  have(h: T) · on j (L · solved)
```

`by_cases` and `induction` with cases work like `cases`. A case that the script leaves out stays open as a goal.

When no goal is open, `try`, `repeat` and `all` do nothing. Every other tactic fails with T001.

### Basic tactics

Every other tactic computes moves for the goal in focus and is one step of the machine:

```text
Δ ⊢ S  ──m₁──▶ … ──mₙ──▶  S′      m₁, …, mₙ are the moves that t computes for S
──────────────────────────────────────────────────────────────  (Basic)
⟨t · K | S | H⟩  ⟶  ⟨K | S′ | H⟩

t computes no moves for S
──────────────────────────────────────────────────────────────  (Basic-Fail)
⟨t · K | S | H⟩  ⟶  ⟨fail · K | S | H⟩
```

How a tactic finds its moves is not part of the semantics. `omega`, `simp` and `auto` may search for as long as they need, but what they do to a proof is only the moves they return.

These are the moves of the most common tactics. The goal in focus is `?i : Γ ⊢ A`, and new goals are numbered from 1. Type arguments of constructors are left out:

```text
refine(e)      ?i := e
exact(e)       ?i := e
apply(f)       ?i := f ā
intro(x)       ?i := (x: A) => ?1            ?1 : Γ, x : A ⊢ B
revert(x)      ?i := ?1 x                    ?1 : Γ ⊢ (x: A) => B
refl           ?i := Eq.Refl(A, a)
exfalso        ?i := match ?1 { }            ?1 : Γ ⊢ False
split          ?i := C(?1, …, ?n)
left, right    ?i := C(?1, …, ?n)
exists(w)      ?i := C(w, ?1)                ?1 : Γ ⊢ P(w)
have(h: T)     ?i := let h: T = ?1; ?2       ?1 : Γ ⊢ T
                                             ?2 : Γ, h : T := ?1 ⊢ A
cases(e)       ?i := match e { case Cₖ(x̄ₖ) => ?k }
                                             ?k : Γ, x̄ₖ ⊢ A for this case
induction(x)   ?i := (fix f(x) => match x {
                       case Cₖ(x̄ₖ) => let ih = f(y); ?k
                     }) x                    y : a recursive argument in x̄ₖ
                                             ?k : Γ, x̄ₖ, ih ⊢ A for this case
```

`refine` opens a goal for each `?` in `e`, and `apply` for each argument that unification leaves open. In `split`, `C` is the only constructor of the type. In `left` and `right`, it is the first or the second of two.

In `induction`, the goals do not show the recursive function `f`, and `ih` is shown without its value. Using `f` on any other argument would make the recursion endless. For `intro`, `A` stands for the domain and `B` for the result of the function type in the goal.

`rewrite`, `symmetry`, `trans`, `subst` and `congr` give a `match` on an equality. `arith`, `omega`, `cc` and `decide` give a complete term and open no goals.

## Unification

`apply` and `refine` leave out arguments, and unification finds them. The semantics asks one thing of a solution: after it is filled in, both sides must be equal by computation. Where a type is expected, the left side may also be a subtype of the right side, such as a lower universe. The move that uses it must then satisfy the rule Move, as any other move.

The search applies these rules in order:

```text
(1)  c(ā) ≟ c(b̄)         try  ā ≟ b̄  without unfolding c,
                         and go on with the values if that fails
(2)  value ≟ value       compare from the outside in, and from left to right
(3)  ?m ≟ e              ?m := e
(4)  ?m(x₁, …, xₙ) ≟ e   ?m := (y₁, …, yₙ) => e[x̄ := ȳ]
                         if x₁, …, xₙ are distinct variables
(5)  ?m(ā) ≟ e           wait, and try again after the rest

In (3) and (4), the solution must not name ?m,
and its variables must be in scope of ?m.
```

- Rule 1 is a guess. `?a + ?b ≟ x + y` gives `?a := x` and `?b := y`, although other solutions may exist.
- In rule 3, `e` can contain an unsolved `?k` from an inner scope. If the type of `?k` does not use the inner variables, a new unknown in the scope of `?m` takes its place, so its solution cannot use them either. Goals and omitted `using` arguments are not replaced.
- Rule 4 abstracts every occurrence of the variables. `?P(n) ≟ (n + 0 === n)` gives `?P := (y) => y + 0 === y`. The solution is unique when the variables are not in scope of `?m`, and otherwise this is a fixed choice.
- Equations of rule 5 that come from the arguments in rule 1 wait until the other arguments are done. If a round adds no solution and one still waits, the guess of rule 1 is undone and rule 2 follows. Other equations wait until the end of the unification, which fails in that case.
- A failed unification leaves no solution behind.

## Examples

```scala
import Prelude.*
import BigUInt.*

property hasEqual(n: BigUInt): exists (m: BigUInt) => m === n = by {
  apply(Exists.Intro)
  exact(n)
  refl
}
```

The moves of this proof are:

```text
?0 := Exists.Intro(BigUInt, (m: BigUInt) => m === n, ?witness, ?proof)    opens ?1, ?2
?1 := n
?2 := Eq.Refl(BigUInt, n)
```

After the first move, the second open goal is `?witness === n`. The move `?1 := n` fills that hole, and the goal becomes `n === n`.

In the next proof, `first` tries `exact(a)` on both goals. It fails on the second one, the machine returns to the saved state, and `exact(b)` succeeds:

```scala
import Prelude.*

property both(A: Prop, B: Prop, a: A, b: B): A and B = by {
  split <;> first { { exact(a) } | { exact(b) } }
}
```

The failed attempt is not in the moves:

```text
?0 := And(?leftProof, ?rightProof)    opens ?1, ?2
?1 := a
?2 := b
```

## Properties

| Property | Statement | Status |
| --- | --- | --- |
| Preservation | A move from a valid state gives a valid state. | Not proved. Tests check validity after each source tactic. |
| Completion | A valid state without open goals gives a proof of `A₀`. | Follows from Valid. The kernel also checks every finished proof. |
| Control is safe | Every rule except Basic keeps a valid state valid. | Not proved. `leave` puts back moves, and the other rules keep a state or return to a saved one. |
| Determinism | At most one rule applies to a configuration, if each basic tactic is a function. | By inspection of the rules. |
| Replay | The moves of a proof rebuild the same proof term. | Tested, see below. |

The tests cover every `by { ... }` proof of the standard library and the examples. A Lean proof of these properties is planned as step 10 of the roadmap.

## Where the implementation differs

- The premises of Move are not checked at each step of a normal run. A tactic is expected to return correct moves, and the kernel checks the finished term. `ProofState.play` checks the premises, and replay uses it.
- The global environment `Δ` is part of the state in the implementation, because a tactic can add a declaration, such as the axiom of `sorry`. Failure restores it too.
- `repeat` stops at its limit without a message.
- The moves are kept in memory. The [AI protocol](AI_PROTOCOL.md) returns them as `moves`, but no file format stores them.

| Part of this page | Source |
| --- | --- |
| Goals, Valid, Move, isolation, replay | [`Goal.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Goal.scala) |
| Holes and filling | [`Holes.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Holes.scala) |
| The machine and the combinators | [`Machine.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Machine.scala) |
| Basic tactics | [`Tactics.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Tactics.scala) |
| Unification | [`Meta.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/elab/Meta.scala) |
| Tests | [`ProofStateSuite.scala`](https://github.com/tautic-lang/tautic/blob/main/src/test/scala/tautic/tactic/ProofStateSuite.scala) |
