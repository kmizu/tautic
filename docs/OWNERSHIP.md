# Ownership of run-time values

`tautic own` checks that every value in a program has one owner, so that native code can free it at a point known before the program runs. `tautic compile` requires this check for LLVM output, its default, which has no garbage collector.

The check is separate from `tautic check`. Proof checking, JVM output, the C and Wasm output and extraction to other languages do not need it.

```bash
tautic own src                       # check files and directories
tautic own src/Main.taut --signatures # also show how each argument is passed
tautic own src --api                  # require written ways of passing for public functions
tautic own src --json
```

## The rules

The check looks at the code that remains after proofs and types are erased. A `property` can use a value any number of times.

```tautic
object Owners {
  import Prelude.*
  import List.*

  def label(name: String): String = { "item: " ++ name }
  def twice(name: String): Pair[String, String] = { Pair(name.clone, name) }
  def sized(xs: List[String]): Pair[List[String], Nat] = { Pair(xs, length(xs)) }
}
```

- **Moving.** Returning a value, storing it in a constructor or passing it to a function that does either moves it. Using it afterwards is an error (`E120`). `Pair(name, name)` is rejected.
- **Borrowing.** A function that only reads an argument borrows it. This is inferred, and `--signatures` shows the result: `borrow`, `own`, `copy` or `once`. A borrowed value cannot be returned or stored, so there are no lifetime annotations.
- **Copying.** `BigInt`, `Nat`, `Bool`, `Unit` and non-recursive types built only from them are copied automatically. For everything else write `value.clone`. `clone` is the identity in proofs.
- **Fields.** Different fields of a value can be moved separately. After `t.a` has moved, `t.b` is still available and `t` as a whole is not.
- **Order.** Arguments have no effects, so arguments that only read run before those that move. `Pair(xs, length(xs))` is accepted.
- **Functions.** A function value that gives away something it captured can run once. Passing it where it may run several times is an error. `once` in a signature means that the callee calls the argument at most once. Clone the captured value inside the function to allow more calls.
- **Callbacks.** A callback receives its argument as owned, unless the caller uses the argument again or the callback returns a copyable result. In those cases the argument is only lent and the callback has to clone it to keep it.
- **Effects.** The continuation of an `Eff` or `AppIO` operation runs at most once, so it can give away what it captured.

## Writing down how arguments are passed

Without a mark, the way of passing follows from the body, so a change of the body can break callers. Write it for the public functions of a [package](LANGUAGE.md#packages):

```tautic
object Titles {
  import Prelude.*

  def size(borrow text: String): BigInt = { text.length }
  def wrap(own text: String): String = { "[" ++ text ++ "]" }
  def label(once make: BigInt => String): String = { make(1z) }
}
```

- `borrow`: the caller keeps the value. The body may not return or store it.
- `own`: the caller gives the value away, even if the body only reads it today.
- `once`: for functions. The argument is called at most once, so it may give away what it captured. A function marked `borrow` or `own` may be called any number of times.

`tautic own` and LLVM output check these promises in the body and at every call. Copied types need no mark. `tautic own --api` reports every public parameter without one (`E121`) and suggests the inferred word.

How a callback receives its own arguments cannot be written yet and is still inferred. The same is true for a function that is kept for a single later call, such as the continuation of `bind`. `--api` leaves it out. Functions with `@owned`, `@borrowed`, `takes` or `observes` follow separate, stricter rules with explicit `move` and `release`. The type checker enforces those rules, and in such functions `own` and `borrow` belong to them.

## Sharing

`Rc[A]` in [Rc.taut](../stdlib/Rc.taut) holds a shared, immutable value. `share(x)` creates one, and `r.value` reads it. The content cannot be moved out. In LLVM output, `r.clone` copies the reference and not the content, and the content is freed with the last reference. The count is atomic, so parallel jobs can share an `Rc`.

## What is proved

The check infers a lot, so the proof does not cover it directly. Its output is code in which every move, borrow and copy is written, and a second, much smaller checker follows these. Lean proves that code which the second checker accepts runs without memory errors ([`memory_safe`](../verification/lean/Tautic/OwnedHeap.lean)). In a heap with explicit frees:

- no block is used after it was freed, and no value after it was moved
- no block is freed twice
- when a program (a function without parameters) returns, the only blocks left are those of its result

`sbt verifyLean` runs the second checker on the standard library and the examples. It accepts all functions that the proof covers, more than 1,700, and Scala and Lean agree on these and on tens of thousands of altered copies, about half of which break a rule.

The proof does not cover everything yet:

- 5 functions use `Rc` or a local function that refers to a borrowed value. The model has neither.
- Other function values are translated to constructors that hold what the function keeps. If a function that runs only once is called through a borrow, the model stops there. So only the first check excludes a second call of such a function.
- The translation from the compiler's code to the model, including that of function values, and the generation of LLVM IR are tested, not proved.
- LLVM output frees variables before the last call of a function, so that a loop needs no stack. The proof covers this order, and the second checker accepts every function in this form too. It does not cover a call that fills in a field of a value that already exists, as in `x :: f(xs)`.
- The second checker runs in `verifyLean`, not when you compile your own program.

## What the result means

The LLVM backend takes the moves, borrows and copies directly from this check and decides nothing about ownership by itself.

The check does not affect which proofs are accepted, and the kernel does not use it. The analysis covers the whole program at once, because the way a callback is used in one file decides what another file may pass to it.

Jobs passed to `parallel` count as functions that can run several times. A function that builds a job therefore has to clone its arguments inside the job, as [ParallelEffects](../examples/ParallelEffects.taut) does.
