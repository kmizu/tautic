# Beginner's Tour: Your First 15 Minutes with Tautic

Welcome to **Tautic** — a practical programming language and program verifier written in whitespace-insensitive Scala 3 brace syntax.

You do **not** need a background in type theory or formal methods to start writing verified programs in Tautic. If you have ever used Scala, TypeScript, Rust, Kotlin, or Java, you can follow this tour in 15 minutes.

All code in this guide lives in a single runnable file: `examples/BeginnerTour.taut`.

---

## 0. Run Your First Verified Program

Get the source, make sure you have **JDK 25** and **sbt** installed, then build once and run the tour with the fast CLI launcher. To write your own programs without building Tautic, use the [one-command installer](GETTING_STARTED.md#1-setup-fast-cli-and-tautic-studio) instead.

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

You will see:

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

Want a browser-based Web IDE instead of the terminal? Launch **Tautic Studio**:

```bash
sbt "run studio"
```

Then open `http://localhost:8080` and pick **Beginner's Tour** from the examples dropdown.

---

## 1. Values, Functions, String Interpolation, and Pipelines

Every `.taut` file is a module containing ordinary functions, data types, and verified properties:

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // Evaluate expressions immediately at check time:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

Key syntax notes for beginners:
- `BigInt` is Tautic's exact arbitrary-precision signed integer (`0z`, `42z`, `-10z`). For fixed-width 32/64-bit overflow-checked integers, see [Contracts, Refinements & Machine Ints](CONTRACTS.md).
- `s"Hello, ${name}!"` interpolates `String`, `BigInt`, `Bool`, and `Int32` values cleanly.
- `x |> f |> g` pipes `x` into `f`, then into `g` (identical to `g(f(x))`).
- `#eval` computes any closed expression directly inside the verifier.

---

## 2. Data Types (`enum`, `case class`) and Exhaustive `match`

Model your domain with algebraic data types (`enum`) and immutable records (`case class`):

```tautic
enum Tier {
  case Free
  case Pro
}

case class User(name: String, tier: Tier, points: BigInt)

def upgradeUser(u: User): User = {
  u.copy(tier = Tier.Pro, points = u.points + 100z)
}

def tierLabel(t: Tier): String = {
  t match {
    case Tier.Free => "Free"
    case Tier.Pro  => "Pro"
  }
}
```

- `u.copy(tier = Tier.Pro, ...)` updates selected fields without mutating `u`.
- `match` is **exhaustively checked** by the compiler (`E071` / `K026`): if you add a new `Tier` case later, Tautic tells you every `match` that needs updating.

---

## 3. Your First Machine-Checked Property (`= verify`)

Unlike unit tests that check only a handful of inputs, a `property` verifies a fact for **all possible inputs** — and checks it through Tautic's small Trusted Kernel with **zero axioms**:

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### What happens when a property is WRONG?

Try writing a buggy claim like `(x <= 0z) === true` for all `x: BigInt`:

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Instead of hanging or giving a cryptic error, Tautic's built-in **CounterexampleFinder** immediately refutes it with error **`E090`** and a concrete witness:

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

You can even keep executable negative tests right inside your `.taut` file using **`#refute`**:

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. Safe Functions with `requires`, `ensures`, and `@ground`

You can attach preconditions (`requires`) and postconditions (`ensures`) directly to ordinary functions:

```tautic
@ground
def applyDiscount(price: BigInt, discount: BigInt): BigInt
  requires (0z <= price)
  requires (0z <= discount)
  requires (discount <= price)
  ensures  (finalPrice => (0z <= finalPrice) and (finalPrice <= price)) = {
  price - discount
}
```

- Tautic **verifies the `ensures` contract** when checking `applyDiscount`, and **enforces `requires`** at every call site (`E066` if a caller cannot prove the precondition).
- Marking a function `@ground` keeps its implementation modularly hidden from symbolic callers (who automatically receive `applyDiscount_ensures`!) while still letting concrete calls reduce directly via `refl`, `#eval`, and `tautic run`:

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// Anonymous `property:` verifies one-off examples without inventing a throwaway name:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. Build a Verified State Machine in 20 Lines (`machine`)

Most real bugs live in stateful transitions (negative balances, double-refunds, broken invariants). With `machine`, you declare your state, invariants, and actions in one block:

```tautic
machine PiggyBank {
  state {
    saved: BigInt = 0z
    goal: BigInt = 500z
  }

  invariant {
    0z <= saved
    0z <= goal
  }

  action deposit(amount: BigInt) {
    if (0z < amount) {
      state.copy(saved = saved + amount)
    } else {
      state
    }
  }

  action withdraw(amount: BigInt) {
    if ((0z < amount) && (amount <= saved)) {
      state.copy(saved = saved - amount)
    } else {
      state
    }
  }
}
```

Behind the scenes, Tautic automatically synthesizes and verifies (with **0 axioms**):
- `PiggyBank_init` and `PiggyBank_init_valid` (initial state satisfies the invariant),
- `PiggyBank_deposit_preserves` and `PiggyBank_withdraw_preserves` (every action preserves the invariant; remove `amount <= saved` and `E090` catches the bug with a concrete counterexample!),
- `PiggyBank_step`, `PiggyBank_run`, and **`PiggyBank_always_valid`** (every finite sequence of actions starting from `PiggyBank_init` preserves `PiggyBank_Inv`!).

### Serve Your Verified Machine as a Live HTTP API

With zero extra code, you can run `PiggyBank` as a live HTTP JSON service + interactive web dashboard:

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

Open `http://127.0.0.1:8080` in your browser, or call `GET /state`, `GET /spec`, and `POST /action/deposit` with `{"amount": 250}`!

---

## 6. Stuck on a Proof? Let `?hole` and `tautic synth` Help

If you are not sure how to finish a proof, place a `?todo` hole and ask Tautic to synthesize it:

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic tests candidate proofs (`verify`, `verify { induct(...) }`, etc.), re-verifies the patched file through the Trusted Kernel, and writes the verified proof back into your file — or reports an `E090` counterexample if your property is false.

---

## 7. Export Clean, Zero-Overhead Production Code

Once verified, extract your program to **Scala 3, TypeScript, JavaScript, Haskell, or OCaml**:

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

Every `Prop` invariant, `ensures` proof, and `PiggyBank_always_valid` specification is **100% erased** at extraction time — leaving clean, dependency-free production code with **zero runtime proof overhead**.

---

## Where to Go Next

| Goal | Recommended Guide |
| --- | --- |
| Set up Tautic Studio, REPL, and project tooling | [Getting Started](GETTING_STARTED.md) |
| Understand how proofs correspond to ordinary functions | [Proofs, Tactics & Ordinary Code](PROOFS_FOR_PROGRAMMERS.md) |
| Learn `Int32`/`Int64`, refinement types `{ x: T \| P(x) }`, and `assert` | [Contracts, Refinements & Machine Ints](CONTRACTS.md) |
| Track Console/FileSys/Fail side effects with `T + (Console, FileSys)!` | [Additive Algebraic Effects](EFFECTS.md) |
| Build full verified HTTP Web apps with LTL temporal logic | [Verified Web Apps & Temporal Logic](WEB_APPS.md) |
| Explore `@ground`, `E090`, `verify { ... }`, `synth --write`, and RPC | [AI-Native Verification Language](AI_NATIVE.md) |
