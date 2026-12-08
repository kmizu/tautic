# Additive Algebraic Effects (`T + (Console, FileSys)!`)

Tautic models real-world side effects using **additive algebraic effect types** (`T + E!` / `T + (E1, E2, ...)!`) backed by a 100% axiom-free, proof-erased capability system in [stdlib/Effect.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Effect.taut).

---

## 1. Additive Effect Type Syntax

Instead of dividing a return type by effects, Tautic **adds** capabilities to a return type with `+ ...!`:

| Syntax | Desugared Type | Meaning |
| --- | --- | --- |
| `String` | `String` | Pure computation (zero effects) |
| `Unit + ()!` | `Eff[Pure, Unit]` | Pure computation inside `Eff` |
| `Unit + Console!` | `Eff[Console, Unit]` | May only use `Console` (`printLine`, `print`, `readLine`) |
| `Unit + (Console, FileSys)!` | `Eff[EffAdd[Console, FileSys], Unit]` | May use `Console` and `FileSys` |
| `String + (Console, FileSys, Args, Fail)!` | `Eff[EffAdd[Console, ...], String]` | Full CLI + filesystem + typed failure |

---

## 2. Least-Privilege Safety (Checked at Compile Time!)

Every effect operation carries a `requires (HasEff[Cap](E))` contract that Tautic discharges automatically — and **rejects at compile time (`E066`)** if a capability is missing:

```scala
import Prelude.*
import Effect.*

// Guaranteed by its type NEVER to touch FileSys or raise Fail!
def logBanner(title: String): Unit + Console! = {
  printLine[Console]("=== " ++ title ++ " ===")
}

// Compile-time error E066: Console does NOT include FileSys!
// def illegalWrite: Bool + Console! = writeFile[Console]("secret.txt", "nope")
```

All `HasEff` and `SubRow` proofs live in `Prop` and are **completely erased to 0 bytes** during 5-language code extraction.

---

## 3. Composing Effects (`liftEff`) & Handlers (`handleFail`)

Use `liftEff` to embed a smaller effect computation into a larger effect row (its `SubRow` proof is synthesized automatically), and `handleFail` to catch and recover from `Fail`:

```scala
def readRequired(path: String): String + (FileSys, Fail)! = do {
  val opt <- readFile[EffAdd[FileSys, Fail]](path)
  opt match {
    case Option.Some(content) => pure[EffAdd[FileSys, Fail], String](content)
    case Option.None          => raise[EffAdd[FileSys, Fail], String]("Missing file: " ++ path)
  }
}

def loadWithDefault(path: String, fallback: String): String + (FileSys, Fail)! = {
  handleFail[EffAdd[FileSys, Fail], String](
    readRequired(path),
    (_: String) => pure[EffAdd[FileSys, Fail], String](fallback)
  )
}
```

---

## 4. Formal Verification with `MemFS` & Live Execution (`tautic run`)

With `runEffect` and the built-in in-memory virtual filesystem (`MemFS`), you can **formally prove** file I/O, console output, and failure recovery with **0 axioms**:

```scala
property saveAndLoadRoundTripVerified:
  runEffect[EffAdd[Console, EffAdd[FileSys, Fail]], String](
    saveAndLoadReport("out.txt", "OK-200"),
    emptyWorld
  ).outcome === Either.Right[String, String]("OK-200") = by {
  reflexivity
}
```

And execute the exact same verified program directly against real `stdin`/`stdout`/filesystem/CLI arguments:

```bash
./bin/tautic run examples/VerifiedEffects.taut --strict -- Alice
# Output:
# === Tautic Effects ===
# Hello, Alice!
```

See the full runnable example in [examples/VerifiedEffects.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEffects.taut).
