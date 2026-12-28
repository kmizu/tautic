# Ownership

Native code runs without a garbage collector, so `tautic own FILE` (or `check` with `native: true`) checks that every run-time value has one owner. Proofs and types do not count, and the check is separate from `tautic check`. `tautic run` and `--backend wasm` do not need it.

- Returning a value, storing it in a constructor or passing it to a function that does so moves it. Using it afterwards is error `E120`.
- A function that only reads an argument borrows it. This is inferred. `tautic own FILE --signatures` shows `borrow`, `own`, `copy` or `once` for each argument.
- An `export` function must write the way of passing: `export def size(borrow text: String)`, `def wrap(own text: String)`, `def label(once make: BigInt => String)`. The error `E121` names a missing word, and `tautic own FILE --write` writes it.
- `BigInt`, `BigUInt`, `Bool` and small types built from them are copied automatically. For `String`, `List` and your own recursive types write `value.clone`.
- A borrowed value cannot be returned or stored. Clone it.
- A closure that gives away something it captured can run once. Clone the captured value inside the closure if it may run again.
- `Rc[A]` (`import Rc.*`) shares one immutable value: `share(x)`, `r.value`, `r.clone`.

```tautic
import Prelude.*
import BigUInt.*
import List.*

def twice(name: String): Pair[String, String] = { Pair(name.clone, name) }
def sized(xs: List[String]): Pair[List[String], BigUInt] = { Pair(xs, length(xs)) }
```

Arguments that only read run before those that move, so `Pair(xs, length(xs))` needs no clone. Prefer to reorder or borrow before adding `.clone`: each one copies the whole value.
