# Errors and their usual fix

`check` lists every independent error. A declaration that uses a broken one is skipped, so fix the first errors and check again.

| Code | Meaning | Fix |
|---|---|---|
| `P082` | `def` body without braces | `= { ... }`, also around `do { ... }` |
| `P001`, `P012` | Unexpected token | Often `if` without `else`, `return`, `var` or a tuple type |
| `E002` | Module not found | `search` without a query lists the modules |
| `E040` | A value where a type or a proposition is needed | Write the claim, such as `f(x) === y`. A `Bool` is a claim by itself |
| `E042` | Type mismatch | `bigUIntToBigInt(n)` for a `BigUInt` where a `BigInt` is needed. Check `==` (`Bool`) against `===` |
| `E061` | Unknown name | Import the module that the hint names, move the definition above its use, or `search` for it |
| `E063` | No such field or method | Import the module that the hint names, or `search` for a function that takes the type |
| `E078` | `@method` does not fit its function | `@method(map)` if the first parameter is the value before the dot, else `@method(map, parameter)` |
| `E066` | A `requires` is not provable at the call | Add the same `requires`, or test with `if` in a function that returns `Option` |
| `E069` | An `ensures` is not provable | Check the statement with `prove`, or add `by { ... }` after it |
| `E081` | A type argument is unknown | Write it: `[]` as `List.Nil[String]`, `f[BigInt](x)` |
| `E090` | The statement is false | Read the counterexample. Change the code or the statement |
| `E120` | Value used after it moved | See `ownership` |
| `E121` | A parameter of an `export` function has no written way of passing | Write the suggested `borrow`, `own` or `once` before the name |
| `E122` | A call left out a `using` value and none is in scope | Name it: `f(using sum)(x)`, or add `(using Name[A])` to the calling function |
| `E125` | The number of `using` values is wrong | Write one value for each `using` parameter |
| `E034` | Checking computes too much | Prove a general fact by induction. Do not `refl` a huge value |
| `K001` | Two files of the project declare the name, or it is a core type such as `BigUInt` or `List` | Rename it |
| `K006` | A type occurs in the argument of its own function field, or inside a type that uses its parameter that way | Return the type instead of taking it. `List[T]`, `Option[T]` and `Pair` are fine |
| `K037` | Types in one `mutual` block have different type parameters | Give every type the same parameters |
| `K020` | Recursion not seen to end | Recurse on a part from `match`, or add `termination_by { measure }` with `import WellFounded.*` |
| `K025` | A program inspects a proof | Use `Either` for `or`, `Subset` for `exists` |
| `K026`, `E071` | A `match` misses a case | Add it, or `case _ => ...` |
| `K031` | A total definition uses a `partial def` | Make it total, or keep the caller partial |
| `E131` | The project needs a newer Tautic | Update Tautic, or lower `tautic` in `tautic.toml` |
| `W002` | A former name of the library, such as `Nat` (warning) | Write the name in the message, such as `BigUInt` |
| `W001` | No value reaches this `case` (warning) | Remove it, or move it above the case that takes its values |
| `E130` | A package is unknown, missing or changed | Follow the message, usually `tautic fetch`. `tautic add` needs the network |
| `T010` | `refl` sides differ | `simp`, `omega` or induction. For variables, `refl` is rarely enough |
| `T015` | Nothing to rewrite | `simp` or `unfold(f)` first, or `rewriteRev` |
| `T030` | `verify` gave up | The message shows the case that is left. State what it needs as a property above. See `proofs` |
| `T061` | `arith` used on something else than an equality of `BigUInt` or `BigInt` | `omega` for inequalities |
