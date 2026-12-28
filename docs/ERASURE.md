# Proof Erasure

Tautic separates **computational data (`Type`)** from **logical evidence (`Prop`)**. The Trusted Kernel lets a program take apart a proof only when that cannot influence a run-time result. `tautic compile` can therefore remove every `Prop` value without changing what the program does.

## What Stays and What Is Erased

| Tautic construct | Sort | In the compiled program |
|---|---|---|
| `BigUInt`, `BigInt` | `Type` | Kept as integers of any size |
| `enum List[A]: Type`, `case class Queue[A](...)` | `Type` | Kept as data |
| `def insertionSort`, `def enqueue`, `def vecHead` | `Type` | Kept as functions |
| `enum Eq`, `enum Le`, `enum Acc`, `enum And`, `enum Or`, `enum False` | `Prop` | **Erased** |
| `property insertionSortIsSorted`, `property countInsertionSort` | `Prop` | **Erased** after the kernel has checked it |
| `requires` and `ensures` | `Prop` | **Erased**. The function keeps its ordinary parameters |
| `Subset.Mk(value, proof)` (`proof: P(value)`) | `Type` with a `Prop` field | Only `value` stays |
| Impossible indexed match branch (e.g. `Vec.Nil` in `vecHead`) | Unreachable | Never runs |

For example, `sortVerified` in `stdlib/Sorting.taut` returns the sorted list together with a proof that it is sorted and has the same elements as the input:

```scala
def sortVerified(items: List[BigUInt]):
  Subset[List[BigUInt], (output: List[BigUInt]) => IsSortedPermutation(items, output)]
```

The compiled function sorts the list and returns it. No part of the proof is computed or stored.

## Compile a Verified Program

```bash
tautic compile examples/BeginnerTour.taut -o build/tour --strict
./build/tour
```

The result is a native executable, and `--backend wasm` makes WebAssembly instead. See [Native Compilation](NATIVE_AND_MODEL_CHECKING.md) for both and [Call C functions](C_FUNCTIONS.md) to use existing libraries.

- `--strict` stops if any `sorry` or `axiom` is used, directly or through an import.
- `--total` also stops on any `partial def`.
- `--json` prints the result for tools.
- [`@noextract`](REFERENCE.md) leaves a definition out of the compiled program.
