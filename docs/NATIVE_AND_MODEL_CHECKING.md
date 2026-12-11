# Batteries-Included Native Compilation, Model Checking & Sized Integers

Tautic is designed as a **self-contained, batteries-included verified programming language**: instead of bolting external model checkers, linters, and proof assistants onto an existing language, Tautic unifies everyday programming, formal verification, bounded model checking, counterexample falsification, and standalone native/JVM compilation in one coherent compiler and standard library.

---

## 1. Direct Compilation (`tautic compile`) — Zero Manual Extraction Required

While `tautic extract` remains available for embedding verified modules into existing Scala 3, TypeScript, JavaScript, Haskell, or OCaml codebases, you do **not** need manual extraction to build standalone programs in Tautic.

`tautic compile` verifies your `.taut` source through the Trusted Kernel, erases 100% of `Prop` proofs, and compiles directly to a standalone executable:

```bash
# Auto-selects native C11 binary if clang/gcc/cc/zig is installed, else standalone JDK 25 JAR
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict

# Emit standalone zero-dependency C11 source (`build/app.c`)
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend c --strict

# Compile to a standalone native machine-code binary (requires clang/gcc/cc/zig cc)
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend native --strict

# Compile directly to a standalone executable JAR targeting JDK 25
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app.jar --backend jvm --strict
```

Both the C11 native runtime (`CNativeEmitter`) and the JDK 25 standalone runtime (`NativeCompiler`) include complete `Z`/`String` primitives and the continuation-passing `AppIO` runtime (`printLine`, `readLine`, `readFile`, `writeFile`, `getArgs`).

---

## 2. Built-in Explicit-State BFS Model Checker (`#model_check`)

Formal induction proves invariants for **all** reachable states, while **bounded model checking** lets you interactively explore reachable state graphs, verify reachability (`reach`), and discover the **shortest concrete action trace** to any bug or target state.

Right inside any `.taut` file containing a `machine`, write:

```tautic
machine BatchQueue {
  state {
    pending: Z = 0z
    processed: Z = 0z
    capacity: Z = 100z
  }
  invariant {
    0z <= pending
    0z <= processed
    pending <= capacity
  }
  action enqueue(n: Z) {
    if ((0z < n) && (pending + n <= capacity)) state.copy(pending = pending + n) else state
  }
  action processOne {
    if (0z < pending) state.copy(pending = pending - 1z, processed = processed + 1z) else state
  }
}

#model_check BatchQueue
#model_check reach(BatchQueue, (q: BatchQueue) => 1z <= q.processed)
#model_check always(BatchQueue, (q: BatchQueue) => (0z <= q.pending + q.processed))
```

- `#model_check <Machine>` runs Breadth-First Search (BFS) from `<Machine>_init` across all actions and boundary parameter domains, reporting `statesExplored`, `transitionsExplored`, `maxDepthReached`, and absorbing states.
- `#model_check reach(<Machine>, pred)` finds and reports the **shortest concrete witness trace** from `_init` to a state satisfying `pred`.
- `#model_check always(<Machine>, pred)` checks `pred` across every explored reachable state; if violated, it fails with **`E092`** and outputs the **shortest counterexample trace** in both human output and `aiPayload`.

You can also run model checking from the CLI or ProofSession JSON-RPC:

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
```

---

## 3. Realistic, Decidably-Verifiable Fixed-Width Integers (`SInt8`, `SInt16`, `SInt32`, `SInt64`)

Real systems need concrete fixed-width signed and unsigned integers without sacrificing decidable verification. `stdlib/MachineInt.taut` models exact bit-width bounds over kernel `Z` using linear inequalities decided in $O(1)$ by `ZOmegaTactic` (Farkas certificates, **0 axioms**, **0-byte proof erasure**):

| Type | Alias | Range | Key Operations |
| --- | --- | --- | --- |
| `Int8` / `UInt8` | `SInt8` | `[-128, 127]` / `[0, 255]` | `s8`, `u8`, `s8ToS16` |
| `Int16` / `UInt16` | `SInt16` | `[-32768, 32767]` / `[0, 65535]` | `s16`, `u16`, `s16Add`, `s16Sub`, `s16Mul`, `s16CheckedAdd`, `s16SaturatingAdd`, `s16WrappingAdd`, `s16ToS32`, `u16ToS32` |
| `Int32` / `UInt32` | `SInt32` | `[-2^31, 2^31 - 1]` / `[0, 2^32 - 1]` | `s32`, `i32Add`, `i32CheckedAdd`, `i32SaturatingAdd`, `i32WrappingAdd`, `s32ToS64`, `s32ToS16`, `s32TryToS16` |
| `Int64` / `UInt64` | `SInt64` | `[-2^63, 2^63 - 1]` / `[0, 2^64 - 1]` | `s64`, `i64Add`, `i64WrappingAdd`, `i64ToI32`, `i64TryToI32` |

Widening (`s8ToS16`, `s16ToS32`, `s32ToS64`) is always free; narrowing (`s32ToS16`, `i64ToI32`) requires a compile-time range proof (or returns `Option` via `s32TryToS16` / `i64TryToI32`).

---

## 4. Batteries-Included Zero-Axiom Standard Library (26 Modules)

In addition to core data structures (`Nat`, `Int`, `List`, `Vec`, `Tree`, `Option`, `Queue`, `Map`, `StrMap`, `Result`, `Sorting`, `WellFounded`, `IO`, `AppIO`, `Effect`, `Web`, `Temporal`, `Verify`, `Json`, `String`, `MachineInt`), Tautic ships with practical verified utilities:

- `stdlib/Math.taut` — `absZ`, `minZ`, `maxZ`, `clampZ`, `signZ`, `powZ`, `isEvenZ` with verified order/bound specs
- `stdlib/Set.taut` — `StrSet` (`strSetEmpty`, `strSetContains`, `strSetInsert`, `strSetRemove`, `strSetUnion`, `strSetSize`) with verified membership & non-negative size specs
- `stdlib/Csv.taut` — `csvParseRow`, `csvEncodeRow`, `csvParse`, `csvEncode`
- `stdlib/Cli.taut` — `CliArgs`, `parseCliArgs`, `hasFlag`, `getOption`, `getOptionOr` for `--flag`, `--key=val`, and positional CLI arguments

See [examples/BatteriesIncludedApp.taut](../examples/BatteriesIncludedApp.taut) for a complete runnable application combining all of these features.
