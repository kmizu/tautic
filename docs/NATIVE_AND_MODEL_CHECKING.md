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
java -jar build/app.jar --label=demo
```

Standalone compilation supports a parameterless `main` returning `AppIO[A]`, `Z`, `String`, `Nat`, `Bool`, or `Unit`. Use `tautic run` for `Eff` and `IO` programs. The JAR includes the Scala runtime classes and runs independently of the project classpath.

- The generated C11 file includes arbitrary-precision arithmetic for `Z` literals and intermediate values. Division rounds toward zero. A nonzero `%` remainder has the sign of the dividend, and `zMod` yields a nonnegative remainder. All three return `0z` for a zero divisor.
- String lengths, search positions, and slices count UTF-16 code units. For example, `😀` has length 2. Standard streams and text files use UTF-8 and preserve embedded NULs in content. `AppIO` supports `print`, `printLine`, `readLine`, `getArgs`, `readFile`, and `writeFile`. Failed reads return `Option.None` and failed writes return `false`.

The [shared regression suite](../src/test/scala/tautic/backend/BackendParitySuite.scala) compares stdout and file bytes with the reference runner. On Linux, run `TAUTIC_REQUIRE_NATIVE=true TAUTIC_UBSAN_CC=gcc sbt 'testOnly tautic.backend.BackendParitySuite'` to require a native compiler and include an optimized build with undefined behavior checks. These comparisons cover concrete inputs. The kernel verifies source properties, and proving the compiler correct remains open. The C runtime retains many values until process exit, so monitor memory use in long-running workloads.

---

## 2. Built-in Explicit-State BFS Model Checker (`#model_check`)

A machine's kernel-checked inductive proof covers every reachable state. The model checker uses breadth-first search to examine concrete executions within a recorded depth and set of action arguments. It can report a witness or a counterexample.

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

- `#model_check <Machine>` checks the machine invariant starting from its initial state.
- `#model_check reach(<Machine>, pred)` looks for a state satisfying `pred`.
- `#model_check always(<Machine>, pred)` looks for a state violating `pred`. Both query forms accept a `Machine => Bool` or `Machine => Prop` predicate.

| JSON `status` | Meaning |
| --- | --- |
| `checked` | Every state in the configured scope passed the safety or `always` check. |
| `witness` | A concrete trace reaches a state satisfying the predicate. |
| `counterexample` | A concrete trace reaches a violation. |
| `unreachable` | The completed search found no witness within the recorded inputs and depth. |
| `incomplete` | An unsupported input, undecidable predicate, evaluation error, or resource limit left part of the search unchecked. |

The report records the predicate, `scope`, `stopReason`, and `issues` with counts and the first occurrence. Action domains distinguish finite enumerations from samples of `Z`, `Nat`, and `String`. The scheduled tuples are the prefix of the Cartesian product in the displayed value order. Completing the requested depth is a complete bounded search. Skipping an argument tuple or dropping a newly discovered state within that depth makes the search incomplete. A concrete trace remains valid when the search has gaps. A true `shortestTrace` field establishes shortest length within the declared scope.

The source directive uses `E093` for an incomplete search and `E092` for a failed query. Diagnostics include the report in the JSON `ai` payload. Successful directive results include `report`.

`model-check` accepts `--depth` (default 5), `--max-states` (200), and `--max-argument-tuples` (8). The default query checks the invariant. Use `--reach NAME` or `--always NAME` to run a named predicate in the source file with those limits. Exit codes are 0 for `checked` or `witness`, 1 for `counterexample` or `unreachable`, and 2 for `incomplete` or input errors.

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --replay trace.json --json
```

Save the JSON array from `witnessSteps` or `violationSteps` as `trace.json`. For example, `[{"action":"enqueue","args":["1z"]},{"action":"processOne","args":[]}]` replays two steps on `BatchQueue`. Each argument is an exact string representation, including arbitrary-precision integers. The CLI checks the source declarations and runs the requested check or replay independently of embedded model-check directives. Replay evaluates the listed transitions and returns the resulting state. [ProofSession RPC](AI_PROTOCOL.md#modelcheck--modelreplay)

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
