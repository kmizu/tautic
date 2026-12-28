# Batteries-Included Native Compilation, Model Checking & Sized Integers

Tautic is designed as a **self-contained, batteries-included verified programming language**: instead of bolting external model checkers, linters, and proof assistants onto an existing language, Tautic unifies everyday programming, formal verification, bounded model checking, counterexample falsification, and standalone native/JVM compilation in one coherent compiler and standard library.

---

## 1. Direct Compilation (`tautic compile`) — Zero Manual Extraction Required

While `tautic extract` remains available for embedding verified modules into existing Scala 3, TypeScript, JavaScript, Haskell, or OCaml codebases, you do **not** need manual extraction to build standalone programs in Tautic.

`tautic compile` verifies your `.taut` source through the Trusted Kernel, erases 100% of `Prop` proofs, and compiles directly to a standalone executable:

```bash
# A native executable through LLVM
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict

# Emit standalone zero-dependency C11 source (`build/app.c`)
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend c --strict

# Compile to a native executable through C, with a garbage collector (requires clang/gcc/cc/zig cc)
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend native --strict

# Compile directly to a standalone executable JAR targeting JDK 25
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app.jar --backend jvm --strict
java -jar build/app.jar --label=demo
```

Without `--backend`, the output is LLVM if clang 15 or later is installed. Otherwise it is C if another C compiler is there, and a JAR if none is. The line `[COMPILED] backend=...` names the choice.

LLVM output needs the [ownership check](OWNERSHIP.md). If a program does not pass it, correct the reported places or use `--backend native` or `--backend jvm`, which do not need it.

`tautic toolchain install` downloads a compiler for `native` and `llvm` to `~/.tautic/toolchain` (or under `TAUTIC_HOME`), so no Visual Studio, Xcode or package manager is needed. It is [Zig](https://ziglang.org) 0.17.1 with clang 22 and the C libraries, about 100 MB to download and 410 MB on disk, checked against a fixed SHA-256 digest. Once installed it is used before any compiler on PATH; `tautic toolchain remove` deletes it.

JVM and C drivers execute both `AppIO` and the capability-indexed `Eff` from `Effect.taut`. Both support arguments, line input, file reads and writes, `printLine` and flushed `print`. Unhandled `Fail` writes to stderr and exits with code 1. The JAR bundles the Scala runtime.

The interpreter, JVM and native drivers use arbitrary-precision `BigInt`. C keeps signed 64-bit values inline and promotes larger results to decimal arithmetic. Division truncates toward zero, `%` takes the dividend's sign and `bigIntMod` is nonnegative. All three operations return zero for a zero divisor.

String length, index and slice count Unicode code points. `strLen("あ😀")` and `strIndexOf("あ😀x", "x")` return 2. `strSlice("あ😀x", 1z, 2z)` returns `"😀"`. Bounds are clamped, the upper end is exclusive and combining marks count separately. `strCodeAt(s, i)` returns the code point at `i`, or -1 when `i` is outside the text. `strFromCode(n)` returns the text of one code point, or `""` when `n` is not one (surrogates are not). C output (`--backend c`) cannot store U+0000 in a String and stops with a message if a program creates it. Recompute any offsets saved using the previous JVM UTF-16 convention. `strIsBigInt` and `strToBigInt` accept an optional sign and ASCII decimal digits after trimming characters through U+0020. Invalid input yields `false` and `0z` respectively.

C targets NUL-free UTF-8 text. Native paths and arguments on Windows still depend on the system code page. C reclaims unreachable values between effect requests and fold steps. A long pure computation can retain temporaries until the next collection point.

---

### LLVM output without a garbage collector

This is the default. It writes LLVM IR (`<out>.ll`) and builds it with clang 15 or later. The program has to pass the [ownership check](OWNERSHIP.md); otherwise the errors are reported and nothing is built.

```bash
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict
```

- Each value is freed when its owner goes out of scope. There is no garbage collector.
- A value is one 64-bit word. Integers that fit in 63 bits and constructors without fields need no memory. Larger integers use binary multi-word arithmetic.
- Functions that do not outlive their caller are kept on the stack, and tail calls run in constant stack space.
- A variable that is used for the last time gives its value away: `s ++ t` then extends `s` in place, and `x.clone` copies nothing. This needs no annotation and never changes a value that is still in use.
- A recursive call in a constructor, as in `x :: f(rest)`, runs as a loop. `map`, `filter` and `++` on lists therefore need no stack. Builds with `--debug` keep the recursion.
- `clone` on a `String` shares the text. A long part of a text, as returned by `strSlice` or `strSplitOnce`, shares it too, unless it would keep more than twice its size alive.
- Text may contain NUL. Results, effects, arguments and recursion depth otherwise match the C output.

| Program | LLVM | C output | JAR |
| --- | ---: | ---: | ---: |
| Build, map and sum a 10,000-element list, 200 times | 0.06 s, 13 MB | 1.26 s, 740 MB | 0.62 s, 185 MB |
| Tree of 300,000 inserts, loops of 3,000,000 steps, 2000! | 0.32 s, 35 MB | out of stack at 5.3 GB | 2.28 s, 608 MB |

These are medians of three runs on a 4-core Linux container, including startup.

A `main` that returns a data structure prints `<value>`. Function values take at most 8 arguments.

---

### Debug information

```bash
./bin/tautic compile src/Main.taut --backend llvm --debug -o build/app
lldb build/app -o "command script import editors/lldb/tautic_lldb.py" -o "b Main.taut:12" -o run
```

`--debug` builds without optimization and adds DWARF information: the line and column of every expression, functions under their source names, and parameters, `val`s and pattern variables. The program behaves as without `--debug`. The runtime has no line numbers, so a step does not enter it.

[tautic_lldb.py](../editors/lldb/tautic_lldb.py) shows values as in the source, such as `[User("a", 10)]`. The [VS Code extension](EDITORS.md#debugging) loads it by itself. Another debugger needs the following to show a value:

- Each variable is a structure with one 64-bit word. Its type is a typedef with the source notation, such as `List[String]`. There is also a typedef for the type of every field that can be reached from a variable.
- If the lowest bit is 1, the other bits are a signed integer or the index of a constructor without fields. Otherwise the word points to a block, described in [value.c](../src/main/resources/tautic/llvm/value.c).
- The string `taut_debug_types` holds JSON with the type parameters, constructors and fields of every data type, in the order of the constructor index.
- `0x8000000000000001` means that the value was moved out.
- Variables that the compiler made are marked as artificial.

Tail calls remove the caller from the stack trace.

---

### Recursion depth and large values

`run`, native binaries and JARs run the program's main thread on a 1 GiB reserved stack, so ordinary non-tail recursion over 100,000 elements works. The system commits only the pages that are used, and a native binary tries smaller stacks when the system refuses this size. Child tasks started by the parallel effects keep the default stack. When you build generated C yourself on POSIX, pass `-pthread`.

At run time a `BigUInt` is an integer like a `BigInt`, in `tautic run` and in all compiled output, so its size has no limit and `+`, `-`, `*`, `divBigUInt` and `modBigUInt` do not count up. Only code that you generate with `tautic extract`, the state-machine server and the model checker still use a chain of `Succ`. The same holds if a project replaces `BigUInt.taut`.

## 2. Built-in Explicit-State BFS Model Checker (`#model_check`)

A machine's kernel-checked inductive proof covers every reachable state. The model checker uses breadth-first search to examine concrete executions within a recorded depth and set of action arguments. It can report a witness or a counterexample.

Right inside any `.taut` file containing a `machine`, write:

```tautic
machine BatchQueue {
  state {
    pending: BigInt = 0z
    processed: BigInt = 0z
    capacity: BigInt = 100z
  }
  invariant {
    0z <= pending
    0z <= processed
    pending <= capacity
  }
  action enqueue(n: BigInt) {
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

The report records the predicate, `scope`, `stopReason`, and `issues` with counts and the first occurrence. Action domains distinguish finite enumerations from samples of `BigInt`, `BigUInt`, and `String`. The scheduled tuples are the prefix of the Cartesian product in the displayed value order. Completing the requested depth is a complete bounded search. Skipping an argument tuple or dropping a newly discovered state within that depth makes the search incomplete. A concrete trace remains valid when the search has gaps. A true `shortestTrace` field establishes shortest length within the declared scope.

The source directive uses `E093` for an incomplete search and `E092` for a failed query. Diagnostics include the report in the JSON `ai` payload. Successful directive results include `report`.

`model-check` accepts `--depth` (default 5), `--max-states` (200), and `--max-argument-tuples` (8). The default query checks the invariant. Use `--reach NAME` or `--always NAME` to run a named predicate in the source file with those limits. Exit codes are 0 for `checked` or `witness`, 1 for `counterexample` or `unreachable`, and 2 for `incomplete` or input errors.

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --replay trace.json --json
```

Transition checks and exhaustive searches use the graph checker via `--mode` or `--exhaustive`. These reports expose `coverage` and `pass` / `fail` / `inconclusive`. For replay, use structured steps from the bounded search above.

### Checking a transition

`#model_check step(Quota, nondecreasing)` applies the predicate to both endpoints of each explored edge, including self-loops and edges to visited states. A violation includes `violationFrom`, `violationState` and the action trace. Use a total predicate returning `Bool` or a decidable `Prop` with two state arguments for `step` and one for `always` or `reach`.

```bash
./bin/tautic model-check examples/VerifiedQuota.taut Quota --mode step --predicate nondecreasing --depth 5 --json
```

```json
{"id":1,"method":"modelCheck","params":{"machine":"Quota","mode":"step","predicate":"nondecreasing","maxDepth":5,"maxStates":200}}
```

CLI and RPC predicates refer to definitions in the loaded file. The default mode is `safety`. A `pass` applies within the depth and argument bounds. `sampledActions` lists actions with sampled inputs. Integer domains include up to 16 values prioritizing program literals, with at most 64 tuples per action. Shortest traces are relative to the explored graph.

A concrete violation or a missed reach target within the checked bounds gives `fail`. When the state cap omits reachable states, a predicate cannot be decided, or no inputs can be generated for an action, an otherwise unresolved check gives `inconclusive`. Both return `passed=false`, directive error `E092` and CLI exit 1. Inspect RPC `result.status` for the verdict. RPC `ok` describes request handling.

### Exploring the entire reachable graph

Wrap a query in `exhaustive` to remove the depth limit. Actions may take no arguments, booleans or enums with nullary constructors. Sampled domains and products larger than 64 tuples give `inconclusive`. The default 200-state cap still applies. Reaching the cap only prevents completion if a new state is omitted.

```tautic
#model_check exhaustive(Progress)
#model_check exhaustive(step(Progress, oneStep))
#model_check exhaustive(reach(Progress, complete))
```

```bash
./bin/tautic model-check examples/VerifiedCheckpoint.taut Progress --mode step --predicate oneStep --exhaustive --json
```

```json
{"id":2,"method":"modelCheck","params":{"machine":"Progress","mode":"step","predicate":"oneStep","exhaustive":true,"maxStates":200}}
```

Omit `--depth` or RPC `maxDepth` with exhaustive search. Reports distinguish `status` from `coverage`. Coverage is `exhaustive` after graph closure, `bounded` at a depth cutoff, `sampled` for sampled input domains, and `partial` for early witnesses, counterexamples or incomplete evaluation. The [checkpoint example](../examples/VerifiedCheckpoint.taut) checks all nine states and nine transitions. Its reach query succeeds after eight steps with partial coverage. Exhaustive search does not generate a kernel proof.

Save the JSON array from `witnessSteps` or `violationSteps` as `trace.json`. For example, `[{"action":"enqueue","args":["1z"]},{"action":"processOne","args":[]}]` replays two steps on `BatchQueue`. Each argument is an exact string representation, including arbitrary-precision integers. The CLI checks the source declarations and runs the requested check or replay independently of embedded model-check directives. Replay evaluates the listed transitions and returns the resulting state. [ProofSession RPC](AI_PROTOCOL.md#modelcheck--modelreplay)

---

## 3. Realistic, Decidably-Verifiable Fixed-Width Integers (`SInt8`, `SInt16`, `SInt32`, `SInt64`)

Real systems need concrete fixed-width signed and unsigned integers without sacrificing decidable verification. `stdlib/MachineInt.taut` models exact bit-width bounds over kernel `BigInt` using linear inequalities decided in $O(1)$ by `ZOmegaTactic` (Farkas certificates, **0 axioms**, **0-byte proof erasure**):

| Type | Alias | Range | Key Operations |
| --- | --- | --- | --- |
| `Int8` / `UInt8` | `SInt8` | `[-128, 127]` / `[0, 255]` | `s8`, `u8`, `s8ToS16` |
| `Int16` / `UInt16` | `SInt16` | `[-32768, 32767]` / `[0, 65535]` | `s16`, `u16`, `s16Add`, `s16Sub`, `s16Mul`, `s16CheckedAdd`, `s16SaturatingAdd`, `s16WrappingAdd`, `s16ToS32`, `u16ToS32` |
| `Int32` / `UInt32` | `SInt32` | `[-2^31, 2^31 - 1]` / `[0, 2^32 - 1]` | `s32`, `i32Add`, `i32CheckedAdd`, `i32SaturatingAdd`, `i32WrappingAdd`, `s32ToS64`, `s32ToS16`, `s32TryToS16` |
| `Int64` / `UInt64` | `SInt64` | `[-2^63, 2^63 - 1]` / `[0, 2^64 - 1]` | `s64`, `i64Add`, `i64WrappingAdd`, `i64ToI32`, `i64TryToI32` |

Widening (`s8ToS16`, `s16ToS32`, `s32ToS64`) is always free; narrowing (`s32ToS16`, `i64ToI32`) requires a compile-time range proof (or returns `Option` via `s32TryToS16` / `i64TryToI32`).

---

## 4. Batteries-Included Zero-Axiom Standard Library (26 Modules)

In addition to core data structures (`BigUInt`, `Int`, `List`, `Vec`, `Tree`, `Option`, `Queue`, `Map`, `StrMap`, `Result`, `Sorting`, `WellFounded`, `IO`, `AppIO`, `Effect`, `Web`, `Temporal`, `Verify`, `Json`, `String`, `MachineInt`), Tautic ships with practical verified utilities:

- `stdlib/Math.taut` — `absBigInt`, `minBigInt`, `maxBigInt`, `clampBigInt`, `signBigInt`, `powBigInt`, `isEvenBigInt` with verified order/bound specs
- `stdlib/Set.taut` — `StrSet` (`strSetEmpty`, `strSetContains`, `strSetInsert`, `strSetRemove`, `strSetUnion`, `strSetSize`) with verified membership & non-negative size specs
- `stdlib/Csv.taut` — `csvParseRow`, `csvEncodeRow`, `csvParse`, `csvEncode`
- `stdlib/Cli.taut` — `CliArgs`, `parseCliArgs`, `hasFlag`, `getOption`, `getOptionOr` for `--flag`, `--key=val`, and positional CLI arguments

See [examples/BatteriesIncludedApp.taut](../examples/BatteriesIncludedApp.taut) for a complete runnable application combining all of these features.
