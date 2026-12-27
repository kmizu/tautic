# Examples by topic

Every program here is checked with zero axioms on each build. Run one from a checkout of the repository:

```bash
tautic run examples/BeginnerTour.taut --strict
tautic check examples/VerifiedSort.taut --strict
```

`run` needs a `main`. Use `check` for files that contain only definitions and proofs. The [Playground](https://kmizu.github.io/tautic/playground/) opens examples in the browser.

## First steps

| Example | What it shows |
| --- | --- |
| [BeginnerTour](../examples/BeginnerTour.taut) | The programs of the [beginner's tour](TUTORIAL.md) |
| [HelloProof](../examples/HelloProof.taut) | A function and its first proof |
| [ScalaStyle](../examples/ScalaStyle.taut) | List literals and trailing lambdas |
| [Showcase](../examples/Showcase.taut) | A short overview of the language |
| [Logic](../examples/Logic.taut), [Symbols](../examples/Symbols.taut) | Prefix, infix and symbolic operators with alphabetic aliases |

## Proofs

| Example | What it shows |
| --- | --- |
| [ProofValues](../examples/ProofValues.taut) | Building and matching proofs of `A and B` and `A or B` |
| [TacticFreeProofs](../examples/TacticFreeProofs.taut) | Short proofs without tactics |
| [TacticGallery](../examples/TacticGallery.taut) | One worked example per tactic |
| [PracticalProving](../examples/PracticalProving.taut), [AdvancedRecursion](../examples/AdvancedRecursion.taut) | Larger proofs and well-founded recursion |
| [SafeVec](../examples/SafeVec.taut) | Vectors that carry their length, with a `head` that cannot fail |
| [VerifiedSort](../examples/VerifiedSort.taut) | A sort that is proved correct and can be extracted |
| [VerifiedContracts](../examples/VerifiedContracts.taut), [VerifiedMachineInt](../examples/VerifiedMachineInt.taut) | Contracts and fixed-width integers |
| [BinaryField](../examples/BinaryField.taut), [Mathematics](../examples/Mathematics.taut) | [Mathematics for Lean users](MATHEMATICS.md) |

## Command-line programs and data

| Example | What it shows |
| --- | --- |
| [HelloApp](../examples/HelloApp.taut), [BatteriesIncludedApp](../examples/BatteriesIncludedApp.taut) | Programs that compile to a native executable or a JAR |
| [SalesReport](../examples/SalesReport.taut), [StockCheck](../examples/StockCheck.taut) | Data processing with test scenarios and the [data library](DATA_LIBRARY.md) |
| [SqliteNotes](../examples/SqliteNotes.taut) | A database through the [C library](C_FUNCTIONS.md) SQLite |
| [NoteServer](../examples/NoteServer.taut) | An [HTTP server](DATA_LIBRARY.md#http-servers-and-clients) that compiles to a native executable |
| [SimulatedNote](../examples/SimulatedNote.taut) | A program that uses the clock and a file, proved in a [simulated computer](EFFECTS.md#simulating-a-whole-computer) |
| [ReleaseCheck](../examples/ReleaseCheck.taut) | A script that runs other programs, with proofs in a simulated computer that it does not publish when the tests fail |
| [VerifiedNote](../examples/VerifiedNote.taut) | A file write that handles a refused write |
| [VerifiedQuota](../examples/VerifiedQuota.taut) | A quota proved never to be exceeded, with a [model check](NATIVE_AND_MODEL_CHECKING.md) and file output |
| [StreamSum](../examples/StreamSum.taut), [VerifiedCheckpoint](../examples/VerifiedCheckpoint.taut) | Reading line by line, and resuming after an interruption |

## Effects, parallelism and ownership

| Example | What it shows |
| --- | --- |
| [QuickEffects](../examples/QuickEffects.taut), [VerifiedEffects](../examples/VerifiedEffects.taut), [VerifiedIO](../examples/VerifiedIO.taut) | [Effects](EFFECTS.md), inferred or declared, and proofs about them |
| [QuickTasks](../examples/QuickTasks.taut), [QuickStreams](../examples/QuickStreams.taut), [AsyncStreams](../examples/AsyncStreams.taut) | Parallel jobs, sequential steps and streams |
| [QuickOwnership](../examples/QuickOwnership.taut), [GenericOwnership](../examples/GenericOwnership.taut), [MultiOwnership](../examples/MultiOwnership.taut) | `own` and `borrow` parameters |
| [OwnedFiles](../examples/OwnedFiles.taut), [CheckedCopies](../examples/CheckedCopies.taut) | Tasks that may not touch the same file at the same time |
| [ParallelRead](../examples/ParallelRead.taut), [ParallelCommit](../examples/ParallelCommit.taut), [ParallelEffects](../examples/ParallelEffects.taut), [EarlyYield](../examples/EarlyYield.taut) | Child tasks that read, write and stop early |
| [NestedWorkers](../examples/NestedWorkers.taut), [LogPeaks](../examples/LogPeaks.taut), [ShardAudit](../examples/ShardAudit.taut), [PrivateMemory](../examples/PrivateMemory.taut) | Nested groups, shared workers and private mutable arrays |
| [ConcurrentCounter](../examples/ConcurrentCounter.taut), [ScopeLifecycle](../examples/ScopeLifecycle.taut) | Two processes that update one counter, and a model of cleanup |

## Applications

| Example | What it shows |
| --- | --- |
| [Sales server](../examples/sales-server/README.md) | A project that imports CSV and answers over HTTP, with a proof that its totals are complete |
| [Site watch](../examples/site-watch/README.md) | A project that checks web sites over HTTPS, stores the results in SQLite and sends signed notices, with a proof that no notice is missing or repeated |
| [Private tasks](../examples/private-tasks/README.md) | A web service with registration, sessions and SQLite, with a proof that users reach only their own tasks |
| [Key-value server](../examples/key-value-server/README.md) | A server for clients of Redis that keeps lists, tables and expiry times, and survives being killed |
| [VerifiedWebApp](../examples/VerifiedWebApp.taut), [VerifiedTaskTrackerApp](../examples/VerifiedTaskTrackerApp.taut) | [Web applications](WEB_APPS.md) served with `tautic serve-web` |
| [VerifiedBookingApp](../examples/VerifiedBookingApp.taut) | Bookings and payments that survive retries, split over [Core](../examples/BookingCore.taut), [Replay](../examples/BookingReplay.taut), [Accounting](../examples/BookingAccounting.taut) and [Payments](../examples/BookingPayments.taut) |
| [VerifiedEcommerceApp](../examples/VerifiedEcommerceApp.taut), [VerifiedEscrowApp](../examples/VerifiedEscrowApp.taut), [VerifiedPayroll](../examples/VerifiedPayroll.taut) | Business rules with proofs |
| [AiNativeShowcase](../examples/AiNativeShowcase.taut) | [Features for AI agents](AI_NATIVE.md) |
