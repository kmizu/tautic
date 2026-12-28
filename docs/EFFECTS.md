# Effect types and capabilities

`Eff[Console, String]` describes a console operation returning a string. The expected effect row allows calls such as `readLine()` inside a `do` block.

```tautic
import Effect.*

def main: Eff[Console, String] = {
  do {
    name <- readLine()
    if (name == "") yield "empty"
    val message = "Hello " + name
    printLine(message)
    yield message
  }
}
```

[QuickEffects](../examples/QuickEffects.taut) verifies that empty input produces no output. See the [language guide](LANGUAGE.md) for task groups and private arrays.

---

## 1. Additive Effect Type Syntax

The additive spelling `T + E!` remains available alongside `Eff[E, T]`. Both forms use the same capability checks.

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
def logBanner(title: String): Eff[Console, Unit] = {
  printLine[Console]("=== " + title + " ===")
}

// Compile-time error E066: Console does NOT include FileSys!
// def illegalWrite: Bool + Console! = { writeFile[Console]("secret.txt", "nope") }
```

All `HasEff` and `SubRow` proofs live in `Prop` and are **completely erased to 0 bytes** during 5-language code extraction.

---

## 3. Composing Effects (`liftEff`) & Handlers (`handleFail`)

Use `liftEff` to embed a smaller effect computation into a larger effect row (its `SubRow` proof is synthesized automatically), and `handleFail` to catch and recover from `Fail`:

```scala
def readRequired(path: String): String + (FileSys, Fail)! = {
  do {
    val opt <- readFile[EffAdd[FileSys, Fail]](path)
    opt match {
      case Option.Some(content) => pure[EffAdd[FileSys, Fail], String](content)
      case Option.None          => raise[EffAdd[FileSys, Fail], String]("Missing file: " ++ path)
    }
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

## 5. Proving outcomes for all host replies

`writeChecked[E](path, text)` requires both `FileSys` and `Fail`. A negative acknowledgement raises `Write failed: <path>` before the next command runs. Use `handleFail` to recover or leave the failure unhandled to exit with status 1.

`effWP[E, A](program, success, failure)` is a proposition. It requires `success(value)` for each normal result and `failure(message)` for each unhandled error. It quantifies over every possible input line, argument list, file read result and write acknowledgement. It makes no assumption that a read following a write will return the same data. [VerifiedQuota](../examples/VerifiedQuota.taut) uses the generated preservation theorem in the successful branch of `saveContract`.

- `effWPBind` lets the continuation's precondition serve as the first computation's success condition.
- `effWPSound` proves that every simulated result satisfies the stated outcome conditions whenever the program meets its precondition.
- `runEffectWith(program, world, canRead, canWrite)` accepts two pure functions from paths to booleans. A denied read returns `None`. A denied write returns `false` and leaves the simulated files unchanged. `runEffect` permits both operations. Simulation accumulates output in reverse and restores order once, taking linear list work.

These proofs cover Tautic's effect tree and simulation. Actual writes can fail partway through, and the simulated output records one string per print operation without distinguishing newlines. The [backend tests](../src/test/scala/tautic/backend/CompiledEffectsSuite.scala) check real I/O separately.

## 6. Resuming from an atomic checkpoint

`replaceFile[E](path, text)` requires `FileSys`. It stages the contents in a sibling file and publishes the closed file with an atomic replacement. It returns a boolean. `replaceChecked[E]` also requires `Fail` and raises `Replace failed: <path>` on failure. Neither operation falls back to truncating the destination.

The [checkpoint example](../examples/VerifiedCheckpoint.taut) uses an explicit `reset` to create or overwrite a checkpoint. Use a dedicated path. Omit `reset` to advance one stage, up to stage 8. An unreadable or invalid checkpoint stops the program before publication.

```bash
./bin/tautic compile examples/VerifiedCheckpoint.taut --backend jvm --strict -o target/checkpoint.jar
java -jar target/checkpoint.jar target/demo.stage reset
java -jar target/checkpoint.jar target/demo.stage
```

Use a trusted, existing local directory and a single writer. The host uses JVM `ATOMIC_MOVE`, Windows `MoveFileExA` or POSIX `rename`. Replacement changes file identity and may change permissions. It does not provide power-loss durability or coordinate concurrent writers. Abnormal termination can leave temporary files behind.

Simulation uses `canWrite` for the replacement decision. `replaceRejected` proves that denial leaves the simulated world unchanged. Custom `RuntimeHost` implementations must explicitly supply `replaceFile`, which otherwise returns false.

## Requests to the system

These operations exist in `Effect.taut` and, without the type argument, in `AppIO.taut`:

| Operation | Capability | Result |
|---|---|---|
| `readInput[E]()` | `Console` | `Option[String]`: the next line, or None at the end of input. `readLine` returns an empty string there, like for a blank line. |
| `printError[E](text)` | `Console` | Writes a line to standard error. |
| `setExitCode[E](code)` | `Process` | The exit status when the program ends normally. Returns `false` if `code` is not from 0 to 255. |
| `failWith(text)`, only in `AppIO.taut` | | Writes a line to standard error and makes the exit status 1. The program goes on. |
| `getEnv[E](name)` | `Process` | `Option[String]` |
| `currentMillis[E]()` | `Process` | Milliseconds since the start of 1970 in UTC |
| `appendFile[E](path, text)` | `FileSys` | Adds text to the end of a file. Creates the file and its directories if needed. |
| `deleteFile[E](path)` | `FileSys` | Deletes a file or an empty directory. |
| `listFiles[E](path)` | `FileSys` | `Option[List[String]]`: the names in a directory, sorted |
| `readBytes[E](path)` | `FileSys` | `Option[Bytes]`: the content of a file that need not be text |
| `foldFile[E, S](path, state, step)` | `FileSys` | `Option[S]`: combines the lines of a file of any size. [Details](#folding-a-file-of-any-size) |
| `writeBytes[E](path, bytes)` | `FileSys` | Replaces the content of a file. Creates the file and its directories if needed. |
| `appendBytes[E](path, bytes)` | `FileSys` | The same as `appendFile` for bytes |
| `moveFile[E](from, to)` | `FileSys` | Renames a file. Replaces a file that is already at `to`, in one step. |
| `syncFile[E](path)` | `FileSys` | Returns when the content of the file is on the disk, so that a power failure does not lose it |
| `randomBytes[E](count)` | `Process` | `Option[Bytes]`: up to 65536 unpredictable bytes, fit for keys |

```tautic
import Prelude.*
import AppIO.*

partial def countLines(n: BigInt): AppIO[BigInt] = {
  do {
    val line <- readInput
    line match {
      case Option.None => pure[BigInt](n)
      case Option.Some(_) => countLines(n + 1z)
    }
  }
}

partial def main: AppIO[Unit] = {
  do {
    val n <- countLines(0z)
    if (n == 0z) {
      do {
        printError("no input")
        val _ <- setExitCode(1z)
        pure[Unit](Unit.Mk)
      }
    } else printLine(bigIntToString(n))
  }
}
```

A loop without a known end needs no `partial def` if it uses `loopIO(state, step)`. `step` gets the state and returns an action with `Option.Some(next)` to go on, or `Option.None` to stop. The loop ends after at most 2^62 steps, so `--total` accepts it, and no program lives long enough to reach that limit. For `AppIO`, `loopUntil(state, step)` also gives back the last state. Its `step` returns `LoopStep.Again(next)` or `LoopStep.Done(last)`.

They work in `tautic run`, LLVM output and JARs. `tautic compile` refuses a program that uses them with `--backend native`, `c` or `wasm`. In proofs, `effWP` covers every possible reply. `runEffect` knows no environment variables, clock or directories. Use [a simulated computer](#simulating-a-whole-computer) for programs that need them.

Functions of C libraries are operations too. See [Calling C functions](C_FUNCTIONS.md).

### Folding a file of any size

`foldFile(path, state, step)` passes the lines of a file to `step`, one after the other, with a state of any type, such as a dictionary, a number or a record. It keeps only about 256 KB of the file and the longest line in memory.

```tautic
import Prelude.*
import List.*
import Dict.*
import AppIO.*

def tally(own seen: Dict[BigInt], own line: String): Option[Dict[BigInt]] = {
  Option.Some(dictUpdate(seen, line, 1z, (n: BigInt) => n + 1))
}
def main: AppIO[Unit] = {
  do {
    val found <- foldFile("words.txt", dictEmpty[BigInt], (seen: Dict[BigInt]) => (line: String) => tally(seen, line))
    printLine(found match {
      case Option.None => "cannot read words.txt"
      case Option.Some(counts) => bigIntToString(dictSize(counts))
    })
  }
}
```

- `step` returns `Some` with the next state, or `None` to stop. The result is `None` if `step` stops, or if the file cannot be read or is not UTF-8 without NUL.
- Lines end with LF or CRLF. The last line may have no end.
- The file is opened again for each part, so another program must not change it meanwhile.
- `foldLines` works the same way for a state that is a `String`. It opens the file once, and `runEffect` can simulate it.

## Running other programs

`RunCommand.taut` runs programs from `AppIO`. `RunCommandEffect.taut` does the same from `Eff`, with the capability `Execute`. Another program can do everything that the user can, so the other capabilities do not limit a function that has `Execute`.

```tautic
import Prelude.*
import List.*
import String.*
import Result.*
import Bytes.*
import Command.*
import RunCommand.*
import AppIO.*

def main: AppIO[Unit] = {
  do {
    val version <- runText("git", ["--version"])
    printLine(version match {
      case Result.Ok(text) => strTrim(text)
      case Result.Err(reason) => reason
    })
    val sorted <- runCommand(command("sort", ["-r"]).copy(input = textBytes("a\nb\n"), timeout = 5000))
    sorted match {
      case Result.Ok(done) => printLine(s"exit code ${done.code}, ${bytesSize(done.output)} bytes")
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

`runText(program, args)` gives the output as text, and an exit code other than 0 is a failure. `runCommand(command)` gives a `CommandResult` with `code`, `output` and `errors`. Change what a command needs with `copy`:

| Field | Meaning |
|---|---|
| `program`, `args` | A path, or a name to look for in `PATH`, and its arguments |
| `input` | The bytes for its standard input. It never reads from the terminal. |
| `env` | Variables to set, as `Pair.Mk(name, value)`. The others stay as they are. |
| `directory` | Where it runs. Use absolute paths together with this. |
| `timeout` | The longest time in milliseconds. After it, the program is stopped, but not the programs that it started. |

- No shell takes part. A space, a quotation mark or a `*` in an argument has no special meaning, so text from a user cannot become another command. For a pipe, run the shell: `command("sh", ["-c", "ls | wc -l"])`.
- A failure is one of `not found`, `denied`, `no directory`, `timeout`, `invalid`, `unavailable` and `failed`. [Command.taut](../stdlib/Command.taut) explains them.
- On Windows, `.bat` and `.cmd` files are `invalid`, because `cmd.exe` would read their arguments as commands.
- `tautic run`, LLVM output and JARs support this.

[ReleaseCheck](../examples/ReleaseCheck.taut) is a script with proofs about the commands that it runs in simulated computers.

## TCP connections

`Net.taut` has the operations for `AppIO`. `NetEffect.taut` has the same ones for `Eff`, where they need the capability `Network`. A program imports one of the two, and `Bytes.taut` for the data.

| Operation | Result |
|---|---|
| `netConnect(host, port, timeout)` | `Connection`. `host` is a name or a numeric address. |
| `netDial(host, port, secure, roots, timeout)` | `Connection`, at once. The system connects in the background, and also starts TLS if `secure` is true. An empty `roots` trusts the authorities of this computer. |
| `netDialed(connection)` | The `Connection` with its `peer`, when `netReady` has reported it in `writing`. Before that, the error is `pending`. After another error, the connection is closed. |
| `netListen(host, port)` | `Listener`. `"127.0.0.1"` accepts programs on the same computer and `"0.0.0.0"` accepts everybody. The port 0 picks a free one, which is in `listener.port`. |
| `netAccept(listener, timeout)` | The next `Connection`. `connection.peer` is the address of the other side. |
| `netRead(connection, limit, timeout)` | `Bytes`: what has arrived, at most `limit` bytes. It is empty when the other side has sent everything. |
| `netWrite(connection, bytes, timeout)` | `Unit`, after all the bytes were handed to the system |
| `netWriteSome(connection, bytes)` | `BigInt`: how many bytes were sent without waiting |
| `netReady(reading, writing, timeout)` | `List[BigInt]`: the sockets that can be used without waiting, among two lists of `connection.socket` and `listener.socket` |
| `netStartTls(connection, host, timeout)` | `Unit`, after the connection became private. See [TLS](#tls). |
| `netServeTls(listener, certificate, key)` | `Unit`. The connections accepted after this are private. See [TLS](#tls). |
| `netClose(connection)`, `netStop(listener)` | No result |

A timeout is in milliseconds, and 0 sets no limit. Every result is a `Result[String, ...]` whose error is one of these texts on every system: `timeout`, `refused`, `unknown host`, `unreachable`, `in use`, `denied`, `closed`, `invalid`, `untrusted`, `unavailable`, `failed`. [Sockets.taut](../stdlib/Sockets.taut) explains them.

Use `netDial` to open many connections at the same time. `httpSendAll` of [HttpClient](DATA_LIBRARY.md#http-servers-and-clients) is built on it.

[EchoServer](../examples/EchoServer.taut) serves many connections at a time with `netReady` and `loopIO`. To test a server without a network, [simulate it](#simulating-a-whole-computer).

### TLS

`netStartTls` turns a connection from `netConnect` into a private one. After it, `netRead`, `netWrite`, `netWriteSome` and `netReady` work as before, and everything they send and receive is encrypted.

```tautic
do {
  val opened <- netConnect("example.com", 443, 5000)
  opened match {
    case Result.Ok(connection) => do {
      val secured <- netStartTls(connection, "example.com", 5000)
      printLine(secured match {
        case Result.Ok(_) => "The connection is private."
        case Result.Err(reason) => reason
      })
      netClose(connection)
    }
    case Result.Err(reason) => printLine(reason)
  }
}
```

- The certificate of the server has to be valid for `host` and come from an authority that the computer trusts. If not, the result is `untrusted`. There is no way to turn this check off.
- `netStartTlsWith(connection, host, roots, timeout)` is for a server with a private authority. `roots` is a PEM text with the only certificates to trust.
- After a failure, close the connection.
- An end of the connection that the server did not announce gives `closed` and not an empty `Bytes`, because somebody else can have cut the connection.
- A program can start TLS in the middle of a conversation, as the protocols of databases and mail servers need.

Programs use the TLS of the system, so its updates also protect them. TLS 1.2 is the oldest version.

| Program | Library | Trusted authorities |
|---|---|---|
| LLVM on Linux | OpenSSL 3 or 1.1, which most systems have. Without it, the result is `unavailable`. | Those of OpenSSL |
| LLVM on macOS | Secure Transport, up to TLS 1.2 | Those of the system |
| LLVM on Windows | Schannel | Those of the system |
| JAR and `tautic run` | Java | Those of Java |

A server calls `netServeTls` once, after `netListen`:

```tautic
val private <- netServeTls(listener, certificate, key)
```

- `certificate` is a PEM text with the certificate of the server and then those between it and an authority, which is what Let's Encrypt calls `fullchain.pem`. `key` is one with the private key, without a password, that begins with `-----BEGIN PRIVATE KEY-----`. If they are wrong or do not belong together, the result is `invalid`.
- To renew a certificate, call it again. Connections that are open stay so. After `invalid`, the old certificate stays in use.
- A slow or silent client does not hold up the others. The client and the server agree on the keys while `netReady` or `netRead` wait for the first bytes. A client that does not know TLS makes the first `netRead` fail.
- LLVM programs on Windows keep the key in the key store of the user while they need it, because the TLS of Windows runs in another process. It is removed when the program ends, but not if the program is killed. They also add the certificates between that of the server and the authority to the store for intermediate certificates, where they stay. An account without a profile gets `unavailable`.
- LLVM programs on macOS join the certificate and the key with a function that Apple does not document. If a later macOS lacks it, the result is `unavailable`.

## Simulating a whole computer

A simulated computer has files, a clock, environment variables and connections. A whole program runs in it, also a server, and the result is a value. `simulateApp(program, world)` in `SimulateApp.taut` runs `AppIO` programs and `simulateEffect[E, A](program, world)` in `SimulateEffect.taut` runs `Eff` programs.

```scala
import Prelude.*
import List.*
import String.*
import Option.*
import Result.*
import Bytes.*
import Simulation.*
import SimulateApp.*
import AppIO.*

def note: AppIO[Unit] = {
  do {
    val at <- currentMillis
    val home <- getEnv("HOME")
    val ok <- appendFile("log.txt", s"${at} ${getOrElse(home, "?")}\n")
    if (ok) printLine("saved") else printError("cannot write")
  }
}

// A computer that exists only here. Everything that is not named is empty.
def desk: SimWorld = { simWorld.copy(clock = 1000, env = [Pair.Mk("HOME", "/me")]) }

property noteIsSaved: simFile(simulateApp(note, desk).world, "log.txt") === Option.Some("1000 /me\n") = by { refl }
property refusalIsReported: simulateApp(note, desk.copy(denied = ["log.txt"])).world.stderr === "cannot write\n" = by { refl }
```

Start with `simWorld` and change what matters with `copy`:

| Field | Meaning |
|---|---|
| `args`, `stdin`, `env`, `clock` | What the program finds |
| `files`, `denied` | Files with their text, and files that cannot be changed |
| `clients` | `simClient(port, text)` connects to a port on which the program listens |
| `programs` | `simProgram(name, output, code)` is another program with a fixed result. `SimProgram` takes a function from its arguments and its input. |
| `peers` | `simPeer(host, port, text)` is another computer with a fixed answer. `SimPeer` takes a function from what it received to what it sends. |

The result has the `end` of the program and the `world` after it, with `stdout`, `stderr`, `exitCode` and the files. `simFile(world, path)` gives one file, `world.ran` the commands that ran, and `simSent(world.closed)` what the program sent on each connection. A server ends with `SimEnd.Waits` once every client was served.

The same start always gives the same result. The clock moves only when the program waits, clients connect one after the other, and random bytes are 0, 1, 2 and so on. While a program with an unfinished answer waits for only 1 millisecond at a time, the next client waits too, for at most 1,000 of these. There are no C functions and no TLS, and files contain text. Only scenario tests can use [SQLite](DATA_LIBRARY.md#sqlite).

`simulationKeepsOutcome` proves that what `effWP` promises for every computer holds in each simulated one. A simulation is one run, so it does not replace a proof about all inputs. [Scenario tests](TOOLING.md#scenario-tests-development-cli) use the same rules from a JSON file.

## Streaming and cooperative updates

`foldLines[E](path, seed, step)` requires `FileSys`. Each call to `step: String => String => Option[String]` receives the accumulator and the next line. `Some` continues, `None` cancels. The runtime closes the reader before the continuation runs. Cancellation and read failures both return `None`. An empty file returns `Some(seed)`. Use NUL-free UTF-8 with LF or CRLF. The final line can be unterminated. Memory depends on the longest line and the accumulator. See [StreamSum](../examples/StreamSum.taut).

The virtual reader has a 128-line budget per fold. It returns `None` if the budget runs out with text remaining. Use `simulateBounded` with a final `BigUInt` argument to set a different limit. `effWPBoundedSound` covers every budget. The runtime has no such line limit.

`compareReplace[E](path, expected, content)` requires `FileSys`. The runtime locks a persistent sibling `path.tautic.lock` while comparing the existing contents with `expected` and publishing the replacement. `Some(true)` confirms publication, `Some(false)` signals a conflict and `None` signals a lock or I/O error. Custom hosts must opt in to both operations. The defaults return `None`.

[ConcurrentCounter](../examples/ConcurrentCounter.taut) uses the counter as a monotonic generation. Two writers each increment once, so the losing writer needs at most one reread and retry. Include a unique generation if the payload can revert to an earlier value. Every writer must use this operation on the same trusted local path. Closing the handle releases the lock. Leave the empty lock file in place so writers keep locking the same file. Ordinary writes, aliases, network filesystems and crash durability are outside this guarantee.

## Scoped parallel input

`readBoth[E](left, right)` requires `Async` and `FileSys`. It runs two regular-file reads on separate workers and returns `Option[Pair[String, String]]` in argument order. A read failure requests sibling cancellation. The caller resumes only after both workers terminate. Use NUL-free UTF-8. Both files are buffered in memory and do not form an atomic snapshot. Cancellation is cooperative and cannot guarantee a deadline for an OS call. Custom hosts must implement `readBoth` or the result is `None`.

[Scope.taut](../stdlib/Scope.taut) encodes registration and join as an indexed plan. `First` accepts an idle plan, `Second` accepts a plan with one child, and `Join` accepts a plan with two. Only joined plans are executable through `runScope`. Plans can be reused. The runtime owns the actual handles and never exposes them. Generic linear types and borrowing are future work.

See [ParallelRead](../examples/ParallelRead.taut), the [lifecycle model](../examples/ScopeLifecycle.taut) and the [design notes in Japanese](ja/SCOPED_IO.md). When building generated C directly on POSIX, pass `-pthread`.

[Bounded asynchronous streams and task groups](ja/ASYNC_STREAMS.md)

[Effectful children, shared I/O and checked ownership contracts](ja/PARALLEL_EFFECTS.md)

[Per-argument transfers, alias tracking and resource-indexed jobs](ja/RESOURCE_OWNERSHIP.md)
