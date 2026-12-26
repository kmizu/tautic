# Programs

`main` is a pure value, which is printed, or an `AppIO` computation. In `do`, `x <- action` runs an action, `val x = e` names a value, and the last line is the result.

```tautic
object LineCount {
  import Prelude.*
  import List.*
  import String.*
  import AppIO.*

  def countLines(lines: List[String]): BigInt = {
    lines match {
      case [] => 0z
      case _ :: rest => 1z + countLines(rest)
    }
  }

  def describe(content: Option[String]): String = {
    content match {
      case None => "cannot read the file"
      case Some(text) => s"${countLines(strSplit("\n", text))} lines"
    }
  }

  def report(path: String): AppIO[Unit] = {
    do {
      content <- readFile(path)
      printLine(describe(content))
    }
  }

  def main: AppIO[Unit] = {
    do {
      args <- getArgs
      args match {
        case path :: [] => report(path)
        case _ => printLine("usage: FILE")
      }
    }
  }

  property usage: runAppIO[Unit](main, AppWorld([], [], [])).world.stdout === ["usage: FILE"] = by { refl }
}
```

- `AppIO`: `readLine` (an empty string at the end of input), `print`, `printLine`, `getArgs`, `readFile(path): AppIO[Option[String]]`, `writeFile(path, text): AppIO[Bool]`, `pure(value)`.
- Also `readInput: AppIO[Option[String]]` (None at the end of input), `printError(text)`, `setExitCode(code)`, `getEnv(name)`, `currentMillis`, `appendFile(path, text)`, `deleteFile(path)`, `listFiles(path): AppIO[Option[List[String]]]`. They need `--backend llvm` or `jvm`, or the default backend.
- Keep decisions in pure functions and leave only input and output in `AppIO`. Then the pure part can have properties.
- For streams, atomic file replacement and parallel jobs, use `Effect.*`, `Resources.*` and `CheckedTasks.*`. Look at them with `search` and `module`.
- Files that are not text: `readBytes(path): AppIO[Option[Bytes]]`, `writeBytes(path, bytes): AppIO[Bool]`. Also `randomBytes(count)`. Import `Bytes.*` for `bytesSize`, `bytesGet`, `bytesSlice`, `textBytes`, `bytesText`.
- TCP: `Net.*` with `Sockets.*`, `Bytes.*` and `Result.*`: `netConnect(host, port, timeout)`, `netListen(host, port)`, `netAccept(listener, timeout)`, `netRead(connection, limit, timeout)` (empty at the end), `netWrite(connection, bytes, timeout)`, `netClose(connection)`. A server for many connections waits with `netReady(reading, writing, timeout)`, as `examples/EchoServer.taut` does. Its main loop is `loopIO(state, step)`, which needs no `partial def`: `step` returns `Option.Some(next)` to go on and `Option.None` to stop. Timeouts are in milliseconds, 0 for none. Errors are texts such as `"timeout"`. For `Eff` import `NetEffect.*` instead. There is no TLS yet.
- C libraries: `foreign "sqlite3" type Db closed by sqlite3_close`, `foreign "sqlite3" def sqlite3_errmsg(borrow db: Db): String`, then `callC(sqlite3_errmsg(db))` returns a `Result[String, ...]` (`Foreign.*`, or `ForeignEffect.*` for `Eff`). Nothing checks the types against the C header. Start from `examples/SqliteNotes.taut`. Only `run`, `--backend jvm` and `--backend llvm` support it.

## Data

- JSON: `Json.*` builds and prints (`jStr`, `jArr`, `jsonEncode`), `JsonDecode.*` reads with error positions.
- Text: `Encoding` (UTF-8, hex, Base64, percent-encoding), `CodePoints` (`strLess`, `listSortStrings`, `asciiLower`, `strCodes`).
- Patterns: `Regex` (`regexChecked("\\d+", by { refl })`, `regexFind`, `regexFindAll`, `regexReplace`, `regexSplit`). No lookaround and no back-references.
- Floating point: `Float` (`Float64`, `1.5`, `+ - * /`, `<`, `floatOf`, `parseFloat`, `floatText`, `floatFixed`, `floatSqrt`). There is no `sin`, `exp` or `log`. Convert integers with `floatOf(n)`. `BigInt` and `Float64` do not mix.
- Dates and times: `Calendar`, `Time` (`parseDateTime`, `formatDateTimeAs`, `httpDate`, `parseDuration`). A point in time is milliseconds since 1970 in UTC.
- HTTP/1.1 messages: `Http` (`httpFeed`, `requestBytes`, `responseBytes`, `parseUrl`) on `Bytes`. Send and receive them with `Net.*`.
- HTTP server: `HttpServer.*` (`httpStart(httpOptions(port), state)`, then `httpServe(server, handler)`; `webHandler` runs the `handle` of a `WebApp`). Start from `examples/NoteServer.taut`. HTTP client: `HttpClient.*` (`httpGet(address)`, `httpPost(address, contentType, text)`, `httpStatus(message)`). No `https` yet.
- PostgreSQL: `Postgres.*` with `Sql.*`: `dbOpen(dbConfig(user, password, database))`, `dbQuery(db, "... WHERE id = $1", [SqlValue.SqlInt(id)])` gives a `DbTable` with `rows` and `count`, `dbTransaction(db, action)`, `dbRunMany`, `dbClose`. Errors have an SQLSTATE in `code`. Compile with `--backend llvm`: a login with a password is too slow elsewhere. No TLS yet.
- SQLite: `Sqlite.*` with `Sql.*`: `sqliteOpen(path)`, `sqliteQuery(db, "... WHERE id = ?", [SqlValue.SqlInt(id)])` gives a `DbTable`, `sqliteTransaction(db, action)`, `sqliteRunMany`, `sqliteRun` for scripts, `sqliteClose`. Needs the installed library, and `libsqlite3-dev` for `--backend llvm`.
- Digests: `Hash` (`sha256Text`, `hmacSha256`, `crc32`), and `Bits` for 64-bit words.
- Also `Csv`, `CsvTable`, `StrMap` (map with string keys), `IdMap`, `Decimal`, `Calendar`, `Config`, `Sequence` (more list functions), `Ordering` (`listSortBy`, `listSortOn`, `thenBefore`), `Division` (`divMod` with its laws).

## State machines

`machine` generates `Vault_init`, `Vault_step`, `Vault_run`, `Vault_Inv` and a proof `Vault_always_valid` that no action breaks the invariant.

```tautic
import Prelude.*

machine Vault {
  state {
    balance: BigInt = 0z
  }
  invariant {
    0z <= balance
  }
  action deposit(amount: BigInt) {
    if (0z < amount) state.copy(balance = balance + amount) else state
  }
  action withdraw(amount: BigInt) {
    if ((0z < amount) && (amount <= balance)) state.copy(balance = balance - amount) else state
  }
}
```

## Commands

```bash
tautic init my-app            # project with tautic.toml, src/Main.taut and tests
tautic check src/Main.taut --strict --total
tautic run src/Main.taut -- arg1 arg2
tautic test src/Main.taut     # scenarios in src/Main.test.json
tautic fmt src
tautic own src                # ownership, needed for native code without a garbage collector
tautic compile src/Main.taut -o main
tautic add https://github.com/someone/csvkit --tag v1.2.0   # then: import csvkit.Table.*
```

A scenario file is a JSON array. `stdout` is compared exactly. `args`, `stdin` (lines), `files`, `denyWrites` and `expectFiles` are optional.

```json
[{"name": "no argument", "args": [], "stdout": "usage: FILE\n"}]
```
