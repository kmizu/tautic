# Networks, databases, other programs and C libraries

Import the module that a line names. Failures are values: match on the `Result`. `tautic test` answers TCP requests and HTTP requests from the test file, without TLS. SQLite works there with `"databases": {"a.db": "CREATE TABLE ..."}` and `"expectRows": [{"database": "a.db", "query": "SELECT ...", "rows": [[1, "x"]]}]`; other C libraries do not. Keep decisions in pure functions.

## Networks

- HTTP server: `HttpServer.*` (`httpStart(httpOptions(port), state)`, then `httpServe(server, handler)`; `webHandler` runs the `handle` of a `WebApp`; `httpStartTls(options, certificate, key, state)` serves `https` with PEM texts). All clients wait while a handler runs. For work of more than a few milliseconds use `httpServeTurns`, whose handler gives `HttpTurn.Done(answer)` or, from `httpInParts(parts, state, work, step, next)`, an answer that comes later. Start from `examples/NoteServer.taut`. HTTP client: `HttpClient.*` (`httpGet(address)`, `httpPost(address, contentType, text)`, `httpStatus(message)`), also for `https`. Many requests at the same time: `httpSendAll([fetchOf("GET", address), ...], limit)` gives a list of `HttpFetched` in the same order, with `result`, `address`, `started` and `ended`. Requests to the same site share connections. For requests one after another, `httpUse(pool, fetch)` gives `HttpUsed(pool, fetched)`: start with `httpPool(limit)`, pass on the new pool, and end with `httpPoolClose(pool)`. Set options with `fetchOf("GET", address).copy(redirects = 5)`; redirects are not followed without it.
- Users and sessions: `Passwords.*` (`newPassword(password)`, `passwordCheck(password, record)` with `None` for an unknown user, `newToken`; in a server do the work in parts with `newWork` or `checkWork`, `workParts`, `workPart`, then `workRecord` or `workFits`; store only `sha256Text(token)`) and `Cookies.*` (`cookieOf(call.message.head, name)`, `setCookie(name, value, seconds, secure)`, `dropCookie`, and `isForged(call.message.head)`, for which the answer is 403). Behind reverse proxies, `Proxy.*` has `clientAddress(proxies, call.message.head, call.peer)`. Answer with `HttpAnswer(state, status, headers, body)`. Escape texts with `safeText`. Start from `examples/private-tasks`. In `tautic test`, a request can have `"headers"`, `"expectHeaders"` and `"contains"`.
- HTTP/1.1 messages: `Http` (`httpFeed`, `requestBytes`, `responseBytes`, `parseUrl`) on `Bytes`. Send and receive them with `Net.*`.
- TCP: `Net.*` with `Sockets.*`, `Bytes.*` and `Result.*`: `netConnect(host, port, timeout)`, `netListen(host, port)`, `netAccept(listener, timeout)`, `netRead(connection, limit, timeout)` (empty at the end), `netWrite(connection, bytes, timeout)`, `netClose(connection)`. A server for many connections waits with `netReady(reading, writing, timeout)`, as `examples/EchoServer.taut` does. Its main loop is `loopIO(state, step)`, which needs no `partial def`: `step` returns `Option.Some(next)` to go on and `Option.None` to stop. `loopUntil(state, step)` gives back the last state: `step` returns `LoopStep.Again(next)` or `LoopStep.Done(last)`. Timeouts are in milliseconds, 0 for none. Errors are texts such as `"timeout"`. For `Eff` import `NetEffect.*` instead. `netStartTls(connection, host, timeout)` after `netConnect` encrypts the connection as a client. `netServeTls(listener, certificate, key)` does it for a server.

## Databases

Both databases share `Sql.*`: `SqlValue` (`SqlNull`, `SqlInt`, `SqlFloat`, `SqlBool`, `SqlText`, `SqlBytes`), `DbTable`, `DbError` and `sqlField(table, row, "name")`. Pass values as parameters and never put them into the text of a statement. Write statements one after the other with `Attempt.*`: `attempt(do { t <- sqliteQuery(...).orStop; now <- currentMillis.always; yield t.count })` is an `AppIO[Result[DbError, BigInt]]` that ends at the first error, and `stopWith(error)` ends it too.

- SQLite: `Sqlite.*` with `Sql.*`: `sqliteOpen(path)`, `sqliteQuery(db, "... WHERE id = ?", [SqlValue.SqlInt(id)])` gives a `DbTable`, `sqliteTransaction(db, action)`, `sqliteRunMany`, `sqliteRun` for scripts, `sqliteClose`. Needs the installed library, and `libsqlite3-dev` for `--backend llvm`.
- PostgreSQL: `Postgres.*` with `Sql.*`: `dbOpen(dbConfig(user, password, database))`, `dbQuery(db, "... WHERE id = $1", [SqlValue.SqlInt(id)])` gives a `DbTable` with `rows` and `count`, `dbTransaction(db, action)`, `dbRunMany`, `dbClose`. Errors have an SQLSTATE in `code`. `dbConfigOf("postgres://user:password@host/db?sslmode=require")` uses TLS.

```tautic
import Prelude.*
import List.*
import Result.*
import AppIO.*
import Sql.*
import Sqlite.*

def main: AppIO[Unit] = {
  do {
    val opened <- sqliteOpen("notes.db")
    opened match {
      case Result.Err(error) => printError(error.message.clone)
      case Result.Ok(db) => do {
        sqliteRun(db.clone, "CREATE TABLE IF NOT EXISTS note (text TEXT NOT NULL)")
        val added <- sqliteQuery(db.clone, "INSERT INTO note VALUES (?)", [SqlValue.SqlText("Buy tea")])
        printLine(added match {
          case Result.Ok(table) => s"${table.count} added"
          case Result.Err(error) => error.message.clone
        })
        sqliteClose(db)
      }
    }
  }
}
```

## Other programs

- `RunCommand.*` with `Command.*`: `runText("git", ["status"])` returns the output or an error text. `runCommand(command("make", ["test"]).copy(timeout = 60000))` returns `code`, `output` and `errors`. There is no shell. For `Eff` import `RunCommandEffect.*`, with the capability `Execute`. Start from `examples/ReleaseCheck.taut`. Only `run`, `--backend jvm` and `--backend llvm` support it.

## C libraries

- C libraries: `foreign "sqlite3" type Db closed by sqlite3_close`, `foreign "sqlite3" def sqlite3_errmsg(borrow db: Db): String`, then `callC(sqlite3_errmsg(db))` returns a `Result[String, ...]` (`Foreign.*`, or `ForeignEffect.*` for `Eff`). Nothing checks the types against the C header. Start from `examples/SqliteNotes.taut`. Only `run`, `--backend jvm` and `--backend llvm` support it.
