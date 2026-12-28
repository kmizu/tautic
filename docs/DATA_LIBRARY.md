# Standard library for data processing

[SalesReport](../examples/SalesReport.taut) reads a config file and CSV, then totals sales per shop from the specified date inclusive. Use negative amounts for refunds. Columns may appear in any order. The program validates even excluded rows and prints input errors to stdout.

`report.conf`
```ini
since=2024-02-29
```

`sales.csv`
```csv
amount,date,shop
999,2024-02-28,old
12.34,2024-02-29,"大阪,北"
-1.05,2024-03-01,"大阪,北"
0.1,2024-03-01,Kyoto
```

```sh
tautic test examples/SalesReport.taut --strict --total
tautic run examples/SalesReport.taut -- report.conf sales.csv
tautic compile examples/SalesReport.taut --strict --total --backend jvm -o sales.jar
java -jar sales.jar report.conf sales.csv
```

```csv
"shop","total"
"大阪,北","11.29"
"Kyoto","0.10"
```

[StockCheck](../examples/StockCheck.taut) reads a single JSON line on stdin and returns out-of-stock SKUs. A missing quantity on the second item produces an error at `/items/1/stock`.

```sh
tautic test examples/StockCheck.taut --strict --total
echo '{"items":[{"sku":"A","stock":0}]}' | tautic run examples/StockCheck.taut
```

## Modules

Import only what you need, for example `import Calendar.*`.

| Module | Selected functions | Behavior |
|---|---|---|
| [Sequence](../stdlib/Sequence.taut) | `listTake`, `listDrop`, `listAt`, `listFind`, `listAny`, `listAll`, `listCount`, `listChoose`, `listFlatMap`, `listZip`, `reversed` | Lists use zero-based indices. Negative indices return None. Zip stops at the shorter input. |
| [Sequence](../stdlib/Sequence.taut) | `listTraverse`, `listFoldResult` | Stop at the first error. Fold combines validation and aggregation without a list of intermediate values. |
| [Sequence](../stdlib/Sequence.taut) | `listFold`, `listSum`, `listSize`, `listRange`, `listLast`, `listTakeWhile`, `listDropWhile`, `listPartition`, `listUnzip`, `listIndexed`, `listIndexWhere`, `listChunks`, `listRuns` | `listRange(first, count)` counts up from `first`. `listChunks` cuts a list into parts of a given size, `listRuns` where neighbours differ. |
| [Ordering](../stdlib/Ordering.taut) | `listSortBy`, `listSortOn`, `listSortIntegers`, `listFirstBy`, `descending`, `thenBefore` | Sorts lists of any type. Equal elements keep their order. See [Sorting](#sorting). |
| [Division](../stdlib/Division.taut) | `divMod`, `divModSound`, `wholeFromParts` | Quotient rounded down and a rest that is never negative, with the laws as properties. None unless the divisor is positive. |
| [String](../stdlib/String.taut) | `strSplit`, `strLines`, `strWords`, `strChars`, `strJoin`, `strPadLeft`, `strPadRight`, `strCount`, `strStripPrefix`, `strStripSuffix`, `parseBigInt` | Positions and widths count Unicode code points. `strLines` accepts LF and CRLF. |
| [CodePoints](../stdlib/CodePoints.taut) | `strLess`, `listSortStrings`, `asciiLower`, `asciiUpper`, `strCodes`, `strFromCodes`, `strMapCodes` | Compares texts by Unicode code point. The case functions change only A to Z and a to z. |
| [Encoding](../stdlib/Encoding.taut) | `utf8Bytes`, `utf8Text`, `hexEncode`, `hexDecode`, `base64Encode`, `base64Decode`, `base64UrlEncode`, `base64UrlDecode`, `percentEncode`, `percentDecode` | Bytes are a list of integers from 0 to 255. Reading returns None for text or bytes that are not valid. |
| [Hash](../stdlib/Hash.taut) | `sha256`, `sha256Text`, `hmacSha256`, `pbkdf2Sha256`, `sameDigest`, `crc32` | Digests of a list of bytes. `sha256Text("abc")` gives 64 hexadecimal digits. Programs compute SHA-256 with Java or, in LLVM output, with C. `crc32` is slow with `tautic run` and in JARs for more than a few kilobytes. |
| [Bits](../stdlib/Bits.taut) | `bitAnd`, `bitOr`, `bitXor`, `shiftLeft`, `shiftRight` | Operations on 64-bit words. Negative arguments count as two's complement, and results are never negative. |
| [Option](../stdlib/Option.taut) | `mapOption`, `flatMapOption`, `getOrElse`, `orElse`, `filterOption`, `zipOption`, `isSome`, `isNone` | Work with values that may be missing. |
| [Array](../stdlib/Array.taut) | `arrayOf`, `arrayFill`, `arrayGet`, `arraySet`, `arrayUpdate`, `arrayPush`, `arrayPop`, `arrayFold`, `arraySort`, `arraySortIntegers`, `arraySize`, `arrayToList` | Elements by zero-based index. An index outside the array reads as None and writes nothing. |
| [Dict](../stdlib/Dict.taut) | `dictEmpty`, `dictGet`, `dictPut`, `dictUpdate`, `dictAlter`, `dictTake`, `dictHas`, `dictRemove`, `dictSize`, `dictToList`, `dictFold` | A map from strings that keeps the order in which keys were added. |
| [IntDict](../stdlib/IntDict.taut) | `intDictEmpty`, `intDictGet`, `intDictPut`, `intDictUpdate`, `intDictAlter`, `intDictTake`, `intDictHas`, `intDictRemove`, `intDictSize`, `intDictToList`, `intDictFold` | The same with `BigInt` keys. |
| [Rc](../stdlib/Rc.taut) | `share`, `Rc` | A shared immutable value for [ownership checking](OWNERSHIP.md). Everywhere else it is a record with one field. |
| [Aggregate](../stdlib/Aggregate.taut) | `summarize`, `combineSummary`, `sumByKey`, `frequencies`, `distinctStrings`, `groupByKey`, `mapIncrement` | Empty summaries return None. Grouping preserves input order. String maps use linear lookup, best for few distinct keys. |
| [Float](../stdlib/Float.taut) | `floatOf`, `parseFloat`, `floatText`, `floatFixed`, `floatSqrt`, `floatAbs`, `floatFloor`, `floatCeiling`, `floatTruncate`, `floatIsNaN`, `floatBits` | 64-bit floating point numbers, as in other languages. See [Floating point](#floating-point). |
| [Decimal](../stdlib/Decimal.taut) | `parseDecimal2`, `formatDecimal2`, `decimalAdd`, `decimalSubtract`, `decimalScale` | Signed decimal with 0–2 fractional digits stored in hundredths as BigInt. Rejects whitespace, exponents and excess precision. No rounding. |
| [Calendar](../stdlib/Calendar.taut) | `parseDate`, `checkedDate`, `validDate`, `formatDate`, `daysBetween`, `nextDay`, `addDays`, `addMonths`, `dayNumber`, `dateOfDay`, `dayOfYear`, `isoWeekday` | Gregorian YYYY-MM-DD, years 0001–9999. Use validated dates for arithmetic and formatting. Monday is 1. Day differences are signed. |
| [Time](../stdlib/Time.taut) | `utcDateTime`, `dateTimeAt`, `millisOf`, `parseDateTime`, `formatDateTime`, `formatDateTimeAs`, `httpDate`, `parseHttpDate`, `parseDuration`, `formatDuration` | Dates with a time of day, and lengths of time. See [Time](#time). |
| [Config](../stdlib/Config.taut) | `parseConfig`, `configRequired`, `configInteger`, `configBool` | Trim keys and values. Split on the first =. Skip blank lines and whole-line # comments. Duplicate keys fail. Only true and false are booleans. |
| [CsvTable](../stdlib/CsvTable.taut) | `parseCsv`, `parseCsvBounded`, `renderCsv` | Commas, escaped double quotes, quoted line breaks, CR/LF/CRLF and empty cells. Always quotes output. Use at least one field per row. |
| [Bytes](../stdlib/Bytes.taut) | `bytesOf`, `bytesSize`, `bytesGet`, `bytesSlice`, `bytesConcat`, `bytesIndexOf`, `textBytes`, `bytesText` | Numbers from 0 to 255, such as the content of a message. `bytesGet` gives -1 outside. |
| [Http](../stdlib/Http.taut) | `requestReader`, `responseReader`, `httpFeed`, `httpClosed`, `httpHeader`, `httpKeepAlive`, `requestBytes`, `responseBytes`, `parseUrl`, `webRequest`, `webResponseBytes` | HTTP/1.1 messages. See [HTTP](#http). |
| [HttpServer](../stdlib/HttpServer.taut) | `httpOptions`, `httpStart`, `httpStartTls`, `httpServe`, `httpServeTurns`, `httpInParts`, `httpRound`, `httpStop`, `textAnswer`, `webHandler` | A [server](#http-servers-and-clients) for many connections |
| [HttpClient](../stdlib/HttpClient.taut) | `httpGet`, `httpPost`, `httpSend`, `httpSendAll`, `httpSendEach`, `httpPool`, `httpUse`, `httpPoolClose`, `httpStatus` | [Requests](#http-servers-and-clients) to a server |
| [HttpRedirect](../stdlib/HttpRedirect.taut) | `resolveUrl`, `urlText`, `httpNext` | Where a redirect leads, and the request after it |
| [Cookies](../stdlib/Cookies.taut) | `cookieOf`, `setCookie`, `dropCookie`, `isForged` | Cookies, and requests from pages of other sites. See [Users and sessions](#users-and-sessions). |
| [Proxy](../stdlib/Proxy.taut) | `clientAddress` | The address of a client behind reverse proxies. See [Users and sessions](#users-and-sessions) |
| [Passwords](../stdlib/Passwords.taut) | `newPassword`, `passwordCheck`, `newWork`, `checkWork`, `workPart`, `newToken` | Stores and checks [passwords](#users-and-sessions) |
| [Postgres](../stdlib/Postgres.taut) | `dbOpen`, `dbConfigOf`, `dbQuery`, `dbRun`, `dbRunMany`, `dbTransaction`, `dbClose` | A client for [PostgreSQL](#postgresql) |
| [Sqlite](../stdlib/Sqlite.taut) | `sqliteOpen`, `sqliteQuery`, `sqliteRun`, `sqliteRunMany`, `sqliteTransaction`, `sqliteClose` | A database in a file with [SQLite](#sqlite) |
| [Attempt](../stdlib/Attempt.taut) | `attempt`, `orStop`, `always`, `stopWith` | A `do` block of actions that ends at the first error. See [Actions that can fail](#actions-that-can-fail) |
| [Sql](../stdlib/Sql.taut) | `SqlValue`, `DbTable`, `DbError`, `sqlField`, `sqlFirst`, `sqlName`, `dbThen`, `dbMap`, `dbFold` | What both databases share: values, rows and errors |
| [Records](../stdlib/Records.taut) | `parseRecords`, `recordsFromRows`, `column`, `columnOr`, `requiredColumn` | Exact header names. Empty or duplicate names and uneven row widths fail. Record 1 is the header even when cells span lines. |
| [Json](../stdlib/Json.taut) | `jsonParse`, `jsonParseBounded`, `jsonEncode`, `jObj`, `jArr`, `jDecimal`, `jScaled` | Reads and writes JSON. See [JSON](#json). |
| [JsonDecode](../stdlib/JsonDecode.taut) | `decodeDocument`, `decodeField`, `decodeFieldOr`, `decodeOnly`, `decodeArray`, `decodeNullable`, `decodeString`, `decodeBool`, `decodeInteger`, `decodeScaled` | Turns JSON into your own types. Rejects duplicates for requested keys. Missing fields differ from explicit null. `decodeFieldOr` gives a value for a missing field, and `decodeOnly` rejects unknown ones. Reports JSON Pointer paths. |
| [Regex](../stdlib/Regex.taut) | `regexChecked`, `regexOf`, `regexWholeOf`, `regexTest`, `regexFind`, `regexFindAll`, `regexReplace`, `regexSplit`, `regexGroup`, `regexNamed`, `regexEscape` | Finds and replaces text by pattern. See [Regular expressions](#regular-expressions). |

### Methods of lists, texts and dictionaries

After its import, a function of these modules can also follow a dot:

```scala
def report(own names: String, own prices: List[BigInt]): String = {
  val shown = names.split(",").zip(prices.clone).map((name, price) => s"${name}: ${price}").join("; ")
  s"${shown}. Total ${prices.sum}, largest ${prices.max.getOrElse(0)}"
}
```

| Type | Import | Methods |
|---|---|---|
| `List` | `Sequence` | `size`, `isEmpty`, `nonEmpty`, `first`, `last`, `get`, `take`, `drop`, `takeWhile`, `dropWhile`, `find`, `indexWhere`, `any`, `all`, `count`, `flatMap`, `filterMap`, `foldLeft`, `foldResult`, `traverse`, `zip`, `unzip`, `indexed`, `partition`, `chunks`. For lists of `BigInt` also `sum`, `max` and `min`. |
| `List` | `List` | `map`, `filter`, `reverse`, `append`, and `length`, which is a `BigUInt` |
| `List` | `Ordering` | `sortBy(key)` with a `BigInt` for each element, `sortWith((a, b) => ...)`, and `sorted` for `BigInt` |
| `List` | `String`, `Aggregate` | `join(separator)` for texts, `groupBy(key)` and `distinctBy(key)` with a text for each element |
| `String` | `String` | `split`, `lines`, `words`, `chars`, `endsWith`, `stripPrefix`, `stripSuffix`, `splitOnce`, `count`, `parseBigInt`, `parseExactBigInt`, `padLeft`, `padRight`, `repeat` |
| `Option` | `Option`, `Result` | `map`, `flatMap`, `filter`, `zip`, `getOrElse`, `orElse`, `isSome`, `isNone`, and `toResult(error)` |
| `Result` | `Result` | `map`, `flatMap`, `mapErr`, `filterOr(test, error)`, `getOrElse`, `orElse`, `toOption`, `isOk`, `isErr` |
| `Json` | `Json`, `JsonDecode` | `get(key)` and `encode`. To read a value: `field(key, read)`, `fieldOr(key, fallback, read)` and `onlyFields(keys)` |
| `Dict`, `IntDict`, `StrMap` | the same name | `get`, `put`, `remove`, `contains`, `size`, `toList`. `Dict` and `IntDict` also have `update`, `alter`, `take` and `foldLeft`, and `StrMap` has `getOrElse`, `keys` and `values`. |
| `Array` | `Array` | `get`, `set`, `update`, `push`, `pop`, `foldLeft`, `sortWith`, `size`, `toList` |

`first`, `last`, `get`, `find`, `max` and `min` give an `Option`. If the import is missing, the error names it. Methods follow the [ownership rules](OWNERSHIP.md) of their functions: `xs.take(2)` uses up `xs`, so write `xs.clone.take(2)` if you need it later.

`parseBigInt` ignores spaces around the number. `parseExactBigInt` reads only what `toString` writes, so it refuses `007`, `+7` and spaces. `foldResult` is a `foldLeft` that stops at the first error. `distinctBy` keeps the first element for each key.

In a `do` block, each line goes on only if the one before had a value. The first error is the result:

```scala
def readItem(own json: Json): Result[DecodeError, Item] = {
  do {
    val _ <- json.clone.onlyFields(["sku", "stock"])
    sku <- json.clone.field("sku", decodeString)
    stock <- json.fieldOr("stock", 0, decodeInteger).filterOr(n => 0 <= n, DecodeError("/stock", "negative stock"))
    yield Item(sku, stock)
  }
}
```

### Sorting

`before(a)(b)` tells whether `a` has to come before `b`.

```scala
def ranking(players: List[Player]): List[Player] = {
  listSortBy(thenBefore((a: Player) => (b: Player) => b.score < a.score, (a: Player) => (b: Player) => a.age < b.age), players)
}
```

`listSortOn(key, items)` sorts by one integer, smallest first. `descending` turns an order around. `listSortStrings` sorts texts by `strLess`.

Two properties hold for every element type. `listSortByInOrder` says that the result is in order, and requires that no two elements come before each other. `listSortBySameElements` says that any test accepts as many elements of the result as of the input.

### JSON

`jsonParse` reads input of any size and depth. An error names the offset in code points, as in `Expected ':' after JSON object key at offset 8`. `jsonParseBounded(limit, text)` rejects input with more than `limit` tokens.

Numbers are exact. `12` is `JInt(12)`, and `1.50` is `JDecimal(150, -2)`, which is written as `1.50` again. `jScaled(2, value)` and `decodeScaled(2, value)` read an amount such as `12.5` as `1250`, and fail instead of rounding.

A string with half a surrogate pair, such as `"\ud83d"`, is an error. Line breaks and other control characters inside strings are accepted, although RFC 8259 forbids them.

### Regular expressions

```scala
def date: Regex = { regexChecked("(?<year>\\d{4})-(?<month>\\d\\d)", by { refl }) }

def years(text: String): List[String] = {
  map[RegexMatch, String]((m: RegexMatch) => getOrElse(regexNamed(date, m, "year"), ""), regexFindAll(date, text))
}
```

`regexChecked` reads a pattern while the program is checked, so a mistake in it is a compile error. `regexOf` reads a pattern that is known only at run time, and an error names the offset. `regexWholeOf` makes a pattern that must match the whole text.

The time of one search grows with the length of the text times the size of the pattern, for every pattern. `regexFindAll`, `regexReplace` and `regexSplit` search once for each match. References to groups (`\1`) and conditions around a match (`(?=...)`) would break this promise, so they are errors.

- Supported: `.`, `[a-z]`, `[^a-z]`, `\d \w \s` and `\D \W \S`, `* + ? {2} {2,} {2,5}` and their short forms with `?`, `|`, `(...)`, `(?:...)`, `(?<name>...)`, `^ $ \A \z \b \B`, `\n \r \t \f \v`, `\x41`, `\u00e9` and `\x{1F600}`.
- The flags `(?i)`, `(?m)` and `(?s)` are allowed at the start of the pattern.
- `\d`, `\w`, `\s`, `\b` and `(?i)` know only ASCII. `$` matches only at the end of the text, or at the end of each line with `(?m)`.
- The leftmost match wins, and at one place the first choice wins: `a|ab` finds `a` in `ab`. Offsets count code points.

### Time

A point in time is a number of milliseconds since the start of 1970 in UTC. A `DateTime` shows it as a date and a time of day at a distance from UTC in minutes, which is 540 for Japan.

```scala
def tomorrow(now: BigInt): String = {
  dateTimeAt(540, now + 86400000) match {
    case Option.Some(t) => formatDateTimeAs("%Y/%m/%d %H:%M", t)
    case Option.None => "out of range"
  }
}
```

- `parseDateTime` and `formatDateTime` use RFC 3339, as in `2026-12-26T09:30:00+09:00`. Digits after the milliseconds are dropped.
- `httpDate` and `parseHttpDate` use the format of HTTP headers.
- `parseDuration("1h30m")` gives milliseconds, and `formatDuration` writes them. The units are `d`, `h`, `m`, `s` and `ms`.
- `addMonths` turns the 31st into the last day of a shorter month.
- Leap seconds and the names of time zones, such as `Asia/Tokyo`, are not supported. The years are 1 to 9999.

### HTTP

`Http` turns bytes into requests and responses and back. It does not open connections. [Net.taut](EFFECTS.md#tcp-connections) does that.

A reader takes the bytes of a connection as they arrive. `requestReader(httpLimits)` is for a server and `responseReader("GET", httpLimits)` is for a client. `httpFeed(reader, bytes)` gives one of three results:

- `More(reader)`: the message is not complete. Pass the next bytes to the new reader.
- `Whole(message, rest)`: a message, and the bytes of the next one.
- `Rejected(problem)`: the input is not valid or is above a limit. A server answers with `problem.status`.

Requests that two servers could read in different ways are rejected, for example with both `Content-Length` and `Transfer-Encoding`. `requestBytes` and `responseBytes` add the size of the body, and give None when a header has a line break.

`webRequest` and `webResponseBytes` connect a message with the `handle` function of a `WebApp`. HTTP/2, compressed bodies and other transfer encodings than `chunked` are not supported.

### HTTP servers and clients

`HttpServer` serves many connections in one thread. It works in LLVM output, in a JAR and with `tautic run`. `httpServe` calls a function with the state of the program and each request, and gets the new state and the answer:

```scala
def main: AppIO[Unit] = {
  do {
    val started <- httpStart(httpOptions(8000), 0z)
    started match {
      case Result.Ok(server) => httpServe(server, (seen: BigInt) => (call: HttpCall) =>
        pure(textAnswer(seen + 1, 200, "text/plain", s"Visitor ${seen + 1}")))
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

- The function gets an `HttpCall` with the message and the address of the client, and may do input and output. All other clients wait until it returns.
- For work that takes longer than a few milliseconds, use `httpServeTurns`. Its function gives an `HttpTurn`: `Done(answer)`, or `Later(state, next)` to serve the other clients before `next` goes on. `httpInParts(parts, state, work, step, next)` does a computation this way, one `step` at a time. The state can change in between, so `next` gets the present one. [Users and sessions](#users-and-sessions) has an example.
- `httpOptions` accepts only programs on the same computer, 1000 connections, 30 seconds of waiting and 10 MB for a body. Change this with `HttpOptions`.
- `httpServe` runs until the program is stopped. To stop in another way, repeat `httpRound` with [`loopIO`](EFFECTS.md) and call `httpStop`.
- `webHandler` runs the `handle` function of a [`WebApp`](WEB_APPS.md), so that its proofs also cover the program. [NoteServer](../examples/NoteServer.taut) is an example.

`httpStartTls` starts a server for `https`. The certificate and the private key are PEM texts, for example the files of Let's Encrypt:

```scala
def main: AppIO[Unit] = {
  do {
    val certificate <- readFile("fullchain.pem")
    val key <- readFile("privkey.pem")
    val options = httpOptions(443).copy(host = "0.0.0.0")
    val started <- httpStartTls(options, getOrElse(certificate, ""), getOrElse(key, ""), 0z)
    started match {
      case Result.Ok(server) => httpServe(server, (seen: BigInt) => (call: HttpCall) =>
        pure(textAnswer(seen + 1, 200, "text/plain", s"Visitor ${seen + 1}")))
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

- The error is `invalid` if the certificate or the key cannot be used.
- To change the certificate while the server runs, repeat `httpRound` with `loopIO` and call [`netServeTls`](EFFECTS.md#tls)`(server.listener.clone, certificate, key)` now and then. Open connections stay. After an error, the server goes on with the old certificate.
- This works in LLVM output, in a JAR and with `tautic run`. [Effects](EFFECTS.md) explains where LLVM output on Windows keeps the key.

`HttpClient` sends requests:

```scala
do {
  val got <- httpGet("http://127.0.0.1:8000/")
  got match {
    case Result.Ok(message) => printLine(s"${httpStatus(message)}: ${getOrElse(bytesText(message.body), "not text")}")
    case Result.Err(reason) => printError(reason)
  }
}
```

A status such as 404 is a response, not an error. `https` addresses use [TLS](EFFECTS.md#tls), and the error is `untrusted` when the certificate is not valid for the host. For a server with a private authority, put its certificate as a PEM text into `roots` of `HttpFetch` and call `httpSend`.

`httpSendAll` sends many requests at the same time. The second argument is the largest number of open connections. The list of results has the order of the requests:

```scala
do {
  val pages <- httpSendAll([fetchOf("GET", "https://example.com/"), fetchOf("GET", "https://example.org/")], 10)
  printLine(strJoin("\n", map((page: HttpFetched) => page.result match {
    case Result.Ok(message) => s"${httpStatus(message)} after ${page.ended - page.started} ms"
    case Result.Err(reason) => reason
  }, pages)))
}
```

The `timeout` of a request starts when it is sent, not while it waits for its turn. `httpSendEach(fetches, limit, state, step)` calls `step` with the state and each result as soon as it is there, and `index` tells which request it belongs to. The program has one thread, so other requests wait while `step` runs. [Site watch](../examples/site-watch/README.md) checks its sites this way.

Redirects are followed only when `redirects`, the largest number of them, is above 0:

```scala
val page = fetchOf("GET", "https://example.com/old").copy(redirects = 5)
```

- The `address` of `HttpFetched` is the one that answered. `timeout` counts for all steps together.
- `Authorization`, `Cookie` and `Proxy-Authorization` are not sent to another site, which is another host, another port or a change between `http` and `https`. The library proves this. Other headers are sent, so do not follow redirects with a key in a header such as `X-Api-Key`.
- After 303, and after 301 or 302 for POST, the next request is a GET without the body. Otherwise the method and the body stay.
- The redirect itself is the result when the limit is reached, when it leads from `https` to `http`, or when its address cannot be used.

`httpSendAll` and `httpSendEach` use a connection again for the next request to the same site. For requests one after another, a pool does this:

```scala
def both(own pool: HttpPool): AppIO[HttpPool] = {
  do {
    val first <- httpUse(pool, fetchOf("GET", "https://example.com/login"))
    val second <- httpUse(first.pool, fetchOf("GET", "https://example.com/items"))
    second match {
      case HttpUsed.Mk(open, fetched) => do {
        printLine(fetched.address)
        pure(open)
      }
    }
  }
}
```

Start with `httpPool(limit)`, where `limit` is the largest number of open connections, and close the last pool with `httpPoolClose`. If the server closes a connection just when the next request is on its way, a GET, HEAD, PUT, DELETE, OPTIONS or TRACE is sent again on a new connection. Other requests, such as POST, are never sent twice. The error is `closed` then, and the server may have done the work. To make this rare, they use only connections that served a request within the last two seconds and that the server has not closed.

### Users and sessions

`Passwords` and `Cookies` have what a server with users needs. [Private tasks](../examples/private-tasks/README.md) is a whole program with registration, sessions and a database.

```scala
def signIn(own name: String, own password: String, own record: Option[String]): AppIO[HttpTurn[Unit]] = {
  val work = checkWork(password, record)
  val parts = workParts(work)
  httpInParts(parts, (), work, (work: PasswordWork) => workPart(work), (state: Unit) => (done: PasswordWork) =>
    if (!workFits(done)) pure(HttpTurn.Done(textAnswer(state, 401, "text/plain", "The name or the password is wrong")))
    else do {
      // Store sha256Text(token) with the user and the end of the session.
      val token <- newToken
      val cookie = setCookie("session", getOrElse(token, ""), 604800, true)
      pure(HttpTurn.Done(HttpAnswer(state, 303, Pair.Mk("Location", "/") :: (cookie match { case Option.Some(c) => [c] case Option.None => [] }), bytesEmpty)))
    })
}
```

- `newPassword(password)` gives a text to store instead of the password: PBKDF2 with HMAC-SHA-256, 600,000 rounds and a random salt. This takes about a third of a second of computing, so limit how often an address can try.
- `passwordCheck(password, record)` takes an `Option`. Pass `None` for a user who does not exist. The check then takes the same time and gives false, so nobody can measure which users exist.
- Both do all the work at once. In a server, use parts of about 5 milliseconds as above, so that the other users need not wait. `checkWork(password, record)` starts a check and `workFits` gives its result. `newWork(password)` starts the work for a new password and `workRecord` gives the text to store.
- `newToken` gives 43 characters that nobody can guess. Store only their `sha256Text`, so that a copy of the database does not open any session.
- `setCookie(name, value, seconds, secure)` gives a header with `HttpOnly` and `SameSite=Lax`. Pass true for `secure` if the server uses `https`. `cookieOf(call.message.head, "session")` reads the cookie, and `dropCookie` removes it.
- `isForged(call.message.head)` is true if a page of another site made the browser send a request that can change something. Answer 403 then. It looks at the headers `Sec-Fetch-Site` and `Origin`. GET requests always pass, so they must not change anything.
- Behind a reverse proxy, `call.peer` is the address of the proxy for everybody. `clientAddress(proxies, call.message.head, call.peer)` from `Proxy` gives the address of the client from `X-Forwarded-For`, where `proxies` is the number of your own proxies in front. Clients can send this header too, so entries before those of your proxies are ignored, and `forgedEntriesDoNotMatter` proves that they do not change the result. Make sure that nobody can reach the server without passing the proxies. With `https` at the proxy, pass true for `secure`.

The functions of [Web](../stdlib/Web.taut) escape the values of attributes, titles and the labels of buttons. `safeText`, `safeP`, `safeH1` and `safeLi` escape a text, but `Html.Text`, `p`, `h1` and `li` do not.

### Actions that can fail

Actions such as database statements have the type `AppIO[Result[E, A]]`. In `attempt`, each line goes on only if the one before had a value. The first error ends the block and is its result:

```scala
def rename(own db: SqliteHandle, id: BigInt, own name: String): AppIO[Result[DbError, String]] = {
  attempt(do {
    val changed <- sqliteQuery(db.clone, "UPDATE item SET name = ? WHERE id = ?", [SqlValue.SqlText(name), SqlValue.SqlInt(id)]).orStop
    if (changed.count == 0) stopWith(dbFailure("no such item"))
    else do {
      val all <- sqliteQuery(db, "SELECT id FROM item", []).orStop
      val now <- currentMillis.always
      yield s"${all.count} items at ${now}"
    }
  })
}
```

- `action.orStop` gives the value of an action that can fail. It also works on a `Result`, so `option.toResult(error).orStop` stops when a value is missing.
- `action.always` is for an action without a `Result`, such as `currentMillis` or `printLine`.
- `stopWith(error)` ends the block with an error. `yield value` ends it with a value.
- The errors of one block have one type. `result.mapErr(change)` changes the type of an error.
- Nothing is undone after an error. For statements that belong together, put the block into `sqliteTransaction` or `dbTransaction`.

### PostgreSQL

`Postgres` talks to a server directly and needs no other library. Import `Sql` for the types.

```scala
def rename(own db: Database, id: BigInt, own name: String): AppIO[Unit] = {
  do {
    val changed <- dbQuery(db, "UPDATE item SET name = $1 WHERE id = $2 RETURNING name", [SqlValue.SqlText(name), SqlValue.SqlInt(id)])
    changed match {
      case Result.Ok(table) => printLine(s"${table.count} changed")
      case Result.Err(error) => printError(if (error.code == "23505") "This name is taken" else error.message.clone)
    }
  }
}

def main: AppIO[Unit] = {
  do {
    val opened <- dbOpen(dbConfig("user", "password", "shop"))
    opened match {
      case Result.Ok(db) => do {
        rename(db.clone, 7, "Tea")
        dbClose(db)
      }
      case Result.Err(error) => printError(error.message.clone)
    }
  }
}
```

- `$1` and `$2` stand for the parameters. They travel apart from the statement, so that a text from outside cannot change it. `sqlName` quotes the name of a table or column.
- Integers, `float8`, booleans and `bytea` have their own cases of `SqlValue`. All other types, such as `numeric`, `timestamptz` and `jsonb`, are `SqlText` in the notation of PostgreSQL. `sqlField(table, row, "name")` finds a value by its column.
- `dbTransaction(db, action)` keeps all changes of `action` when it returns `Ok`, and none when it returns `Err`.
- `dbRunMany(db, sql, rows)` runs one statement for many rows with few round trips. `dbRun` runs a script without parameters.
- `error.code` is the [SQLSTATE](https://www.postgresql.org/docs/current/errcodes-appendix.html). When it is empty, the connection failed and is closed, also after a timeout.
- `dbConfigOf` reads an address such as `postgres://user:password@host:5432/shop?sslmode=require`.
- `sslmode=require` in the address, or `DbTls.SystemTls` in `DbConfig`, encrypts the connection with [TLS](EFFECTS.md#tls). The certificate has to be valid for the host, as with `verify-full` in other programs. `DbTls.PrivateTls(pem)` trusts only the certificates in a PEM text, such as those that a cloud provider gives you.

Without TLS, others can read the data on its way, so use that only on the same computer or in a private network. Passwords then need SCRAM-SHA-256, the default since PostgreSQL 14. A login with a password takes about 0.1 seconds, because many digests make guessing slow. A result is read into memory as a whole. `COPY` and `LISTEN` are not supported.

### SQLite

`Sqlite` keeps a database in a file, without a server. It [calls the C library](C_FUNCTIONS.md) SQLite, which must be installed: `tautic run` and JARs need the library, and LLVM output its development files, such as the package `libsqlite3-dev`. Import `Sql` for the types.

```scala
def note(own db: SqliteHandle, own text: String): AppIO[Unit] = {
  do {
    sqliteQuery(db.clone, "INSERT INTO note (text) VALUES (?)", [SqlValue.SqlText(text)])
    val found <- sqliteQuery(db, "SELECT text FROM note ORDER BY id", [])
    printLine(found match {
      case Result.Ok(table) => s"${table.count} notes"
      case Result.Err(error) => error.message.clone
    })
  }
}

def main: AppIO[Unit] = {
  do {
    val opened <- sqliteOpen("notes.db")
    opened match {
      case Result.Ok(db) => do {
        sqliteRun(db.clone, "CREATE TABLE IF NOT EXISTS note (id INTEGER PRIMARY KEY, text TEXT NOT NULL)")
        note(db.clone, "Buy tea")
        sqliteClose(db)
      }
      case Result.Err(error) => printError(error.message.clone)
    }
  }
}
```

- `?` stands for the next parameter, and `?1` for the first one. The path `":memory:"` gives a database that is gone at the end.
- The types and `sqlField` are those of [PostgreSQL](#postgresql). SQLite has no booleans: `SqlBool` is stored as 0 or 1, and comes back as `SqlInt`. An integer has 64 bits, and a larger one gives an error.
- `sqliteTransaction(db, action)` keeps all changes of `action` when it returns `Ok`, and none when it returns `Err`. `sqliteRunMany(db, sql, rows)` runs one statement for many rows, and keeps all or none.
- `sqliteQuery` accepts one statement. `sqliteRun` runs a script without parameters.
- `error.code` is the [number of SQLite](https://www.sqlite.org/rescode.html), such as `"2067"` for a value that must be unique. It is empty when the database is closed or the library is missing.
- Foreign keys are checked, which SQLite itself does only on request. A call waits up to 5 seconds while another program writes.
- `tautic test` runs a program with databases of its own and checks their rows. See [Scenario tests](TOOLING.md#scenario-tests-development-cli). Proofs cannot run statements, so keep decisions in functions without a database.

### Arrays and dictionaries

`Array` and `Dict` are defined with lists, and proofs use these definitions. In [LLVM output](NATIVE_AND_MODEL_CHECKING.md) an array is one block of memory and a dictionary is a hash table. Both change in place, since the [ownership check](OWNERSHIP.md) guarantees that nothing else sees the old value. In a JAR, where a program may keep using the old value, both are trees: a change copies a few small parts and shares the rest. `tautic run`, C output and WebAssembly use the lists. The compiler and the tests connect the versions, not a proof.

```scala
partial def count(words: List[String], seen: Dict[BigInt]): Dict[BigInt] = {
  words match {
    case [] => seen
    case word :: rest => count(rest, dictUpdate(seen, word, 1z, (n: BigInt) => n + 1))
  }
}
```

- `arrayGet` and `dictGet` return a copy. LLVM output makes none when the program only reads the element. `arrayUpdate` and `dictUpdate` change a value without copying it.
- `dictAlter(d, key, change)` can also add or remove the key and give a result: `change` gets the old value or None, and returns the new one or None with the result. `dictTake` removes a value and returns it.
- `arrayFold` and `dictFold` go through all elements and keep the collection. LLVM output copies only what a function written in the call keeps of an element.
- `arraySort(a, (x: A, y: A) => ...)` takes a function that says whether `x` comes before `y`. Equal elements keep their order.
- With `tautic run`, C output and WebAssembly, every access takes time in proportion to the size.
- [Bytes](../stdlib/Bytes.taut) are also defined with a list, and stored next to each other in LLVM output and in JARs.
- LLVM output rejects code that uses the constructors or fields of these types.

## Floating point

`import Float.*` adds the type `Float64`, literals such as `1.5` and `2.0e-7`, and the operators `+ - * / == != < <= > >=` on it.

```scala
import Float.*

def distance(x: Float64, y: Float64): Float64 = { floatSqrt(x * x + y * y) }
def half(n: BigInt): Float64 = { floatOf(n) / 2.0 }
```

- Results are the same as in C, Java, Go or Python: IEEE 754 binary64, rounded to the nearest number. `0.1 + 0.2` is `0.30000000000000004`. Use [Decimal](../stdlib/Decimal.taut) for money.
- The operations are ordinary definitions on integers, so proofs can compute with them: `property p: 0.5 + 0.25 === 0.75 = by { refl }`. LLVM output uses the instructions of the processor instead. Tests compare both with Java. The other backends run the definitions, which is much slower.
- `Float64` and `BigInt` do not mix. `floatOf(n)` converts an integer. `floatFloor`, `floatCeiling` and `floatTruncate` return None for NaN and infinity.
- `floatText` writes the shortest text that `parseFloat` reads as the same number. `floatFixed(x, 2)` writes two digits after the point.
- As usual, `NaN == NaN` is false and `0.0 == -0.0` is true. The proposition `===` is about the values themselves, so it holds for NaN and itself.
- There is no `sin`, `exp` or `log`. Their results differ between C libraries, so a definition could not promise what native code computes.

## Input size and execution

Legacy `Csv` handles simple delimiters. `CsvTable`, `Json`, `Config` and the query strings and forms of `Web` read a text of any size that fits in memory. `parseCsvBounded(n, s)` reads at most `n` blocks of 64 characters, and unread input is an error. `parseConfigBounded` and `parseQueryStringBounded` limit the number of separators.

`tautic run` interprets the program and stops at an evaluation limit. In the single-shop 5,000-row test it reached that limit, and the JVM build completed. For large inputs, compile with `--backend llvm` or `--backend jvm`.
