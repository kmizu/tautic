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
- Also `readInput: AppIO[Option[String]]` (None at the end of input), `printError(text)`, `setExitCode(code)`, `failWith(text)` (both, with status 1), `getEnv(name)`, `currentMillis`, `sleepMillis(millis)`, `appendFile(path, text)`, `deleteFile(path)`, `listFiles(path): AppIO[Option[List[String]]]`. `--backend wasm` does not support them.
- Keep decisions in pure functions and leave only input and output in `AppIO`. Then the pure part can have properties.
- For streams, atomic file replacement and parallel jobs, use `Effect.*`, `Resources.*` and `CheckedTasks.*`. Look at them with `search` and `module`.
- Large text files: `foldFile(path, state, (s: S) => (line: String) => Option.Some(next)): AppIO[Option[S]]` reads line by line with a state of any type, such as a `Dict`. None from the function stops.
- Files that are not text: `readBytes(path): AppIO[Option[Bytes]]`, `writeBytes(path, bytes): AppIO[Bool]`, `appendBytes(path, bytes)`. Also `randomBytes(count)`.
- To replace a file safely, write a new one, then `syncFile(new)` and `moveFile(new, old)`. Both return `AppIO[Bool]`.
- Import `Bytes.*` for `bytesSize`, `bytesGet`, `bytesSlice`, `textBytes`, `bytesText`.
- TCP, HTTP, PostgreSQL, SQLite and C libraries: see the page `services`.

## Data

- JSON: `Json.*` builds and prints (`jStr`, `jArr`, `jsonEncode`), `JsonDecode.*` reads with error positions (`decodeDocument`, `decodeField`, `decodeFieldOr(key, fallback, read, json)`, `decodeOnly(keys, json)`). As methods in a `do` block: `x <- json.clone.field("x", decodeInteger)`, `.fieldOr(key, fallback, read)`, `.onlyFields(keys)`, then `yield`.
- Text: `Encoding` (UTF-8, hex, Base64, percent-encoding), `CodePoints` (`strLess`, `listSortStrings`, `asciiLower`, `strCodes`).
- Patterns: `Regex` (`regexChecked("\\d+", by { refl })`, `regexFind`, `regexFindAll`, `regexReplace`, `regexSplit`). No lookaround and no back-references.
- Floating point: `Float` (`Float64`, `1.5`, `+ - * /`, `<`, `floatOf`, `parseFloat`, `floatText`, `floatFixed`, `floatSqrt`). There is no `sin`, `exp` or `log`. Convert integers with `floatOf(n)`. `BigInt` and `Float64` do not mix.
- Dates and times: `Calendar`, `Time` (`parseDateTime`, `formatDateTimeAs`, `httpDate`, `parseDuration`). A point in time is milliseconds since 1970 in UTC.
- Digests: `Hash` (`sha256Text`, `hmacSha256`, `pbkdf2Sha256`, `crc32`), and `Bits` for 64-bit words.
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
tautic test src/Main.taut     # scenarios in src/Main.test.json, for a server with "requests": [{"path": "/", "response": "hi"}]
tautic fmt src
tautic own src                # ownership, needed for native code without a garbage collector
tautic compile src/Main.taut -o main   # native; --dev builds sooner without optimization; --backend wasm for WebAssembly
tautic add https://github.com/someone/csvkit --tag v1.2.0   # then: import csvkit.Table.*
```

A scenario file is a JSON array. `stdout` is compared exactly. `args`, `stdin` (lines), `files`, `denyWrites` and `expectFiles` are optional.

```json
[{"name": "no argument", "args": [], "stdout": "usage: FILE\n"}]
```
