# Calling C functions

A program can call the functions of a C library, such as SQLite or zlib. `foreign` declares what the program uses.

```tautic
object Versions {
  import Prelude.*
  import Result.*
  import Foreign.*

  foreign "sqlite3" type Db closed by sqlite3_close
  foreign "sqlite3" def sqlite3_open_v2(path: String, out db: Option[Db], flags: CInt, vfs: CPointer = 0): CInt
  foreign "sqlite3" def sqlite3_errmsg(borrow db: Db): String
  foreign "sqlite3" def sqlite3_close(own db: Db): CInt
  foreign "sqlite3" def sqlite3_libversion(): String

  def main: AppIO[Unit] = {
    do {
      val version <- callC(sqlite3_libversion)
      version match {
        case Result.Ok(text) => printLine(text)
        case Result.Err(reason) => printLine("Failed: " ++ reason)
      }
    }
  }
}
```

The text after `foreign` is the name of the library without `lib` and the ending. `"c"` and `"m"` are the standard library and its mathematics.

A declaration makes an ordinary function that only describes the call. `callC` performs it and returns a `Result`. `Foreign.taut` has `callC` for `AppIO`. `ForeignEffect.taut` has it for `Eff`, where it needs the capability `Native`. A program imports one of the two.

[SqliteNotes.taut](../examples/SqliteNotes.taut) is a complete program with a database, statements and rows.

## Types

| In the declaration | In C | In the program |
|---|---|---|
| `CInt`, `CUInt`, `CInt64`, `CUInt64`, `CLong`, `CULong`, `CSize` | `int`, `unsigned`, `int64_t`, `uint64_t`, `long`, `unsigned long`, `size_t` | `BigInt` |
| `Float64` | `double` | `Float64` |
| `String` | `const char *`, ended by a zero | `String` |
| `Sized[String, N]`, `Sized[Bytes, N]` | An address and then a length of the type `N` | `String`, `Bytes` |
| A `foreign` type | A pointer | A value of that type |
| `Option` of a text, `Sized` or a pointer | May be `NULL` | `Option.None` for `NULL` |
| `Unit`, only as a result | `void` | `Unit` |

- **Constants.** `flags: CInt = 6` always passes 6, and the program does not give this argument. An address can only be a constant: `vfs: CPointer = 0`.
- **Results through pointers.** `out db: Db` passes the address of a variable that C sets. The call returns these values after the result of the function, as `Pair.Mk(code, db)`. With several of them, the second part is a pair again.
- **Memory that C fills.** `out dest: Room[CULong]` passes memory and the address of its length. The program gives the size, and gets the `Bytes` that C wrote.
- **Results with a length.** C returns only the address of a text or bytes with a length, so the declaration names the function that gives the length. It is called with the same arguments: `foreign "sqlite3" def sqlite3_column_blob(borrow stmt: Stmt, column: CInt): Option[Sized[Bytes, CInt]] sized by sqlite3_column_bytes`.
- **Another name.** `foreign "m" def cosine(x: Float64): Float64 = "cos"` calls `cos`.

A text or bytes that C returns are copied at once. Structures, callbacks, functions with a variable number of arguments, and memory that the caller has to free cannot be declared. Write a small C library around such functions.

## Pointers

`foreign "sqlite3" type Db closed by sqlite3_close` declares a pointer and the function that closes it. `own` marks the parameter of a function that closes its pointer.

The program never holds the address. It holds a number that the runtime looks up:

- After a pointer is closed, a call with it returns `"closed"`. C is not called.
- A pointer that a call makes depends on the pointers passed to the call. Closing a database first closes the statements that were made from it.
- What is still open at the end of the program is closed then, the newest first. The type checker does not report a pointer that stays open, so close pointers in programs that run for long.
- Two threads never use a pointer, or pointers that depend on each other, at the same time.

Leave out `closed by` for a pointer that the program does not have to close.

## Failures

| Reason | Meaning |
|---|---|
| `"closed"` | The pointer was closed |
| `"null"` | C returned `NULL` where the declaration has no `Option` |
| `"range"` | A number does not fit the C type |
| `"text"` | A text contains the character 0, which ends a text in C |
| `"missing"` | The library or the function was not found |
| `"unavailable"` | The program runs without C, as in a simulation |

An error code of the C function is a normal result. The program has to check it.

## Running and compiling

`tautic run` and JARs load the library when the first function is called. They need only the library itself, in a place where the system looks for it: the standard folders, or those in `LD_LIBRARY_PATH` on Linux, `DYLD_LIBRARY_PATH` on macOS and `PATH` on Windows.

`--backend llvm` links the library, so it needs the development files, such as the package `libsqlite3-dev`. Name other folders in `LIBRARY_PATH`, or in `LIB` on Windows. A function that does not exist is an error of the linker.

`--backend native`, `c` and `wasm`, and the extraction to other languages, do not support `foreign`.

## What the proofs cover

The kernel learns nothing about C, and a declaration adds no axiom. A proof about a program holds for every possible answer of the C functions. The declaration itself is not checked against the header of the library. If the types or the number of arguments are wrong, the call can crash the program or corrupt its memory, as in C.
