# C の関数を呼ぶ

SQLite や zlib のような C のライブラリの関数を呼び出せます。使うものを `foreign` で宣言します。

```tautic
object Versions {
  import Prelude.*
  import Result.*
  import AppIO.*
  import CTypes.*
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

`foreign` の次の文字列は、`lib` と拡張子を除いたライブラリの名前です。`"c"` は標準ライブラリ、`"m"` はその数学関数です。

宣言すると、呼び出しの内容を表すだけの普通の関数ができます。実際に呼び出すのは `callC` で、結果は `Result` で返ります。`AppIO` 用の `callC` は `Foreign.taut`、`Eff` 用は `ForeignEffect.taut` にあり、どちらか一方をインポートします。`Eff` では権限 `Native` が必要です。

データベースを開き、文を実行して行を読むプログラムの全体は [SqliteNotes.taut](../../examples/SqliteNotes.taut) にあります。

## 型

| 宣言での型 | C の型 | プログラムでの型 |
|---|---|---|
| `CInt`、`CUInt`、`CInt64`、`CUInt64`、`CLong`、`CULong`、`CSize` | `int`、`unsigned`、`int64_t`、`uint64_t`、`long`、`unsigned long`、`size_t` | `BigInt` |
| `Float64` | `double` | `Float64` |
| `String` | 0 で終わる `const char *` | `String` |
| `Sized[String, N]`、`Sized[Bytes, N]` | アドレスと、それに続く型 `N` の長さ | `String`、`Bytes` |
| `foreign` で宣言した型 | ポインタ | その型の値 |
| 文字列、`Sized`、ポインタの `Option` | `NULL` になりうる | `NULL` は `Option.None` |
| `Unit`（結果のみ） | `void` | `Unit` |

- **定数**: `flags: CInt = 6` は常に 6 を渡し、プログラムではこの引数を書きません。アドレスは `vfs: CPointer = 0` のように、定数としてだけ書けます。
- **ポインタを通した結果**: `out db: Db` は、C が書き込む変数のアドレスを渡します。書き込まれた値は、`Pair.Mk(code, db)` のように関数の結果の後に返ります。複数あるときは、2 番目の要素がさらに `Pair` になります。
- **C が埋めるメモリ**: `out dest: Room[CULong]` は、メモリと、その長さのアドレスを渡します。プログラムは大きさを指定し、C が書いた分を `Bytes` で受け取ります。
- **長さのある結果**: C の関数が返すのは先頭のアドレスだけなので、長さを返す関数を宣言に書きます。その関数は同じ引数で呼ばれます。例: `foreign "sqlite3" def sqlite3_column_blob(borrow stmt: Stmt, column: CInt): Option[Sized[Bytes, CInt]] sized by sqlite3_column_bytes`
- **別の名前**: `foreign "m" def cosine(x: Float64): Float64 = "cos"` は `cos` を呼びます。

C が返した文字列とバイト列は、すぐに複製されます。構造体、コールバック、可変長引数の関数、呼び出し側が解放するメモリは宣言できません。そのような関数は、小さな C のライブラリで包んでください。

## ポインタ

`foreign "sqlite3" type Db closed by sqlite3_close` は、ポインタの型と、それを閉じる関数を宣言します。ポインタを閉じる関数の引数には `own` を付けます。

プログラムがアドレスを持つことはありません。持つのは番号で、実行時に対応するポインタを探します。

- 閉じたポインタを渡すと、C を呼ばずに `"closed"` を返します。
- 呼び出しで作られたポインタは、その呼び出しに渡したポインタに依存します。データベースを閉じると、そこから作った文が先に閉じられます。
- プログラムの終了時に開いているものは、新しい順に閉じられます。閉じ忘れは型検査では見つからないので、長く動くプログラムでは自分で閉じてください。
- 同じポインタや、依存関係のあるポインタを、二つのスレッドが同時に使うことはありません。

閉じる必要のないポインタでは `closed by` を省きます。

## 失敗

| 理由 | 意味 |
|---|---|
| `"closed"` | ポインタは閉じられている |
| `"null"` | 宣言に `Option` がないのに、C が `NULL` を返した |
| `"range"` | 数が C の型に収まらない |
| `"text"` | 文字列に、C では終わりを表す文字 0 が含まれている |
| `"missing"` | ライブラリか関数が見つからない |
| `"unavailable"` | シミュレーションなど、C を使えない環境で動いている |

C の関数が返すエラーコードは通常の結果です。プログラムで調べてください。

## 実行とコンパイル

`tautic run` は、最初に関数を呼ぶときにライブラリを読み込みます。必要なのはライブラリ本体だけです。標準の場所か、Linux では `LD_LIBRARY_PATH`、macOS では `DYLD_LIBRARY_PATH`、Windows では `PATH` のフォルダに置きます。

`--backend llvm` はライブラリをリンクするので、`libsqlite3-dev` パッケージのような開発用のファイルが必要です。ほかのフォルダは `LIBRARY_PATH`（Windows では `LIB`）で指定します。存在しない関数はリンク時にエラーになります。

WebAssembly 出力は `foreign` に対応していません。

## 証明が保証する範囲

カーネルは C について何も知らず、宣言によって公理が増えることもありません。プログラムについての証明は、C の関数がどんな結果を返しても成り立ちます。ただし、宣言がライブラリのヘッダーと合っているかは検査しません。型や引数の数を間違えると、C と同じように、プログラムが異常終了したり、メモリを壊したりすることがあります。
