# 加算的代数的エフェクト（`T + (Console, FileSys)!`）

Tautic は、返り値型にエフェクトを「足す」直感的な構文 **`T + E!` / `T + (E1, E2, ...)!`** によって、最小権限の副作用管理・仮想ファイルシステム（`MemFS`）による公理 0 の形式検証・`tautic run` による実実行・5 言語への 0 バイト証明消去抽出を統合しています（[stdlib/Effect.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Effect.taut)）。

---

## 1. エフェクトを「足す」構文

| 構文 | 展開される型 | 意味 |
| --- | --- | --- |
| `String` | `String` | 純粋計算（副作用なし） |
| `Unit + ()!` | `Eff[Pure, Unit]` | `Eff` 内の純粋計算 |
| `Unit + Console!` | `Eff[Console, Unit]` | `Console`（`printLine`, `print`, `readLine`）のみ許可 |
| `Unit + (Console, FileSys)!` | `Eff[EffAdd[Console, FileSys], Unit]` | `Console` と `FileSys` を許可 |
| `String + (Console, FileSys, Args, Fail)!` | `Eff[EffAdd[Console, ...], String]` | CLI・ファイル・失敗エフェクトを合成 |

---

## 2. 最小権限のコンパイル時保証

各エフェクト操作は `requires (HasEff[Cap](E))` を持ち、エラボレータが自動で証拠を合成します。宣言されていないエフェクトを呼ぶと **コンパイル時に `E066` で拒否** されます。

```scala
import Prelude.*
import Effect.*

// 型によって FileSys や Fail を使わないことが保証される
def logBanner(title: String): Unit + Console! = {
  printLine[Console]("=== " ++ title ++ " ===")
}

// コンパイル時エラー E066: Console に FileSys は含まれない！
// def illegalWrite: Bool + Console! = writeFile[Console]("secret.txt", "nope")
```

`HasEff` / `SubRow` の証拠はすべて `Prop` に属するため、5 言語コード抽出時には **0 バイトに完全消去** されます。

---

## 3. エフェクトの持ち上げ（`liftEff`）とハンドラ（`handleFail`）

小さいエフェクト集合の関数を大きいエフェクト行へ合成するには `liftEff`（`SubRow` 証拠は自動合成）、失敗を捕捉して回復するには `handleFail` を使います。

```scala
def readRequired(path: String): String + (FileSys, Fail)! = do {
  val opt <- readFile[EffAdd[FileSys, Fail]](path)
  opt match {
    case Option.Some(content) => pure[EffAdd[FileSys, Fail], String](content)
    case Option.None          => raise[EffAdd[FileSys, Fail], String]("Missing file: " ++ path)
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

## 4. `MemFS` による公理 0 の形式検証と `tautic run` 実実行

組み込みのインメモリ仮想ファイルシステム（`MemFS`）と純粋インタープリタ `runEffect` により、**ファイル読み書き・標準出力・エラー回復まで含めて公理 0 で形式検証**できます。

```scala
property saveAndLoadRoundTripVerified:
  runEffect[EffAdd[Console, EffAdd[FileSys, Fail]], String](
    saveAndLoadReport("out.txt", "OK-200"),
    emptyWorld
  ).outcome === Either.Right[String, String]("OK-200") = by {
  reflexivity
}
```

同じ検証済みプログラムを、そのまま実環境（実 `stdin`/`stdout`/ファイルシステム/CLI 引数）で直接実行できます。

```bash
./bin/tautic run examples/VerifiedEffects.taut --strict -- Alice
# 出力:
# === Tautic Effects ===
# Hello, Alice!
```

完全なサンプルは [examples/VerifiedEffects.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEffects.taut) を参照してください。
