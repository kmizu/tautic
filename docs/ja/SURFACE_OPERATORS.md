# 演算子と構文用インターフェース

演算子は固定で、ファイルで新しく宣言することはできない。構文を解析するのに、importした先の演算子表は要らない。

## 1. 自分の型で演算子を使う

`+`、`-`、`*`、`/`、`%` は、左側の値の型にメソッド `plus`、`minus`、`times`、`div`、`mod` があれば、それを呼ぶ。

```tautic
case class Point(x: BigInt, y: BigInt)

@method(plus)
def addPoints(a: Point, b: Point): Point = { Point(a.x + b.x, a.y + b.y) }

property same(a: Point, b: Point): a + b === addPoints(a, b) = by { refl }
```

呼び出す関数は左側の型だけで決まる。右側の型から探し直すことはない。`tautic run examples/Symbols.taut --strict` を実行すると `4` が返る。

## 2. 論理記号

`∧`、`∨`、`¬`、`→`、`∀`、`∃`、`≤`、`≥`、`≠` は、`and`、`or`、`not`、`=>`、`forall`、`exists`、`<=`、`>=`、`!==` と同じ意味になる。`and`、`or`、`not` は `Prelude` の普通の関数で、`and(A, B)` とも書ける。証明の値とパターンには `And(a, b)`、`Or.Left(a)`、`Or.Right(b)` を使う。

## 3. 優先順位

大きい数ほど強く結合する。

| 優先順位 | 演算子 | 結合 |
|---|---|---|
| 100 | 関数適用、型適用、メソッド選択 | 左 |
| 90 | 単項 `-`、`!`、`~` | 前置 |
| 80 | `*`、`/`、`%` | 左 |
| 70 | `+`、`-` | 左 |
| 65 | `::`、`++` | 右 |
| 60 | `<`、`<=`、`>`、`>=`、`==`、`!=` | 非結合 |
| 55 | &#124;&gt; | 左 |
| 50 | `===`、`!==` | 非結合 |
| 46 | `&&` | 左 |
| 45 | &#124;&#124; | 左 |
| 40 | `not` | 前置 |
| 30 | `and` | 左 |
| 20 | `or` | 左 |
| 10 | `=>` | 右 |

`a < b < c` のような非結合演算子の連続には括弧が要る。`not x === y` は `not (x === y)`。

## 4. 構文用インターフェース

[SurfaceHeader](../../src/main/scala/tautic/syntax/SurfaceHeader.scala) は、本体を解析せずに、モジュール名、importとその位置、宣言した名前、`export` した名前を集める。[SurfaceModules](../../src/main/scala/tautic/syntax/SurfaceModules.scala) はそれを使って依存先を探し、循環を報告する。

結果は `target/interfaces/*.tauti` に保存する。削除しても `.taut` から作り直せる。ソースのハッシュ、形式の版、チェックサムを記録し、壊れたファイルは読み飛ばす。型検査の結果は保存しない。

`tautic surface examples/Logic.taut --json`、[AIプロトコル](AI_PROTOCOL.md)の `surface`、LSPの `tautic/surface` は、同じ形式でこの情報を返す。検証済みとは限らない。

## 5. 診断

| 診断 | 原因 |
|---|---|
| P083 | ファイルで演算子を宣言した |
| P086 | importの循環 |
| P087 | 非結合演算子の連続。括弧で区切る |
| P089 | 使えない記号がある |

`sbt "testOnly tautic.syntax.OperatorSuite"` で確かめられる。
