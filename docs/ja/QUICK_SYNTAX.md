# Tautic の基本構文と並行処理

`def` の本体は式が一つでも必ず `{ ... }` で囲む。たとえば `def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n }` と書く（`import Prelude.*` が必要）。`partial def` と `mutual` 内の各定義にも同じ規則が適用される。`do` が本体なら `= { do { ... } }` と書く。外側の波括弧を省くと `P082` になる。証明は引き続き `property ... = by { ... }` と書ける。

`BigInt` は任意精度の符号付き整数、`BigUInt` は負にならない整数（`2 - 5` は `0`）。旧版の型注釈 `Z` は `BigInt` に置き換える。リテラルの `42z` や `-1z` はそのまま使える。

整数の変換関数も改名した。旧名は組み込み関数としては使えない。

| 旧名 | 新しい書き方 | 結果 |
|---|---|---|
| `strToZ` | `strToBigInt("-42")` | `-42z`。変換に失敗したときは `0z` |
| `strIsZ` | `strIsBigInt("42x")` | `false` |
| `zToString` | `bigIntToString(-42z)` | `"-42"`。`n.toString` も使える |
| `parseZ` | `parseBigInt("42x")` | `Option.None`。`import String.*` が必要 |
| `zMod` | `bigIntMod(-7z, 3z)` | `2z`。剰余は非負で、除数がゼロなら `0z` |

`import Math.*` で使える関数は `absBigInt`、`minBigInt`、`maxBigInt`、`clampBigInt`、`signBigInt`、`powBigInt`、`isEvenBigInt`。

最初に [ScalaStyle](../../examples/ScalaStyle.taut)、[QuickEffects](../../examples/QuickEffects.taut)、[QuickTasks](../../examples/QuickTasks.taut)、[QuickStreams](../../examples/QuickStreams.taut)、[QuickOwnership](../../examples/QuickOwnership.taut) を試せる。各例には結果を確かめる `property` がある。検査中は実ファイルを変更しない。

~~~powershell
.\bin\tautic.cmd check examples\ScalaStyle.taut --strict --total
.\bin\tautic.cmd check examples\QuickEffects.taut --strict --total
.\bin\tautic.cmd check examples\QuickTasks.taut --strict --total
.\bin\tautic.cmd check examples\QuickStreams.taut --strict --total
.\bin\tautic.cmd check examples\QuickOwnership.taut --strict --total
sbt "testOnly tautic.backend.QuickSyntaxSuite"
~~~

## リストと関数

~~~tautic
object Alerts {
  import List.*

  def labels(lines: List[String]): List[String] = {
    lines.filter { line => line.contains("ERROR") }.map { line =>
      val message = line.trim
      "alert: " + message
    }
  }

  def main: List[String] = { labels(["ok", "  ERROR timeout ", "ERROR retry"]) }
  property ordered: main === ["alert: ERROR timeout", "alert: ERROR retry"] = by { refl }
}
~~~

宣言を `object 名前 { ... }` にまとめる。`object` は予約語なので、変数名や関数名には使えない。リストの型は `List[String]`、値は `["a", "b"]`、空リストは `[]`。分解には `case [] => ...` と `case head :: tail => ...` が使える。条件分岐は `if (条件) 値1 else 値2` と書き、複数行の枝は波括弧で囲む。

~~~tautic
import Prelude.*

def choose(a: String, b: String, score: (String, String) => BigInt): String = {
  if (score(a, b) < 0) b else a
}

def longer(a: String, b: String): String = {
  choose(a, b) { (x, y) => x.length - y.length }
}
~~~

最後の関数引数は波括弧で渡せる。型の位置にある `(String, String) => BigInt` は2引数の関数。値の位置では `(x, y) => ...` と名前を付ける。`() => String` は `Unit => String` の略で、`f()` で呼び出す。空の値 `()` は `Unit.Mk` と同じ。複数の名前だけを並べる列挙型は `enum Severity { case Info, Warning, Error }` と書ける。

文字列の連結は `a + b`、リストの連結は `xs ++ ys` と書く。文字列には `.length`、`.trim`、`.contains(s)`、`.startsWith(s)`、`.indexOf(s)`、`.slice(from, until)`、`.replace(old, replacement)` が使える。数値 `BigInt` を連結するときは `.toString` か文字列補間を使う。文字列の長さは `BigInt`、リストの長さは `BigUInt`。

## 演算子

演算子は決まっていて、ファイルで新しく作ることはできない。そのため、importを読まなくても、前から順に構文を解析できる。`import Prelude.*` で `not A`、`A and B`、`A or B` を使える。`not x === y` は `not (x === y)`、`not A and B` は `(not A) and B`。`and` と `or` は左結合。

自分の型で `+`、`-`、`*`、`/`、`%` を使うには、関数に `plus`、`minus`、`times`、`div`、`mod` というメソッド名を付ける。どの関数を呼ぶかは、左側の値の型で決まる。

~~~tautic
import Prelude.*

case class Point(x: BigInt, y: BigInt)

@method(plus)
def addPoints(a: Point, b: Point): Point = { Point(a.x + b.x, a.y + b.y) }

property sum: Point(1z, 2z) + Point(3z, 4z) === Point(4z, 6z) = by { refl }
property same(a: Point, b: Point): a + b === addPoints(a, b) = by { refl }
~~~

英字の代わりに論理記号でも書ける。どちらで書いても意味は同じ。

| 記号 | 同じ意味の書き方 | 記号 | 同じ意味の書き方 |
| --- | --- | --- | --- |
| `∧` | `and` | `∃` | `exists` |
| `∨` | `or` | `≤` | `<=` |
| `¬` | `not` | `≥` | `>=` |
| `→` | `=>` | `≠` | `!==` |
| `∀` | `forall` | | |

見本は [Symbols.taut](../../examples/Symbols.taut)、優先順位は[演算子と構文](SURFACE_OPERATORS.md)にある。

## 証明を組み立てて分解する

`A and B` は両方の証明を持つ。作るときも分解するときも `And(a, b)` と書く。`A or B` は片方の証明を持ち、`Or.Left(a)` と `Or.Right(b)` で左右を区別する。両側が同じ型の `A or A` でも区別できる。`and` は `or` より強く結合する。

~~~tautic
object ProofValues {
  import Prelude.*

  def swap[A: Prop, B: Prop](p: A and B): B and A = {
    p match {
      case And(a, b) => And(b, a)
    }
  }

  def flip[A: Prop, B: Prop](p: A or B): B or A = {
    p match {
      case Or.Left(a) => Or.Right(a)
      case Or.Right(b) => Or.Left(b)
    }
  }
}
~~~

[ProofValues](../../examples/ProofValues.taut) では、同じ型の左右を作る例も試せる。証明の分解には `Prop` の制約がある。たとえば `A or B` の左右を実行時の数値に変換することはできない。実行時に分岐したい場合は `Either[A, B]` を使う。

## 関数の型に権限を一度書く

~~~tautic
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
~~~

`do` の中は上から順に実行する。`name <- readLine()` は操作の結果を受け取り、`val message = ...` は値に名前を付ける。`yield 値` に到達すると、その値を返して直近の `do` を抜ける。空の名前なら `"empty"` が返り、`printLine` は実行されない。名前があれば表示後に `message` を返す。

- `if (条件) yield 値` と `if (条件) { yield 値 }` が使える。条件が偽なら次の行に進む。偽のときにも結果が必要になる。
- 複数の `yield` があっても最初に実行した一つだけが有効。条件なしの `yield` より後の行も検査するが、実行はしない。
- 内側の `do` を抜けると、外側の `do` はその結果を受け取って続く。末尾を `printLine(message)` で終えて `yield` を省略すると、その経路の戻り値は `Unit` になる。すべての経路で結果の型を揃える。
- 以前の `do { ... } yield 値` も読める。新しい例と補完では `yield` を波括弧の内側に置く。

期待される型が `Eff[Console, String]` のとき、返り値の `Eff` の第1引数が暗黙の型引数に直接対応する関数には、その行を渡してから権限を検査する。`readLine()` を `readFile("data")` に変えると `E066` になる。期待型のない箇所や推論できない式では `readLine[Console]()` のように明示できる。

## 子ごとに順序を書き、群で並行度を指定する

`parallel(limit = 2)(a, b, c)` の第2引数リストでは、コンマで区切った式が一つずつ独立した子になる。下の例では、二つのコピーと文字数の集計のうち最大2件が同時に動く。各コピーの読み取りと保存はこの順で実行する。

~~~tautic
import Prelude.*
import List.*
import Parallel.*
import Resources.*
import Effect.*

def copyTo(dest: String): Job([Claim.Read("input.txt"), Claim.Own(dest)]) = {
  job {
    text <- load("input.txt")
    save(dest, text)
    yield dest
  }
}

def main: Parallel[ResourceRow] = {
  parallel(limit = 2)(
    copyTo("a.txt"),
    copyTo("b.txt"),
    do {
      text <- load("input.txt")
      yield "characters=" + text.length.toString
    }
  )
}
~~~

子を直接書くときは `do { ... yield 値 }`、再利用する関数の本体には `job { ... yield 値 }` を使う。どちらもここでは資源を型に記録した `Job` を作る。通常の関数の `do` は上のコンソール例のように `Eff` を組み立てる。

実行すると作業ディレクトリの `input.txt` を読み、**`a.txt` と `b.txt` を置き換える**。テストでは一時ディレクトリを使う。入力が改行なしの `あ😀` なら、成功時の標準出力は引数順に `a.txt`、`b.txt`、`characters=2` の3行。子の完了順や各書き込みの公開順には制約を置かない。

子は0個以上。`dir` は読み書きするディレクトリで、既定値は `"."`。`limit` は1から64までの同時実行数。静的に範囲外なら `E097`、実行時に範囲外なら終了処理へ `Left("width")` を渡す。群の型は `Parallel[ResourceRow]`。実行時にファイル数が決まる一括処理には [Tasks.Batch](../../examples/AsyncStreams.taut) も使える。

| 子の中での書き方 | 意味 | 他の子との共有 |
|---|---|---|
| `s <- load(key)` | ファイル全体を読む | 読み手同士で共有 |
| `s <- lines(key, seed) { (acc, line) => ... }` | 行ごとに文字列の状態を更新する | 読み手同士で共有 |
| `save(key, s)` | ファイルを置き換える | 同じキーを占有 |
| `s <- receive()` | 標準入力を読む | 入力を占有 |
| `send(s)` | 子の実行中に出力する | 出力を占有 |
| `args <- arguments()` | 引数の一覧を受け取る | 共有可 |

`lines` の例は `text <- lines("data", "") { (a, s) => Option.Some[String](a + s) }`。行ごとの関数が `None` を返すと失敗する。[QuickStreams](../../examples/QuickStreams.taut) は同じファイルを2回、別々の子で行単位に読み、行数と最長行を求める。同じ長さの行が複数あれば最初の行を残す。全行をリストに保存する必要はない。

### 子を途中で終了する

[EarlyYield](../../examples/EarlyYield.taut) は入力が空なら、既存の `output.txt` を変更せずに `"skipped"` を返す。もう一つの子はそのまま実行され、結果は `["skipped", "joined"]` になる。空でなければ `output.txt` を置き換える。

~~~tautic
import Prelude.*
import List.*
import Parallel.*
import Resources.*
import Effect.*

def main: Parallel[ResourceRow] = {
  parallel(limit = 2)(
    do {
      text <- load("input.txt")
      if (text == "") yield "skipped"
      save("output.txt", text)
      yield "saved"
    },
    do { yield "joined" }
  )
}
~~~

途中で抜ける経路では、残りの操作に対応する `Job.Skip` を使って `Job.Done` に進む。これによりどちらの経路も同じ資源の型を持つ。実行時に書き込みを飛ばせる場合も、競合検査では書き込み先を含める。`yield` より前の出力や保存は残る。

各子は `yield 文字列` か `fail 理由` で終える。読み書きの失敗後はその子の残りの操作を行わない。標準の終了処理は失敗を `Fail` に伝える。例えば先頭の子の読み込み失敗は `child:0:load failed: input.txt` になる。

合流後の処理は `parallel(limit = 2, dir = "data", onComplete = finish)(...)` のように指定する。`finish` の型は `Either[String,List[String]] => Eff[ResourceRow,Unit]`。成功時に受け取るリストは引数順。失敗前に公開したファイルや `send` の出力は巻き戻さない。

### 競合を検出する仕組み

2番目の `copyTo` の引数を `"a" + ".txt"` に変えて `check --format ai` で検査すると、`E099` が両方の子と正規化したキーを示す。同じ子の中で順に読み書きすることはできる。

1. 子の式の展開で各操作の後に必要な `Claim` の列を構築する。
2. 検査した各子の型 `Job(uses)` から資源を取得し、後続の子と `checkClaims` で比較する。
3. 結果が `Clear` に簡約できれば `Group.Add` に `refl` を渡す。最後に `runGroup` を含む項全体をカーネルで型検査する。[テスト](../../src/test/scala/tautic/backend/QuickSyntaxSuite.scala) には手書きした項との等しさの証明もある。

キーは最初の操作前の `val` や関数の引数で指定できる。操作開始後に束縛した変数をキーに使うと `P076`。`parallel(limit = ...)` で群の構築時に競合がないと判定できなければ `E099`。明示的な証明が必要な場合は [Group.Add](../../stdlib/Resources.taut) を直接使える。

ディレクトリは呼び出し側が管理する。キーは小文字英数字と `_-.` からなる1～64文字の単一ファイル名で、末尾の点、予約デバイス名、`.tautic-` を含む名前は使えない。同じ群内の論理キーを検査する。異なるキーを同じ実体に結びつけるリンクや外部プロセスの更新は[対象外](RESOURCE_OWNERSHIP.md)。

引数からコピー先を受け取るときは [`parallel.map` と `parallel.checked`](CHECKED_TASKS.md) を使える。群全体の検査が終わるまで子は起動しない。

### 以前のコードからの移行

従来の構文も引き続き読み込める。補完と `syntaxGuide` には新しい形式を表示する。

| 従来 | 現在 |
|---|---|
| `parallel in "." limit 2 { task a = f() task b = g() }` | `parallel(limit = 2)(f(), g())` |
| `parallel checked in "." limit 2 { task copy each dest in names = copy(dest) }` | `parallel.map(names, limit = 2) { dest => copy(dest) }` |
| `task summary { val s <- load("a") yield s }` | `do { s <- load("a") yield s }` |
| `then report` | 第1引数リストに `onComplete = report` を指定 |

診断では固定個の子を `copyTo#1`、`copyTo#2` のように関数名と引数位置で区別する。直接書いた `do` の場合は `job#1` などになる。実行時の `child:0:...` の番号は従来どおり0始まり。

## 複数の群と可変配列

`Pooled.*` と `Resources.*` をインポートすると、[ShardAudit](../../examples/ShardAudit.taut) のように処理を群にまとめられる。

~~~tautic
import Prelude.*
import List.*
import Option.*
import Effect.*
import Parallel.*
import Pooled.*
import Resources.*

def scan(path: String): () => Eff[ResourceRow, String] = {
  () => do {
    count <- foldLines(path, "0") { (acc, line) =>
      Option.Some[String]((strToBigInt(acc) + 1).toString)
    }
    count match {
      case Option.None => raise[ResourceRow, String]("read:" + path)
      case Option.Some(n) => pure[ResourceRow, String](n)
    }
  }
}

def service(name: String): Parallel[ResourceRow] = {
  parallel.group(limit = 2)(
    scan(name + ".0.log"),
    scan(name + ".1.log"),
    scan(name + ".2.log"),
  )
}

def groups: List[Parallel[ResourceRow]] = { [service("api"), service("billing"), service("search"), service("web")] }
def main: Parallel[ResourceRow] = { parallel.dynamic(groups, limit = 4) }
~~~

| 書き方 | 受け取るものと実行方法 |
|---|---|
| `parallel(limit = 2)(...)` | 資源を検査する `Job`。各子は `do` で書ける |
| `parallel.group(limit = 2)(...)` | `() => Eff[ResourceRow, String]` の子。共有する入出力の競合は呼び出し側で管理する |
| `parallel.pooled(limit = 4)(a, b)` | 群を固定幅で実行し、毎回の合流後に次の子を選ぶ |
| `parallel.dynamic([a, b], limit = 4)` | 空いたワーカーがすぐに次の子を選ぶ |

下の3形式は、一覧を第1引数に渡す書き方と、子や群を2組目の括弧に列挙する書き方の両方に対応する。既定の効果行は `ResourceRow`。別の行を使うときは `parallel.dynamic[Row](groups, limit = 4)` のように指定する。`parallel.group` の既定の終了処理は `printTaskResults`。別の行ではその行に合う `onComplete` を指定する。

~~~tautic
import Prelude.*
import Region.*
import Effect.*

def edit: Eff[Pure, Option[String]] = {
  localMemory(["old", "backup"]) { cells =>
    val before = cells(0)
    cells(0) = "new"
    cells.swap(0, 1)
    before + "/" + cells(1)
  }
}
~~~

結果は `Some("old/new")`。最後の式が文字列の結果になる。範囲外なら `None`。配列そのものを返したり捕捉したりできない。分岐や別のラムダの中で値が必要なら、先に `val value = cells(i)` で読み取る。操作列だけを作る `Region { cells => ... }` は、後で `localMemory(seed, code)` に渡せる。[動的配分と可変配列の仕様](DYNAMIC_MEMORY.md)も参照。

## 引数の渡し方を書く

~~~tautic
import Prelude.*

def size(borrow text: String): BigInt = { text.length }
def pick(own first: String, own second: String): String = {
  if (size(first) < size(second)) second
  else first
}
~~~

`borrow` の引数は読むだけで、呼び出し側に残る。`own` の引数は、関数が返したり格納したりできる。規則の全体は[所有権の検査](OWNERSHIP.md)を参照。

## エディタと生成ツール

LSP の補完と [serve の syntaxGuide](AI_PROTOCOL.md) は同じテンプレートを使う。`checkSource` で候補を繰り返し検査し、`result.valid` と診断を確認してから `loadSource` で登録できる。`E099` の `task`、`otherTask`、`otherSpan`、`claims` を参照すると、修正対象を絞り込める。
