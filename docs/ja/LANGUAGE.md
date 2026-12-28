# 言語ガイド

このガイドは、例を使って言語を説明する。構文、演算子、名前の規則の正確な定義は[言語仕様](REFERENCE.md)にある。以前の版から変わった点と、1.0 に向けた方針は[互換性](COMPATIBILITY.md)にまとめた。

`def` の本体は式が一つでも必ず `{ ... }` で囲む。たとえば `def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n }` と書く（`import Prelude.*` が必要）。`partial def` と `mutual` 内の各定義にも同じ規則が適用される。`do` が本体なら `= { do { ... } }` と書く。外側の波括弧を省くと `P082` になる。証明は引き続き `property ... = by { ... }` と書ける。

`BigInt` は任意精度の符号付き整数で、リテラルは `42z` や `-1z`。`BigUInt` は負にならない整数で、大きさに上限はない。`2 - 5` は `0` になる。`strToBigInt` は、整数として読めない文字列に `0z` を返す。ゼロと区別したいときは、`String.*` の `parseBigInt` を使う。結果は `Option[BigInt]` になる。

Tautic はインデントに依存せず、ブロックを波括弧で囲む。条件式は `if (条件) 値1 else 値2` と書く。複数の式を含む枝には `{ ... }` を使う。

## 基本の書き方

```tautic
object Alerts {
  import List.*

  def labels(lines: List[String]): List[String] = {
    lines.filter { line => line.contains("ERROR") }.map { line =>
      val message = line.trim
      "alert: " + message
    }
  }

  def main: List[String] = { labels(["ok", " ERROR timeout "]) }
  property result: main === ["alert: ERROR timeout"] = by { refl }
}
```

- 宣言は `object 名前 { ... }` にまとめる。引数のない列挙子は `enum Color { case Red, Green, Blue }` のように並べられる。
- リストの型は `List[A]`、リテラルは `[a, b]` と `[]`。パターンは `case []` と `case x :: xs`。引数やリストの最後のカンマは省略できる。行頭の `[` と `(` は、前の行の続きではなく新しい式になる。
- 最後の引数が関数なら `choose(a, b) { (x, y) => x.length - y.length }` と書ける。型は `(String, String) => BigInt`。名前付きの `(x: String, y: String) => BigInt` も使える。遅延する関数は `() => A`、その呼び出しは `f()`。値の `()` は `Unit.Mk`。
- `a + b` は文字列同士の連結にも使える。数値を含める場合は `s"件数=${n}"` または `"件数=" + n.toString`。リスト同士は `xs ++ ys`。
- 効果の型は `Eff[Console, String]` と書ける。`do { ... yield 値 }` は最初に実行した `yield` でそのブロックを抜ける。群の動的な配分は `parallel.dynamic(groups, limit = 4)`。可変配列は `localMemory(["a"]) { cells => cells(0) }` のように専用のブロックで使う。

[動作する例](../../examples/ScalaStyle.taut)と[並行処理・所有権の構文ガイド](QUICK_SYNTAX.md)も参照。

## 公開する宣言と、別名つきの import

ほかのファイルから使えるのは、前に `export` を付けた宣言だけ。`export` のない宣言の名前は、別のファイルで別の用途に使える。

```tautic
object Report {
  import Prelude.*
  import BigUInt as N

  def twice(n: N.BigUInt): N.BigUInt = { N.add(n, n) }
  export def total(borrow n: N.BigUInt): N.BigUInt = { twice(n) }
  property three: total(3) === 6 = by { refl }
}
```

- `export` は、`def`、`partial def`、`val`、`property`、`spec`、`enum`、`case class`、`trait`、`given`、`axiom`、`machine`、`foreign` のすぐ前に書く。アノテーションがあれば、その後に置く。`mutual` の中では、宣言ごとに書く。
- 公開する関数の引数には、`own`、`borrow`、`once` を書く。詳しくは[所有権](OWNERSHIP.md)。`export` がなければ、推論される。
- 読み込んだモジュールが import している名前は、入ってこない。足りない import はエラーに示される。名前を引き継いで公開するには、import したうえで `export { name, other }` と書く。
- `export` が決めるのは名前だけで、定義の中身は隠さない。公開関数が `export` のない関数を呼んでいても、ほかのファイルの証明で展開できる。
- 一つのプロジェクトの中では、公開名の名前空間は一つ。同じ名前を公開する二つのファイルを読み込むと、片方に別名を付けても衝突する。[パッケージ](#パッケージ)や標準ライブラリの名前とは衝突しない。

`import BigUInt as N` と書くと、`BigUInt.taut` の公開名を、型も含めて `N.add` や `N.BigUInt` の形で使える。`import BigUInt.*` を別に書かない限り、`add` だけではエラー（`E061`）になり、`N.add` と書くよう案内が出る。構築子は短い名前のまま使える。別名は大文字で始め、ほかの別名やファイル内の型と重ならない名前にする。

`import BigUInt.{add}` と書くと、`BigUInt.taut` のほかの名前は、`mul` も型の `BigUInt` も入らない。`BigUInt.mul` と書くか、一覧に加える。

`tautic surface FILE` は、ファイルが公開している宣言を、本体を除いて型とともに表示する。

## パッケージ

[`tautic add`](TOOLING.md#パッケージの利用tautic-addtautic-fetch) で加えたパッケージのモジュールは、前にパッケージの名前を付けて読み込む。

```scala
import csvkit.Table.*          // Table.taut が宣言するすべての名前
import csvkit.Table.{parse}    // parse だけ
import csvkit.Table as T       // T.parse、T.Row、T.Row(1z, "a")
```

- パッケージの名前は独立している。プロジェクトで `parse` を宣言してもよく、二つのパッケージがどちらも `Table` というモジュールを持っていてもよい。プロジェクトで宣言した名前が優先される。
- 使った名前を、読み込んだ二つのモジュールが宣言しているときは、両方を示すエラー（`E061`）になる。片方に別名を付けて `T.parse` と書く。
- 読み込まれるのは、そのモジュール自身が宣言した名前だけ。モジュールがさらに読み込んだ名前は含まない。
- パッケージから見えるのは、自分のモジュール、自分のマニフェストに書いたパッケージ、標準ライブラリだけで、プロジェクトは見えない。
- 標準ライブラリに同じ名前があるときは、パッケージやプロジェクトの宣言が優先される。ライブラリの側は `List.length` のように書く。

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

## 宣言構文

### 帰納的データ型（`enum`）

```tautic
enum BigUInt: Type {
  case Zero
  case Succ(pred: BigUInt)
}

// 添字付き帰納族（長さ付きベクタ）
enum Vec[Element](size: BigUInt): Type {
  case Nil: Vec[Element](BigUInt.Zero)
  case Cons(tailSize: BigUInt, head: Element, tail: Vec[Element](tailSize)): Vec[Element](BigUInt.Succ(tailSize))
}

// 命題は Prop に属し、コンパイル時に完全に消去される
enum Le(lower: BigUInt, upper: BigUInt): Prop {
  case Refl(value: BigUInt): Le(value, value)
  case Step(lower: BigUInt, upper: BigUInt, prev: Le(lower, upper)): Le(lower, BigUInt.Succ(upper))
}
```

### レコード型（`case class`）

```tautic
case class Pair[First, Second](first: First, second: Second)

def swap[A, B](pair: Pair[A, B]): Pair[B, A] = {
  Pair(pair.second, pair.first)
}
```

### 型クラス（`trait`、`given`、`using`）

`trait` は、型が持つ演算と法則に名前を付ける。`given` は、ある型についてそれらを与える。`using` の引数はその値を受け取り、呼び出し側は使う値の名前を書く。

```tautic
import Prelude.*
import List.*

trait Monoid[A] {
  def combine(x: A, y: A): A
  def empty: A
  property left(x: A): combine(empty, x) === x
}

given sum: Monoid[BigInt] {
  def combine(x, y) = x + y
  def empty = 0z
  property left(x) = by { omega }
}

def concat[A](using Monoid[A])(items: List[A]): A = {
  items match {
    case [] => Monoid.empty
    case item :: rest => item.combine(concat(rest))
  }
}

#eval concat(using sum)([1z, 2z, 3z]) // 6
```

- `Monoid.combine(x, y)` と `x.combine(y)` は、型に合う値を使う。`Monoid.empty[BigInt]` のように型を書くこともできる。
- `(using ...)` は型引数のすぐ後に書く。`(using m: Monoid[A])` と名前を付けると、法則を `m.left(x)` として使える。
- `given both[A, B](using Monoid[A], Monoid[B]): Monoid[Pair[A, B]]` のように、`given` にも引数を付けられる。
- 別の `trait` を型とするフィールドも持てる。`Monoid` のフィールドを持つ `Group` は、`Monoid` が必要な場所でも使える。
- 使う値は `concat(using sum)(items)` や `concat(using both(using sum, sum))(pairs)` のように、呼び出しに書く。コンパイラは `given` を探さない。そのため、import を変えても呼び出しの意味は変わらない。
- 関数の中では、型の合う引数がスコープにあれば省ける。上の `concat(rest)` がその例。なければエラー（`E122`）になり、合う `given` の名前が示される。

渡した値は普通の引数で、カーネルがほかの引数と同じように検査する。ネイティブコードでは、`trait` の値を使うたびに複製する。例は [Traits.taut](../../examples/Traits.taut)。

### 値としての型（宇宙）

型は、リストの要素、関数の引数、等式の両辺にもなれる。`Type` に対して書いた定義が、そのまま使える。

```tautic
import Prelude.*
import List.*

def columns: List[Type] = { [String, BigInt] ++ [Bool] }

property columnCount: length(columns) === 3 = by { refl }

property sameLists(left: Type, right: Type, same: left === right): List[left] === List[right] = by {
  rewrite(same)
  refl
}
```

- `Type` 自身の型は `Type1`、その型は `Type2` と続く。型のリストは `Type1` に属する。
- 大きな宇宙が必要な場所では、定義の宇宙をすべて引き上げた写しを処理系が作り、カーネルが検査する。メッセージやゴールでは `List^1` のように表示する。型は消去されるので、コンパイル後のコードに写しはない。
- `trait` も同じように使える。`Monoid[List[A]]` の `given` は、型のリストもつなげる。
- `enum`、`case class`、`trait` は、フィールドが収まる最も低い宇宙に属する。`: Type1` のように明示することもできる。

`List^1[BigInt]` と `List[BigInt]` は別の型になる。そのため、`f[A, B](xs: List[A], y: B)` に `List[BigInt]` と、`y` として型を同時に渡すことはできない。公理は、宣言した宇宙でだけ成り立つ。例は [Universes.taut](../../examples/Universes.taut)。

### 再帰関数（`def`）と性質（`property` / `spec`）

- 角括弧の型パラメータ `[A, B]` は呼び出し側で暗黙引数として推論されます。
- 構造的再帰における減少引数は自動的に検出されます（必要に応じて `@decreasing(paramName)` で明示可能）。
- 性質の本体は直接の証明項として記述することも、`by { ... }` タクティクブロックで記述することもできます。
- `@simp` アノテーションを付けた等式性質は、`simp` タクティクの書き換え規則に登録されます。

```tautic
import Prelude.*
import BigUInt.*

@simp
property plusZero(value: BigUInt): value + 0 === value = by {
  induction(value) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      simp(ih)
    }
  }
}
```

### 相互構造的再帰（`mutual { ... }`）

同一の帰納型に対して構造的に減少する相互再帰関数は、カーネルの `MutualFix` により停止性が検証されます。

```tautic
import Prelude.*
import BigUInt.{BigUInt}

mutual {
  def isEven(value: BigUInt): Bool = {
    value match {
      case BigUInt.Zero => true
      case BigUInt.Succ(pred) => isOdd(pred)
    }
  }

  def isOdd(value: BigUInt): Bool = {
    value match {
      case BigUInt.Zero => false
      case BigUInt.Succ(pred) => isEven(pred)
    }
  }
}
```

### 入れ子と相互の型

コンストラクタは、`List[Rose[A]]` のように、自身の型をほかの型の中に入れて持てる。互いに参照する型は、1 つの `mutual` にまとめる。その上の関数は、型ごとに 1 つずつ、別の `mutual` に書く。

```tautic
object Folders {
  import Prelude.*
  import List.*

  mutual {
    case class Folder(name: String, items: List[Item])

    enum Item {
      case File(name: String, bytes: BigInt)
      case Sub(folder: Folder)
    }
  }

  mutual {
    def total(folder: Folder): BigInt = { totals(folder.items) }

    def totals(items: List[Item]): BigInt = {
      items match {
        case Nil => 0z
        case Cons(File(_, bytes), rest) => bytes + totals(rest)
        case Cons(Sub(folder), rest) => total(folder) + totals(rest)
      }
    }
  }
}
```

こうした型についての性質を帰納法で示すには、型ごとに 1 つの `property` を `mutual` の中に書く。小さい部分についての再帰呼び出しが、帰納法の仮定になる。例は [NestedTypes.taut](../../examples/NestedTypes.taut)。

- 1 つの `mutual` に書く型は、型引数と宇宙が同じでなければならない（`K037`）。
- 入れ子にできるのは、外側の型が型引数を正の位置だけで使う場合に限る。`List`、`Option`、`Pair` は使える。`A => BigUInt` のフィールドを持つ型は使えない（`K006`）。
- 再帰呼び出しには、パターンやフィールドで取り出した部分を渡す。`children.map(size)` は通らないので、リストの上の関数を書く。
- `induction` が仮定を作るのは、`Expr` のような直接のフィールドだけ。`List[Expr]` の要素や、同じ `mutual` のほかの型については作らない。
- `mutual` の中では、`requires`、`ensures`、`termination_by` を使えない。

### 整礎再帰（`termination_by` / `decreasing_by`）

`import WellFounded.*` を読み込むと、構成的到達可能性述語 `Acc[BigUInt, Lt]`（公理 0）に基づく整礎再帰を記述できます。`fuel: BigUInt` を引き回すことなくユークリッドの互除法 `gcd`、除算 `divBigUInt`、剰余 `modBigUInt`、クイックソート `quickSort` 等を自然に定義でき、`Acc` と `Lt` の証明項はコンパイル時に完全に消去されます。

```tautic
import BigUInt.*
import List.*
import WellFounded.*

def sortDemo(items: List[BigUInt]): List[BigUInt] = {
  items match {
    case [] => []
    case pivot :: rest => {
      val smaller = rest.filter { elem => elem <= pivot }
      val larger = rest.filter { elem => pivot < elem }
      sortDemo(smaller) ++ (pivot :: sortDemo(larger))
    }
  }
} termination_by {
  length(items)
}
```

独自の測度を用いる場合は、末尾に `decreasing_by { ... }` タクティクブロックを記述するか、補助補助性質に `@wf` アノテーションを付けて自動減少証明へ登録できます。

### 健全に隔離された一般再帰（`partial def`）

停止性が未知あるいは無界な計算（コラッツ列やイベントループ等）には `partial def` を使用できます。論理的健全性を守るため、カーネルは以下の規則を強制します。

- `partial def` は `Prop` 型を返せません（`K030`）。`property` / `spec` も `partial` にできません。
- 全関数（通常の `def`）および性質（`property`）から `partial def` を参照できません（`K031`）。
- 型検査中の NbE は `partial def` を展開しません。`#eval` ではステップ上限付きで評価され、コンパイルでは通常の再帰関数として出力しつつ `ExtractionManifest` の `partialFunctions` に明記されます（`--total` 指定時は拒否）。

```tautic
import BigUInt.*
import WellFounded.*

partial def collatzSteps(value: BigUInt): BigUInt = {
  if (value <= 1) {
    0
  } else {
    if (modBigUInt(value, 2) == 0) { 1 + collatzSteps(divBigUInt(value, 2)) }
    else { 1 + collatzSteps(3 * value + 1) }
  }
}
```

## 演算子と糖衣構文

| 構文 | 意味 |
|---|---|
| `a === b`, `a !== b` | 命題的等価 `Eq` および否定 `Not(Eq)` |
| `P and Q`, `P or Q`, `not P` | 論理積 `And`、論理和 `Or`、否定 `Not` |
| `forall (x: A) => B` | 依存関数型 / 全称量化（`Pi`） |
| `exists (x: A) => P` | 存在命題（`Exists`） |
| `a + b`, `a - b`, `a * b` | `BigUInt` と `BigInt` の算術演算。`BigUInt` では `2 - 5` は `0` |
| `a / b`, `a % b` | `BigInt` の除算（ゼロの方向に丸める）と剰余。ゼロで割った結果は `0` |
| `a == b`, `a != b`, `a <= b`, `a < b` | `Bool` を返す比較 |
| `a && b`, `a \|\| b`, `!a` | ブール論理演算（`andBool`, `orBool`, `notBool`） |
| `h :: t`, `xs ++ ys`, `[1, 2, 3]`, `[]` | `List.Cons`、`append`、リストリテラルおよびリストパターン |
| `xs.length`, `pair.first` | UFCS 呼び出しおよび `case class` フィールド参照 |
| `map(bigIntToString, ns)` | 組み込みの操作を、ラムダなしで関数として渡す |
| `0, 1, 2`, `true, false` | 数と `Bool` のリテラル。`1` は `BigInt` で、`BigUInt` が期待される場所では `BigUInt` になる。[接尾辞のない数](REFERENCE.md#接尾辞のない数)を参照 |
| `1.5`, `2.0e-7`, `x * y / 2.0`, `x < y` | `import Float.*` の後で使える `Float64` のリテラル、四則演算、比較。[浮動小数点数](DATA_LIBRARY.md#浮動小数点数)を参照 |
| `do { val x <- act; ... }` | モナディックな `do` 構文。`AppIO`、`Option`、`Result` と、`bind` という[メソッド](REFERENCE.md#メソッド)か見える関数のある型で使える |

## モナディックな `do { ... }` 構文

`do { ... }` の内部では、`val x <- action` が `bind(action, x => rest)` へ、`val x = expr` が純粋なローカル束縛へ、単独の式文 `action` が `bind(action, _ => rest)` へ脱糖されます。`do` は `{` の直前でのみ有効な文脈キーワードのため、それ以外の場所では識別子 `do` もそのまま使えます。検証済み IO プログラム・`HoareIO` 不変条件の詳細は [IO_VERIFICATION.md](IO_VERIFICATION.md) を参照してください。

## 等式推論（`calc { ... }`）とタクティク不要の証明式

`calc { ... }` の各ステップでは、`by { ... }` のほかに `using 証明式`・`= 証明式` を指定でき、計算だけで一致するステップは理由を省略して自動 `refl` にできます。各ステップは内部で推移律（`Eq.trans`）のカーネル証明項に変換されます。

```tautic
import List.*

property calcExample[Element](first: List[Element], second: List[Element], third: List[Element]):
  length((first ++ second) ++ third) === length(third) + (length(first) + length(second)) = {
  calc {
    length((first ++ second) ++ third)
    === (length(first) + length(second)) + length(third) by { simp }
    === length(third) + (length(first) + length(second)) using prove
  }
}
```

タクティクを使わず短く証明するための式レベル支援（同名のユーザー変数があればそちらが優先される文脈依存機能、`examples/TacticFreeProofs.taut` 参照）：
- `refl` — 期待型から `Eq.Refl` を自動推論
- `prove` — 1 語の公理 0 自動証明式（`refl` / `arith` / `omega` / `cc` / `tauto` / `simp(*)` / `decide` / `auto`）
- `sym(eq)` / `trans(eq1, eq2)` / `cong(fn, eq)` — 型引数を省略できる等式コンビネータ
- `Prop` 位置での条件を覚える `if (cond) { ... } else { ... }` — 各分岐に `cond === true` / `cond === false` を自動注入
- `property` 本体での直接構造的再帰（カーネルの停止性検査 `Termination` により検証）

## 組み込みタクティク一覧（`by { ... }`）

- **基本構造**: `intro(x)`, `intros(x, y)`, `revert(x)`, `rename(old, new)`, `exact(term)`, `apply(term)`, `refine(term)`, `assumption`, `have(name: Type) { ... }`, `specialize(hyp, arg1, ...)`, `obtain(x, h) = expr`
- **等式操作**: `refl`, `symmetry`, `trans(mid)`, `rewrite(h1, ...) [in h | in *]`, `rewriteRev(h1, ...) [in h | in *]`, `subst(eq)`, `congr`
- **帰納型**: `induction(x) { case ... => { ... } }`, `cases(expr[, eqHyp]) { case ... => { ... } }`, `by_cases(cond[, h])`, `discriminate`, `injection(h, name)`
- **命題論理**: `split`, `left`, `right`, `exists(witness)`, `contradiction`, `exfalso`, `tauto`（公理 0 の直観主義命題論理ソルバ）
- **自動化**: `unfold(defName)`, `simp[(lem, *)] [in h | in *]`, `arith` / `ring`（`BigUInt`、`BigInt`、`CommRing` を持つ型の多項式の等式）, `omega` / `lia`（`BigUInt` の引き算を含む線形な事実、`BigInt` の多項式の等式と不等式）, `cc`（公理 0 の合同閉包ソルバ）, `trivial`, `decide`, `auto`（別名 `tautic`）
- **コンビネータ**: `t1 <;> t2`, `all { ... }`, `try { ... }`, `repeat { ... }`, `first { t1 | t2 | ... }`
- **開発支援**: `?holeName`（未完ゴール検査）, `sorry`（カーネルの信頼レポートで明示的に追跡される）
