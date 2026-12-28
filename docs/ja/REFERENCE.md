# Tautic 言語仕様

どのテキストが Tautic のプログラムで、各部分が何を意味するかを定める。例による説明は[言語ガイド](LANGUAGE.md)にある。予約語、演算子、注釈、ディレクティブ、タクティクの表は、変更のたびに英語版を処理系と照合する。`tautic` と付いた例も、すべて検査している。

版によって何が変わりうるかは、[互換性](COMPATIBILITY.md)にまとめた。

## 字句

ソースファイルは UTF-8 のテキストで、拡張子は `.taut`。空白、タブ、改行がトークンを区切る。字下げに意味はない。

**コメント**は `//` から行末まで、または `/*` から `*/` まで。`/* */` は入れ子にできる。

**識別子**は文字か `_` で始まり、文字、数字、`_`、`'` が続く。ASCII 以外の文字も使える。`_` だけのものは名前ではなく、名前のないものを表す。`Type0` や `Type1` などは識別子ではなく宇宙を表す。

**予約語**は名前に使えない。

| 用途 | 語 |
| --- | --- |
| 宣言 | `object` `import` `enum` `case` `class` `def` `partial` `mutual` `val` `property` `spec` `axiom` |
| 節 | `termination_by` `decreasing_by` `returning` |
| 式 | `match` `if` `else` `by` `calc` `forall` `exists` `true` `false` `sorry` |
| 宇宙 | `Prop` `Type` |

**文脈で決まる語**は、特定の位置でだけ意味を持つ。ほかの場所では名前として使える。

| 位置 | 語 |
| --- | --- |
| 宣言の先頭 | `private` `prefix` `infix` `trait` `given` `foreign` `machine` |
| 宣言や import の中 | `as` `alias` `using` `requires` `ensures` `own` `borrow` `once` `takes` `observes` |
| 式や文の先頭 | `do` `yield` `job` `parallel` `assert` `verify` |

**リテラル**

| 形 | 型 |
| --- | --- |
| `0`、`42`、`1_000` | `BigInt` か `BigUInt`。[接尾辞のない数](#接尾辞のない数)を参照。2147483647 を超えると、`BigUInt` が期待される場所でだけ `BigUInt` |
| `42z`、`1_000z` | `BigInt` |
| `1.5`、`2.0e-7` | `Float64`。`import Float.*` が必要。小数点の両側に数字を書く |
| `"text"` | `String`。1 行に収める。エスケープは `\n` `\r` `\t` `\\` `\"` |
| `s"n=${n + 1} of $total"` | `String`。`$$` か `\$` でドル記号になる |
| `true`、`false` | `Bool` |
| `[a, b]`、`[]` | `List` |
| `()` | `Unit` |

**記号**は `! # $ % & * + - / : < = > ? @ \ ^ | ~` と、ASCII 以外の数学記号、通貨記号、その他の記号の並び。ファイルから見える演算子のうち最も長いものを、左から順に切り出す。

**改行**だけでは何も終わらない。例外は一つで、行頭の `(` と `[` は新しい式の始まりになる。行頭の演算子は、前の行の式の続きになる。宣言、文、タクティクは `;` で区切ってもよい。

## ファイルと名前

ファイルには宣言を書く。普通は `object Name { ... }` の中に入れる。モジュールの名前になるのは、`object` の名前ではなくファイルの名前。

```ebnf
import   = "import" module [ "." ( "*" | name | "{" name { "," name } "}" ) | "as" Name ]
module   = [ package "." ] Name
```

- `import M` と `import M.*` は、モジュール `M` の公開名を読み込む。
- `import M.{a, b}` と `import M.a` は、そのモジュールの名前のうち、書いたものだけを読み込む。ほかの名前は `M.c` と書く。モジュールにない名前はエラーになる（`E061`）。
- `import M as S` は名前を読み込まない。すべて `S.a` と書く。
- `M` 自身が読み込んだ名前も使える。ただし[パッケージ](LANGUAGE.md#パッケージ)からは入らない。
- 構築子は型に付いてくる。`x.f(y)` の形の呼び出しは、読み込まれたモジュールのすべての関数を探す。

名前は、最も内側の同名のローカル変数を指し、なければ宣言を指す。宣言から見えるのは、ファイルの中でそれより上にある宣言、自分自身、同じ `mutual` の仲間だけ。例外は演算子で、宣言より上でも使える。プロジェクトの中で、同じ名前の公開宣言は二つ置けない（`K001`）。

```tautic
import BigUInt.{BigUInt, add}

def double(n: BigUInt): BigUInt = { add(n, n) }
def square(n: BigUInt): BigUInt = { BigUInt.mul(n, n) }
```

プロジェクトとパッケージの宣言、モジュール、演算子には、標準ライブラリにある名前も付けられる。両方が見えるファイルでは自分の宣言が優先され、モジュール名を前に付ければライブラリの側を使える。

```tautic
import Prelude.*
import List.*

def length(text: String): BigInt = { text.length + 1 }

property own: length("ab") == 3 = { refl }
property library: List.length([true, false]) === 2 = { refl }
```

リテラル、`if`、`===`、論理演算子は、いつも `Bool`、`BigUInt`、`List`、`Eq`、`And`、`Or`、`Not`、`True`、`False`、`Exists`、`Subset`、`Pair`、`Unit` という型を指す。これらのどれかを宣言するモジュールは、ライブラリのその部分を置き換える。同じ型を宣言するライブラリのモジュールとは、一緒に読み込めない（`K001`）。

## 宣言

```ebnf
declaration = { annotation } [ "private" ] function
            | { annotation } ( type | value | trait | given | axiom | mutual | foreign | machine )
            | directive

function    = ( "def" | "partial" "def" ) name [ types ] { using } { params } [ ":" expr ] { contract }
                "=" block [ "termination_by" "{" expr "}" ] [ "decreasing_by" "{" tactics "}" ]
            | ( "property" | "spec" ) [ name ] [ types ] { using } { params } [ ":" expr ] "=" expr
            | fixity "def" ( name | symbol "alias" name ) [ types ] params [ ":" expr ] "=" block
value       = "val" name [ ":" expr ] "=" expr
type        = "enum" Name [ types ] [ params ] [ ":" universe ] "{" { case } "}"
            | "case" "class" Name [ types ] [ params ] [ ":" universe ]
case        = "case" Name [ params ] [ ":" expr ] | "case" Name { "," Name }
trait       = "trait" Name [ types ] [ ":" universe ] "{" { member ":" expr } "}"
given       = "given" name [ types ] { using } ":" expr ( "=" block | "{" { member [ ":" expr ] "=" expr } "}" )
member      = ( "def" | "property" | "spec" ) name { params }
axiom       = "axiom" name [ types ] { params } ":" expr
mutual      = "mutual" "{" { function | type } "}"

types       = "[" name [ ":" expr ] { "," name [ ":" expr ] } "]"
using       = "(" "using" [ name ":" ] expr { "," [ name ":" ] expr } ")"
params      = "(" [ param { "," param } [ "," ] ] ")"
param       = [ "own" | "borrow" | "once" ] name [ ":" expr ]
contract    = "requires" "(" expr { "," expr } ")"
            | "ensures" "(" [ name "=>" ] expr ")" [ "by" "{" tactics "}" | "using" expr ]
fixity      = "prefix" "(" number ")" | "infix" "(" number "," ( "left" | "right" | "none" ) ")"
```

- `def` の引数には型が要る。結果の型は、再帰関数でなければ省ける。
- 引数、フィールド、パターンのそれぞれの中で、同じ名前は 2 回使えない（`P096`）。`_` は繰り返してよい。
- `mutual` には、型だけ、または関数だけを書く。
- 再帰関数は、止まることを示す必要がある。引数が構造的に小さくなるか、`termination_by` を書く。`partial def` ではこの条件がなくなるが、証明や全域関数からは参照できない。
- `own`、`borrow`、`once` は、コンパイルしたコードでの引数の渡し方を決める。[所有権](OWNERSHIP.md)を参照。
- `foreign` は [C の関数を呼ぶ](C_FUNCTIONS.md)、`machine` は[モデル検査](NATIVE_AND_MODEL_CHECKING.md)を参照。

### 注釈

注釈は宣言の前に書く。知らない注釈と、その宣言に効かない注釈はエラーになる（`P095`）。

| 注釈 | 効果 |
| --- | --- |
| `@simp` | `simp` がこの等式を左から右への書き換えに使う |
| `@hint` | `auto` がこの事実の適用を試す |
| `@wf` | 減少する測度を探すときに、この事実を使う |
| `@decreasing(x)` | 再帰は引数 `x` について構造的 |
| `@opaque` | 証明の中で定義を展開できない。`ensures` の事実を使う |
| `@ground` | 具体的な引数のときだけ定義を展開する |
| `@method(name)` `@method(name, x)` | 最初の引数の型、または引数 `x` の型の値で、`value.name(…)` がこの関数を呼ぶ。[メソッド](#メソッド)を参照 |
| `@noextract` | 生成するコードに含めない。`enum` と `case class` にも付けられる |
| `@owned(x)` `@borrowed(x)` `@takes(f)` `@observes(f)` | `move` と `release` を明示する、従来の所有権の規則 |

### ディレクティブ

ディレクティブは、検査中の処理系に問い合わせる。何も宣言しない。

| ディレクティブ | 結果 |
| --- | --- |
| `#check e` | `e` の型 |
| `#eval e` | `e` の値 |
| `#print name` | `name` の宣言 |
| `#axioms name` | `name` が依存する公理 |
| `#refute p` | `p` の反例。見つからなければエラー |
| `#model_check machine` | 到達したすべての状態で、機械の不変条件が成り立つか |

## 式

```ebnf
expr     = [ prefix ] postfix { infix expr } | lambda | binder
postfix  = atom { "." name | "[" exprs "]" | "(" exprs ")" | trailing | match | "." "copy" "(" updates ")" }
trailing = "{" ( name | params ) "=>" statements "}"
match    = "match" [ "returning" expr ] "{" { "case" pattern [ "if" expr ] "=>" expr } "}"
lambda   = ( name | params ) "=>" expr
binder   = ( "forall" [ types ] { params } | "exists" { params } ) "=>" expr
atom     = literal | name | hole | block | "(" expr [ ":" expr ] ")" | "if" "(" expr ")" expr "else" expr
         | "by" "{" tactics "}" | "calc" "{" expr { "===" expr [ reason ] } "}" | "verify" "{" tactics "}"
         | "{" name ":" expr "|" expr "}" | "do" "{" steps "}" | "sorry"
block    = "{" { statement } expr "}"
statement = "val" ( name [ ":" expr ] | "(" name "," name ")" ) "=" expr
         | "assert" "(" expr ")" [ "by" "{" tactics "}" | "using" expr ]
         | expr
hole     = "_" | "?" [ name ]
reason   = "by" "{" tactics "}" | "using" expr | "=" expr
```

### 演算子

数が大きいほど強く結合する。結合方向の違う同じ順位の演算子と、結合しない演算子の連続には、括弧が要る（`P087`）。

| 順位 | 演算子 | 結合 |
| --- | --- | --- |
| 80 | `*` `/` `%` | 左 |
| 70 | `+` `-` | 左 |
| 65 | `::` `++` | 右 |
| 60 | `==` `!=` `<` `<=` `>` `>=` | なし |
| 55 | `\|>` | 左 |
| 50 | `===` `!==` | なし |
| 46 | `&&` | 左 |
| 45 | `\|\|` | 左 |
| 30 | `/\` | 左 |
| 20 | `\/` | 左 |
| 10 | `=>` `->` | 右 |

前置の `-`、`!`、`~` の順位は 90 で、どの中置演算子よりも強く、呼び出しやフィールドの参照よりも弱い。`-x.size` は `-(x.size)` になる。`Prelude` は `not` を 40、`and` を 30、`or` を 20 で宣言している。ファイルの中では、1 から 99 の順位で演算子を宣言できる。

- `==`、`!=`、`<`、`<=`、`>`、`>=`、`&&`、`||`、`!` の結果は `Bool`。`===`、`!==`、`and`、`or`、`not` の結果は `Prop`。`/\`、`\/`、`~` は `and`、`or`、`not` の別の書き方。
- `x |> f` は `f(x)`。
- `BigUInt` の `a - b` は、`b` の方が大きければ `0`。`/` と `%` は `BigInt` と `Float64` の演算。
- `BigInt` の `/` はゼロの方向に丸め、`%` の符号は左辺に合わせる。ゼロで割ると、商も剰余も `0` になる。

```tautic
import Prelude.*

property grouping: 1z + 2z * 3z === 7z = by { refl }
property negation: -2z * 3z === -6z = by { refl }
property quotient: -7z / 2z === -3z = by { refl }
property remainder: -7z % 2z === -1z = by { refl }
property noQuotient: 7z / 0z === 0z = by { refl }
```

### 関数と呼び出し

`A => B` は関数の型。`(x: A) => B` と書くと、`B` の中で引数を参照できる。値が期待される場所では、`(x: A) => e` は関数になる。`forall (x: A) => P` は常に型を表す。

複数の引数を取る関数には、一部の引数だけを渡せる。`def f(a: A, b: B): C` なら、`f(a)` の型は `B => C`。引数を `(a: A)(b: B)` と書いても `(a: A, b: B)` と書いても意味は同じ。

`x.f(y)` は、`x` のフィールド `f`、`x` の型の[メソッド](#メソッド) `f`、どちらもなければ `f(x, y)` になる。最後の引数が関数なら、`xs.map { x => x + 1 }` のように波括弧で続けられる。

角括弧の引数は推論される。明示するときは `f[A](x)` と書く。

### パターンマッチ

`case` は上から順に試す。`match` はすべての値を扱わなければならない（`E071`）。ガード付きの `case` は、ガードが偽になりうるので、扱ったことにはならない。どの値も届かない `case` には、警告 `W001` が出る。

```ebnf
pattern = "_" | name | [ Name "." ] Name [ "(" pattern { "," pattern } ")" ]
        | [ "-" ] number | string | "true" | "false" | "[" [ pattern { "," pattern } ] "]" | pattern "::" pattern
```

大文字で始まる名前は構築子、それ以外の名前は新しい変数になる。`case class Point(x: BigInt, y: BigInt)` のフィールドは、`Point.Mk(x, y)` のほかに `Point(x, y)` でも取り出せる。

```tautic
import Prelude.*
import List.*

def describe(numbers: List[BigInt]): String = {
  numbers match {
    case [] => "none"
    case [0] => "only zero"
    case first :: _ if first < 0 => "starts below zero"
    case _ => "some"
  }
}
```

`case` ごとに型が違うときは、`returning P` で `match` の型を書く。`Prop` の証明から値を計算することはできない。例外は、`Eq` や `And` のように証明が情報を持たない場合（[詳細](KERNEL.md)）。

### 順に実行する

`do { ... }` の中の `x <- action` と `val x <- action` は `bind(action, x => 残り)`、式だけの文は `bind(action, _ => 残り)` になる。`yield e` は `pure(e)` でブロックを終える。`bind` と `pure` の意味は[メソッド](#メソッド)、`job` と `parallel` は[エフェクト](EFFECTS.md)を参照。

### メソッド

`def mapOption[A, B](once transform: A => B, own option: Option[A])` の前に `@method(map, option)` と書くと、`o` が `Option` のとき、`o.map(f)` は `mapOption(f, o)` になる。点の前の値を先に読むので、後ろの関数に型を書かなくてよい。

- 型は、最初の引数、または注釈に書いた引数の型。`enum`、`case class`、`BigInt`、`String` のどれかに限る（`E078`）。
- 一つの型が持てる同じ名前のメソッドは一つ（`E078`）。標準ライブラリの[メソッド](DATA_LIBRARY.md#リスト文字列辞書のメソッド)は、プロジェクトで置き換えられる。
- フィールドと、最初の引数がその型で同じ名前の見える関数は、メソッドより優先する。
- `bind(action, next)` と `pure(value)`、つまり `<-` と `yield` は、期待される型か `action` の型のメソッド `bind` と `pure` を使う。その型になければ、その場所で見える関数を使う。だから一つのファイルに、`Option`、`Result`、`AppIO` の `do` ブロックを書ける。

### 接尾辞のない数

`5` は、`BigInt` か `BigUInt` が期待される場所ではその型になり、`n + 5` や `n == 5` ではもう一方の側の型になる。`val n = 5` のように手がかりがなければ、`def` と `val` はまず `BigUInt` として読む。それで型が合わなければ、そのような数をすべて `BigInt` として、もう一度だけ読む。`property` は `BigUInt` でしか読まない。証明できるかどうかで、主張の意味が変わらないようにするため。`BigInt` を選ぶには `5z` と書く。

`BigUInt` は 0 以上の整数で、大きさに上限はない。実行中のプログラムは `BigInt` と同じように計算する。証明の中では `BigUInt.Zero` か、`n + 1` を表す `BigUInt.Succ(n)` のどちらかであり、`match` や `induction` で一つずつ分解できる。ただし、一つずつ減らす再帰は、その数と同じ回数だけ進む。1000000 を超えるリテラルは、証明の中では中身を展開しない一つの定数になる。`omega` はその値を知っているが、`refl` はそこまで数え上げない。

`(k, v) => e` は二引数の関数。一つの `Pair` を受け取る関数が期待される場所では、組の二つの部分に名前を付ける。

## 型と評価

- データの型は `Type` に属する。`Type` の型は `Type1`、その型は `Type2` と続く。命題は `Prop` に属する。
- 計算した結果が同じになる二つの型は、同じ型とみなす。定義の展開、関数の適用、`case` の選択、リテラルの計算がこの計算に当たる。
- 全域のコードは必ず止まるので、評価の順序で結果は変わらない。
- コンパイルしたコードには、型も証明も含まれない。
- `{ x: A | P }` は、`A` の値のうち `P` が成り立つものの型。
- `axiom` と `sorry` を使わないプログラムが信頼するのは[カーネル](KERNEL.md)だけ。`tautic check --strict` はどちらも拒否する。`--classical` を付けると、`Classical.taut` の三つの公理を認める。

## タクティク

`by { ... }` は、証明を一歩ずつ組み立てる。最初の名前が標準の書き方で、括弧の中は同じ意味の別名。

| 分類 | タクティク |
| --- | --- |
| 基本 | `intro`（`intros`）、`exact`、`apply`、`refine`、`assumption`、`have`、`specialize`、`obtain`、`revert`（`generalize`）、`rename`、`exfalso` |
| 等式 | `refl`（`reflexivity`）、`symmetry`（`sym`）、`trans`（`transitivity`）、`rewrite`、`rewriteRev`（`rewriteBack`）、`subst`、`congr`（`congruence`）、`unfold` |
| 場合分け | `induction`、`induct`、`cases`（`destruct`）、`by_cases`（`byCases`）、`discriminate`、`injection`、`contradiction` |
| 論理 | `split`、`left`、`right`、`exists`（`witness`） |
| 自動化 | `simp`、`arith`（`ring`）、`omega`（`lia`）、`cc`（`congruence_closure`）、`tauto`、`decide`、`trivial`、`auto`（`tautic`）、`auto_cases`（`autoCases`）、`auto_verify`（`autoVerify`） |
| 組み合わせ | `try`、`repeat`、`all`（`all_goals`）、`first` |

`t <;> u` は、`t` の後に残ったすべてのゴールで `u` を実行する。`?name` はゴールを未完のまま残し、`sorry` は証明なしで認める。どちらも報告される。タクティクが証明の状態をどう変えるかは[タクティクの操作的意味論](TACTIC_SEMANTICS.md)、どれを使うかは[タクティク・クックブック](TACTICS_COOKBOOK.md)を参照。
