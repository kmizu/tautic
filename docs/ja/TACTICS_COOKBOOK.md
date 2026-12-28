# タクティク・クックブック

タクティクをアルファベット順に暗記するのではなく、現在のゴールの形から適切なタクティクを選ぶための実践リファレンスです。

以下の各タクティクはいずれも裏側で通常の関数項（ラムダ・`match`・コンストラクタ呼び出し・再帰呼び出し・安全な等式キャスト）を生成し、最終的に信頼カーネルが検証します。通常の `def` で書いた証明との具体的な見比べは第 02 章「証明とタクティクは通常のプログラムと何の関係があるのか」を参照してください。

タクティクが証明に対して何をするかの正確な定義は、[タクティクの操作的意味論](TACTIC_SEMANTICS.md)にあります。

## ゴール形状別リファレンス

| 現在のゴール・状況 | 最初に試すタクティク | 通常コードでの対応 | 動作 |
|---|---|---|---|
| `a === b`（具体値。例: `2 + 3 === 5`） | `refl` または `decide` | `Eq.Refl`（コンパイル時評価） | 両辺を正規化して一致すれば証明完了 |
| `a === b`（`+`, `*`, `0`, `Succ` から成る `BigUInt` の等式） | `arith`（または `ring`） | ボイラープレート自動合成 | 可換半環の恒等式を公理 0 の証明項で一括証明 |
| `Le`・`Lt`・`ble`・`blt`・`beq`・線形 `BigUInt` 不等式と矛盾 | `omega`（または `lia`） | 線形算術ソルバ（公理 0） | 推移律・両辺消去・反対称性・背理法を一括証明 |
| 等式連鎖・合同 `f(a) === f(b)`・単射性・矛盾 | `cc` | 合同閉包ソルバ（公理 0） | 多段等式置換・関数適用合同・コンストラクタ矛盾を自動証明 |
| 直観主義命題論理（`=>`, `and`, `or`, `~`, `Iff`） | `tauto` | 命題論理決定手続き（公理 0） | 対偶・ド・モルガン・分配則等の恒真式を一括証明 |
| `a === b`（`@simp` 補助性質や関数定義を含む） | `simp` / `simp(*)` / `simp in h` | ボイラープレート自動合成 | ゴール・仮定 `h`・全体 `*` を定義展開と `@simp` で簡約 |
| `f(a) === f(b)` | `congr` | `congrArg(f, ...)` | `a === b` の証明へ帰着 |
| `a === c`（中間式 `b` を経由したい） | `trans(b)` または `calc { ... }` | 等式キャストの連鎖 | `a === b` と `b === c` に分割 |
| `a === b`（仮定に `h: b === a` がある） | `symmetry` | `eqSym(...)` | ゴールを `b === a` に反転 |
| `forall (x: A) => ...` または `P => Q` | `intro(x)` / `intros(x, y)` | `(x, y) => ...` | 束縛変数や前提を仮定へ移動 |
| `P and Q` | `split` | `And(?, ?)`（2 要素タプル） | `P` と `Q` の 2 つのサブゴールに分割 |
| `P or Q` | `left` または `right` | `Or.Left(?)` / `Or.Right(?)`（`Either`） | 証明する側の分岐を選択 |
| `exists (x: A) => P(x)` | `exists(witness)` | `Exists.Intro(w, ?)`（値と証拠のペア） | 具体的な証人（witness）を提示 |
| 命題論理の組合せ（`=>`, `and`, `or`, `~`） | `auto`（または `tautic`） | ボイラープレート自動合成 | 探索を行い、カーネル検証済みの証明項を合成 |
| 矛盾する等式仮定 `h: 0 === BigUInt.Succ(n)` や `true === false` | `discriminate(h)` | 到達不能分岐の消去（`Nothing`） | コンストラクタの非交性により任意のゴールを閉じる |
| 同一コンストラクタの等式 `h: BigUInt.Succ(a) === BigUInt.Succ(b)` | `injection(h, eqAB)` | コンストラクタ引数分解 | 引数の等式 `eqAB : a === b` を仮定に追加 |
| 仮定に `h: False` がある、または `P` と `not P` の両方がある | `contradiction` | `False` の空 `match` | 矛盾から即座にゴールを閉じる |
| 背理法的に `False` を導きたい | `exfalso` | `absurd(falseProof)` | ゴールを `False` に変更 |

## パターン 1: 連続書き換え（`rewrite` / `rewriteRev`）

複数の等式による書き換えを 1 行にまとめて記述できます。

```scala
import Prelude.*
import BigUInt.*

property chainRewrites(first: BigUInt, second: BigUInt, third: BigUInt, eq1: first === second, eq2: second === third):
  first + 1 === third + 1 = by {
  rewrite(eq1, eq2)
  refl
}
```

右辺から左辺の向きに書き換える場合は `rewriteRev(helper property)` を使います。どちらの向きでも自動試行したい場合は `subst(eqHyp)` が便利です。

## パターン 2: 条件式を記憶したケース分割（`cases(expr, eqHyp)`）

`if (ble(x, y))` を含む関数の性質を証明するとき、各分岐の中で `ble(x, y)` が `true` だったか `false` だったかの等式仮定が必要になることがあります。`cases` の第 2 引数に仮定名を渡すと、各分岐に等式仮定が束縛されます。

```scala
cases(ble(element, head), cmpEq) {
  case True => {
    // この分岐では cmpEq : ble(element, head) === true が利用可能
  }
  case False => {
    // この分岐では cmpEq : ble(element, head) === false が利用可能
  }
}
```

この機構は純粋な `Eq.Refl` のモチーフ構成で実装されており、公理を一切追加しません。

## パターン 3: 帰納法前の一般化（`revert`）

帰納法の仮定を、別の変数 `right` の特定の値に対してだけでなく**すべての `right`** に対して適用したい場合は、`induction(left)` の直前に `revert(right)` を呼び出します。

```scala
import Prelude.*
import BigUInt.*

property bleTotalExample(left: BigUInt, right: BigUInt):
  (ble(left, right) === true) or (ble(right, left) === true) = by {
  revert(right)
  exact(bleTotal(left))
}
```

## パターン 4: 前向き推論（`have` と `specialize`）

複雑な証明を名前付きの中間事実へ分割するには `have(name: Type) { ... }` を使用します。

```scala
import Prelude.*
import BigUInt.*

property forwardReasoning(left: BigUInt, right: BigUInt, eqLR: left === right):
  BigUInt.Succ(left) === BigUInt.Succ(right) = by {
  have(step: left + 1 === right + 1) {
    rewrite(eqLR)
    refl
  }
  rewrite(eqLR)
  refl
}
```

### 証明の一部だけを書く（`refine`）

`refine(term)` は項でゴールを解き、項の中の `?` や `?name` をそれぞれ新しいゴールにします。ホールのない場合が `exact` で、`apply` はホールを自動で補います。

```scala
import Prelude.*
import BigUInt.*

property viaMiddle(a: BigUInt, b: BigUInt, c: BigUInt, first: a === b, second: b === c): a === c = by {
  refine(eqTrans(a, b, c, ?left, ?right))
  exact(first)
  exact(second)
}

property hasEqual(n: BigUInt): exists (m: BigUInt) => m === n = by {
  refine(Exists.Intro(?witness, ?proof))
  exact(n)
  refl
}
```

後のゴールが前のゴールを参照することもあります。`hasEqual` の 2 つ目のゴールは、`exact(n)` で証人を与えるまでは `?witness === n` で、与えた後は `n === n` になります。

## パターン 5: 再帰データ型に対する構造的帰納法（`BigUInt`, `List`, `Tree`）

`induction(x)` は添字のない任意の帰納型に対して機能し、再帰フィールドごとに帰納法の仮定（二分木 `Tree.Node` であれば `ihLeft`, `ihRight` の 2 つ）を自動生成します。

```scala
import Prelude.*
import Tree.*

property mirrorTwice[Element](tree: Tree[Element]): mirror(mirror(tree)) === tree = by {
  induction(tree) {
    case Leaf => { refl }
    case Node(left, value, right, ihLeft, ihRight) => {
      simp
      rewrite(ihLeft, ihRight)
      refl
    }
  }
}
```

## パターン 6: 実用的な自動証明（`omega`・`cc`・`tauto`）とコンビネータ（`<;>`・`in hyp`・`obtain`・`by_cases`）

証明生成型の決定手続きとタクティクコンビネータを組み合わせることで、実務的な証明を短く保てます。

```scala
import Prelude.*
import BigUInt.*
import WellFounded.*

// 線形 BigUInt 不等式・両辺消去・反対称性・構成的背理法
property strictFromNeq(a: BigUInt, b: BigUInt, hLe: Le(a, b), hNeq: a !== b): Lt(a, b) = by {
  omega
}

// 多段の等式連鎖と関数適用の合同閉包
property congruenceChain[A](f: A => A, g: A => A, a: A, b: A, c: A, h1: a === b, h2: f(b) === c):
  g(f(a)) === g(c) = by {
  cc
}

// 仮定の中身を直接書き換え・簡約（`in h` / `in *`）
property rewriteHyp(a: BigUInt, b: BigUInt, c: BigUInt, hEq: a === b, hLe: Le(a + 1, c)): Le(b, c) = by {
  rewrite(hEq) in hLe
  omega
}

// フラット分解（`obtain`）と全サブゴール連鎖（`<;>`, `by_cases`, `first`, `try`, `all`）
property totalOrder(a: BigUInt, b: BigUInt): (ble(a, b) === true) or (ble(b, a) === true) = by {
  by_cases(ble(a, b), cmp) <;> first { { left; omega } | { right; omega } }
}
```


## パターン 7: タクティクを 1 つずつ試す実例集

以下の証明はすべて [`examples/TacticGallery.taut`](https://github.com/tautic-lang/tautic/blob/main/examples/TacticGallery.taut) からそのまま引用しています。このファイルはテストスイートで公理 0 として検証されます（`sbt "run check examples/TacticGallery.taut --strict"`）。各証明の上のコメントに、そのタクティクが裏でどんな通常のプログラムを組み立てているかを書いています。

### 論理はプログラミング: `intros`, `obtain`, `left`, `split`, `exists`

```scala
// `P => Q => R` の証明はカリー化された関数。引数の順序を入れ替える関数がそのまま証明になる。
property swapArgs(P: Prop, Q: Prop, R: Prop): (P => Q => R) => (Q => P => R) = by {
  intros(f, q, p)
  exact(f(p, q))
}

// `and` はペア（`obtain` で分解）、`or` は Either（`left` で `Inl` を選ぶ）。
property andImpliesOr(P: Prop, Q: Prop): (P and Q) => (P or Q) = by {
  intro(h)
  obtain(hp, hq) = h
  left
  exact(hp)
}

// ペアを作るには両方の要素を渡す。
property andFromBoth(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
  exact(hp)
}

// 存在命題は (証人, 証明) のペア: `Exists.Intro(Succ(n), Eq.Refl)`。
property hasSuccessor(n: BigUInt): exists (m: BigUInt) => m === BigUInt.Succ(n) = by {
  exists(BigUInt.Succ(n))
  refl
}
```

### 計算とコンストラクタ: `refl`, `decide`, `discriminate`, `injection`, `contradiction`

```scala
property sixTimesSeven: 6 * 7 === 42 = by { refl }       // プログラムを実行して閉じる
property threeIsNotTen: not Le(10, 3) = by { decide }       // 決定可能なので評価して判定

// 異なるコンストラクタは衝突せず、同じコンストラクタは単射。
property succIsNotZero(n: BigUInt, h: BigUInt.Succ(n) === 0): False = by {
  discriminate(h)
}

property succCancel(a: BigUInt, b: BigUInt, h: BigUInt.Succ(a) === BigUInt.Succ(b)): a === b = by {
  injection(h, eq)
  exact(eq)
}

// `P` と `not P` が同時にあれば、どんなゴールも証明できる。
property fromContradiction(P: Prop, hp: P, hnp: not P): 1 === 2 = by {
  contradiction
}
```

### 等式推論: `symmetry`, `trans`, `calc`, `simp in h`

```scala
property meetInTheMiddle(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: c === b): a === c = by {
  trans(b)
  exact(h1)
  symmetry
  exact(h2)
}

property calcExample(a: BigUInt, b: BigUInt): (a + b) + 0 === b + a = {
  calc {
    (a + b) + 0
    === a + b by { simp }
    === b + a by { arith }
  }
}

property simplifyHypothesis(a: BigUInt, b: BigUInt, h: (a + 0) === (b + 0)): a === b = by {
  simp in h
  exact(h)
}
```

### 自動化: `arith`, `omega`, `cc`, `tauto`, `auto`

```scala
property squareOfSum(a: BigUInt, b: BigUInt): (a + b) * (a + b) === a * a + 2 * (a * b) + b * b = by {
  arith
}

property windowBound(x: BigUInt, lo: Le(10, x), hi: Le(x, 20)): Le(x, 25) = by {
  omega
}

// `BigInt` では、`omega` は積を展開し、2 つの不等式の積も使う。
property scaled(rate: BigInt, low: BigInt, high: BigInt, positive: 0 <= rate, order: low <= high): rate * low <= rate * high = by {
  omega
}

property congruenceChain(f: BigUInt => BigUInt, a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: f(b) === c):
  f(f(a)) === f(c) = by {
  cc
}

property distribute(P: Prop, Q: Prop, R: Prop): (P and (Q or R)) => ((P and Q) or (P and R)) = by {
  tauto
}
```

### 自作関数についての証明: `induction`, `by_cases`

```scala
def double(n: BigUInt): BigUInt = {
  n match {
    case BigUInt.Zero => 0
    case BigUInt.Succ(pred) => BigUInt.Succ(BigUInt.Succ(double(pred)))
  }
}

// 帰納法の仮定 `ih` は `pred` に対する再帰呼び出しそのもの。
property doubleIsAddSelf(n: BigUInt): double(n) === n + n = by {
  induction(n) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      simp
      rewrite(ih)
      refl
    }
  }
}

def total(items: List[BigUInt]): BigUInt = {
  items match {
    case List.Nil => 0
    case List.Cons(head, tail) => head + total(tail)
  }
}

property totalOfAppend(first: List[BigUInt], second: List[BigUInt]):
  total(first ++ second) === total(first) + total(second) = by {
  induction(first) {
    case Nil => { simp }
    case Cons(head, tail, ih) => {
      simp
      rewrite(ih)
      arith
    }
  }
}

// 関数内の Bool 判定で分岐し、各分岐を `omega` に任せる。
def clamp(x: BigUInt, cap: BigUInt): BigUInt = {
  if (x <= cap) { x } else { cap }
}

property clampStaysBelowCap(x: BigUInt, cap: BigUInt): Le(clamp(x, cap), cap) = by {
  unfold(clamp)
  by_cases(ble(x, cap), cmp) <;> { simp; omega }
}
```
