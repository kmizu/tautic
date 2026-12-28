# Lean ユーザーのための数学の証明

[Playground で Mathematics.taut を開く](https://tautic-lang.github.io/tautic/playground/?file=examples/Mathematics.taut)。証明の各行にカーソルを置くと、タクティクの適用前後の目標を確認できる。

## 割り切れることを、商を作って示す

連続する 3 自然数の積はなぜ 6 で割り切れるのか。四面体に積んだ玉を一段ずつ数えてみよう。上から k 段目にあるのは三角数 1 + … + k 個。これを n 段足した四面体数が、求める商になる。

```tautic
property threeConsecutive(n: BigUInt): 6 divides (n * (n + 1) * (n + 2)) = by {
  exists(tetrahedral(n))
  symmetry
  exact(tetrahedralFormula(n))
}
```

6 を 7 に変えると、最後の等式が目標と合わなくなる。実際、n = 1 なら積は 6 だ。「元に戻す」を押し、`tetrahedralFormula` から `sixTriangles`、`gauss` と補題をたどってみよう。ガウスの和の公式は両辺を 2 倍し、自然数の割り算による切り捨てを避けた。

## 対角線論法

[Diagonal.taut](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Diagonal.taut) には二つの定式化がある。

- `lawvere` では、A から B へのどんな関数も表のどれかの行と各点で一致すると仮定する。B 上の自己写像 f を取り、x ↦ f(rows(x,x)) を表す行 a を選ぶ。その行の a 列を読むと不動点が得られる。B を Bool、f を notBool とすれば不動点は存在しない。これを使って二進無限列が列挙できないことを示すのが `uncountableCantorSpace` だ。
- `cantor` は部分集合を A → Prop という述語で表す。各点で双方向の含意が成り立つときに集合が一致すると考える。x ↦ ¬rows(x,x) はどの行ともその行番号の位置で食い違う。排中律も関数や命題の外延性も仮定しない。

## Lean からの読み替え

| Lean での概念や記法 | Tautic |
| --- | --- |
| `Finset.range n` 上の自然数の和 | [sumRange(f, n)](https://tautic-lang.github.io/tautic/playground/?file=stdlib/FiniteSum.taut) は 0 以上 n 未満を走る |
| 有限和の線形性 | `sumRangeAdd` と `sumRangeScale` |
| 望遠和 | `sumRangeSteps` が漸化式から増分の和を導く |
| `d ∣ n` | [divides(d, n)](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Divisibility.taut) は ∃ k, n = d * k を表す |
| `obtain ⟨k, hk⟩ := h` | `obtain(k, hk) = h` |
| `rw [ih]` | `rewrite(ih)` |
| 自然数上の多項式恒等式 | 必要な書き換えの後に `arith` |

今回の有限和と整除性は BigUInt に特化している。mathlib 全体の代数的な型クラス階層は導入していない。サンプル選択から標準ライブラリを開くと、奇数和・平方和・立方和の公式や線形結合の整除性も読める。

リポジトリのルートで `bin/tautic check examples/Mathematics.taut --strict --total` を実行すると、3 つの `#axioms` で公理への依存が確認できる。最後の `#eval tetrahedral(4)` は 20 になる。

## モノイドから体まで

[Algebra.taut](https://tautic-lang.github.io/tautic/playground/?file=stdlib/Algebra.taut) は台となる型 A と演算を指定し、法則を満たす証明を引数に渡す。たとえば環では加法が可換群、乗法がモノイドをなす。この二つを左右の分配法則で結ぶ。乗法の可換性は CommRing で初めて要求する。体ではさらに 0 と 1 が異なること、ゼロ以外で逆数の法則が成り立つことを要求する。ゼロの逆数の値は指定していない。

```text
Monoid ── Group ── AbelianGroup ──┐ 加法
                                  ├─ Ring ── CommRing ── Field
Monoid ───────────────────────────┘ 乗法
```

`fieldZeroProduct` から `fieldCancel` と `ringMulZero` をたどってみよう。前者はモノイドで左逆元を持つ元の消去則を使い、後者は加法群の消去則を使う。一方の因子がゼロでないという仮定を取ることで排中律を使わずに済む。

[BinaryField.taut](https://tautic-lang.github.io/tautic/playground/?file=examples/BinaryField.taut) では XOR と AND を演算とする二元体を構成し、最後に体の一般定理を適用する。XOR の else 節を x に書き換えると、単位元の法則が崩れるのを確認できる。

## 環と `ring`

[Ring.taut](../../stdlib/Ring.taut) の `CommRing[A]` は、普通の法則に従う足し算と掛け算を表す trait。`BigInt` 用の `given` も入っている。`CommRing` を持つ型なら、タクティック `ring` が、この法則だけから導ける等式を証明する。

```scala
import Ring.*

property twoSquares[A](using r: CommRing[A])(a: A, b: A, c: A, d: A):
  a.times(a).plus(b.times(b)).times(c.times(c).plus(d.times(d))) ===
    a.times(c).plus(b.times(d).negate).times(a.times(c).plus(b.times(d).negate))
      .plus(a.times(d).plus(b.times(c)).times(a.times(d).plus(b.times(c)))) = by {
  ring
}
```

`ring` が使う比較の正しさは、ライブラリの `byRing` が証明している。そのため、信頼する範囲は増えない。`BigInt` では、`omega` が多項式の不等式も証明する。たとえば `0 <= x` と `0 <= y` から `0 <= x * y` を導ける。

[Field.taut](../../stdlib/Field.taut) は、これを土台に `TotalOrder`、`OrderedRing`、`Field`、`OrderedField` の trait を定める。前の節の [Algebra.taut](../../stdlib/Algebra.taut) は、同じ法則を、与えられた演算についての命題として書いたもの。`ring` や `x.plus(y)` のような書き方は trait を使うので、新しく書くときは trait を選ぶ。

## 数と行列

| モジュール | 内容 | 公理 |
| --- | --- | --- |
| [NumberTheory.taut](../../stdlib/NumberTheory.taut) | 素因数の存在、素数が無限にあること、ベズーの等式、ユークリッドの補題、素数の平方根が無理数であること。すべて `BigUInt` の上で証明する | なし |
| [LinearAlgebra.taut](../../stdlib/LinearAlgebra.taut) | 有限和、任意の大きさの行列の積とその結合法則、2 次と 3 次の行列式、2 次のケイリー・ハミルトンの定理と逆行列、ベクトル空間、線形写像 | なし |
| [Rational.taut](../../stdlib/Rational.taut) | 順序体としての有理数 | 古典論理の 3 つ |

`Fraction` は `BigInt` の分子と正の分母を持ち、プログラムの計算に使う。`Rational` は 1/2 と 2/4 を等しくした商で、証明だけで使う。`rational(x)` で分数から有理数に移る。`plusOf`、`timesOf`、`inverseOf`、`atMostOf` は、それぞれの演算が分数の上で何をするかを表す。0 の逆数は 0 とする。

[Numbers.taut](../../examples/Numbers.taut) に、3 つのモジュールの短い例がある。

## 古典論理と商

[Classical.taut](../../stdlib/Classical.taut) は 3 つの公理を宣言する。標準ライブラリでこれを使うのは、[Quotient.taut](../../stdlib/Quotient.taut) と [Rational.taut](../../stdlib/Rational.taut) だけ。

| 公理 | 主張 |
| --- | --- |
| `funext` | すべての点で一致する関数は等しい |
| `propext` | 互いに含意する命題は等しい |
| `choice` | 存在すると分かっている値を一つ選べる |

排中律は Lean と同じく定理になる。`excludedMiddle(P)` が `P \/ ~P` を証明し、`byContradiction`、`notForall`、`choiceFunction` がそこから導かれる。

商は、関係する値どうしを等しくする。関係は `Setoid` として書く。

- `quotient(s, a)` は `a` を代表とする値。
- `quotientEqual` は関係する値を等しい値に変え、`quotientExact` はその逆を示す。
- `lift(s, f, respects, q)` は、関係する値に同じ結果を返す関数を商に適用する。`liftOf` は、その結果が `f` と一致することを示す。

[ClassicalLogic.taut](../../examples/ClassicalLogic.taut) では、この方法で順序のない対を定義し、「酒飲みの逆説」も証明する。

`--strict` はこれらの公理を拒否する。`--classical` を付けるか、`tautic.toml` の `[project]` に `classical = true` と書くと、この 3 つだけを許可する。`#axioms(name)` は、定理が使う公理を表示する。証明では自由に使えるが、プログラムの計算には使えない。`main` が選択した値を必要とすると、`run` と `compile` はエラーになる。カーネルに商の計算規則はないので、`liftOf` は計算ではなく、書き換えに使う等式になる。

## 証明図の読み方

Playground または VS Code の InfoView で [Welcome.taut](https://tautic-lang.github.io/tautic/playground/?file=Welcome.taut&step=6) の `swapProof` にある `split` を選ぶ。下の結論から上の二つの前提に向かって読もう。式を選ぶと対応するタクティクに移動する。図の矢印で証明内を前後に移動し、「適用後」でその手の結果を確認できる。長い式は図を広げて読む。角括弧は新しく導入した仮定を示す。チェックはカーソルが通過した手を表す。定理全体の検証状態は別に表示される。

図はタクティク単位の導出を表す。`arith` などの複合的な処理は一手として扱い、カーネルの証明項の内部までは展開しない。Zed などではホバーでその手の直接の前提と結論を確認できる。
