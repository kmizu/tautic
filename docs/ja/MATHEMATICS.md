# Lean ユーザーのための数学の証明

[Playground で Mathematics.taut を開く](https://kmizu.github.io/tautic/playground/?file=examples/Mathematics.taut)。証明の各行にカーソルを置くと、タクティクの適用前後の目標を確認できる。

## 割り切れることを、商を作って示す

連続する 3 自然数の積はなぜ 6 で割り切れるのか。四面体に積んだ玉を一段ずつ数えてみよう。上から k 段目にあるのは三角数 1 + … + k 個。これを n 段足した四面体数が、求める商になる。

```tautic
property threeConsecutive(n: Nat): 6 divides (n * (n + 1) * (n + 2)) = by {
  exists(tetrahedral(n))
  symmetry
  exact(tetrahedralFormula(n))
}
```

6 を 7 に変えると、最後の等式が目標と合わなくなる。実際、n = 1 なら積は 6 だ。「元に戻す」を押し、`tetrahedralFormula` から `sixTriangles`、`gauss` と補題をたどってみよう。ガウスの和の公式は両辺を 2 倍し、自然数の割り算による切り捨てを避けた。

## 対角線論法

[Diagonal.taut](https://kmizu.github.io/tautic/playground/?file=stdlib/Diagonal.taut) には二つの定式化がある。

- `lawvere` では、A から B へのどんな関数も表のどれかの行と各点で一致すると仮定する。B 上の自己写像 f を取り、x ↦ f(rows(x,x)) を表す行 a を選ぶ。その行の a 列を読むと不動点が得られる。B を Bool、f を notBool とすれば不動点は存在しない。これを使って二進無限列が列挙できないことを示すのが `uncountableCantorSpace` だ。
- `cantor` は部分集合を A → Prop という述語で表す。各点で双方向の含意が成り立つときに集合が一致すると考える。x ↦ ¬rows(x,x) はどの行ともその行番号の位置で食い違う。排中律も関数や命題の外延性も仮定しない。

## Lean からの読み替え

| Lean での概念や記法 | Tautic |
| --- | --- |
| `Finset.range n` 上の自然数の和 | [sumRange(f, n)](https://kmizu.github.io/tautic/playground/?file=stdlib/FiniteSum.taut) は 0 以上 n 未満を走る |
| 有限和の線形性 | `sumRangeAdd` と `sumRangeScale` |
| 望遠和 | `sumRangeSteps` が漸化式から増分の和を導く |
| `d ∣ n` | [d divides n](https://kmizu.github.io/tautic/playground/?file=stdlib/Divisibility.taut) は ∃ k, n = d * k を表す |
| `obtain ⟨k, hk⟩ := h` | `obtain(k, hk) = h` |
| `rw [ih]` | `rewrite(ih)` |
| 自然数上の多項式恒等式 | 必要な書き換えの後に `arith` |

今回の有限和と整除性は Nat に特化している。mathlib 全体の代数的な型クラス階層は導入していない。サンプル選択から標準ライブラリを開くと、奇数和・平方和・立方和の公式や線形結合の整除性も読める。

リポジトリのルートで `bin/tautic check examples/Mathematics.taut --strict --total` を実行すると、3 つの `#axioms` で公理への依存が確認できる。最後の `#eval tetrahedral(4)` は 20 になる。
