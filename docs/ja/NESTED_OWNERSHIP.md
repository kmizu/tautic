# 入れ子の並行処理と、関数を引数に取る所有権契約

## 外側の群で同時実行数を決める

[空きワーカーを共有するログ集計](POOLED.md)では、複数の群をまとめて親から実行する方法と、複数の引数を移動・借用するコールバックを扱う。

[実行例](../../examples/NestedWorkers.taut) では外側の幅が2で、3件の子を宣言する。各子は次のように2件の操作を含む内側の群を呼ぶ。

~~~tautic
def worker(label: String): Unit => Eff[ResourceRow,String] = {
  (u: Unit) => do {
    val done <- nested[ResourceRow](parallel[ResourceRow](64z, [scanFiles, pairFiles], verifyGroup))
    yield label
  }
}

def main = { parallel[ResourceRow](2z, [worker("left"), worker("right"), worker("last")], printTaskResults) }
~~~

`import Nested.*` で `nested[E](group: Parallel[E]): Eff[E,Unit]` を使える。内側の群は呼び出し元と同じ権限の行を持つ。`nested` は内側の終了処理まで実行して戻る。例の `verifyGroup` は行の集計と2ファイルの読み取りの結果を照合する。`printTaskResults` と `ResourceRow` は `Resources.*` が提供する。

- 外側の並行度 `W` は1〜64。標準実行系では、その群の子の処理に同時に使うワーカースレッドは最大 `W` 本。起動元や JVM の管理スレッド、無関係な群、独自ホストが作るスレッドは含まない。C は組ごとにスレッドを作り直すため、累計起動数は `W` を超えうる。
- [nested](../../stdlib/Nested.taut) は入力順に子を一つずつ実行する。再帰的に入れ子にしても同じワーカーを使う。内側の幅も検査し、範囲外なら `Left("width")` を終了処理へ渡す。空の群は `Right([])`。内側で指定した幅は上限で、外側に空きがあっても貸し借りしない。外側の子が1件だけの場合も内側は逐次実行になる。
- 全員が同じプールに仕事を追加して空きを待つと、全ワーカーが待機したままになる。そこでワーカー内の `streamGroup` と `readBoth` もその場で読み取る。通常のトップレベルで使うときは従来の先読みと並行読み取りを維持する。`nested` 自体をトップレベルの `Eff` から呼ぶ場合、外側のワーカー枠は存在しない。
- 内側の子が失敗すると、後続の子は起動せず、失敗した子の番号を付けて終了処理を一度実行する。そこで回復すれば外側の親は続行できる。再送出すると `child:外側の番号:child:内側の番号:理由` になる。すでに実行した副作用は残る。
- `parallel` の `SharedIO` を使う例なので、別の子と共有している資源の排他性は別に考える必要がある。`nested` は複数の群のキーをまとめて検査しない。群全体で資源の分離が必要なら、一つの [checked 群](CHECKED_TASKS.md) にまとめる。

`joined`、`missing`、`stopAndJoin` は仮想世界での成功、失敗の伝播、後続処理を飛ばして終了処理に入ることを確認する。スレッドの上限は実行系の試験で調べる。Java は2ワーカーが同期点に揃ってから再帰的に合流し、読み取りのスレッドと呼び出し経路を照合する。C は[生成コードの計測](../../scripts/check_nested_workers.py)で同時稼働数を数え、内側でのスレッド起動を検出する。

## 型引数と関数引数の契約

[GenericOwnership](../../examples/GenericOwnership.taut) では同じ処理を複数の型に適用し、選択基準と所有権の受け渡しを別の関数に委ねる。

~~~tautic
@owned(x)
def pass[A](x: A): A = { release(x) }
@borrowed(text)
def size(text: String): BigInt = { strLen(text) }
def applyOwned[A, B](own x: A, takes f: A => B): B = { f(move(x)) }
def measure[A](borrow x: A, observes f: A => BigInt): BigInt = { f(x) }

def use(s: String): String = {
  own (x = s) {
    val n = measure[String](borrow(x), size)
    applyOwned[String,String](move(x), pass[String])
  }
}
~~~

| 引数 | 契約 |
|---|---|
| `own x: A` | 所有者を受け取る。全経路で消費する |
| `borrow x: A` | 呼び出し中だけ観測する |
| `takes f: A => B` | 呼び出すたびに1個の所有者を渡し、結果を新しい所有者として扱う |
| `observes f: A => BigInt` | 借用した引数を観測し、数値を返す |

`takes` と `observes` はそれぞれ `@takes(f)`、`@observes(f)` とも書ける。呼び出し側で、名前付き関数の各引数の契約と通常の関数型の両方を照合する。型引数は `pass[String]` のように明示でき、`pass(move(x))` のように推論できる場合もある。契約のあるコールバックを同じ契約の引数へ転送することもできる。

直接渡すラムダには期待される契約を適用する。例えば `(v: String) => release(v)` は `takes` として使える。`(v: String) => v` は所有権の解放がなく、`(v: String) => release(x)` は外側の所有者を捕捉するため拒否する。借用を使うラムダでは `(v: String) => strLen(v)` のように検査済みの観測だけを許す。契約のない名前付き関数は同じ型でも渡せない。違反は `E095` で報告し、`listSymbols` では `argumentModes` を参照できる。

現在の範囲は、定義ごとの型パラメータと、具体化された1個以上の引数を持つコールバック。多相関数を一つの引数として受け取って異なる型で使う高ランク多相、契約付き関数を一般の値として保存・返却する処理、相互再帰、一般の値の物理的な一意性は対象外。[専用の可変配列](DYNAMIC_MEMORY.md) には別途、参照を外に渡せない仕組みがある。所有権の規則は展開時にソース上で検査し、カーネルは展開後の型と証明項を検査する。

## 再現手順

~~~powershell
.\bin\tautic.cmd check examples\GenericOwnership.taut --strict --total
.\bin\tautic.cmd check examples\NestedWorkers.taut --strict --total
sbt "testOnly tautic.backend.NestedOwnershipSuite"
.\bin\tautic.cmd compile examples\NestedWorkers.taut --strict --backend c -o target\NestedWorkers.c
python scripts/check_nested_workers.py target\NestedWorkers.c
~~~

最後の試験には C コンパイラが必要。直接 `NestedWorkers` を実行する場合は、作業ディレクトリに改行なしで `a` と `b` をそれぞれ含む同名のファイルを用意する。成功時の出力は `left`、`right`、`last` の3行。
