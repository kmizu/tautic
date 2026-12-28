# 入れ子の並行処理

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

- 外側の並行度 `W` は1〜64。標準実行系では、その群の子の処理に同時に使うワーカースレッドは最大 `W` 本。起動元や Java の管理スレッド、無関係な群、独自ホストが作るスレッドは含まない。ネイティブのプログラムは組ごとにスレッドを作り直すため、累計起動数は `W` を超えうる。
- [nested](../../stdlib/Nested.taut) は入力順に子を一つずつ実行する。再帰的に入れ子にしても同じワーカーを使う。内側の幅も検査し、範囲外なら `Left("width")` を終了処理へ渡す。空の群は `Right([])`。内側で指定した幅は上限で、外側に空きがあっても貸し借りしない。外側の子が1件だけの場合も内側は逐次実行になる。
- 全員が同じプールに仕事を追加して空きを待つと、全ワーカーが待機したままになる。そこでワーカー内の `streamGroup` と `readBoth` もその場で読み取る。通常のトップレベルで使うときは従来の先読みと並行読み取りを維持する。`nested` 自体をトップレベルの `Eff` から呼ぶ場合、外側のワーカー枠は存在しない。
- 内側の子が失敗すると、後続の子は起動せず、失敗した子の番号を付けて終了処理を一度実行する。そこで回復すれば外側の親は続行できる。再送出すると `child:外側の番号:child:内側の番号:理由` になる。すでに実行した副作用は残る。
- `parallel` の `SharedIO` を使う例なので、別の子と共有している資源の排他性は別に考える必要がある。`nested` は複数の群のキーをまとめて検査しない。群全体で資源の分離が必要なら、一つの [checked 群](CHECKED_TASKS.md) にまとめる。

`joined`、`missing`、`stopAndJoin` は仮想世界での成功、失敗の伝播、後続処理を飛ばして終了処理に入ることを確認する。スレッドの上限は実行系の試験で調べる。Java は2ワーカーが同期点に揃ってから再帰的に合流し、読み取りのスレッドと呼び出し経路を照合する。

## 再現手順

~~~powershell
.\bin\tautic.cmd check examples\NestedWorkers.taut --strict --total
sbt "testOnly tautic.backend.NestedOwnershipSuite"
~~~

直接 `NestedWorkers` を実行する場合は、作業ディレクトリに改行なしで `a` と `b` をそれぞれ含む同名のファイルを用意する。成功時の出力は `left`、`right`、`last` の3行。
