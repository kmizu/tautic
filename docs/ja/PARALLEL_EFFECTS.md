# 副作用を持つ子タスクと関数間の所有権

[ParallelEffects.taut](../../examples/ParallelEffects.taut) は一つ目の子で標準入力を読み、二つ目の子でファイルを保存する。入力を待つ間に保存を終えられる。三つ目の子は先の二つが終わってから動く。

~~~tautic
def main: Parallel[Row] = {
  parallel[Row](2z, [echo, save, constant("done")], finish)
}
~~~

[Parallel.taut](../../stdlib/Parallel.taut) をインポートして、各子を `Unit => Eff[Row, String]` で記述する。引数の `Unit` は起動まで計算を遅らせるために使う。子ごとに異なる関数と不変の環境を渡せる。子は既存の `Eff` の全操作を組み合わせられる。親は `Either[String, List[String]] => Eff[Row, Unit]` を渡す。この版では群は `main` の戻り値で、子の結果は文字列に限定した。子の中で `readBoth` や `streamGroup` も使える。

## 検査する権限と実行時の排他制御

`Row` には `Async` と `SharedIO` が必要になる。後者は、同じ入出力先を操作単位で共有することを明示する権限。コンストラクタにも両方の証拠を要求し、コンパイル時に消去する。さらに `readLine` には `Console`、`replaceFile` には `FileSys` など、各操作の権限が要る。パスの一致や操作順を静的に判定する機能はない。

| 対象 | 同じ群での実行規則 |
| --- | --- |
| ファイル読み取り | 複数の読み手が同時に進める。ストリームは読み取りの終了まで共有ロックを保持する。 |
| 書き込み、置換、比較付き置換 | 全パス共通の排他ロックを持つ。単純な置換では一時ファイルを並行して書き、公開時にだけロックを取る。 |
| 標準入出力 | 入力と出力に別々のロックを使う。複数の子が同時に要求したとき、入力行の割り当てと出力順は未規定。 |
| 実行時引数 | 子は同じ不変の引数列を参照できる。 |

読み取ってから無条件に書くと、間に入った別の更新を失うことがある。[ParallelCommit.taut](../../examples/ParallelCommit.taut) は `compareReplace` で初期値 `open` を提案者の名前に変更する。最初に成功した子だけが名前を返す。外部プロセスとも協調するには全員が同じパスとロック規約を使う必要がある。比較対象の値を再利用すると過去の世代と区別できない。

## 起動、中止、合流

- 幅は 1〜64。範囲外なら子を起動せず `Left("width")` を親へ返す。空の群は有効な幅で `Right([])` になる。
- 幅ごとに区切り、その組の全員が終わってから次を開始する。[内側の群とファイル読み取り](NESTED_OWNERSHIP.md)は外側のワーカーを使い、群の実行中に幅を超えてスレッドを追加しない。
- 成功時は入力順に結果を返す。子が `raise` すると兄弟に中止を要求し、開始済みの全員を待ち、親に `Left("child:番号:理由")` を渡す。番号は 0 始まり。失敗が重なったときに選ぶ理由は未規定。後続の組は起動しない。
- 中止は協調的に行う。開始済みの書き込みは残る。入力待ち、OS の呼び出し、終了しない純粋計算などで合流が遅れることがある。副作用の取り消しや終了時刻は保証しない。
- インタープリタと JVM は同じ固定長プールの実装を使う。インタープリタの評価ステップ上限は子ごとに独立する。独自の `RuntimeHost` の読み取りコールバックは同時に呼び出せるようにする。
- C は子ごとにヒープを持つ。親のヒープは合流まで回収せず、子のトレースは他のヒープに入らない。結果とエラーの文字列をコピーしてから子のヒープを破棄する。入力リストと出力全体は親のメモリに載る。大量の行を逐次集計する用途には [非同期ストリーム](ASYNC_STREAMS.md) を使える。

## 関数間で所有権を渡す

~~~tautic
@borrowed
def size(view: String): BigInt = { strLen(view) }

@owned
def handoff(source: String): String = {
  val n = size(borrow(source))
  val target = move(source)
  release(target)
}

def transfer(line: String): String = {
  withOwner(line, (source: String) => {
    val target = handoff(move(source))
    release(target)
  })
}
~~~

`@owned` は名前付き型の単項関数 `T => T` に付ける。各分岐で現在の所有者を一度だけ返すか、検査済みの所有権移動で次の関数に渡す。呼び出し後に元の名前を使うと `E095` になる。関数をそのまま変数に入れて呼び出し規約を外すこともできない。

`@borrowed` は `T => BigInt` に付ける。借用した引数を直接渡せる相手は `strLen`、`strToBigInt`、`strIsBigInt` と検査済みの借用関数。別名への保存、クロージャへの捕捉、未検査の関数への引き渡しは拒否する。関数から戻ると所有者を再び使える。

[検査器](../../src/main/scala/tautic/elab/Ownership.scala) は定義本体を調べてから契約を登録する。インポートした関数も同じ規則で扱う。ここでは単項関数を例にした。`withOwner` に渡した局所変数の元の名前は領域内で使用できない。複数引数、移動前の別名、資源ごとの競合の静的検査は[第14〜第16段階の仕様](RESOURCE_OWNERSHIP.md)を参照。

## 再現と保証の範囲

~~~powershell
sbt "testOnly tautic.backend.ParallelSuite"
.\bin\tautic.cmd check examples\ParallelEffects.taut --strict --total
.\bin\tautic.cmd check examples\ParallelCommit.taut --strict --total
"hello" | .\bin\tautic.cmd run examples\ParallelEffects.taut --strict -- target\saved.txt
.\bin\tautic.cmd compile examples\ParallelCommit.taut --strict --backend jvm -o target\race.jar
.\bin\tautic.cmd compile examples\ParallelCommit.taut --strict --backend native -o target\race
python scripts/check_parallel.py target/race.jar
python scripts/check_parallel.py target/race.exe
~~~

`serialSchedule` は子を入力順に一つずつ完了させる仮想実行を表す。例ではこの順序での成功と失敗、所有権移動後の値を `refl` で検査する。全スケジュールについての証明は含まない。[実行テスト](../../src/test/scala/tautic/backend/ParallelSuite.scala) は待ち合わせ、合流後の結果、拒否するプログラムを検査する。競合試験は毎回新しい一時ディレクトリで、勝者とファイル内容の一致、再実行時の上書き防止を調べる。
