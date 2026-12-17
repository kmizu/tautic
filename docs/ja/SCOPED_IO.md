# 二つのファイルを並行して読む

[ParallelRead.taut](../../examples/ParallelRead.taut) は二つのファイルを並行して読み、引数の順で内容を表示します。片方が読めないときは、どちらの内容も出力しません。たとえば、設定の本体と補足ファイルが両方そろったときだけ次の処理を始めたい場合に使えます。

~~~tautic
def Row: Type = { EffAdd[FileSys, Async] }

def load(x: String, y: String): Eff[Row, Option[Pair[String, String]]] = {
  runScope[Row](twoReads(x, y))
}
~~~

`FileSys` はファイルへのアクセス、`Async` は並行して子処理を開始する権限です。どちらも `HasEff` の証拠が必要で、証明項はコード生成時に取り除かれます。`Option.Some` が返すペアの順番は常に `x`、`y` です。失敗時は `Option.None` が返り、呼び出し側で `Fail` に変換できます。

## どこに資源の所有権があるか

[Scope.taut](../../stdlib/Scope.taut) は `ReadScope(phase)` という添字付きの型で、実行計画に含まれる読み取りの登録と合流を検査します。

| 構築子 | 入力の段階 | 結果の段階 |
| --- | --- | --- |
| `Begin` | なし | `Idle` |
| `First` | `Idle` | `One` |
| `Second` | `One` | `Both` |
| `Join` | `Both` | `Joined` |

`runScope` が受け取れるのは `ReadScope(Phase.Joined)` だけです。たとえば次の式は、二つ目を登録する前に合流するので型検査で拒否されます。

~~~tautic
ReadScope.Join(ReadScope.First(ReadScope.Begin, "a"))
~~~

計画は純粋な値です。`Join` は実行時に合流するという指定で、計画を組み立てる段階ではファイルを開きません。同じ計画を二度実行すると別々のスコープが開きます。開いたファイルは各子だけが所有し、親は子の終了を待つ責任を持ちます。ファイルや子のハンドルを Tautic の値として返す操作はありません。基礎操作 `readBoth` を直接呼んでも、同じ合流処理を通ります。

この仕組みでは登録数と合流順序を型で検査し、ハンドルを外へ持ち出せないよう API を制限しています。任意の値の複製を禁止する線形型や、可変資源を貸し出す借用検査は今後の課題です。

## 実行時の順序

1. 親は二つの読み取りを開始します。各子は独立したワーカーで動きます。親の次の処理は合流まで待ちます。
2. 読み取りが片方でも失敗すると、他方にも中止を要求します。各子は読み取りの区切りで中止を確認します。OS の呼び出し自体が戻らない場合の終了時間は保証しません。
3. どちらのファイルも閉じ、起動できたすべての子が終了したことを確認します。両方が成功していれば結果を指定順にまとめ、それ以外は失敗を通知します。

インタープリタと単体 JAR は [AtomicFiles.readBoth](../../src/main/java/tautic/runtime/AtomicFiles.java) を共有します。スコープごとに最大二つのワーカーを使い、完了順で失敗を検出し、終了を待ってから戻ります。親スレッドが割り込まれたら子の中止と終了確認を行い、割り込み状態を復元します。独自の `RuntimeHost` では `readBoth` を指定します。省略時は `None` です。

[C 版](../../src/main/resources/tautic/native/async.c) は Windows のスレッドまたは POSIX の pthread を使います。子は専用のバッファに読み込み、合流後に親が管理ヒープへコピーします。親の割り込み API は JVM のみです。生成した C を POSIX 上で直接ビルドする場合は `-pthread` を指定します。

対象は NUL を含まない UTF-8 の通常ファイルです。空ファイルは成功します。二つのファイル全体を保持するため、大きな入力の集計には [foldLines](EFFECTS.md) も検討してください。二つの読み取りが同じ時刻のファイル内容を取得する保証はありません。

## 証明と実行試験

- `lowerScope` は、完成した計画が両パスを指定順に渡すことを証明します。`effWPBind`、`effWPBoundedSound`、`effWPSound` は新しい応答型にも適用できます。仮想実行は最終結果を扱い、ワーカーの実際の開始時刻は扱いません。
- [ScopeLifecycle.taut](../../examples/ScopeLifecycle.taut) は、読み取りの終了と資源の解放を別々の遷移として扱います。全 27 状態・216 遷移で、親の復帰時には両方が閉じており、中止後の結果公開がないことを確認しました。成功と中止の両方に到達できます。一方、`earlyReturnUnsafe` で「中止要求時にはすでに両方を閉じている」と仮定すると、`finishLeft(false)` の 1 手で反例が出ます。これは有限モデルの安全性検査であり、OS の進行保証は含みません。
- [ScopeSuite](../../src/test/scala/tautic/backend/ScopeSuite.scala) は、誤った計画と権限の拒否、二つの子の同時待機、兄弟の失敗、親の割り込みと後始末、3 実行系の出力を検査します。
- [Linux 用の検査](../../scripts/check_scope.py) は生成した C に同期点を挿入します。二つの子がそろわないと先に進めない条件で、成功・左の欠損・右の欠損を各 100 回試し、毎回合流後のファイル記述子数を確認します。

~~~powershell
sbt "testOnly tautic.backend.ScopeSuite"
.\bin\tautic.cmd check stdlib\Scope.taut --strict --total
.\bin\tautic.cmd check examples\ParallelRead.taut --strict --total
.\bin\tautic.cmd check examples\ScopeLifecycle.taut --strict --total
.\bin\tautic.cmd compile examples\ParallelRead.taut --strict --backend c -o target\pair.c
wsl -d Ubuntu -- python3 scripts/check_scope.py target/pair.c
~~~

[行単位の非同期ストリームとタスク群](ASYNC_STREAMS.md)
