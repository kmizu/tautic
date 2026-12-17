# 空きワーカーで複数サービスのログを調べる

[LogPeaks](../../examples/LogPeaks.taut) は各サービスの `NAME.log` と `NAME.log.1` を一行ずつ読む。大文字の `ERROR` を含む行を数え、二つのファイルのうち多い方が指定値を超えたら `ALERT` と表示する。1行に2回出てきても1件と数える。

## 試す

プロジェクト直下から PowerShell で実行する。入力は新しい一時ディレクトリに作る。

```powershell
$root = (Get-Location).Path
$dir = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid()))
Push-Location $dir
try {
  Set-Content api.log "INFO ready" -Encoding ascii
  Set-Content api.log.1 "ERROR 500","ERROR timeout" -Encoding ascii
  Set-Content billing.log "INFO ready" -Encoding ascii
  Set-Content billing.log.1 "ok" -Encoding ascii
  & "$root/bin/tautic.cmd" run "$root/examples/LogPeaks.taut" --strict -- api 1 billing 0
} finally {
  Pop-Location
}
```

```text
ALERT api peak=2 limit=1
OK billing peak=0 limit=0
```

サービス名と非負整数の組を追加できる。引数なしの既定値は `api 1 billing 0`。名前は [Resources の validKey](../../stdlib/Resources.taut) を満たす作業ディレクトリ内のファイル名に限る。信頼できるディレクトリで使う。入力の組や名前が不正なら読み取りを始めない。ファイルを読めなければ集計は出力しない。しきい値超過は正常終了で、実行失敗とは区別する。

## ワーカーをどう配るか

```tautic
def demo = { parallel.pooled(limit = 4)(logs("api", "1"), logs("billing", "0")) }
```

[parallel.pooled](../../stdlib/Pooled.taut) は、あらかじめ列挙できる内側の `Parallel[E]` 群を一つの `Parallel[E]` に組み直す。外側と各群の幅は1〜64。空の群も幅を検査する。開始に必要なのは `Async`、`SharedIO`、`Fail`。任意の共有操作を許すので、同じファイルへの競合する書き込みは自動的に排除されない。例では子は読み取りだけを行う。

1. 空でない群を順に回り、先頭の子を1件ずつ取り出す。まだ枠があればもう一巡する。幅に達した群は次の回まで待つ。
2. 外側の幅までの子を既存の実行系で一緒に動かして合流する。群ごとに新たなプールを作る必要はない。
3. すべて成功したら、群番号を使って値を元の順に戻す。親が群の宣言順に各 `finish` を呼ぶ。空の群には空リストを渡す。

| 実行方法 | 1回目の読み取り | 2回目の読み取り | 同時に読み取った最大件数 |
|---|---|---|---|
| `baseline`、外側4、各群で `nested` | api、billing の現行 | 各群で現行の後に前回分 | 2 |
| `pooled`、外側4、内側2 | api、billing の現行と前回分 | なし | 4 |
| `pooled`、外側4、内側1 | api、billing の現行 | api、billing の前回分 | 2 |

[PoolSuite](../../src/test/scala/tautic/backend/PoolSuite.scala) で同じ4入力に対し、インタープリタの読み取り処理に同期点を置いて測定した。合流後の稼働数はすべて0。`baseline` ではサービス間に同期点はなく、各サービスが個別に報告できる。

個々の子が失敗すると、外側の `Parallel` の失敗処理に従って合流し、どの群の `finish` も開始せずに `child:番号:理由` を送出する。番号は0始まりの実行計画上の位置。上の例なら `api.log.1` は2番。既に実行した副作用は取り消さない。`finish` 自体が失敗した場合は後続の `finish` を実行しない。群ごとに失敗を処理したい場合や、直前の成功を確かめてから次の子を開始する場合には [nested](../../stdlib/Nested.taut) を使う。

### 実ファイルでの所要時間

Windows のネイティブ版で [measure_log_peaks.py](../../scripts/measure_log_peaks.py) を実行した。API と課金の現行・前回の計4ファイルを用意し、すべての報告内容を毎回検査した。各方式を1回ずつ予備実行し、先に実行する方式を交互に入れ替えた。表はコンパイルを除き、プロセス起動から終了までを8回測った中央値と範囲。どちらも同じ固定入力を直接指定し、コマンドライン引数の解析は含めていない。

| 1ファイルの行数 | `nested` の中央値（最小〜最大） | `pooled` の中央値（最小〜最大） |
|---|---|---|
| 100 | 10.85 ms（9.99〜31.75） | 11.46 ms（10.54〜29.73） |
| 100,000 | 155.15 ms（144.99〜170.60） | 95.05 ms（76.81〜125.20） |

今回の環境では10万行の中央値が約39%短縮した。100行では差が小さく、実行時間の範囲も重なる。保存装置、キャッシュ、同時負荷が変わると結果も変わる。C11 コンパイラを PATH に置き、プロジェクト直下で `python scripts/measure_log_peaks.py` を実行すると再測定できる。

### 適用範囲とコスト

共有の単位は一度の `pooled` に渡した群。実行中の子が動的に呼ぶ `nested` は引き続きその子の枠で動く。次の割り当ては一斉に開始した子が合流した時点で行う。途中で先に終わったワーカーへの再配分が必要なら [dynamicPool](DYNAMIC_MEMORY.md) を使う。

固定幅の実行系で内側の幅を守るため、次の回に仕事が残る場合に限り、空いた位置に副作用のない処理を入れる。結果は群番号で除外するため、子が返した空文字列は消えない。群数が多い場合は、待ち行列の更新や各群の結果を取り出すための反復走査もコストになる。非常に短い処理、件数に極端な偏りがある場合は、既存の `nested` と比べてから選ぶ。

## 所有権の契約

```tautic
def combine[A](own a: A, own b: A, takes merge: (A, A) => A): A = {
  merge(move(a), move(b))
}

def applyPair[A](own a: A, borrow b: A,
  takes f: (own x: A, borrow y: A) => A): A = {
  f(move(a), borrow(b))
}
```

`takes` の引数は既定で所有権を受け取る。`borrow` を付けた位置だけ借用になり、少なくとも1個の所有者が必要。`observes compare: (A, A) => BigInt` はすべて借用で、結果は `BigInt`。外側の関数が所有者を持つときは `compare(borrow(a), borrow(b))` と書く。

名前付き関数や転送されたコールバックは、個数と各位置のモードを照合する。直接渡すラムダでは期待される契約を各引数に割り当て、分岐ごとの消費を検査する。二重移動、移動と借用の重複、外側の所有者の捕捉、借用した値を所有者として返す操作は `E095` になる。契約の検査は展開時に行い、実行時は通常の関数呼び出しになる。

例の `higher` は2件を借用して数値で比較し、小さい側を破棄する。同数なら現行を選ぶ。リストから取り出した二つの文字列には別名の可能性が残るため、それぞれ数値として読み直してから独立の値として渡す。`numeric` は文字列の「2」と「10」の選択を、`reports` は仮想ファイルでの集計と表示順を検証する。

```powershell
.\bin\tautic.cmd check examples\LogPeaks.taut --strict --total
sbt "testOnly tautic.backend.PoolSuite"
```
