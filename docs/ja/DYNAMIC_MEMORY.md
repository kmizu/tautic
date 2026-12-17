# 空いたワーカーへの再配分と専用の可変配列

[ShardAudit](../../examples/ShardAudit.taut) で、サービスごとに3本のログを調べる。API の最初のファイルが大きくても、課金の読み取りを終えたワーカーはすぐ次のファイルへ進める。各サービスの結果は宣言順に報告する。

```tautic
def groups = { [service("api"), service("billing"), service("search"), service("web")] }
def main = { parallel.dynamic(groups, limit = 4) }
```

実際の例では引数なしで上記を実行し、`waves` で固定幅の `pooled` を選ぶ。作業ディレクトリには `api.0.log`、`api.1.log`、`api.2.log` と、同様に `billing`、`search`、`web` の3本ずつを置く。文字列 `ERROR` を含む行を1件として数える。サービスごとに合計、最多件数、最初に最多となったファイル番号を出力する。例えば順に2件、10件、10件なら `api errors=22 peak=10 shard=1`。

## 配分と合流

[parallel.dynamic](../../stdlib/Pooled.taut) は `List[Parallel[E]]` と全体の上限を受け取る。`parallel.dynamic(limit = 4)(a, b)` と列挙することもできる。内部では `dynamicPool[E](4z, [a, b])` に展開する。外側と各群の幅は1〜64。各群の子を連続して並べ、空でない群ごとに件数と上限を実行系に渡す。空き位置を埋めるための子は作らない。

- 開始時に幅、区間の件数、区間の合計を検査する。不正なら子を開始せず `width` を返す。ワーカー数の上限は外側の幅と、各群の件数と幅の小さい方を足した数のうち小さい方。
- 一つのロックで次の群、各群の未着手位置、稼働数を保護する。前回選んだ群の次から巡回し、仕事が残り、かつ上限を下回る群の先頭を取得する。子の評価と入出力はロックを外して行う。
- 実行中の子が完了すると自分の枠を返し、次を選ぶ。選べる群がないワーカーは終了できる。新しい子の追加がないため、その後に空く枠は既に動いているワーカーが引き継げる。
- 各結果の書き込み先は取得した位置に固定する。全員の終了を待ってから、成功時には空の群も含め、親が各群の `finish` を宣言順に呼ぶ。失敗時は残りの配分を止め、実行中の子に中止を要求して合流する。親は集計を開始しない。既に発生した副作用は残る。
- `child:4:read:billing.1.log` の4は群の宣言順に子を並べた0始まりの位置。複数の失敗が競合したときの報告対象は固定しない。各群の上限を守っても、別々の子による同一ファイルの更新は自動では防げない。

対象は事前に列挙できる群。動的に変わるのは次の子を選ぶ時点と担当ワーカー。実行中に呼んだ `nested` は従来通り呼び出し元の枠で逐次実行する。配分情報を持つ `dynamicPool` をさらに `pooled` や `dynamicPool` に渡すと、内側の上限を失うため `width` で拒否する。

従来の `parallel`、`pooled`、`nested` の呼び方は変わらない。低水準の `Parallel.Jobs` を直接使う場合、末尾に `limits: List[Pair[BigInt,BigInt]]` を追加する。従来の方式は `[]`。手書きの `Eff` の網羅的なパターンマッチには `Local` の分岐も必要になる。

## 可変配列を共有させない仕組み

```tautic
def snapshot(label: String): Region = {
  Region { cells =>
    val old = cells(0)
    cells(0) = label
    cells.swap(0, 1)
    old + "/" + cells(1)
  }
}
```

[PrivateMemory](../../examples/PrivateMemory.taut) は同じ初期値 `["shared", "backup"]` でこの処理を並行に実行する。`localMemory[ResourceRow](seed, snapshot("a"))` の結果は `Some("shared/a")`。別の子が `"b"` を書いても、先に読み出した `old` の値は変化しない。

[Region](../../stdlib/Region.taut) は繰り返し使える不変の操作列で、`Read` が渡すのは不変の文字列。`Write` は指定したセルを上書きし、`Done` が結果を返す。`modifyCell` と `swapCells` はこれらの操作で定義している。添字は0始まりで、負数・配列長以上・機械整数に収まらない値を指定するとそこで中断し、`None` を返す。

可変領域の所有者は `Eff.Local` を評価する1回の処理だけ。初期リストを新しい配列に展開し、更新可能な参照は言語の値にしない。コールバックや戻り値、他の子へ渡せるのは不変値だけ。JVM とインタープリタは呼び出しごとに専用の配列を持ち、C は領域から出る前に配列を解放する。読み取り済みの文字列は変更しない。ワーカーを使い回しても配列は引き継がない。

[Effect](../../stdlib/Effect.taut) の仮想実行と事前条件の計算にはリスト版の `simulateRegion` を使う。`privateResult` と `freshStart` は任意の操作列・初期値・外部状態に対して、外部の状態が変わらず、次回の呼び出しも同じ初期値から始まることを証明する。実配列の確保・解放と排他処理は実行系の責任で、各版の回帰テストで確認する。対象は固定長の文字列配列で、任意の既存の値や外部ポインタまで一意にする仕組みは含まない。

## 比較の再現

Windows では C11 コンパイラを PATH に置いて実行する。計測用ファイルはスクリプトが一時ディレクトリに作る。

```powershell
.\bin\tautic.cmd check examples\PrivateMemory.taut --strict --total
.\bin\tautic.cmd run examples\PrivateMemory.taut --strict
.\bin\tautic.cmd compile examples\ShardAudit.taut --strict --backend native -o target\shard
python scripts/check_dynamic_workers.py target/shard.c
python scripts/measure_shard_audit.py target/shard.exe
sbt "testOnly tautic.backend.DynamicSuite"
```

[計測](../../scripts/measure_shard_audit.py)では同じ実行ファイルに同じ12本を渡す。均等な配置は各51,000行。偏った配置は `api.0.log`、`billing.1.log`、`search.2.log` の3本が各201,000行、残り9本が各1,000行。どちらも合計612,000行でエラー数も等しい。固定幅では重い3本が別々の回に割り当たる。各方式を1回ずつ予備実行し、先に実行する方式を交互に変えて各10回測る。プロセスの起動から終了までを測り、全行の内容と順序が期待通りか毎回検査する。

Windows のネイティブ版で測定した結果（2026年12月17日）。表は中央値と最小〜最大。両方式とも外側の上限は4、各サービスの上限は2。

| 配置 | 固定幅 `pooled` | 動的 `dynamicPool` | 動的配分での所要時間の変化 |
|---|---|---|---|
| 均等 | 172.79 ms（148.70〜206.87） | 195.45 ms（180.18〜200.82） | 13.1%増 |
| 偏りあり | 325.17 ms（313.42〜343.99） | 221.37 ms（211.00〜237.99） | 31.9%減 |

この配置では、同じ回のほかの子を待たずに重い処理を重ねられる。均等な場合は待ち時間の削減が小さく、実測範囲も重なっている。最適な方式はファイルの配置、記憶装置、キャッシュや同時負荷によって変わる。

[生成したCの検査](../../scripts/check_dynamic_workers.py)では先頭の子を、後続の子が始まるまで待たせる。10回とも4ワーカーで12件を1回ずつ実行し、各群の稼働数は2以下、終了時は0となった。[インタープリタの検査](../../src/test/scala/tautic/backend/DynamicSuite.scala)でも同様に、時間の短さから推測せず、後続の開始を待って先頭の子を解放する。
