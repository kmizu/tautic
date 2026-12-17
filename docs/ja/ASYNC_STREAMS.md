# 非同期ストリームと所有権の移動

[AsyncStreams.taut](../../examples/AsyncStreams.taut) は、コマンドラインで渡されたファイルを最大三つずつ並行して読み、各行の整数を合計します。すべてが成功したときだけ合計を出力します。例ではファイル名を何個渡してもよく、引数がなければ 0 を返します。

~~~powershell
.\bin\tautic.cmd compile examples\AsyncStreams.taut --strict --backend jvm -o target\streams.jar
$dir = New-Item -ItemType Directory -Path (Join-Path target ([guid]::NewGuid().ToString()))
$a = Join-Path $dir.FullName "a.txt"
$b = Join-Path $dir.FullName "b.txt"
[IO.File]::WriteAllText($a, "10" + [Environment]::NewLine + "2")
[IO.File]::WriteAllText($b, "-3")
java -jar target\streams.jar $a $b $a $b
~~~

結果は 18 です。最後のファイルは先の三つが終わってから読み始めます。同じパスを複数回指定すると、指定回数だけ読みます。

## 同時実行数と先読み

`streamGroup[E](files, width, seed, step)` には `FileSys` と `Async` の両方が必要です。`width` は 1〜64 の整数です。`step` の型は `String => String => Option[String]` です。最初の引数に累積値、二つ目に次の行が渡ります。`Some` で次の累積値を返し、`None` でグループを中止します。

ファイルを指定順に最大 `width` 個ずつの組に分けます。読み手はそれぞれ独立して動き、キューが 4 行で満杯になると空きができるまで待ちます。親だけが入力順に `step` を実行します。先のファイルが遅ければ後続のファイルの処理も待ちます。失敗もこの順序で観測します。処理中の組が終わったらすべての読み手を回収し、次の組へ進みます。

各行は LF を除き最大 65,536 バイトで、CRLF の CR は上限に含めます。NUL を含まない UTF-8 が対象です。最終行に改行は不要です。キューのほかに各読み手の作業領域と入出力バッファが必要です。ファイル名のリスト、累積値、利用者のコールバックが作るデータは別にメモリを使います。

| 応答 | 意味 |
| --- | --- |
| `Either.Right(acc)` | 全ファイルの集計が完了。空のリストなら初期値 |
| `Either.Left("width")` | 同時実行数が範囲外 |
| `Either.Left("read:パス")` | 読み取り失敗、不正な UTF-8、NUL |
| `Either.Left("line:パス")` | 行が上限を超過 |
| `Either.Left("stop:パス")` | 集計関数が処理を中止 |
| `Either.Left("cancel")` | JVM の親スレッドが割り込まれた |
| `Either.Left("start:パス")` | C 版で読み手を起動できなかった |

中止時はキューで待機中の子を起こし、開いたファイルを閉じ、起動した子すべての終了を待ちます。OS の読み取り自体が戻らない場合の期限は保証しません。C 版を手動でコンパイルするときは POSIX で `-pthread` が必要です。独自ホストが `streamGroup` を実装しないと `Left("unsupported")` を返します。

## 入れ子のタスク群

[TaskGroup.taut](../../stdlib/TaskGroup.taut) の `Tasks.Batch` に複数のファイルを渡すと、それぞれが一つの子になります。`Tasks.Then` は、左側の群が終了してから右側の群を開始します。両側にさらに `Then` を置けます。

~~~tautic
Tasks.Then(
  Tasks.Batch(["header"]),
  Tasks.Then(Tasks.Batch(["a", "b", "c"]), Tasks.Batch(["footer"]))
)
~~~

`runTasks[E](tasks, width, seed, step)` は、成功した群の累積値を次の群へ渡します。失敗した場合はその理由を保持し、後続の群を開始しません。例の `nested` は順番どおりの結合、`stopFirst` は先の群で中止された理由を後の群の失敗で上書きしないことを証明します。入れ子は順序と合流の境界を定めます。副作用のある子を並行実行する場合は [Parallel と nested](NESTED_OWNERSHIP.md) を使えます。

仮想実行は `groupReply` で入力順の結果を計算します。`simulateBounded` の行数上限はファイルごとに適用され、上限超過は `stop:` に含まれます。実ファイルのバイト列の検査やスレッドのスケジュールは仮想実行の範囲外です。

## 所有権を移す

~~~tautic
def handoff(line: String): String = {
  withOwner(line, (source: String) => {
    val size = borrow(source, (view: String) => strLen(view))
    if (size == 0z) release(source)
    else {
      val target = move(source)
      release(target)
    }
  })
}
~~~

`withOwner` は一つの値を管理する局所的な範囲を作ります。`borrow` ではその場で値を調べ、`BigInt` の結果だけを取り出せます。借用中は所有者の名前を使えません。借用した名前のクロージャへの捕捉や別の変数への保存も拒否します。

`val target = move(source)` の後は `target` が所有者です。`source` をもう一度使うと `E095` になります。`if` と `match` の各分岐は現在の所有者を一度だけ `release` して終わります。`release` は値を通常の式の結果として返します。ファイルのクローズやメモリの即時解放を指示する操作ではありません。

[所有権の検査](../../src/main/scala/tautic/elab/Ownership.scala)は型検査の前段で構文を調べ、受理した式を通常の局所束縛に変換します。カーネルは変換後の型と証明を検査します。現在は[領域外の別名と複数引数](RESOURCE_OWNERSHIP.md)も追跡します。可変メモリに対する一般的な排他性の保証はありません。

## 検証と測定

~~~powershell
sbt "testOnly tautic.backend.GroupSuite"
.\bin\tautic.cmd check examples\AsyncStreams.taut --strict --total
.\bin\tautic.cmd compile examples\AsyncStreams.taut --strict --backend c -o target\streams.c
wsl -d Ubuntu -- python3 scripts/measure_group.py target/streams.c
~~~

[計測スクリプト](../../scripts/measure_group.py) は C 版の親を 100 行ごとに 0.1 ms 待たせます。キューが満杯になった回数、最大常駐メモリ、終了時の読み手とファイル記述子の数を調べます。中止の試験では先頭のファイル末尾に不正な数値を置きます。

[第12・第13段階の副作用を持つ子タスクと関数間の所有権](PARALLEL_EFFECTS.md)
