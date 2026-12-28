# 実行時に決まる資源を検査してから子を起動する

コピー先の一覧をコマンドラインで受け取る場合、コンパイル時にはファイル名も子の数も分からない。[CheckedCopies](../../examples/CheckedCopies.taut) は `parallel.map` を使って、子を一つでも起動する前に、群全体のキーと権限を照合する。

~~~tautic
import Prelude.*
import List.*
import Effect.*
import Parallel.*
import Resources.*
import CheckedTasks.*

def copy(dest: String): Job([Claim.Read("input.txt"), Claim.Own(dest)]) = {
  job {
    text <- load("input.txt")
    save(dest, text)
    yield dest
  }
}

def copies(names: List[String]): Parallel[ResourceRow] = {
  parallel.map(names, limit = 2) { dest => copy(dest) }
}

def main: Launch[ResourceRow] = { withArguments(copies) }
~~~

`parallel.map` は `List[String]` の各要素に対して一つずつ子を作る。`dest => copy(dest)` は一件分の処理。空の一覧からは一つも作らない。`limit` は同時実行数で、指定範囲は1〜64。結果はリスト順に並ぶ。`withArguments` は `Args` の証拠を持つ `Launch.WithArgs` を作り、実行系から引数の一覧を受け取る。

一件分の処理をその場に書くこともできる。

~~~tautic
import Prelude.*
import List.*
import Effect.*
import Parallel.*
import Resources.*
import CheckedTasks.*

def copies(names: List[String]): Parallel[ResourceRow] = {
  parallel.map(names, limit = 2) { dest =>
    do {
      text <- load("input.txt")
      save(dest, text)
      yield dest
    }
  }
}
~~~

固定個の処理と一覧を組み合わせるときは `parallel.checked` を使う。下の例では一覧のコピー先に `summary.txt` が含まれると、最後の子の読み取りと競合するため全件を拒否する。`names.map` はこの引数リストの中で子を展開する構文。最初の子の結果 `"begin"` は合流後の結果の先頭に入る。子同士の実行順は保証しない。

~~~tautic
import Prelude.*
import List.*
import Effect.*
import Parallel.*
import Resources.*
import CheckedTasks.*

def batch(names: List[String]): Parallel[ResourceRow] = {
  parallel.checked(limit = 2)(
    do { yield "begin" },
    names.map { dest =>
      do {
        save(dest, "ok")
        yield dest
      }
    },
    do { s <- load("summary.txt") yield s }
  )
}
~~~

## 手元で試す

以下はリポジトリのルートで PowerShell から実行する。作業用に新しいディレクトリを作る。コピー先にすでにファイルがあると成功時に置き換えるため、実際のデータとは分けて使う。

~~~powershell
$cli = (Resolve-Path .\bin\tautic.cmd).Path
$src = (Resolve-Path .\examples\CheckedCopies.taut).Path
& $cli check $src --strict --total
$work = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
Push-Location $work
try {
  [IO.File]::WriteAllText((Join-Path $work input.txt), "hello")
  & $cli run $src --strict -- a b b
  Get-ChildItem -Name
  & $cli run $src --strict -- a b c
  Get-Content a,b,c
} finally {
  Pop-Location
}
~~~

最初の実行は `conflict:copy:b` で終了し、残るのは `input.txt` だけ。次の実行では `a`、`b`、`c` の順で出力先が表示され、各ファイルに `hello` が入る。

| 入力 | 起動前の判定 |
|---|---|
| `a b c` | 入力の読み取りは共有可能。出力先はすべて別なので許可 |
| `a b b` | 二つの子が `b` に書き込むため拒否 |
| `a input.txt` | 一方が読む入力に他方が書き込むため拒否 |
| `a ../bad` | 単一のファイル名ではないため `invalid:copy:../bad` |
| 引数なし | 空の群として正常終了 |

## 何が保証されるか

- `parallel(limit = ...)(...)` はコンパイル時に判定する。分離を証明できなければ `E099`。動的な検査に自動で切り替わることはない。
- `parallel.map` と `parallel.checked` は [Plan](../../stdlib/CheckedTasks.taut) に各 `Job(mine)` を保持する。`mine` は検査済みの子の型から得る。各子の中で入出力を始めた後に得た値をキーにはできない。
- `prepare` は末尾から子を追加する。[checkClaims](../../stdlib/Resources.taut) が `Clear` を返す枝で、依存パターンマッチから得た等式を `Group.Add` に渡す。検査用の比較は実行時にも残る。証明引数はコンパイル時に消える。すべての子と後続の子を比較するので、資源数に対して比較回数は最悪で二次になる。
- 失敗時には子リストを空にし、親の終了処理へ `Left(reason)` を渡す。複数の違反があれば、末尾から調べて先に検出した一件が返る。`onComplete = report` で独自の処理を指定していれば、親はそこで出力などを行える。
- `rejectionLeavesWorld` は任意の拒否理由・初期状態について、標準終了処理を使った `serialSchedule` で拒否後の世界が変わらないことを証明する。実際の実行系の挙動は[回帰テスト](../../src/test/scala/tautic/backend/CheckedTasksSuite.scala)で別に調べる。

検査するのは同一の管理ディレクトリにある[論理キー](RESOURCE_OWNERSHIP.md)。リンクや外部プロセスの干渉は扱わない。同じ子の中では同じキーに順にアクセスできる。例えば引数が `input.txt` 一つなら、自分が読んだファイルに自分で書き戻す。検査後の読み取り失敗やディスク容量不足による書き込み失敗では、他の子がすでに公開した結果は巻き戻らない。

## 再検査

~~~powershell
sbt "testOnly tautic.backend.CheckedTasksSuite"
.\bin\tautic.cmd verify-project . --strict --classical
~~~

テストはインタープリタで読み書きの呼び出し回数を確認し、clang がある環境ではネイティブのプログラムの一時ディレクトリのファイル内容と終了コードを照合する。

[件数を増やした試験](../../scripts/check_checked_tasks.py)は並行度2で65件すべての内容と結果順を照合する。さらに末尾に先頭と同じ出力先を追加した66件では、終了コード1、競合キー、空の標準出力、出力ファイル0件を確認する。以下は Windows で JDK と clang が使える環境の例。

~~~powershell
.\bin\tautic.cmd compile examples\CheckedCopies.taut --strict -o target\stage18
python -X utf8 scripts/check_checked_tasks.py
~~~
