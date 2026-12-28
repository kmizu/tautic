# 複数の所有者、別名、資源ごとの並行実行

[MultiOwnership.taut](../../examples/MultiOwnership.taut) は複数の所有者を関数に渡す例、[OwnedFiles.taut](../../examples/OwnedFiles.taut) は同じ入力を二つの子が読み、別々のファイルに保存する例。前者は名前の使い方をコンパイラで検査する。後者は操作が使う資源を型に記録し、子同士が競合しないことをカーネルでも検査する。

## 引数単位の契約

~~~tautic
@borrowed(left, right)
def combinedSize(left: String, right: String): BigInt = {
  strLen(left) + strLen(right)
}

@owned(first, second)
@borrowed(label)
def choose(first: String, second: String, label: String, limit: BigInt): String = {
  val n = combinedSize(borrow(first), borrow(label))
  if (n < limit) {
    discard(second)
    release(first)
  } else {
    discard(first)
    release(second)
  }
}
~~~

引数名を省略した `@owned` と `@borrowed` は全引数に適用する。名前を列挙した場合、指定しなかった `limit` などは通常の引数となる。未知の引数、重複指定、同じ引数への両方の指定は `E095` になる。

~~~tautic
def select(a: String, b: String, c: String, limit: BigInt): String = {
  withOwners(a, b, c, (x: String, y: String, label: String) => {
    val winner = choose(move(x), move(y), borrow(label), limit)
    val n = combinedSize(borrow(winner), borrow(label))
    discard(label)
    release(winner)
  })
}
~~~

- 一つの呼び出しに含まれる移動と借用はまとめて検査する。同じ所有者を二度動かす、同時に動かして借りる、通常の引数から参照する、という使い方を拒否する。読み取りの借用同士は重なってよい。
- 呼び出し後に `x` と `y` は使えない。借用した `label` は再び使える。両方の分岐で、各所有者を返すか、別の検査済み関数に渡すか、`discard` で手放す。`discard` は静的な消費で、ファイルを閉じたりメモリを即座に解放したりする操作ではない。
- `release(b, a)` は両方を消費して `Pair.Mk(b, a)` を返す。3個以上は右に入れ子になる。呼び出し側では結果全体が一つの所有者になる。

~~~tautic
@owned(a, b)
def swap(a: String, b: BigInt): Pair[BigInt,String] = { release(b, a) }
~~~

[Ownership.scala](../../src/main/scala/tautic/elab/Ownership.scala) が本体を検査し、その後で契約を登録する。既存の単項契約はそのまま使える。戻り値の型を明記する。借用だけを行う観察関数は `BigInt` を返す。[多相関数とコールバック](NESTED_OWNERSHIP.md)にも契約を付けられる。相互再帰は対象外。

## 領域に入る前に作った別名

~~~tautic
def stale(x: String): String = {
  val a = x
  val b = a
  val current = withOwner(b, (v: String) => release(v))
  a
}
~~~

最後の `a` は `E095`。返された `current` を使えば通る。領域の中から元の `x` に触れた場合も同様に拒否する。

[Aliases.scala](../../src/main/scala/tautic/elab/Aliases.scala) は各束縛に出所を割り当て、別名の連鎖、関数に渡した値、集約値、クロージャの捕捉、パターン束縛、参照された大域定義をたどる。分岐は同じ入口から調べ、どちらかで移動した出所は合流後に使わせない。値の内容が等しいだけの独立した束縛は区別する。

通常の名前付き関数が引数を領域へ移すと、どの引数を消費するかを呼び出し側にも伝える。その関数を別の関数で包んだ場合やモジュールをまたぐ場合も、同じ出所を重ねて渡すと拒否する。消費する関数の部分適用や、通常の関数値として取り出す使い方は制限する。

これはソース上の出所を追跡する保守的な解析で、すべての高階関数や実行時の参照関係を推論するものではない。例えば普通の関数が引数と無関係な値を返す場合にも、引数由来の値として扱うことがある。外部資源の同一性は次の仕組みで別に検査する。

## 資源を型に含める

[Resources.taut](../../stdlib/Resources.taut) の `Job(uses)` は、操作ごとに必要な権限を型の添字に加える。`Job.Load(k, ...)` は `Claim.Read(k)`、`Job.Save(k, ...)` は `Claim.Own(k)` を追加する。操作に渡したキー自身が型に現れるため、保存先だけ違う名前を申告することはできない。

| 操作 | 必要な権限 | 別の子と共有できる条件 |
| --- | --- | --- |
| `Load`、行の集計 `Lines` | `Read(key)` | 同じキーは読み取り同士に限る |
| 完成した内容を公開する `Save` | `Own(key)` | 同じキーを読む子も書く子もいない |
| `Receive`、`Send` | `Input`、`Output` | 標準入力と標準出力を別々に占有する |
| `Arguments`、`Done`、`Stop` | 追加なし | 不変の引数列、結果、失敗は共有先を変更しない |

一人の子が順番に同じキーを使うことはできる。条件によって操作を行わない場合は `Job.Skip` で権限を予約したまま通過する。継続が返せる型も `Job(tail)` に固定し、任意の `Eff` を紛れ込ませない。

~~~tautic
def readOne: Job([Claim.Read("input.txt")]) = {
  Job.Load("input.txt", [], (s: Option[String]) => Job.Done("read"))
}

def saveOne: Job([Claim.Own("output.txt")]) = {
  Job.Save("output.txt", "ready", [], (ok: Bool) =>
    if (ok) Job.Done("saved") else Job.Stop("cannot save"))
}
~~~

`Group.Add(mine, rest, job, more, refl)` は `job: Job(mine)` と `more: Group(rest)` に加え、`checkClaims(mine, rest) === AccessCheck.Clear` の証拠を要求する。各子を残りの全員と比較するため、隣り合わない子も対象になる。幅が小さくても群全体で権限を確保する。証拠はコンパイル時に消える。実行用の添字やタスクのリストにはメモリを使う。

[例](../../examples/OwnedFiles.taut)の `b.txt` をすべて `a.txt` に変更すると、コンパイル前に `E058` が発生する。診断には次の値が含まれる。

~~~text
AccessCheck.Conflict(Claim.Own("a.txt"), Claim.Own("a.txt"))
~~~

文字列連結などで同じキーになる場合も正規化して比較する。無効な名前には `AccessCheck.Invalid` が出る。動的なキー同士では、分離を示す証拠がない限り `refl` は通らない。証明に公理を混ぜないため `--strict` を使う。

### ファイルシステムと保証の境界

`runGroup` は全員に同じ基準ディレクトリを使う。キーは英小文字、数字、下線、ハイフン、ピリオドからなる1〜64文字の単一ファイル名。末尾のピリオド、Windows の予約デバイス名、一時ファイル用の `.tautic-` を含む名前は拒否する。

この検査が区別するのは論理キー。呼び出し元が管理するディレクトリを使い、リンクや特殊なマウントによって別の名前が同じ資源を指さないことが前提となる。外部プロセス、別グループ、意図的な共有を許す従来の [SharedIO](PARALLEL_EFFECTS.md) は検査範囲外。競合する更新を意図して行う場合は `compareReplace` の規約が必要になる。

実行時には各子が専用の一時ファイルに並行して書く。書き終えて閉じた後の公開操作だけを排他制御する。比較付き更新は読み取りから公開まで排他制御を維持する。群全体のロールバックや電源断への耐性は保証しない。

## 再現手順

~~~powershell
sbt "testOnly tautic.backend.ResourceOwnershipSuite"
.\bin\tautic.cmd check examples\MultiOwnership.taut --strict --total
.\bin\tautic.cmd check examples\OwnedFiles.taut --strict --total
.\bin\tautic.cmd compile examples\OwnedFiles.taut --backend c --strict -o target\owned.c
wsl -d Ubuntu -- python3 scripts/check_resources.py target/owned.c
~~~

[回帰テスト](../../src/test/scala/tautic/backend/ResourceOwnershipSuite.scala) は一時ディレクトリを使う。例を直接実行すると、作業ディレクトリの `input.txt` を読み、`a.txt` と `b.txt` を置き換える。[Linux の並行書き込み試験](../../scripts/check_resources.py) は生成した C の公開直前にバリアを挿入し、両方の子が書き終えない限り先へ進めないようにする。
