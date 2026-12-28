# 資源ごとの並行実行

[OwnedFiles.taut](../../examples/OwnedFiles.taut) は、同じ入力を二つの子が読み、別々のファイルに保存する例。操作が使う資源を型に記録し、子同士が競合しないことをカーネルで検査する。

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
tautic check examples\OwnedFiles.taut --strict --total
~~~

[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/ResourceOwnershipSuite.scala) は一時ディレクトリを使う。例を直接実行すると、作業ディレクトリの `input.txt` を読み、`a.txt` と `b.txt` を置き換える。
