# 実用 CLI・プロジェクト管理・LSP・CI/CD ガイド

Tautic は実務の日常開発や CI/CD にそのまま組み込める実用ツールとして設計されています。高速 CLI ランチャー、プロジェクト雛形生成（`tautic.toml`）、ライブ監視（`watch`）、依存関係ゼロの LSP サーバ、仕様ドキュメント自動生成、SARIF / JUnit レポート出力を備えています。

---

## 1. 高速 CLI ランチャー（`bin/tautic` / `bin/tautic.cmd`）

毎回 `sbt` の起動を待つ代わりに、同梱のラッパースクリプトを使用できます（`bin/` を `PATH` に追加すると `tautic` として直接実行できます）。

```bash
# macOS / Linux
./bin/tautic version
./bin/tautic check examples/VerifiedMachineInt.taut --strict

# Windows
.\bin\tautic.cmd version
.\bin\tautic.cmd check examples\VerifiedMachineInt.taut --strict
```

初回実行時にクラスパスを `target/.tautic.classpath` へキャッシュし、`TAUTIC_STDLIB` を自動設定します。2 回目以降は JVM を直接起動するため高速に動作します。標準ライブラリの場所は `--stdlib <dir>` または環境変数 `TAUTIC_STDLIB` で上書き可能です。

引数なしの `tautic` で、すべてのコマンドを一覧できます。このページにあるもののほか、`tautic repl` は宣言や `#eval` を対話的に受け付け、`tautic goals draft.taut` はファイルに残った `?hole` を表示し、`tautic search stdlib/Sorting.taut sort` は定義と性質を探します。

---

## 2. プロジェクト管理（`init`, `tautic.toml`, `build`, `watch`）

### 新規プロジェクトの雛形作成

```bash
tautic init my-verified-app
cd my-verified-app
tautic run -- Alice
tautic test
tautic build
./dist/Main Alice
```

以下のファイルが自動生成されます。
- `tautic.toml` — プロジェクト設定マニフェスト
- `src/Main.taut` — `MachineInt`（`Int32`）と `requires`/`ensures` を使った検証済みサンプル
- `.github/workflows/tautic.yml` — プロジェクトを作った版の Tautic を入れ、検証とシナリオを実行し、検証結果の SARIF と生成した実行ファイルを Actions の成果物に保存する。ソースの配置を変えた場合はワークフロー内のパスも更新する。

ひな形の `receiptForAlice` は標準出力が `Alice: 5000` の 1 行になることを証明する。引数なしでは `Total: 5000` と表示する。

`run` と `compile` は引数を省略すると現在のディレクトリを使う。ディレクトリを指定すると、その直下の `tautic.toml` の `src` 内にある `Main.taut` と依存先を検査する。`strict` と `total` は明示的な `false` でのみ解除され、`--strict` と `--total` で再度有効にできる。`compile` の出力先は `out_dir` 内の `Main` にバックエンドの拡張子を付けたもので、`-o` が優先される。ファイルを直接指定した場合は従来どおり CLI フラグで検査を指定する。全ソースの検査と `Main.taut` のコンパイルには `build` を使う。

### 入出力のテスト（開発版）

`tautic test` はひな形の `src/Main.test.json` を読み込む。ファイル単位なら `tautic test examples/VerifiedNote.taut --strict --total --json` で同じ場所の `VerifiedNote.test.json` を使う。プロジェクト指定は `run` と同じ検査設定を使い、ファイル指定は CLI フラグに従う。

各ケースに重複しない `name` と標準出力全体の `stdout` が必要。改行は LF。任意の `args` と `stdin` は文字列の配列で、入力が尽きると空文字を返す。`files` は仮想パスから内容への辞書、`denyWrites` は書き込みを拒否するパスの配列。`expectFiles` を指定すると最終状態を全件照合する。パスは文字列の完全一致で比較する。`stderr` と `exitCode` は、書いた場合だけ照合する。各ケースは独立し、実ファイルを読み書きしない。失敗時は終了コード 1。

`AppTest.simulate` は同じ振る舞いを Tautic の式として記述し、`property` で結果を証明できる。書き込み履歴は新しい順で、`lookupFile` で現在値を取得する。CLI は検査済みの `main` を実行する。対象は AppIO、Eff、IO、純粋な値。並列タスクは対象外。

```json
[
  {
    "name": "read back new note",
    "stdin": ["new"],
    "files": {"note.txt": "old"},
    "stdout": "saved: new\n",
    "expectFiles": {"note.txt": "new"}
  },
  {
    "name": "preserve note after denied write",
    "stdin": ["new"],
    "files": {"note.txt": "old"},
    "denyWrites": ["note.txt"],
    "stdout": "unchanged: old\n",
    "expectFiles": {"note.txt": "old"}
  }
]
```

サーバーは `requests` で試す。要求は順に届く。次の要求が届くのは、前の要求に応答した後か、サーバーが次の接続を待っているときである。すべてに応答するとケースが終わる。次は[売上サーバー](../../examples/sales-server/README.ja.md)のケースの 1 つ。

```json
{
  "name": "imports sales and adds them up",
  "args": ["sales.csv"],
  "now": 1767225600000,
  "requests": [
    {"path": "/sales", "body": "date,shop,amount\n2026-12-01,Kyoto,1.20\n", "status": 201},
    {"path": "/totals", "response": "{\"total\":\"1.20\",\"shops\":[{\"shop\":\"Kyoto\",\"total\":\"1.20\"}]}"}
  ],
  "stdout": "listening at http://127.0.0.1:8000/totals\n"
}
```

| フィールド | 意味 |
| --- | --- |
| `requests` | HTTP の要求。`path` のほか、`method`、`body`、`port` を書ける。メソッドは、`body` があれば `POST`、なければ `GET`。`status` を省略すると 200。`response` は応答の本文全体、`contains` は本文に含まれるべき文字列の配列。`headers` は要求に付けるヘッダー。`expectHeaders` は応答のヘッダーで、ないことを確かめるときは null を書く。 |
| `clients` | HTTP 以外の接続。`port`、相手が送る `sends`、相手が受け取る内容全体の `receives` |
| `peers` | プログラムが接続するほかのコンピューター。`host`、`port`、`sends` と、受け取る内容全体の `receives` |
| `programs` | ほかのプログラム。`program` のほか、`args`、`stdout`、`stderr`、`exitCode` を指定できる。`args` がなければ、どの引数にも応答する |
| `expectCommands` | 実行したコマンドの一覧。`[["git", "push"]]` のように書き、完全に一致する必要がある |
| `databases` | 開始前からある [SQLite](DATA_LIBRARY.md#sqlite) のデータベース。パスと、それを作る SQL 文を書く |
| `expectRows` | 終了後に実行する問い合わせ。`database`、`query`、完全に一致すべき `rows` |
| `env`、`now` | 環境変数と、1970 年からのミリ秒で表す時刻 |

乱数はケースの間 0 から順に増えるので、トークンやソルトは毎回同じになる。[利用者ごとの作業リスト](../../examples/private-tasks/src/Main.test.json)は、これを使ってログインし、続く要求で Cookie を送る。

`Sqlite.taut` を使うプログラムには、本物の SQLite のライブラリが要る。それぞれのパスは、ケースが終わると消えるデータベースを表す。次は[サイトの監視](../../examples/site-watch/README.ja.md)のケースを短くしたもの。

```json
{
  "name": "keeps a notice that the receiver refuses",
  "args": ["settings.json", "once"],
  "databases": {"watch.db": "CREATE TABLE alarms (site TEXT PRIMARY KEY, down INTEGER NOT NULL, failures INTEGER NOT NULL); INSERT INTO alarms VALUES ('home', 0, 1)"},
  "stdout": "home: status 500\n",
  "expectRows": [{"database": "watch.db", "query": "SELECT sent FROM notices", "rows": [[0]]}]
}
```

- `rows` の中では、バイト列を `"x'00ff'"` のように書き、53 ビットを超える整数を文字列で書く。
- `denyWrites` にあるパスは開けない。データベースは `expectFiles` の対象にならず、`readFile` と `deleteFile` からも見えない。
- `ATTACH` は `':memory:'` にだけ使える。`VACUUM INTO` は拒否する。どちらも手元のファイルに届くおそれがあるため。
- SQL 文の中の `datetime('now')` と `random()` は、シミュレーションの対象にならない。代わりに `currentMillis` の時刻をパラメーターで渡す。
- C のほかの関数は `unavailable` で失敗する。

実際のネットワークには接続しない。規則と、証明の中での使い方は[コンピューター全体のシミュレーション](EFFECTS.md#コンピューター全体のシミュレーション)にある。

### `tautic.toml` マニフェスト

```toml
[project]
name = "my-verified-app"
src = "src"
tautic = "0.1.10"
strict = true
total = true

[build]
out_dir = "dist"
```

`tautic` は、このプロジェクトを検査できる最も古い Tautic の版。それより古い版では、知らない機能についてのエラーの代わりに `E131` で止まる。`tautic init` は使用中の版を書く。パッケージも同じように自分の版を書く。

### 警告

警告は、書けるがおそらく間違っているコードを指す。どの値も届かない `case`（`W001`）や、`BigUInt` の古い名前 `Nat`（`W002`）など。古い名前は、エディタのクイックフィックスでファイル全体をまとめて直せる。`check`、`build`、`verify-project`、`watch`、エディタ、MCP サーバーは、自分のファイルについての警告を表示し、読み込んだファイルの警告は表示しない。終了コードは変わらない。JSON では `diagnostics` に `"severity": "warning"` として入り、`ok` が true のときも出る。

### パッケージの利用（`tautic add`、`tautic fetch`）

パッケージは、`tautic.toml` と `.taut` ファイルを持ち、`v1.2.0` のような版のタグを付けた Git リポジトリである。中央のレジストリはない。

```bash
tautic add https://github.com/someone/csvkit              # 最新の版のタグ
tautic add https://github.com/someone/csvkit --tag v1.2.0
tautic add ../shapes                                      # このコンピューターのディレクトリ
tautic fetch                                              # tautic.lock の内容をダウンロードする（CI など）
```

`add` は依存をマニフェストに書き、ダウンロードする。

```toml
[dependencies]
csvkit = { git = "https://github.com/someone/csvkit", tag = "v1.2.0" }
parser = { git = "https://github.com/someone/parser", rev = "0123456789012345678901234567890123456789" }
shapes = { path = "../shapes" }
```

左辺の名前を `import csvkit.Table.*` のように使う。[言語ガイドのパッケージの節](LANGUAGE.md#パッケージ)を参照。

- **版の固定。** `tautic.lock` に、各パッケージのコミットとファイルの SHA-256 を記録する。マニフェストと一緒にコミットする。タグが別のコミットに移ったときや、ダウンロードしたファイルが変わったときは、ビルドが止まる。
- **版の選び方。** 一つのビルドで使う版は、パッケージごとに一つ。複数のマニフェストが同じパッケージを指定していれば、その中で最も高い版を使う。誰も指定していない新しい版は使わない。最初の数字が違う版は互換性がないと見なし、1.0 より前は二番目の数字の違いも同じ扱いにする。このような衝突はエラーになり、プロジェクト自身の `path` か `rev` で解決する。
- **ネットワーク。** 使うのは `add` と `fetch` だけ。検査、実行、コンパイルはオフラインで動き、パッケージが足りなければ知らせる。Git が必要で、非公開のリポジトリには Git の認証情報を使う。
- **信頼。** ダウンロードのときにパッケージの中身は実行されず、証明は自分のコードと同じくカーネルが検査する。`--strict` はパッケージの公理も拒否する。ただし、証明のない誤ったプログラムが含まれることはあるので、依存するものは読んで確かめる。

保存先は `~/.tautic/packages`。`TAUTIC_PACKAGES` で変えられる。ダウンロードしたパッケージは `path` でディレクトリを参照できない。

### プロジェクトの検証とコンパイル（`tautic build`）

```bash
tautic build
```

`src` 配下の全 `.taut` ファイルを `strict` / `total` 設定に従って検証します。`src/Main.taut` に `main` があれば、続けてプログラムを `dist/Main` にコンパイルします。出力の種類は [`tautic compile`](NATIVE_AND_MODEL_CHECKING.md) と同じ方法で選びます。`main` のないプロジェクトは検証だけします。出力先は `[build]` の `out_dir` で変えられます。`--json` を付けると機械可読なビルドレポートを出力します。

ビルド、監視、検証、エディタの検索では、探索先の下にある `target`、`dist`、`.git`、`.bloop`、`.metals`、`.idea`、`node_modules` を除外します。明示的に指定した探索先は、ビルド用ディレクトリの中でも検査します。CI でパスの指定ミスを検出できるように、ソースが 0 件の場合は `build` と `verify-project` が失敗します。

### ソースの整形（`tautic fmt`）

```bash
tautic fmt                  # 現在のディレクトリ以下の .taut をすべて書き換える
tautic fmt src/Main.taut    # 1 ファイルだけ書き換える
tautic fmt --check .        # 変更が必要なファイルを表示し、終了コード 1 を返す（CI 用）
tautic fmt --stdin < A.taut # 整形結果を標準出力に書く
```

字下げを括弧 1 段につき空白 2 個にそろえ、区切り記号の前後の空白を整えます。連続する空行は 1 行に縮め、行末の空白は削ります。改行の位置、コメント、演算子の前後の空白は変えません。設定項目はありません。整形後の字句や行の並びが元と違ってしまう場合は、書き換えずに `F001` を報告します。文字列やコメントが閉じていないファイルも、報告だけして変更しません。

### 所有権の検査（`tautic own`）

`tautic own src` は、ネイティブコードが GC なしですべての値を解放できるかを検査します。[所有権](OWNERSHIP.md)を参照してください。

### インストールの確認

`tautic doctor` は Tautic の版、実行中の Java の版と場所、検査した Prelude のパス、検出した clang を表示します。自動処理には `tautic doctor --json` を使えます。clang の未検出を失敗にするには `--native` を付けます。コンパイラの検出には `--version` を使うので、リンクまで確認するには実際にビルドしてください。`--stdlib` や `TAUTIC_STDLIB` の指定に誤りがあれば、ほかにライブラリが見つかっても報告します。

VS Code の **Tautic: Check Installation** は拡張が使うランチャーで同じ診断を実行し、出力パネルの **Tautic Doctor** に結果を表示します。

### 一度通った証明の省略

`check`、`run`、`compile`、`test`、`own` は、import したファイルのどの性質が証明できたかを記録します。同じ import を使う次のコマンドはその証明を省くので、多くのプログラムで時間が半分ほどになります。性質の文、すべての定義、自分のファイルの内容は毎回検査します。

- 証明を省くのは、tautic 自身と、それまでに読んだすべてのソースが、順番も含めて同じ場合だけです。import が少しでも変わると、証明し直します。
- `--strict` と `tautic verify-project` は、すべての証明を必ず検査します。CI とリリースの前にはこちらを使ってください。
- 記録は `~/.tautic/proofs` にあります。`TAUTIC_HOME` を設定した場合はその下です。tautic 本体と同じだけ信頼するファイルです。いつ消しても構いません。`TAUTIC_PROOFS=off` で使わない設定になります。

### ライブ監視モード（`tautic watch`）

```bash
tautic watch src --strict
```

同一 JVM プロセスで、変更したファイルと、それを直接または間接的に読み込むファイルを再検証します。単一ファイルの監視でも、別のディレクトリにある依存先の変更や、不足していたモジュールの作成を検出します。集計には、変更していないファイルに残るエラーも含まれます。

---

## 3. エディタ連携 LSP サーバ（`tautic lsp`）

[Zed / VS Code の導入手順](EDITORS.md)。`.taut` を開くと、色分けに加えて `tautic lsp` の診断、ホバー、補完、アウトラインを使える。

外部依存ゼロの **LSP 3.17** サーバ（stdio JSON-RPC 2.0）を内蔵しています。

- **リアルタイム診断（`publishDiagnostics`）**: 契約違反（`E066`/`E069`）、オーバーフロー、停止性違反（`K020`）、`?hole` の情報診断を即時表示
- **ホバー（`hover`）**: `def` / `property` / `enum` / `case class` のカーネル検証済み型や、`?hole` のゴールと推奨タクティクを表示
- **シンボル一覧（`documentSymbol`）**: モジュール・データ型・関数・性質のアウトライン表示
- **補完（`completion`）**: キーワード、タクティク、スコープ内の検証済み定義を補完

### エディタ設定例

**Neovim（`vim.lsp.start`）**:
```lua
vim.api.nvim_create_autocmd("FileType", {
  pattern = "tautic",
  callback = function()
    vim.lsp.start({
      name = "tautic-lsp",
      cmd = { "tautic", "lsp" },
      root_dir = vim.fs.dirname(vim.fs.find({ "tautic.toml", ".git" }, { upward = true })[1]),
    })
  end,
})
```

**Helix（`~/.config/helix/languages.toml`）**:
```toml
[language-server.tautic-lsp]
command = "tautic"
args = ["lsp"]

[[language]]
name = "tautic"
file-types = ["taut"]
language-servers = ["tautic-lsp"]
```

---

## 4. CI/CD レポート出力（`--format sarif` / `--format junit`）

### GitHub Code Scanning（SARIF 2.1.0）

```bash
tautic verify-project . --strict --format sarif > tautic.sarif
```

`github/codeql-action/upload-sarif@v3` でアップロードすると、Pull Request の差分上に契約違反・整数オーバーフロー・カーネルエラーを直接アノテーション表示できます。

### CI テストダッシュボード（JUnit XML）

```bash
tautic verify-project . --strict --format junit > tautic-junit.xml
```

GitHub Actions、GitLab CI、Jenkins、CircleCI のテスト結果ダッシュボードでそのまま集計できます。

---

## 5. 仕様ドキュメント自動生成（`tautic doc`）

検証済み `.taut` モジュールから、データ型・関数シグネチャ・検証済み性質・公理 0 / 全関数ステータスをまとめた Markdown 仕様書を自動生成します。

```bash
tautic doc examples/VerifiedMachineInt.taut --out docs/VerifiedMachineInt.md
```

---

## 6. プログラムの直接実行（`tautic run`, `String`, `AppIO`）

Tautic は検証器だけでなく、そのまま実行できる実用プログラミング言語です。組み込みの `String`（`"..."`, `++`, `strLen`, `strSlice`, `strContains`, `bigIntToString`, `parseBigInt`）と公理 0 の `AppIO`（`printLine`, `print`, `readLine`, `readFile`, `writeFile`, `getArgs`、`do { ... }` 構文対応）を使って、検証済みの CLI アプリケーションを直接実行できます。

```bash
# 契約と性質を検証したうえで `main` を CLI 引数付きで直接実行
./bin/tautic run examples/HelloApp.taut --strict -- Alice
# 出力: Hello, Alice! Total = $1320
```

詳細は [examples/HelloApp.taut](https://github.com/tautic-lang/tautic/blob/main/examples/HelloApp.taut)、[stdlib/String.taut](https://github.com/tautic-lang/tautic/blob/main/stdlib/String.taut)、[stdlib/AppIO.taut](https://github.com/tautic-lang/tautic/blob/main/stdlib/AppIO.taut) を参照してください。
