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

---

## 2. プロジェクト管理（`init`, `tautic.toml`, `build`, `watch`）

### 新規プロジェクトの雛形作成

```bash
tautic init my-verified-app
cd my-verified-app
```

以下のファイルが自動生成されます。
- `tautic.toml` — プロジェクト設定マニフェスト
- `src/Main.taut` — `MachineInt`（`Int32`）と `requires`/`ensures` を使った検証済みサンプル
- `.github/workflows/tautic.yml` — SARIF アップロード込みの GitHub Actions ワークフロー

### `tautic.toml` マニフェスト

```toml
[project]
name = "my-verified-app"
src = "src"
strict = true
total = true

[extract]
targets = ["scala3", "ts"]
out_dir = "dist"
```

### 一括検証＆マルチ言語抽出（`tautic build`）

```bash
tautic build
```

`src` 配下の全 `.taut` ファイルを `strict` / `total` 設定に従って検証し、`dist/<target>/<Module>.<ext>`（`scala3`, `ts`, `js`, `haskell`, `ocaml`）へ本番コードを自動出力します。`--json` を付けると機械可読なビルドレポートを出力します。

### ライブ監視モード（`tautic watch`）

```bash
tautic watch src --strict
```

同一 JVM プロセス上で `.taut` ファイルの保存を監視し、変更があったファイルだけを即座に再検証します。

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

詳細は [examples/HelloApp.taut](https://github.com/kmizu/tautic/blob/main/examples/HelloApp.taut)、[stdlib/String.taut](https://github.com/kmizu/tautic/blob/main/stdlib/String.taut)、[stdlib/AppIO.taut](https://github.com/kmizu/tautic/blob/main/stdlib/AppIO.taut) を参照してください。
