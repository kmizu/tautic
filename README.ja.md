# <img src="docs/favicon.svg" alt="" width="28" height="28" align="absmiddle" /> Tautic (`tautic`)

[English](README.md) | [日本語](README.ja.md) | [简体中文](docs/zh-CN/TUTORIAL.md) | [한국어](docs/ko/TUTORIAL.md) | [Español](docs/es/TUTORIAL.md) | [Français](docs/fr/TUTORIAL.md) | [Deutsch](docs/de/TUTORIAL.md) | [Português (Brasil)](docs/pt-BR/TUTORIAL.md) | [ドキュメント (GitHub Pages / 日本語)](https://kmizu.github.io/tautic/#ja/home)

[Tautic Playground](https://kmizu.github.io/tautic/playground/) でブラウザから証明の編集、目標の確認、WebAssembly の実行を試せます。[ブラウザ版と CLI の使い方](web/README.md)

**Lean を使っている方へ**　[二元体の構成を証明図でたどる](https://kmizu.github.io/tautic/playground/?file=examples/BinaryField.taut)。連続する 3 自然数の積が 6 で割り切れることと、二進無限列が列挙できないことの[証明をブラウザで開く](https://kmizu.github.io/tautic/playground/?file=examples/Mathematics.taut)。[Lean からの読み替えと解説](docs/ja/MATHEMATICS.md) · [代数構造の階層](stdlib/Algebra.taut)

[Zed / VS Code の導入手順](docs/ja/EDITORS.md)。`.taut` を開くと、色分けに加えて `tautic lsp` の診断、ホバー、補完、アウトラインを使える。

インデント非依存の Scala 風ブレース構文を採用した依存型プログラム検証器です。小規模な信頼カーネル（Trusted Kernel）による厳密な検証と、証明項を完全に消去する Scala 3 / TypeScript / JavaScript / Haskell / OCaml へのコード抽出機能を備えています。

[開発ロードマップ](ROADMAP.md) · [非同期入出力と所有権](docs/ja/SCOPED_IO.md) · [並行読み取りの例](examples/ParallelRead.taut) · [非同期ストリームと所有権の移動](docs/ja/ASYNC_STREAMS.md) · [副作用を持つ子タスクと関数間の所有権](docs/ja/PARALLEL_EFFECTS.md) · [資源別の競合検査と別名](docs/ja/RESOURCE_OWNERSHIP.md) · [実行時に決まる資源の検査](docs/ja/CHECKED_TASKS.md) · [入れ子の並行処理と高階・多相関数の所有権契約](docs/ja/NESTED_OWNERSHIP.md) · [ワーカーを共有するログ集計](docs/ja/POOLED.md) · [動的な再配分と可変配列の一意性](docs/ja/DYNAMIC_MEMORY.md)

[構文ガイド](docs/ja/QUICK_SYNTAX.md)では、[リストと末尾のラムダ](examples/ScalaStyle.taut)、[副作用の推論](examples/QuickEffects.taut)、[並行処理と逐次処理](examples/QuickTasks.taut)、[所有権と借用](examples/QuickOwnership.taut)を、実行できる例と一緒に紹介しています。

[演算子の定義](docs/ja/SURFACE_OPERATORS.md)は [Logic.taut](examples/Logic.taut) で、記号と英字名の使い分けは [Symbols.taut](examples/Symbols.taut) で試せます。`tautic surface examples/Logic.taut --json` で、import した演算子も含めて優先順位と結合方向を確認できます。

関数の本体は単一式でも `def id[A](x: A): A = { x }` のように囲みます。任意精度の符号付き整数は `BigInt` と書きます。[証明の構築と分解](examples/ProofValues.taut)では `A and B`、`A or B` の具体例を紹介しています。

[行単位の集計](examples/StreamSum.taut)と[二つのプロセスによるカウンターの更新](examples/ConcurrentCounter.taut)は、インタープリタ、JVM、C で実行できます。[副作用の仕様](docs/ja/EFFECTS.md)には、読み取りの中止と競合時の再試行を記載しています。

---

## 概要

- **インデント非依存の Scala 風ブレース構文**
  - `object`、`enum`、`case class`、`def`、`mutual`、`termination_by` / `decreasing_by`
  - 隔離された `partial def`、`val`、`property`、`[1, 2, 3]` リストリテラル
  - `match { case ... => ... }`
  - `if (...) { ... } else { ... }`
  - `calc { ... }` 等式推論
  - ドット射影（`pair.first`）
  - UFCS（`items.length`）
  - `by { ... }` タクティクブロック
  - すべてのブロックは `{ ... }` で明示的に囲みます。
- **小規模な信頼カーネル（`tautic.kernel`）**
  - de Bruijn 基準に基づく De Bruijn インデックス型 Martin-Löf / CIC コア（エラボレータ、タクティク、`arith`、`auto`、AIセッションはいずれも非信頼扱いとし、最終的にカーネルが最初から型検査）
  - 累積的宇宙階層（`Prop : Type0 : Type1 : ...`）
  - NbE 正規化を伴う厳密正性検査
  - 構造的減少・相互再帰の停止性検査、公理 0 の `Acc` ベース整礎再帰（`termination_by`）、および `partial def` の健全な隔離（`K030` / `K031`）
  - Subsingleton・添字強制 `Prop` 除去規則と定義的証明無関係性（`False` / `Eq` / `Acc` の `Type` 除去を許可、`Or` / `Exists` は拒否）
  - 公理・`sorry` の推移的追跡（`--strict` で公理 0、`--total` で `partial def` 禁止を強制）
- **検証済みコード抽出（`tautic.extract`）**
  - `Prop` 型、性質、`Subset` の証明フィールド、到達不能な添字付き分岐（`vecHead` の `Vec.Nil` など）を健全に消去
  - スタンドアロンの Scala 3（ブレース構文）、TypeScript、JavaScript（ES モジュール）、Haskell（`NoImplicitPrelude`）、OCaml（SCC による `let rec ... and ...` 生成）および JSON 形式の `ExtractionManifest` を出力
- **ローカル Web IDE と AI 証明サーバ（`tautic.ui`, `tautic.ai`）**
  - **Tautic Studio**（`sbt "run studio"`）: ライブカーネル検証、`?hole` 検査、分岐可能な対話的証明ツリー、コード抽出、日英ドキュメントを備えた Web IDE
  - **MCPサーバーとプラグイン**（`tautic mcp`）: [Claude Code、Codex、Antigravity の設定](docs/ja/AI_AGENT_GUIDE.md#プラグインとmcpサーバー)
  - **NDJSON 証明サーバ**（`sbt "run serve"`）: 低トークン畳み込みゴール、不変状態分岐（`stateId`）、`proveGoal`、`batchStep`、`inspectHoles`、`listSymbols`、`getProofTrace`

---

## インストール

1 コマンドで、今のユーザー用に Tautic をインストールできます。Java も含まれているので、先に入れておくものはありません。

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

新しいターミナルを開き、最初のプログラムを作ります。

```bash
tautic init hello
cd hello
tautic run
```

[ほかの入れ方、更新と削除](docs/ja/GETTING_STARTED.md)

---

## ソースから試す

リポジトリからビルドするには JDK 25 と sbt が必要です。

```bash
# テストスイートの実行
sbt test

# リポジトリ内の全 .taut ファイルを公理 0 で一括検証
sbt "run verify-project . --strict"

# ローカル Web IDE の起動 (http://localhost:8080)
sbt "run studio"
```

### 検証済みのアプリを作る（開発版）

直接実行と JAR の両方で `Alice: 5000` と表示する。

```bash
tautic init my-verified-app
cd my-verified-app
tautic run -- Alice
tautic test
tautic build
tautic compile --backend jvm
java -jar dist/Main.jar Alice
```

### 状態と副作用を検証して実行する

[予約枠のサンプル](examples/VerifiedQuota.taut)では、使用量の上限を証明し、操作の前後で使用量が減らないかを有界モデル検査で調べます。保存処理には書き込みが失敗した場合の契約もあります。[設計と検証範囲](docs/ja/VERIFIED_EFFECTS.md)を参照してください。

```bash
sbt "run check examples/VerifiedQuota.taut --strict --total"
sbt "run compile examples/VerifiedQuota.taut --strict --backend jvm -o target/quota.jar"
echo 42 | java -jar target/quota.jar target/quota.txt
```

### 主な CLI コマンド

```bash
# 単一ファイルの検証と #eval 評価
sbt "run check examples/Showcase.taut --strict"

# 未完ホール (?hole) のゴールとタクティク候補を検査
sbt "run goals draft.taut --json"

# 検証済み定義・性質の検索
sbt "run search stdlib/Sorting.taut sort"

# 検証済み挿入ソートを Scala 3 / TypeScript / JavaScript / Haskell / OCaml へ抽出
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
sbt "run extract stdlib/Sorting.taut --target ts --strict"
sbt "run extract stdlib/Sorting.taut --target js --strict"
sbt "run extract stdlib/Sorting.taut --target haskell --module VerifiedSorting --strict"
sbt "run extract stdlib/Sorting.taut --target ocaml --module VerifiedSorting --strict"

# 対話型 REPL / AI 向け NDJSON サーバ
sbt "run repl"
sbt "run serve"
```

---

## ドキュメント

Web 版: https://kmizu.github.io/tautic/#ja/home （入門ツアーと「はじめに」は 8 言語。[訳の管理方法](docs/TRANSLATING.md)）

- [はじめに](docs/ja/GETTING_STARTED.md)
- [実用データ処理の標準ライブラリ（CSV・JSON・日付・金額）](docs/ja/DATA_LIBRARY.md)
- [証明・タクティクと通常コードの関係](docs/ja/PROOFS_FOR_PROGRAMMERS.md)
- [言語リファレンス](docs/ja/LANGUAGE.md)
- [タクティク・クックブック](docs/ja/TACTICS_COOKBOOK.md)
- [契約・篩型・マシン整数](docs/ja/CONTRACTS.md)
- [加算的代数的エフェクト（`T + E!`）](docs/ja/EFFECTS.md)
- [検証済み Web アプリと時相論理](docs/ja/WEB_APPS.md)
- [実用 CLI・プロジェクト管理・LSP・CI/CD](docs/ja/TOOLING.md)
- [検証済みコード抽出](docs/ja/EXTRACTION.md)
- [IO・副作用プログラムの形式検証](docs/ja/IO_VERIFICATION.md)
- [カーネル・型エラー解決ガイド](docs/ja/TROUBLESHOOTING.md)
- [CoC / CIC 入門：プログラム検証器の正体](docs/ja/COC_CIC.md)
- [実行時の値の所有権](docs/ja/OWNERSHIP.md)
- [信頼カーネルのアーキテクチャ](docs/ja/KERNEL.md)
- [Lean 4 によるカーネル検証と反例](docs/ja/KERNEL_VERIFICATION.md)（`sbt verifyLean`）

- [検証可能性を保って言語を育てるロードマップ](docs/ja/ROADMAP.md)
- [AI エージェント連携ガイド](docs/ja/AI_AGENT_GUIDE.md)
- [JSON-RPC プロトコル仕様](docs/ja/AI_PROTOCOL.md)

---

## ディレクトリ構成

sbt の `root`（CLI、構文解析、型推論、証明タクティク、コード生成）は `kernel` に依存します。`kernel` のコンパイルに必要なのは Scala 標準ライブラリだけです。`sbt kernel/test` でカーネル単体の健全性を、`sbt test` で両モジュールと統合テストを検査できます。`sbt kernel/package` は `tautic-kernel` の JAR を生成します。

- `kernel/src/main/scala/tautic/kernel/` — 信頼カーネル（`Term`, `Env`, `NbE`, `Positivity`, `Termination`, `TypeChecker`, `ZFarkasVerifier`, `Pretty`）
- `src/main/scala/tautic/syntax/` — インデント非依存 Scala 3 ブレース構文の字句解析・AST・パーサ
- `src/main/scala/tautic/elab/` — 双方向エラボレータ、メタ変数単一化、パターンマッチコンパイラ、`calc`・`termination_by` 展開
- `src/main/scala/tautic/tactic/` — LCF スタイルタクティク・コンビネータ（`<;>`, `in hyp`, `obtain`, `by_cases`, `tauto`）、証明生成型 `ArithTactic`（`arith`/`ring`）、`OmegaTactic`（`omega`/`lia`）、`CongruenceClosure`（`cc`）、`ProofSearch`（`auto`, `suggest`）
- `src/main/scala/tautic/extract/` — `Prop`・型消去 IR およびコード生成器（`Scala3Emitter`, `TsEmitter`, `JsEmitter`, `HaskellEmitter`, `OCamlEmitter`）
- `src/main/scala/tautic/ui/` & `src/main/resources/studio/` — 組み込み HTTP サーバと Tautic Studio Web IDE
- `src/main/scala/tautic/ai/` — 分岐対応 NDJSON 証明サーバ（`ProofSessionServer`）と複数行 REPL
- `stdlib/` — 公理 0 で検証済みの標準ライブラリ（`Prelude`, `Nat`, `Int`, `Map`, `List`, `Vec`, `Tree`, `Option`, `Queue`, `Sorting`, `WellFounded`, `IO`）
- `examples/` — 実行可能なサンプル（`HelloProof`, `VerifiedSort`, `SafeVec`, `Showcase`, `AdvancedRecursion`, `PracticalProving`, `TacticGallery`, `TacticFreeProofs`, `VerifiedContracts`, `VerifiedIO`）
- `docs/` — 英語のドキュメント、各言語の訳（`docs/<言語>/`）、GitHub Pages サイト

## ライセンス

[MIT](LICENSE)
