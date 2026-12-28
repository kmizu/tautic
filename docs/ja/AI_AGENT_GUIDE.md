# AI エージェント連携ガイド

Tautic は、人間のエンジニアだけでなく LLM プローバや探索型エージェントが扱いやすいように設計されています。トークン消費を抑えたゴール表現、コピーコストのない不変状態分岐、構造化された診断出力、そして誤った証明を一切通さない信頼カーネルを備えています。

## プラグインとMCPサーバー

[`plugins/tautic`](../../plugins/tautic) のプラグインは、エージェントに言語を教え、検証器につなぎます。`tautic mcp` を起動するので、`tautic` に PATH を通しておいてください。

| ツール | 導入 |
| --- | --- |
| Claude Code | `/plugin marketplace add kmizu/tautic` の後に `/plugin install tautic@tautic` |
| Codex | `codex plugin marketplace add kmizu/tautic` の後に `codex plugin add tautic@tautic` |
| Antigravity | このリポジトリを clone し、`agy plugin install <plugins/tauticのパス>` |
| その他のMCPクライアント | コマンド `tautic`、引数 `mcp` の stdio サーバーとして登録 |

サーバーには5つのツールがあります。どれもファイルを変更しません。

| ツール | 返すもの |
| --- | --- |
| `check` | ファイルや下書きの独立したエラーすべて、未完成のゴールと合うタクティク、`#eval` の結果。`native` を付けると所有権の検査も行う |
| `prove` | 複数の証明案のうち、カーネルが最初に受理したもの。なければ、それぞれが止まった場所。案を渡さなければ、証明か反例を自分で探す |
| `run` | `main` の出力。書き込んだファイルはメモリーに置いて内容を示す |
| `search` | ライブラリとプロジェクトにある名前、シグネチャ、必要な import |
| `guide` | 言語、証明、プログラム、HTTP やデータベースなどのサービス、所有権、エラーについての1ページの説明 |

答えは短い平文で、5つの定義が使う文脈は4,500文字未満です。同じ説明は `tautic guide <ページ>` でも読めます。MCPの2026-07-28版と、`initialize` で始まるそれ以前の版に対応します。

[`bench/ai`](../../bench/ai) では、決まった課題をエージェントがどれだけ解けるか、往復回数とトークン数とともに測れます。

証明探索を自作するときは、下のNDJSONサーバーを使ってください。

## エージェント設計における主な特徴

1. **低トークンな畳み込みゴール表示**: 停止した再帰関数（`add`、`append`、`insertionSort` など）は生の `fix` AST を展開せず、`a + b`、`xs ++ ys`、`[0, 1, 2]` といった簡潔な表記で返します。
2. **不変状態による分岐・バックトラック**: `step(stateId, tactic)` は親状態を変更せずに新しい `stateId` を返すため、MCTS、ビーム探索、Tree-of-Thought にそのまま組み込めます。
3. **ワンショット検証・修正ループ（`proveGoal`）**: 候補のタクティク列全体を 1 往復で実行し、`kernelVerified: true` か、あるいは失敗箇所（`failedAtStep`、`goalShape`、残余ゴール、タクティク候補）を受け取れます。
4. **ファイル単位のホール一括検査（`inspectHoles` / `tautic goals --json`）**: `?hole1`, `?hole2` を含む証明スケルトンを 1 回の呼び出しで解析できます。
5. **シンボル一覧の取得（`listSymbols`）**: タクティク生成前に、利用可能なコンストラクタ・関数・性質・`@simp` 補助性質の正確な名前と型を確認できます。

## 推奨ワークフロー

### ステップ 1: NDJSON サーバの起動

```bash
sbt "run serve"
```

標準入力（`stdin`）へ 1 行 1 JSON オブジェクトを送信し、標準出力（`stdout`）から 1 行 1 JSON 応答を読み取ります。

### ステップ 2: コンテキスト読み込みとシンボル確認

```json
{"id": 1, "method": "loadFile", "params": {"path": "stdlib/List.taut"}}
{"id": 2, "method": "listSymbols"}
```

### ステップ 3: ワンショット証明検証（`proveGoal`）

```json
{
  "id": 3,
  "method": "proveGoal",
  "params": {
    "name": "aiHelper property",
    "statement": "forall (a: BigUInt, b: BigUInt) => (a + b) + 0 === b + a",
    "tactics": ["intros(a, b)", "arith"]
  }
}
```

応答例:

```json
{
  "id": 3,
  "ok": true,
  "result": {
    "verified": true,
    "kernelVerified": true,
    "propertyName": "aiHelper property",
    "axiomsUsed": [],
    "isAxiomFree": true
  }
}
```

### ステップ 4: `batchStep` と `getProofTrace` による探索

1. `startProof` でルートの `stateId` と初期タクティク候補を取得します。
2. `batchStep` で同一の `stateId` に対し複数候補を 1 往復で評価します。
   ```json
   {"id": 4, "method": "batchStep", "params": {"stateId": 1, "tactics": ["refl", "intro(n)", "auto(5)"]}}
   ```
3. `isSolved: true` に到達した `stateId` に対し `getProofTrace` を呼び出し、そのままソースへ貼り付け可能な Scala 3 の `by { ... }` スクリプトを取得します。
   ```json
   {"id": 5, "method": "getProofTrace", "params": {"stateId": 7}}
   ```

### ステップ 5: 厳密モードでのコード抽出

```json
{"id": 6, "method": "extract", "params": {"target": "scala3", "moduleName": "VerifiedApp", "requireAxiomFree": true}}
```

## シェル型エージェント向け CLI（`--json` / `--format ai`）

```bash
tautic check examples/AiNativeShowcase.taut --strict --format ai
tautic synth draft.taut --json
sbt "run check examples/Showcase.taut --strict --json"
sbt "run goals draft.taut --json"
sbt "run search stdlib/Sorting.taut sort --json"
sbt "run verify-project . --strict --classical --json"
```

> `@ground` 契約の自動伝播、`CounterexampleFinder`（`E090`）、`verify { ... }`、`machine` 状態機械、および `falsify` / `autoVerify` / `diagnose` RPC の詳細は [AI ネイティブ検証言語設計](AI_NATIVE.md) を参照してください。
