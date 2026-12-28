# JSON-RPC プロトコル仕様（`tautic serve`）

`def` の本体は式が一つでも必ず `{ ... }` で囲む。たとえば `def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n }` と書く（`import Prelude.*` が必要）。`partial def` と `mutual` 内の各定義にも同じ規則が適用される。`do` が本体なら `= { do { ... } }` と書く。外側の波括弧を省くと `P082` になる。証明は引き続き `property ... = by { ... }` と書ける。

`sbt "run serve"` は、`stdin` / `stdout` 上で動作する状態付き・分岐対応の NDJSON JSON-RPC サーバを起動します。LLM プローバ、木探索・MCTS エージェント、および自律型コーディングエージェントからの利用を想定しています。

## 基本特性

1. **不変状態による分岐・バックトラック**: すべての `step(stateId, tactic)` は元の `stateId` を変更せず新しい `stateId` を発行します。同じ親状態から複数の候補タクティクを並列に試行できます。
2. **カーネルによる健全性保証**: すべてのサブゴールが閉じた時点で、サーバは明示的な De Bruijn 証明項を再構成し、`tautic.kernel.TypeChecker` で最初から検証したうえで `kernelVerified: true`、`axiomsUsed`、`isAxiomFree` を返します。
3. **構造化されたゴール情報**: 各応答には型付き仮定一覧、生ゴール型、NbE 正規化済みゴール型、および信頼度付き `suggestions` が含まれます。

## メソッド一覧

### `surface`

~~~jsonl
{"id":9,"method":"surface","params":{"file":"examples/Logic.taut"}}
~~~

`source` を渡すと編集中のテキストを使う。`result.operators` はローカルの演算子、`result.visibleOperators` は import を含む表。記号演算子は `name` に英字名、`symbol` に記号が入る。構文情報を取得しても宣言は登録されない。証明の成否は `checkSource` で検査する。LSP は `tautic/surface` に `textDocument.uri` を渡して同じ形式の情報を取得できる。

### `syntaxGuide` / `checkSource`

~~~jsonl
{"id":10,"method":"syntaxGuide","params":{}}
{"id":11,"method":"checkSource","params":{"file":"Demo.taut","source":"import Effect.*\ndef main: Eff[Console, String] = { do { x <- readLine() yield x } }"}}
~~~

`syntaxGuide` はエディタと共通の補完例、操作ごとの引数の数と束縛の要否を返す。`checkSource` は現在の環境で候補を検査し、宣言を登録しない。`ok` が真でも `result.valid` を確認する。失敗時は `diagnostics`、成功時は検査後の環境の `axioms` と `partial` が返る。厳密な検査では両方が空かも確認する。採用する候補は `loadSource` で登録する。`listSymbols` の関数には `argumentModes` があり、利用可能な引数の情報を `own`、`borrow`、`takes`、`observes`、`consume`、`plain` で返す。[構文ガイド](QUICK_SYNTAX.md)も参照。

### `loadFile` / `loadSource`

```json
{"id": 1, "method": "loadFile", "params": {"path": "stdlib/BigUInt.taut"}}
```

```json
{"id": 2, "method": "loadSource", "params": {"file": "demo.taut", "source": "def id[A](x: A): A = { x }"}}
```

### `startProof`

```json
{"id": 3, "method": "startProof", "params": {"name": "myProperty", "statement": "forall (n: BigUInt) => n + 0 === n"}}
```

### `proveGoal`（一括検証・修正用）

候補のタクティク列全体を 1 往復で実行し、信頼カーネルで検証します。

```json
{
  "id": 4,
  "method": "proveGoal",
  "params": {
    "name": "rearrange",
    "statement": "forall (a: BigUInt, b: BigUInt) => (a + b) + 0 === b + a",
    "tactics": ["intros(a, b)", "arith"]
  }
}
```

途中で失敗した場合は `failedAtStep`、`failedTactic`、畳み込み表示済みの `remainingGoals`（`goalShape` 付き）、および次の候補 `suggestions` を返します。

### `listSymbols`

ロード済みの帰納型、コンストラクタ、関数、性質、`@simp` 補助性質の一覧をコンパクトな JSON で返します。

### `step` / `batchStep` / `autoSolve` / `getProofTrace`

単一ステップ実行:

```json
{"id": 4, "method": "step", "params": {"stateId": 1, "tactic": "intro(n)"}}
```

単一の親状態に対して複数候補をまとめて評価（ビーム探索・MCTS 向け）:

```json
{"id": 5, "method": "batchStep", "params": {"stateId": 1, "tactics": ["refl", "intro(n)"]}}
```

組み込み自動証明探索を実行:

```json
{"id": 6, "method": "autoSolve", "params": {"stateId": 1, "maxDepth": 6}}
```

証明完了した `stateId` から Scala 3 の `by { ... }` スクリプトを再構成:

```json
{"id": 7, "method": "getProofTrace", "params": {"stateId": 5}}
```
`step` と `getProofTrace` の結果には `moves` 配列があります。1 つの手は、どのゴールをどの項で解き、どのゴールが新しくできたかを表します。ほかのタクティクを動かすタクティクは複数の手になり、自動タクティクは証明全体を 1 つの手にすることがあります。
```json
{"goal": 0, "term": "(n: BigUInt) => ?myProperty", "opened": [1]}
```

### `inspectHoles`

```json
{"id": 8, "method": "inspectHoles", "params": {"file": "draft.taut", "source": "..."}}
```

### `suggest`

```json
{"id": 9, "method": "suggest", "params": {"stateId": 2}}
```

### `searchRules`

- キーワード検索:
  ```json
  {"id": 10, "method": "searchRules", "params": {"query": "addComm", "limit": 10}}
  ```
- 現在のゴールとの型単一化による関連補助性質検索:
  ```json
  {"id": 11, "method": "searchRules", "params": {"stateId": 2, "limit": 10}}
  ```

### `modelCheck` / `modelReplay`

状態機械を定義したソースをセッションにロードしてから呼び出します。`modelCheck` の `mode` は既定で `safety` です。`reach` と `always` では、ロード済みソースの述語名を `predicate` に指定します。`maxDepth`、`maxStates`、`maxArgumentTuples` の既定値は 5、200、8 です。

```json
{"id":20,"method":"modelCheck","params":{"machine":"BatchQueue","maxDepth":4}}
```

RPC 応答の `ok: true` はレポートが返ったことを示します。反例、証人が見つからなかった場合、未完了などは `result.status` で確認します。`loadSource` は成功したディレクティブを `directives` に、失敗したディレクティブのレポートを `error.ai` に返します。[探索結果の意味](NATIVE_AND_MODEL_CHECKING.md)

レポートの `witnessSteps` または `violationSteps` を `steps` に渡すと、最終状態を再現できます。

```json
{"id":21,"method":"modelReplay","params":{"machine":"BatchQueue","steps":[{"action":"enqueue","args":["1z"]}]}}
```

### `extract`

```json
{"id": 12, "method": "extract", "params": {"target": "scala3", "moduleName": "VerifiedApp", "requireAxiomFree": true}}
```

`"scala3"`、`"ts"`、`"js"` をサポートし、生成コードおよび `manifest`（`extractedTypes`, `extractedFunctions`, `erasedPropositions`, `verifiedProperties`, `axiomsUsed`, `isAxiomFree`）を返します。
