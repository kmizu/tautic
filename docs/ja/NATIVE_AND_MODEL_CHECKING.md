# バッテリー全部入り設計：直接コンパイル・内蔵モデル検査・固定幅整数

Tautic は「既存の言語に後から外部検証ツールを継ぎ足す」のではなく、**通常プログラミング・形式検証・有界モデル検査・反例探索・スタンドアロンコンパイル・実用標準ライブラリを 1 つの言語に統合**したバッテリー全部入りの検証言語として設計されています。

---

## 1. 手動 `extract` 不要の直接コンパイル（`tautic compile`）

既存プロジェクトへ組み込むための `tautic extract`（5 言語抽出）も残しつつ、Tautic 単体でアプリケーションを直接コンパイルできます。

`tautic compile` は信頼カーネルで検証・`Prop` の 100% 消去を行った上で、直接実行可能な成果物を生成します。

```bash
# clang/gcc/cc/zig があればネイティブバイナリ、なければ JDK 25 スタンドアロン JAR を自動選択
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict

# 外部依存ゼロのスタンドアロン C11 ソース（build/app.c）を出力
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend c --strict

# ネイティブ機械語バイナリへ直接コンパイル（clang / gcc / cc / zig cc 利用時）
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend native --strict

# JDK 25 向けスタンドアロン実行可能 JAR へ直接コンパイル
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app.jar --backend jvm --strict
```

JVM 版と C 版はともに `AppIO` と `Effect.taut` の `Eff` を実行します。`print` は改行せずに出力をフラッシュします。未処理の `Fail` は標準エラーに出力し、終了コード 1 を返します。JAR には Scala ランタイムが含まれます。

インタープリタ、JVM、C は `BigInt` を任意精度で計算します。C では符号付き 64 ビットに収まる値を直接保持し、範囲を超えたときに十進の多倍長演算に切り替えます。除算はゼロ方向に丸め、`%` は被除数の符号、`bigIntMod` は非負の剰余を使います。除数がゼロならいずれも 0 を返します。

文字列の長さ・検索・切り出しは Unicode コードポイント単位です。`strLen("あ😀")` は 2、`strIndexOf("あ😀x", "x")` は 2、`strSlice("あ😀x", 1z, 2z)` は `"😀"` です。切り出しは終端を含まず、境界を文字列内に収めます。結合文字は個別に数えます。旧 JVM 版で UTF-16 の添字を保存していた場合は再計算してください。`strIsBigInt` と `strToBigInt` は前後の U+0020 以下を除き、任意の正負記号と ASCII の十進数字を扱います。変換できない場合はそれぞれ `false` と `0z` を返します。

C 版は NUL を含まない UTF-8 テキストを対象とします。Windows の C 版のパスと引数にはシステムの文字コードの制約が残ります。メモリの回収箇所と測定結果は[ロードマップ](../../ROADMAP.md)を参照してください。

---

## 2. 内蔵 BFS 有界モデル検査器（`#model_check`）

形式帰納法が「無限の全到達状態での安全性」を保証する一方、**有界モデル検査**は到達可能な状態グラフを幅優先探索（BFS）で実際に展開し、到達可能性（`reach`）の最短証人トレースや違反時の最短反例トレースを即座に示します。

`machine` を定義した `.taut` ファイル内にそのまま記述できます。

```tautic
machine BatchQueue {
  state {
    pending: BigInt = 0z
    processed: BigInt = 0z
    capacity: BigInt = 100z
  }
  invariant {
    0z <= pending
    0z <= processed
    pending <= capacity
  }
  action enqueue(n: BigInt) {
    if ((0z < n) && (pending + n <= capacity)) state.copy(pending = pending + n) else state
  }
  action processOne {
    if (0z < pending) state.copy(pending = pending - 1z, processed = processed + 1z) else state
  }
}

#model_check BatchQueue
#model_check reach(BatchQueue, (q: BatchQueue) => 1z <= q.processed)
#model_check always(BatchQueue, (q: BatchQueue) => (0z <= q.pending + q.processed))
```

- `#model_check <Machine>`: 初期状態から全アクション・境界引数ドメインで BFS 展開し、探索状態数・遷移数・最大深度・吸収状態数を報告します。
- `#model_check reach(<Machine>, pred)`: `pred` を満たす状態への **最短アクション列（証人トレース）** を発見します。
- `#model_check always(<Machine>, pred)`: 全探索到達状態で `pred` を検証し、違反があれば **`E092`** とともに **最短反例トレース** を返します。

CLI および ProofSession JSON-RPC（`modelCheck`）からも直接実行できます。

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
```

### 遷移の前後を比べる

`#model_check step(Quota, nondecreasing)` は、調べた各遷移の前後の状態を `nondecreasing` に渡します。同じ状態に留まる操作や、訪問済みの状態へ戻る操作も対象です。`step` の述語は状態を二つ、`always` と `reach` は一つ受け取り、`Bool` または判定可能な `Prop` を返します。違反時には操作列と、直前の状態 `violationFrom`、遷移先 `violationState` が得られます。

```bash
./bin/tautic model-check examples/VerifiedQuota.taut Quota --mode step --predicate nondecreasing --depth 5 --json
```

```json
{"id":1,"method":"modelCheck","params":{"machine":"Quota","mode":"step","predicate":"nondecreasing","maxDepth":5,"maxStates":200}}
```

CLI と RPC では定義済みの述語名を指定します。RPC は先にファイルを読み込んでください。既定は不変条件を検査する `safety` です。

`pass` は指定の深さと引数の範囲での結果です。`sampledActions` は引数の一部を試した操作を示します。整数はプログラム中の定数を含め最大 16 個、引数の組は操作ごとに最大 64 通りです。最短の操作列は探索した範囲に限ります。

反例の発見や範囲内での目標未到達は `fail` です。状態数の上限で未探索の状態が残った場合、述語の真偽が決まらない場合、引数を一つも生成できない場合は、結論が出なければ `inconclusive` になります。どちらも `passed=false` で、ディレクティブは `E092`、CLI は終了コード 1 を返します。RPC の `ok` は要求自体の成否なので、検査結果は `result.status` で判別します。

### 到達可能な状態をすべて調べる

`exhaustive` を指定すると深さの制限を外し、未訪問の状態がなくなるまで探索します。引数なしの操作、`Bool`、引数のない構築子だけでできた列挙型を扱えます。整数などのサンプリングが必要な場合や引数の組が 64 通りを超える場合は `inconclusive` になります。状態数の上限は既定で 200 です。上限に達しても、新しい状態を一つも取りこぼさなければ全探索は成立します。

```tautic
#model_check exhaustive(Progress)
#model_check exhaustive(step(Progress, oneStep))
#model_check exhaustive(reach(Progress, complete))
```

```bash
./bin/tautic model-check examples/VerifiedCheckpoint.taut Progress --mode step --predicate oneStep --exhaustive --json
```

```json
{"id":2,"method":"modelCheck","params":{"machine":"Progress","mode":"step","predicate":"oneStep","exhaustive":true,"maxStates":200}}
```

`--depth` と `--exhaustive` は併用できません。RPC では `maxDepth` を省きます。`status` は問いへの答え、`coverage` は実際に探索した範囲です。

| coverage | 意味 |
| --- | --- |
| `exhaustive` | 全到達状態から全操作を展開した |
| `bounded` | 深さの上限で展開を止めた |
| `sampled` | 一部の引数だけを試した。深さの制限も適用される |
| `partial` | 証人や反例を見つけて終了したか、状態数の上限や判定不能で調べ残しがある |

[進捗の例](../../examples/VerifiedCheckpoint.taut)では、`step` が 9 状態・9 遷移を調べ切ります。`reach` は 8 手で目標を見つけた時点で終了するため、`pass` かつ `partial` です。全探索はモデル上の計算結果であり、カーネルが受理する証明項は生成しません。

---

## 3. 検証可能な現実的固定幅整数（`SInt8`, `SInt16`, `SInt32`, `SInt64`）

現実のシステム開発で求められる固定幅整数を、検証の決定可能性を壊さない範囲（カーネル `BigInt` 上の線形不等式境界＋`ZOmegaTactic` Farkas 証明書・**公理 0**・**抽出時 0 バイト消去**）で完備しています。

| 型 | エイリアス | 値域 | 主な演算 |
| --- | --- | --- | --- |
| `Int8` / `UInt8` | `SInt8` | `[-128, 127]` / `[0, 255]` | `s8`, `u8`, `s8ToS16` |
| `Int16` / `UInt16` | `SInt16` | `[-32768, 32767]` / `[0, 65535]` | `s16`, `u16`, `s16Add`, `s16Sub`, `s16Mul`, `s16CheckedAdd`, `s16SaturatingAdd`, `s16WrappingAdd`, `s16ToS32`, `u16ToS32` |
| `Int32` / `UInt32` | `SInt32` | `[-2^31, 2^31 - 1]` / `[0, 2^32 - 1]` | `s32`, `i32Add`, `i32CheckedAdd`, `i32SaturatingAdd`, `i32WrappingAdd`, `s32ToS64`, `s32ToS16`, `s32TryToS16` |
| `Int64` / `UInt64` | `SInt64` | `[-2^63, 2^63 - 1]` / `[0, 2^64 - 1]` | `s64`, `i64Add`, `i64WrappingAdd`, `i64ToI32`, `i64TryToI32` |

拡幅変換（`s8ToS16`, `s16ToS32`, `s32ToS64`）は常に無条件に安全、縮小変換（`s32ToS16`, `i64ToI32`）はコンパイル時の範囲証明（または `s32TryToS16` / `i64TryToI32` の `Option` 返却）を強制します。

---

## 4. 公理 0 の実用標準ライブラリ（全 26 モジュール）

従来のデータ構造・IO・エフェクト・Web・時相論理・JSON ライブラリに加え、実用アプリをそのまま書けるモジュールを同梱しています。

- `stdlib/Math.taut` — `absBigInt` / `minBigInt` / `maxBigInt` / `clampBigInt` / `signBigInt` / `powBigInt` / `isEvenBigInt` と順序・範囲の検証済み性質
- `stdlib/Set.taut` — `StrSet`（`strSetEmpty` / `strSetContains` / `strSetInsert` / `strSetRemove` / `strSetUnion` / `strSetSize`）と所属・非負サイズ性質
- `stdlib/Csv.taut` — `csvParseRow` / `csvEncodeRow` / `csvParse` / `csvEncode`
- `stdlib/Cli.taut` — `--flag`・`--key=val`・位置引数を解析する `CliArgs` / `parseCliArgs` / `hasFlag` / `getOptionOr`

これらすべてを 1 本にまとめた実行可能サンプルは [examples/BatteriesIncludedApp.taut](../../examples/BatteriesIncludedApp.taut) を参照してください。
