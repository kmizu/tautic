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

C11 ネイティブランタイム（`CNativeEmitter`）および JDK 25 ランタイム（`NativeCompiler`）の双方に、`Z`/`String` プリミティブと継続渡し `AppIO` ランタイム（`printLine`, `readLine`, `readFile`, `writeFile`, `getArgs`）が組み込まれています。

---

## 2. 内蔵 BFS 有界モデル検査器（`#model_check`）

形式帰納法が「無限の全到達状態での安全性」を保証する一方、**有界モデル検査**は到達可能な状態グラフを幅優先探索（BFS）で実際に展開し、到達可能性（`reach`）の最短証人トレースや違反時の最短反例トレースを即座に示します。

`machine` を定義した `.taut` ファイル内にそのまま記述できます。

```tautic
machine BatchQueue {
  state {
    pending: Z = 0z
    processed: Z = 0z
    capacity: Z = 100z
  }
  invariant {
    0z <= pending
    0z <= processed
    pending <= capacity
  }
  action enqueue(n: Z) {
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

---

## 3. 検証可能な現実的固定幅整数（`SInt8`, `SInt16`, `SInt32`, `SInt64`）

現実のシステム開発で求められる固定幅整数を、検証の決定可能性を壊さない範囲（カーネル `Z` 上の線形不等式境界＋`ZOmegaTactic` Farkas 証明書・**公理 0**・**抽出時 0 バイト消去**）で完備しています。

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

- `stdlib/Math.taut` — `absZ` / `minZ` / `maxZ` / `clampZ` / `signZ` / `powZ` / `isEvenZ` と順序・範囲の検証済み性質
- `stdlib/Set.taut` — `StrSet`（`strSetEmpty` / `strSetContains` / `strSetInsert` / `strSetRemove` / `strSetUnion` / `strSetSize`）と所属・非負サイズ性質
- `stdlib/Csv.taut` — `csvParseRow` / `csvEncodeRow` / `csvParse` / `csvEncode`
- `stdlib/Cli.taut` — `--flag`・`--key=val`・位置引数を解析する `CliArgs` / `parseCliArgs` / `hasFlag` / `getOptionOr`

これらすべてを 1 本にまとめた実行可能サンプルは [examples/BatteriesIncludedApp.taut](../../examples/BatteriesIncludedApp.taut) を参照してください。
