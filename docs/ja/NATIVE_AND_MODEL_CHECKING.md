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
java -jar build/app.jar --label=demo
```

直接コンパイルで実行できる `main` は引数を取らず、`AppIO[A]`、`Z`、`String`、`Nat`、`Bool`、`Unit` のいずれかを返します。`Eff` や `IO` のプログラムには `tautic run` を使います。JAR は Scala の実行用クラスを含み、実行時にプロジェクトのクラスパスを必要としません。

- C11 版は任意精度の整数演算を単一の C ファイルに含めます。`Z` のリテラルや計算途中の値を 64 ビットに切り詰めません。`/` はゼロ方向に丸め、`%` は被除数と同じ符号の剰余を返し、`zMod` は非負の剰余を返します。除数がゼロならどれも `0z` を返します。
- 文字列の長さ、検索位置、切り出しの単位は UTF-16 コード単位です。絵文字 `😀` の長さは 2 です。標準入出力とテキストファイルには UTF-8 を使い、本文中の NUL を保持します。`AppIO` は `print`、`printLine`、`readLine`、`getArgs`、`readFile`、`writeFile` を扱います。ファイルの読み込み失敗は `Option.None`、書き込み失敗は `false` です。

[共通の回帰試験](../../src/test/scala/tautic/backend/BackendParitySuite.scala) は参照実行と生成物の標準出力・ファイルをバイト単位で照合します。Linux では `TAUTIC_REQUIRE_NATIVE=true TAUTIC_UBSAN_CC=gcc sbt 'testOnly tautic.backend.BackendParitySuite'` で C コンパイラを必須にし、最適化と未定義動作の検査を併用するケースも実行できます。照合は具体例を対象とします。カーネルが検証するのはソースの性質で、コンパイラ全体の正しさの証明は今後の課題です。C ランタイムは多くの値をプロセス終了まで保持するため、長時間の連続実行ではメモリ使用量に注意してください。

---

## 2. 内蔵 BFS 有界モデル検査器（`#model_check`）

カーネルは帰納的な証明によって、任意の到達状態に対する不変条件を検証します。有界モデル検査では、指定の深さとアクション引数の集合で実際の遷移を幅優先探索（BFS）し、具体的な証人や反例を見つけます。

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

- `#model_check <Machine>` は初期状態から不変条件を確認します。
- `#model_check reach(<Machine>, pred)` は `pred` を満たす状態を探します。
- `#model_check always(<Machine>, pred)` は `pred` に違反する状態を探します。どちらのクエリにも `Machine => Bool` または `Machine => Prop` の述語を渡せます。

| JSON の `status` | 意味 |
| --- | --- |
| `checked` | 指定範囲のすべての状態で不変条件または `always` の述語が成立した。 |
| `witness` | 述語を満たす状態に至る実行列が見つかった。 |
| `counterexample` | 違反する状態に至る実行列が見つかった。 |
| `unreachable` | 記録された引数集合と深さで探索を終え、証人が見つからなかった。 |
| `incomplete` | 未対応の引数型、判定不能な述語、評価失敗、または上限により、指定範囲に未確認の箇所がある。 |

レポートには述語、`scope`、停止理由の `stopReason`、問題の件数と最初の発生箇所を含む `issues` が入ります。引数の種類には有限の全列挙と `Z`、`Nat`、`String` のサンプルがあります。引数の組は、表示順に作った直積の先頭から調べます。指定した深さを調べ終えれば、その範囲の探索は完了です。範囲内で引数の組や新規状態を取りこぼした場合は未完了になります。具体的な証人・反例は探索に欠落があっても有効です。`shortestTrace` が `true` のとき、指定した探索範囲での最短性も確認されています。

`#model_check` は未完了に `E093`、クエリの失敗に `E092` を返します。診断 JSON の `ai` にレポートが入り、成功したディレクティブ結果には `report` が入ります。

CLI では `--depth`（既定値 5）、`--max-states`（200）、`--max-argument-tuples`（8）を設定できます。既定のクエリは不変条件を調べます。`--reach NAME` または `--always NAME` でソースに定義した述語を指定できます。終了コードは `checked` と `witness` が 0、`counterexample` と `unreachable` が 1、`incomplete` と入力エラーが 2 です。

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --replay trace.json --json
```

`witnessSteps` または `violationSteps` の JSON 配列を `trace.json` として保存すると再生できます。例えば `[{"action":"enqueue","args":["1z"]},{"action":"processOne","args":[]}]` は `BatchQueue` の二手を表します。任意精度整数も丸めずに表せる文字列形式で引数を保持します。CLI はソースの宣言を型検査し、埋め込みのモデル検査とは独立に、指定した探索や再生を実行します。再生結果には最終状態が入ります。[ProofSession RPC](AI_PROTOCOL.md#modelcheck--modelreplay)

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
