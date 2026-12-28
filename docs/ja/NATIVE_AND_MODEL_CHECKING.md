# バッテリー全部入り設計：直接コンパイル・内蔵モデル検査・固定幅整数

Tautic は「既存の言語に後から外部検証ツールを継ぎ足す」のではなく、**通常プログラミング・形式検証・有界モデル検査・反例探索・スタンドアロンコンパイル・実用標準ライブラリを 1 つの言語に統合**したバッテリー全部入りの検証言語として設計されています。

---

## 1. 手動 `extract` 不要の直接コンパイル（`tautic compile`）

既存プロジェクトへ組み込むための `tautic extract`（5 言語抽出）も残しつつ、Tautic 単体でアプリケーションを直接コンパイルできます。

`tautic compile` は信頼カーネルで検証・`Prop` の 100% 消去を行った上で、直接実行可能な成果物を生成します。

```bash
# LLVM でネイティブの実行ファイルを作る
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict

# 外部依存ゼロのスタンドアロン C11 ソース（build/app.c）を出力
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend c --strict

# C を経由し、GC を使う実行ファイルを作る（clang / gcc / cc / zig cc が必要）
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --backend native --strict

# JDK 25 向けスタンドアロン実行可能 JAR へ直接コンパイル
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app.jar --backend jvm --strict
java -jar build/app.jar --label=demo
```

`--backend` を省くと、clang 15 以降があれば LLVM で出力します。なければ、ほかの C コンパイラがあるときは C、ないときは JAR になります。どれを選んだかは `[COMPILED] backend=...` の行に出ます。

LLVM 出力には[所有権の検査](OWNERSHIP.md)が必要です。検査に通らないときは、示された箇所を直すか、検査の要らない `--backend native` か `--backend jvm` を使ってください。

`tautic toolchain install` は、`native` と `llvm` に使うコンパイラを `~/.tautic/toolchain`（`TAUTIC_HOME` を指定した場合はその中）にダウンロードします。Visual Studio、Xcode、パッケージマネージャーは要りません。中身は clang 22 と C ライブラリを含む [Zig](https://ziglang.org) 0.17.1 で、ダウンロードは約 100 MB、展開後は約 410 MB です。SHA-256 は決まった値と照合します。インストールすると PATH にあるコンパイラより優先して使います。`tautic toolchain remove` で削除できます。

JVM 版と C 版はともに `AppIO` と `Effect.taut` の `Eff` を実行します。`print` は改行せずに出力をフラッシュします。未処理の `Fail` は標準エラーに出力し、終了コード 1 を返します。JAR には Scala ランタイムが含まれます。

インタープリタ、JVM、C は `BigInt` を任意精度で計算します。C では符号付き 64 ビットに収まる値を直接保持し、範囲を超えたときに十進の多倍長演算に切り替えます。除算はゼロ方向に丸め、`%` は被除数の符号、`bigIntMod` は非負の剰余を使います。除数がゼロならいずれも 0 を返します。

文字列の長さ・検索・切り出しは Unicode コードポイント単位です。`strLen("あ😀")` は 2、`strIndexOf("あ😀x", "x")` は 2、`strSlice("あ😀x", 1z, 2z)` は `"😀"` です。切り出しは終端を含まず、境界を文字列内に収めます。結合文字は個別に数えます。`strCodeAt(s, i)` は `i` 番目のコードポイントを返し、`i` が文字列の外なら -1 を返します。`strFromCode(n)` はコードポイント1つの文字列を返し、`n` が文字を表さない値（サロゲートを含む）なら `""` を返します。Cの出力（`--backend c`）は U+0000 を文字列に入れられないため、作ろうとするとメッセージを出して止まります。旧 JVM 版で UTF-16 の添字を保存していた場合は再計算してください。`strIsBigInt` と `strToBigInt` は前後の U+0020 以下を除き、任意の正負記号と ASCII の十進数字を扱います。変換できない場合はそれぞれ `false` と `0z` を返します。

C 版は NUL を含まない UTF-8 テキストを対象とします。Windows の C 版のパスと引数にはシステムの文字コードの制約が残ります。メモリの回収箇所と測定結果は[ロードマップ](../../ROADMAP.md)を参照してください。

---

### GC を使わない LLVM 出力

既定の出力です。LLVM IR（`<出力名>.ll`）を書き出し、clang 15 以降で実行ファイルにします。プログラムは[所有権の検査](OWNERSHIP.md)に通る必要があります。通らなければエラーを表示し、何も生成しません。

```bash
./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict
```

- 値は、所有者のスコープが終わる時点で解放します。GC はありません。
- 値は 64 ビット 1 語で表します。63 ビットに収まる整数と、フィールドのない構築子はメモリを確保しません。それより大きな整数は、二進の多倍長演算で計算します。
- 呼び出し元より長く残らない関数はスタックに置きます。末尾呼び出しは一定のスタックで動きます。
- 最後に使われる変数は、値を手放します。そのため `s ++ t` は `s` をその場で伸ばし、`x.clone` は何も複製しません。注釈は不要で、まだ使われる値が変わることはありません。
- `x :: f(rest)` のように、構築子の中で自分を呼ぶ関数はループになります。リストの `map`、`filter`、`++` はスタックを使いません。`--debug` を付けたビルドでは再帰のままです。
- `String` の `clone` は文字列を共有します。`strSlice` や `strSplitOnce` が返す長い部分も、自身の 2 倍を超えるメモリを残すことにならない限り共有します。
- 文字列に NUL を含められます。そのほかの結果、副作用、引数、再帰の深さは C 出力と同じです。

| プログラム | LLVM | C 出力 | JAR |
| --- | ---: | ---: | ---: |
| 1 万要素のリストの作成、変換、合計を 200 回 | 0.06 秒、13 MB | 1.26 秒、740 MB | 0.62 秒、185 MB |
| 30 万回の木への挿入、300 万回のループ、2000! | 0.32 秒、35 MB | 5.3 GB で異常終了 | 2.28 秒、608 MB |

4 コアの Linux コンテナで、起動時間を含めて 3 回測った中央値です。

`main` がデータ構造を返す場合は `<value>` とだけ表示します。関数の値が取れる引数は 8 個までです。

---

### デバッグ情報

```bash
./bin/tautic compile src/Main.taut --backend llvm --debug -o build/app
lldb build/app -o "command script import editors/lldb/tautic_lldb.py" -o "b Main.taut:12" -o run
```

`--debug` を付けると、最適化せずにビルドし、DWARF 形式の情報を加えます。含まれるのは、各式の行と列、ソースでの名前が付いた関数、引数と `val` とパターン変数です。プログラムの動作は `--debug` なしの場合と変わりません。ランタイムには行の情報がないので、ステップ実行で中に入りません。

[tautic_lldb.py](../../editors/lldb/tautic_lldb.py) は、値を `[User("a", 10)]` のようにソースと同じ書き方で表示します。[VS Code の拡張](EDITORS.md#デバッグ)では自動で読み込みます。ほかのデバッガーが値を表示するための情報は次のとおりです。

- 変数はどれも、64 ビットの語を一つ持つ構造体です。型は `List[String]` のようなソースの表記を名前とする typedef です。変数からたどれるフィールドの型にも typedef があります。
- 最下位ビットが 1 なら、残りのビットは符号付き整数か、フィールドのない構築子の番号です。0 ならブロックを指します。ブロックの形は [value.c](../../src/main/resources/tautic/llvm/value.c) にあります。
- 文字列 `taut_debug_types` は、全データ型の型引数、構築子、フィールドを収めた JSON です。構築子は番号順に並びます。
- `0x8000000000000001` は、値がすでに移動したことを表します。
- コンパイラが作った変数には、artificial の印が付きます。

末尾呼び出しをすると、呼び出し元は呼び出し履歴から消えます。

---

### 再帰の深さと大きな値

`run`、ネイティブバイナリ、JAR は、プログラムのメインスレッドを 1 GiB のスタックを予約して実行します。末尾再帰でない通常の再帰でも 10 万要素を処理できます。実際に割り当てられるのは使った分だけで、ネイティブバイナリはこの大きさを確保できなければ小さなスタックを試します。並列処理の子タスクのスタックは既定の大きさのままです。生成した C を POSIX 上で直接ビルドするときは `-pthread` を指定してください。

`BigUInt` は、`tautic run` でもコンパイルした出力でも、実行時には `BigInt` と同じ整数です。大きさに上限はなく、`+`、`-`、`*`、`divBigUInt`、`modBigUInt` は数え上げずに計算します。`tautic extract` が生成するコード、状態機械のサーバー、モデル検査器だけは、今も `Succ` の連なりを使います。プロジェクトが `BigUInt.taut` を置き換えた場合も同じです。

## 2. 内蔵 BFS 有界モデル検査器（`#model_check`）

カーネルは帰納的な証明によって、任意の到達状態に対する不変条件を検証します。有界モデル検査では、指定の深さとアクション引数の集合で実際の遷移を幅優先探索（BFS）し、具体的な証人や反例を見つけます。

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

レポートには述語、`scope`、停止理由の `stopReason`、問題の件数と最初の発生箇所を含む `issues` が入ります。引数の種類には有限の全列挙と `BigInt`、`BigUInt`、`String` のサンプルがあります。引数の組は、表示順に作った直積の先頭から調べます。指定した深さを調べ終えれば、その範囲の探索は完了です。範囲内で引数の組や新規状態を取りこぼした場合は未完了になります。具体的な証人・反例は探索に欠落があっても有効です。`shortestTrace` が `true` のとき、指定した探索範囲での最短性も確認されています。

`#model_check` は未完了に `E093`、クエリの失敗に `E092` を返します。診断 JSON の `ai` にレポートが入り、成功したディレクティブ結果には `report` が入ります。

CLI では `--depth`（既定値 5）、`--max-states`（200）、`--max-argument-tuples`（8）を設定できます。既定のクエリは不変条件を調べます。`--reach NAME` または `--always NAME` でソースに定義した述語を指定できます。終了コードは `checked` と `witness` が 0、`counterexample` と `unreachable` が 1、`incomplete` と入力エラーが 2 です。

```bash
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --depth 5 --max-states 200 --json
./bin/tautic model-check examples/BatteriesIncludedApp.taut BatchQueue --replay trace.json --json
```

遷移の検査と全探索では、以下の `--mode` または `--exhaustive` を使います。この形式は `coverage` と `pass` / `fail` / `inconclusive` を返します。トレース再生には上の有界探索で得たステップ列を使います。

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

`witnessSteps` または `violationSteps` の JSON 配列を `trace.json` として保存すると再生できます。例えば `[{"action":"enqueue","args":["1z"]},{"action":"processOne","args":[]}]` は `BatchQueue` の二手を表します。任意精度整数も丸めずに表せる文字列形式で引数を保持します。CLI はソースの宣言を型検査し、埋め込みのモデル検査とは独立に、指定した探索や再生を実行します。再生結果には最終状態が入ります。[ProofSession RPC](AI_PROTOCOL.md#modelcheck--modelreplay)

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
