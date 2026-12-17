# 状態遷移と副作用を一緒に検証する

[予約枠のサンプル](../../examples/VerifiedQuota.taut)は、1〜100 の整数を受け取り、予約数をファイルに保存します。書き込んだ値を読み戻して一致したときだけ、予約数を表示します。毎回、使用量 0 から始まり、出力先に同名のファイルがあれば上書きします。

## 実行して確かめる

JDK 25 と sbt がある環境で、リポジトリのルートから実行します。

1. `sbt "run check examples/VerifiedQuota.taut --strict --total"` で、証明とモデル検査の結果を確認します。
2. `sbt "run compile examples/VerifiedQuota.taut --strict --backend jvm -o target/quota.jar"` で実行用 JAR を作ります。
3. `java -jar target/quota.jar target/quota.txt` を実行し、`Amount?` に `42` と入力します。

`Reserved 42` と表示され、指定先に `42` が残ります。次に `101` を入力すると、範囲外として終了し、前のファイルは更新されません。出力先にディレクトリ `.` を指定して `42` を入力すると、書き込みに失敗した場合も試せます。

## 何をどこまで確かめるか

| 問い | 手段 | 予約枠の例で確かめたこと |
| --- | --- | --- |
| どの操作列でも状態は正しいか | `machine` が生成する帰納的な証明 | 初期状態から予約を繰り返しても、使用量は 0〜100 に収まる |
| 操作の前後で何が変わるか | `#model_check step` による幅優先探索 | 調べた遷移では使用量が減らない |
| OS が失敗を返したらどうなるか | `effWP` で各応答に対する条件を証明 | `saveReservation` の正常な戻り値は不変条件を満たし、失敗時は対象のパスを含むエラーを返す |
| ファイルや出力に何が残るか | `runEffectWith` による仮想実行 | 書き込みを拒否したとき、古い内容を保持し、成功メッセージを出さない |
| 実際に同じ入出力になるか | [コンパイル・実行テスト](../../src/test/scala/tautic/backend/CompiledEffectsSuite.scala) | JAR と C 版で、長い入力行、保存、範囲外、書き込み失敗を確認する |

### 状態と保存処理を分ける

`Quota_reserve` は状態と予約数から次の状態を計算します。ファイルには触れません。保存を担当する関数には `FileSys` と `Fail` だけを許可します。

```tautic
def saveReservation(path: String, q: Quota, n: BigInt): Quota + (FileSys, Fail)! = {
  do {
    val updated = Quota_reserve(q, n)
    writeChecked[EffAdd[FileSys, Fail]](path, bigIntToString(updated.used))
    pure[EffAdd[FileSys, Fail], Quota](updated)
  }
}
```

`writeFile` の戻り値を捨てると、保存に失敗しても後続の処理に進みます。古いファイルを読み戻して成功と表示するおそれがあります。`writeChecked` はホストが `false` を返すと `Fail` を発生させ、後続の処理を止めます。回復処理には `handleFail` が使えます。

### ホストの応答を固定せずに証明する

[Effect.taut](../../stdlib/Effect.taut) の `effWP(program, success, failure)` は、プログラムの結果に要求する条件を表す命題です。`Pure` なら値に `success` を、`Raise` ならメッセージに `failure` を適用します。読み取りでは全ての `Option[String]`、書き込みでは両方の `Bool` について、続きが条件を満たす必要があります。引数と標準入力も同様です。連続する読み取りが同じ値を返すという仮定は置きません。

`saveContract` の証明では、書き込みの応答が `true` なら `Quota_reserve_preserves` を再利用します。`false` ならエラーメッセージが指定どおりであることを示します。

- `effWPBind` は、後続の処理が必要とする条件を前段の成功条件に使えることを示します。`do` の各段階を分けて証明できます。
- `effWPSound` は、どの初期状態、保留中の出力、読み書きの許可関数でも、仮想実行の結果が証明した条件を満たすことを示します。`pending = []` が `runEffectWith` に対応します。

いずれも既存のカーネルが検査します。証明項はコード生成時に消去します。

### 失敗を再現する

`runEffectWith(program, world, canRead, canWrite)` の最後の二つは、パスを受け取り許可の有無を返す純粋関数です。読み取りを拒否すると `None`、書き込みを拒否すると `false` を返します。`runEffect` は両方を常に許可します。[古いファイルが残る例](../../examples/VerifiedEffects.taut)の `rejectedSavePreservesOldFile` では、初期ファイルの内容も新しい内容も任意です。

このモデルは拒否された書き込みでファイルが変化しないと仮定します。実際の OS では、途中まで書き込んでからエラーになる場合があります。通常の書き込みでは原子的な置換を保証しません。既存の内容を途中で壊したくない場合は、[別の操作 `replaceChecked`](EFFECTS.md) を使います。永続化や他プロセスとの競合は別の問題です。また、仮想出力は文字列の列で、`print` と `printLine` の改行の差を記録しません。実機の改行や終了コードは実行テストで確認します。

## 実行コストと今後の拡張

仮想実行では出力をリストの先頭に追加し、終了時に一度だけ順序を戻します。出力するたびに過去の全出力をコピーしていたため、空の出力から n 件を記録するリスト操作は従来の O(n²) から O(n) になります。

[EffectsSuite](../../src/test/scala/tautic/effects/EffectsSuite.scala) の `output` で同じ文字列を繰り返し出力し、`runEffect` の評価で消費した `NbE.Fuel` を測りました。出力件数と各文字列も照合しました。表の数値は正規化のステップ数です。実際の端末やディスクへの書き込み時間は含みません。

| 出力件数 | 変更前（8a4ab1a） | 変更後 |
| ---: | ---: | ---: |
| 16 | 10,260 | 5,198 |
| 32 | 31,124 | 10,030 |
| 64 | 105,108 | 19,694 |
| 128 | 382,100 | 39,022 |
| 256 | 1,452,180 | 77,678 |

回帰テストでは 16 件と 32 件を比較します。上の測定で 256 件まで試した際は、再帰的な評価に備えて JVM のスタックを `-Xss16m` に設定しました。

実行時には `AppIO` と `Eff` の共通操作を同じループで処理します。JVM 版は `@tailrec` で末尾再帰をコンパイラに確認させ、C 版は単項の継続を呼ぶときに引数配列のヒープ確保を省きます。C 版では、副作用の実行直前と `foldLines` の各行の処理前に、必要に応じてメモリを回収します。現在の処理、引数、累積値からたどれるクロージャ、部分適用の引数、文字列、多倍長整数を残します。長い純粋計算の途中では回収しません。数値と文字列の仕様は[実行系のリファレンス](NATIVE_AND_MODEL_CHECKING.md)、実測値は[ロードマップ](../../ROADMAP.md)にまとめました。

新しい副作用を追加するときは、まず応答の型と失敗の表現を決めます。次に `Eff` の構築子、`bind`、`liftEffWith`、`handleFail`、`effWP`、仮想実行を拡張し、二つの一般定理に対応する場合を追加します。最後に実行系と両バックエンドに操作を実装し、同じ入力で成功時と失敗時の振る舞いを比べます。

遷移の反例の読み方と探索範囲は[モデル検査のリファレンス](NATIVE_AND_MODEL_CHECKING.md)にまとめています。
