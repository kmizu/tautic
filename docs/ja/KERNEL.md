# 信頼カーネルのアーキテクチャと健全性

[Lean 4 による検証報告](KERNEL_VERIFICATION.md)では、依存積の体系での βη 判定、帰納型を含む計算規則での正規形比較、Scala の実行との照合を区別しています。再実行には `sbt verifyLean` を使います。

*依存型理論の基礎（カリー＝ハワード対応、`Pi` 型、帰納型の `motive`、NbE 変換規則、なぜ各検査がないとパラドクスが起きるのか）から知りたい場合は、先に [CoC / CIC 入門：プログラム検証器の正体](COC_CIC.md) を参照してください。*

Tautic は **de Bruijn 基準（de Bruijn criterion）** に基づいて設計されています。構文解析、エラボレータ、メタ変数単一化、パターンマッチのコンパイル、タクティクスクリプト、自動探索（`auto`）、AI セッションのすべては**非信頼コンポーネント（untrusted）**として扱われ、すべての宣言と証明項は `KernelEnv` に登録される前に、小規模で独立した信頼カーネル（`tautic.kernel`）によって一から型検査されます。

## sbt のモジュール境界

`root` から `kernel` への一方向の依存です。`kernel/src/main/scala/tautic/kernel/` は Scala 標準ライブラリと JDK だけでコンパイルできます。構文解析やエラボレーション、コード生成の実装をカーネル内から参照すると、`kernel/compile` が失敗します。Scala のパッケージ名は `tautic.kernel` です。

- `sbt kernel/test` はコアの項を直接組み立てる `KernelSoundnessSuite` を実行します。
- `sbt kernel/package` は `kernel/target/` 以下に独立した JAR を生成します。
- `sbt test` は両モジュールを検査します。Tautic のソースや標準ライブラリを読み込む `AdversarialSoundnessSuite` は `root` 側の統合テストです。

[Lean 4 の検証報告](KERNEL_VERIFICATION.md) では、以下の規則について機械証明した範囲、Scala との照合、発見した反例と修正を区別して記録しています。`sbt verifyLean` で再実行できます。

## 健全性のための7つの検査

1. **宇宙階層と可述性（`Term.scala` / `TypeChecker.scala`）**
   - `Prop : Type(0)` および `Type(i) : Type(i + 1)` を採用し、`i <= j` に対して累積的部分型付け `Type(i) <= Type(j)` を持ちます。
   - `Type(i) : Type(i)` は拒否され、ジラール／ラッセルのパラドクスを防ぎます。
   - `Type(k)` に属する帰納型のコンストラクタ引数は `j > k` の `Type(j)` に属することができません。

2. **厳密正性検査（`Positivity.scala`）**
   - 帰納型は自身のコンストラクタ引数において矢印（`=>`）の左辺、任意の関数適用内部、および自身の結果添字に現れることが禁止されます。
   - 透過的な定義（例: `def Not(P: Prop): Prop = { P => False }`）は検査前に正規化展開されるため、別名経由の隠れた負出現によるカリーのパラドクスも防止されます。

3. **Subsingleton `Prop` 除去規則（`TypeChecker.scala`）**
   - `Prop` は `Pi` 型に対して非可述であり、定義的証明無関係性（proof irrelevance）を持ちます。
   - `Prop` 帰納型から `Type(k)` への除去は、対象が subsingleton（コンストラクタが 0 個の `False`、またはコンストラクタが 1 個ですべてのフィールドが `Prop` であるか結果添字により一意に定まる `Eq`、`True`、`Acc`）である場合にのみ許可されます。
   - `Or` や `Exists` を `Type` へ除去する操作は拒否され（`K025`）、証明の分岐を計算結果に利用することを制限します。

4. **構造的・相互再帰の停止性検査（`Termination.scala`）**
   - すべての再帰項 `Fix` および相互再帰項 `MutualFix` は、`recArgIdx` 番目に帰納型の減少引数を取る必要があります（相互再帰では共通の帰納型）。
   - すべての再帰呼び出しは `recArgIdx` まで完全適用されており、減少パラメータのパターンマッチから得た構造的に真に小さい部分項（`Acc.Intro` のような高階再帰フィールドを含む）を渡さなければなりません。これにより、公理 0 の `termination_by` 整礎再帰がカーネル内で完全に検証されます。
   - 未適用または非減少な再帰参照は拒否され（`K020`）、`def loop(n: Nat): False = { loop(n) }` や非減少な相互再帰ループを防ぎます。
   - NbE（`NbE.scala`）では、`Fix` / `MutualFix` の展開は減少引数がコンストラクタ値（`VCtor`）であるときに限られるため、正規化の停止性が保証されます。
   - 関数適用では引数の型を必ず検査しますが、引数の値を評価するのは、結果の型に束縛変数が現れる場合だけです。現れなければ引数によらず結果の型が同じになることを Lean で証明しています（[`Binding.inst_unused`](../../verification/lean/Tautic/Binding.lean)）。

5. **全関数と `partial def` の厳格な隔離（`TypeChecker.scala`, `Env.scala`）**
   - `partial def` は無制限の再帰を記述できますが、`Prop` 型や宇宙ソート（`Type` 等）を返すことは禁止され（`K030`）、`KernelEnv` 内では不透過（型検査時に展開しない）として登録され、全関数・性質・帰納型（`enum`）・公理（`axiom`）からの参照はすべて禁止されます（`K031`）。
   - `#eval` での評価はステップ上限と再帰深さガード付きで安全に中断され（`E033`）、コード抽出時には `ExtractionManifest` の `partialFunctions` として明示的に監査できます（`--total` 指定時は拒否）。

6. **網羅性検査（`TypeChecker.scala`）**
   - コア言語の `Match` は、対象帰納型のすべてのコンストラクタを定義順に網羅する分岐を持たなければなりません。
   - 表面構文で到達不能コンストラクタを省略した添字付きマッチ（例: `Vec[A](Nat.Succ(n))` で `Vec.Nil` を省略）は、エラボレータによって判別モチーフ付きコア項へ変換されたうえでカーネルによる完全検査を受けます。

7. **公理・`sorry` の推移的追跡（`Env.scala`）**
   - `KernelEnv` は検証済みのすべての定義・性質について `axiomsUsed` を推移的に追跡します。
   - `--strict` チェックおよび厳密コード抽出は、依存関係内のどこかに `axiom` または `sorry` が含まれていた場合に失敗します。
