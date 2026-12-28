# Lean 4 による Tautic カーネルの検証

[Rust のカーネルの実装](../../rust/kernel/src/)と[Lean 4 の証明](../../verification/lean/Tautic/)を、規則の共有、判定の照合、検査後の環境の監査で結び付けている。自然数の宇宙階層、非可述な命題、累積性、βη 変換を含む依存積の体系 `Dependent.Typed` 全体について無矛盾性と強正規化を示した。カーネルで検査できる一般の帰納型、再帰、組み込みの証明への拡張は継続中。

## 再実行する

Rust の cargo と、Lean 4.24.0 の Lake を使う。elan を使う場合は [lean-toolchain](../../verification/lean/lean-toolchain) で版を選択できる。リポジトリ直下で次を実行する。

```sh
verification/verify.sh
```

Lean が必要なのはこのコマンドだけで、Tautic のビルドには要らない。Lean 付属の clang には環境によってシステムの C ヘッダがない。ネイティブ実行テストでは普段の C コンパイラが選ばれるよう、Lean の bin ディレクトリを PATH の先頭に固定しない。

[このスクリプト](../../verification/verify.sh)は、Lean の証明と公理依存（proofs）、カーネルのソースとの照合（sources）、個別の計算結果（observations）、判定の照合（decisions）、実環境の監査（declarations）、所有権の検査（ownership）の順に実行し、失敗した段階で停止する。段階の名前を渡すと、その段階だけを実行する。中間ファイルは `verification/lean/.lake/` に毎回出力する。Lean だけを検査する手順は[検証プロジェクト](../../verification/lean/README.md)を参照。

## 2026年12月17日の検証結果

この節は、Scala で書いた以前のカーネルでの結果である。今の Rust のカーネルでの結果は[下の節](#rust-のカーネルとの照合)にある。標準ライブラリとサンプルの計82ファイルについて、各ファイルを独立に検査した。比較用に公理と循環依存を持つ環境を1個追加した。次の件数はこの版のスナップショットであり、将来の合格条件として固定していない。

| 検査対象 | 結果 |
|---|---|
| Lean ソースで明示した定理 | 1,503件。非公開の補題を含み、生成補題と照合用の定理は除外 |
| Lean の判定と Scala の実行結果 | 15系統、4,320件一致 |
| Scala の実行結果に対する個別の定理 | 型検査など33件と各例4項の強正規化、Π 型の累積性6件、評価値の比較55件（真40件、偽15件）、残り評価回数を含む実行20件、呼び出し元の入力からの実行12件、帰納型の比較12件、フィールドの判定7件、コンストラクタの η 比較7件、停止した計算の比較14件と両辺の読み戻し28件。別に対照7件 |
| 登録項目 | 13,696件。うち4件が対照用 |
| 帰納型と match | 帰納型1,940件と分岐列509,439件を確認 |
| 変数の束縛 | 2,081,933個の変数出現について、添字が束縛の深さ未満であることを確認 |

同じ宣言や部分項が何回も現れるので、件数は独立した証明の数を表していない。対照環境で実際に公理依存を一つ消した場合は、監査が該当する依存元を報告して失敗した。

## Rust のカーネルとの照合

2026年12月28日に、照合の相手を Scala のカーネルから Rust のカーネルに変えた。Lean の定理は変えていない。

| 検査対象 | 結果 |
|---|---|
| Lean の判定と Rust の実行結果 | 16系統、4,734件一致 |
| Rust の実行結果に対する個別の定理 | 型検査など33件、評価値の比較55件、帰納型の比較12件、コンストラクタの η 比較7件、停止した計算の比較14件、プログラムの実行10件、型検査を通らない入力の分岐9件と相互再帰2件 |
| 監査した環境 | 282個（公理なし277個、`Classical` の公理を使うもの5個）と対照1個、登録項目90,368件 |
| 帰納型と match | 帰納型8,252件と match 235,451件 |
| 所有権の検査 | 160個のプログラムから作った、受理26,205件と拒否27,234件が一致 |

Rust のカーネルは次の点で Scala のカーネルと違う。

- 引数を必要になった時に1回だけ計算する。消費回数はモデルと違うので、結果だけを比べ、残量は比べない。
- 待っている引数全部に関数を一度に適用する。[RustControl](../../verification/lean/Tautic/RustControl.lean) の `batch` と `split_run` は、1個ずつ適用した場合と同じ結果になることを示す。展開の条件は、まだ展開されていない関数について `lower_unfolds` が仕様との一致を示す。
- 型を途中まで計算した形で返すことがある。推論型は、正規形が Lean の推論型と一致することを確かめる。

カーネルが使う [control.rs](../../rust/kernel/src/control.rs) と [policy.rs](../../rust/kernel/src/policy.rs) は Lean から生成する。[RustCaller](../../verification/lean/Tautic/RustCaller.lean) は、カーネルの値から入力を取り出す参照式を定義し、評価のモデル [Recursive](../../verification/lean/Tautic/Recursive.lean) の各段と一致することを示す。[RustSource](../../verification/lean/Tautic/RustSource.lean) は、同じ参照式から呼び出し元の Rust のテキストを組み立てる。[RustCheck](../../verification/lean/RustCheck.lean) は `eval.rs`、`check.rs`、`env.rs`、`farkas.rs`、`termination.rs` を毎回読み直し、このテキストから実ファイルを再構成できることを Lean カーネルで検査する。ほかの場所で同じ処理を呼んだ場合も止まる。メモリ上のソースに加えた16種類の変更を検出できることも確認する。

値をいつ計算するか、計算した値の共有、消費回数は、証明の対象に含まれない。

## 入れ子と相互の帰納型

2026年12月24日に、互いに参照する型と、`List[Rose[A]]` のような入れ子の型を規則に加えた。

- [正性の判定](../../verification/lean/Tautic/Guards.lean)に、外側の型のコンストラクタへ引数を代入した形を加え、禁止する出現がないことと同値であると証明した。
- [型の組のモデル](../../verification/lean/Tautic/Blocks.lean)で、組のどの型から始めても、フィールドを無限にたどれないことを証明した。組をまたぐ相互再帰の呼び出しも必ず止まる。
- Lean とカーネルの判定の照合は 4,734 件になった。環境の監査は、各型の入れ子の形も Lean で判定し直す。

下の強正規化の証明が扱うのは、入れ子も相互参照もない帰納型である。新しい型を含む体系全体の強正規化と、Scala の実装がこのモデルに従うことは証明していない。

## 見つかった反例と修正

修正前のカーネルに `KernelEnv.empty` から型を登録し、外部公理を一つも使わずに `TypeChecker.checkDef` が `False` の証明を受理する反例を4通り確認した。通常の Prelude の宣言を差し替えずに利用した場合まで同じ反例が成立するとは限らない。

| 反例 | 原因と変更 |
|---|---|
| コンストラクタのない `Bool` に整数比較の結果を入れ、空の match で `False` を返す | 名前だけを検査していた。比較結果には、引数も添字もなく、引数なしの `True` と `False` だけを持つ `Bool : Type` が必要。文字列比較も同じ条件を使う。 |
| コンストラクタのない `Eq` で、係数のない証明書から `0 = 0` の証明を得て空の match で除去する | 算術証明書を検査する前に `Eq[A: Type, x: A](y: A): Prop` のパラメータ、添字、唯一の `Refl` の結論まで確認する。 |
| 任意の左右を許す `Eq.Any` で `1 = 0` を作り、重み1の算術証明書で矛盾を導く | 同じ形状検査を仮説にも適用する。結論が `False` のときも検査を省略しない。 |
| 宣言途中のコンストラクタに偽の証明フラグを設定してデータを同一視し、等式で `False` への型変換や発散する自己適用を作る | 登録が終わるまでは型構成子のシグネチャだけを参照できる。コンストラクタの参照・分解は K014 になる。 |
| `Type(2147483647)` の後継が負の値に折り返す | 後継の計算前に K002 で拒否する。帰納型の宣言にも同じ境界を適用する。 |
| `0 ≠ 1` の証明書の未使用の補助列に未束縛変数を隠す | 型検査では無視され、NbE では評価される欄だった。二つ目の列が空でなければ等式の証明に限り受理し、全項を検査する。 |
| 減少引数までのラムダの型に `let _ = self(Zero)` に相当する項を隠す | 単独・相互再帰の本体の先頭で読み飛ばしていた引数の型を、その時点の束縛の深さで検査する。減少を示す部分項はまだないため、この呼び出しは K020 になる。 |

[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/kernel/src/test/scala/tautic/kernel/PrimitiveBoundarySuite.scala)で、拒否する箇所と正しい等式証明の受理を確認できる。

公理依存の記録も、帰納型のフィールド、コンストラクタ、他の公理の型、相互再帰する部分関数の経路を反映するよう修正した。相互再帰のグループ内では、各関数から到達できる公理だけを記録する。匿名の性質を検証したときは、登録前の環境を保持して宣言順の一覧と定義表のずれを防ぐ。

## 無矛盾性と強正規化

### 簡約列と反例

[項](../../verification/lean/Tautic/KernelTerms.lean)は束縛の数を子ごとに記録する。[一歩の簡約](../../verification/lean/Tautic/KernelReduction.lean)は β、ζ、δ、ι、コンストラクタを減少引数に取る単独・相互再帰、整数・文字列の演算を含む。η は変換で扱う。型注釈・使われない引数・分岐・型や証明書の内部も任意の順序で簡約できる。`SN r t` は逆向きの一歩に関する `Acc` であり、評価回数に上限を置かない。

修正前は `I.C(b : Bit)` のフラグを偽装し、登録途中だけ `C(T)` と `C(F)` を同一視させることができた。これを利用した等式除去で、型検査上は命題なのに `Bit` に簡約される型を `I.D` のフィールドに指定できた。登録後も `D(T)` と `D(F)` が同一視され、同様の等式除去で閉じた `False` の証明と全域定義としての自己適用が受理された。

[カーネルの回帰入力](../../rust/lean/src/observe/regressions.rs)を Lean に出力し、束縛名を除いた三つの項の一致を検査する。[旧入力の証明](../../verification/lean/Tautic/KernelCounterexample.lean)では最初の変換が `Bit`、次の変換が恒等関数に簡約される。`Old.loop_not_sn` は自己適用が同じ項に戻る β 簡約に到達することから導く。前提は `Eq` のパラメータが2個あることだけである。旧実装による受理は Scala で再現した結果。`Registry.bogus_rejected` と `Registry.no_early_iota` は[新しい登録モデル](../../verification/lean/Tautic/KernelFamily.lean)での拒否と簡約の禁止を示す。Scala 全体を Lean で実行したという主張は含まない。

### 依存型と宇宙階層

[強正規化](../../verification/lean/Tautic/SemanticFundamental.lean)と[無矛盾性](../../verification/lean/Tautic/SemanticConsistency.lean)は [Dependent.Typed](../../verification/lean/Tautic/Dependent.lean) の導出から直接従う。以下の名前空間は `Tautic.Dependent.Sem`。

| 定理 | 結論 |
|---|---|
| `strong_normalization`、`type_normal` | 整形式な文脈で `Typed Γ t a` なら、安定な簡約規則の下で、埋め込んだ項とその型の両方が強正規化する。ラムダの型注釈も簡約の対象。 |
| `consistency`、`no_convertible_absurd` | 空の文脈では `Π P : Prop. P` と、それに βη 同値な型の項を導出できない。 |
| `checker_normal`、`checker_consistent` | 任意の入力と検査深さに対して [Checker.check](../../verification/lean/Tautic/Checker.lean) が空文脈で受理した項は強正規化し、上の命題の証明は受理しない。 |
| `observation` | Scala から取り出した各入力について、Lean で型検査と比較を再現した上で、項、比較相手、推論型、期待型の強正規化を導く。 |

1. [並列簡約](../../verification/lean/Tautic/ParallelDiamond.lean)はラムダの引数型だけを消して β と η の競合を扱う。[合流性](../../verification/lean/Tautic/ParallelClosure.lean)から、Π 型の同値性を成分に分けられること、異なるソートの非同値性、変数を先頭とする適用の分解を[導く](../../verification/lean/Tautic/ConversionShape.lean)。型の形成や簡約の停止を仮定しない。
2. [βη 同値類](../../verification/lean/Tautic/QuasiCodes.lean)ごとに区別できる変数を用意する。[命題の判定](../../verification/lean/Tautic/QuasiSpine.lean)は、その変数を引数とする結果だけをたどる。[宇宙の解釈](../../verification/lean/Tautic/QuasiTower.lean)が命題と交わらず、宇宙を持ち上げても一意であることを示す。[型の形成](../../verification/lean/Tautic/QuasiRegular.lean)を復元し、[型付きの項にこの解釈を割り当てる](../../verification/lean/Tautic/QuasiFundamental.lean)。証明用に後継の上限を外した規則は Scala が受理する上限を変更しない。
3. [整礎性](../../verification/lean/Tautic/QuasiRank.lean)により、宇宙からその要素へ、計算に使う Π 型から引数型および適切な各引数での結果型へと下る再帰が可能になる。命題はこの関係の葉になる。[意味を持つ値の空間](../../verification/lean/Tautic/SemanticView.lean)をこの再帰で構成し、[命題を簡約候補として解釈する](../../verification/lean/Tautic/SemanticTypes.lean)。
4. [観測の一意性](../../verification/lean/Tautic/SemanticObservation.lean)と[環境を拡張した場合の関数の振る舞い](../../verification/lean/Tautic/SemanticReal.lean)を使って、[すべての型付けに意味を与える](../../verification/lean/Tautic/SemanticRules.lean)。この段階では同値類を用いる。最後に、型注釈をすべて残した元の項を適切な代入の下で簡約候補に入れる。閉じた矛盾の証明があれば、閉じた要素のない候補を命題に割り当てることで矛盾が得られる。

### カーネルの他の規則

- [同時代入](../../verification/lean/Tautic/KernelSubstitution.lean)は一歩の簡約と両立する。`Stable` は定数の本体が閉じていることと演算規則が代入に関して安定なことを要求する。[整数演算とリテラル上の任意の文字列演算](../../verification/lean/Tautic/KernelPrimitives.lean)についてこの条件を示した。文字列の等値判定は Scala が同じ変数に行う簡約を任意の同一項に広げた。[定義の展開](../../verification/lean/Tautic/KernelDefinitions.lean)では全域定義をすべて展開できる規則の強正規化から、展開を制限する任意の方針での強正規化を導く。
- [簡約候補](../../verification/lean/Tautic/KernelCandidates.lean)は強正規化、簡約に対する閉性、中立項への展開を備える。空の候補には閉じた項がないことを[スコープ保存](../../verification/lean/Tautic/KernelScope.lean)から導いた。[依存積の解釈](../../verification/lean/Tautic/KernelUniverses.lean)は Lean の宇宙多相を使う。上記の一般定理では自然数の宇宙に対して別の構成を使う。
- [SystemF](../../verification/lean/Tautic/KernelSystemF.lean)は非可述な命題の多相性を扱う。すべての導出は既存の `Dependent.Typed` に移せる。型付けから強正規化を示し、空の文脈で `Π P : Prop. P` の導出が存在しないことを示した。
- [CC の注釈付き規則](../../verification/lean/Tautic/KernelCC.lean)は高階述語、証明への依存、型関数の適用と抽象化を扱う。変換には元の項と注釈の両方で導出が要る。[基本定理](../../verification/lean/Tautic/KernelFundamental.lean)はすべての適切な代入で解釈に入ることを示す。[再検査器](../../verification/lean/Tautic/KernelRecheck.lean)は注釈のない項からこの導出を復元する。[注釈の βη 変換](../../verification/lean/Tautic/KernelKindCheck.lean)にも対応する。通常の依存積の強正規化定理はこの再検査を要求しない。
- [空の帰納型と定数](../../verification/lean/Tautic/KernelRawCheck.lean)では、`False` を上記の命題に写し、空の分岐の除去、`let`、定数展開を依存積の項に写す。[簡約の模倣](../../verification/lean/Tautic/KernelSimulation.lean)は元の一歩ごとに一歩以上を保証する。変換後の `Cumulative.check` が成功したときの強正規化と、`ind "False"` への受理がないことを証明した。この変換で扱う空の除去は動機の結果が命題である場合に限る。
- [帰納型の候補](../../verification/lean/Tautic/KernelInduction.lean)から子の整礎性を導き、[正のフィールド](../../verification/lean/Tautic/KernelPositive.lean)、[分岐の簡約](../../verification/lean/Tautic/KernelElimination.lean)、[単独・相互再帰](../../verification/lean/Tautic/KernelRecursion.lean)を扱う。再帰本体を小さい子への呼び出しに限って解釈できることが前提。[自然数の例](../../verification/lean/Tautic/KernelNat.lean)では任意の自然数に対してこの前提を満たす。

[検査済みの環境](../../verification/lean/Tautic/KernelPackage.lean)は、依存積の項を実際のカーネル項に結び付ける。型変数に割り当てる簡約候補と、関数に割り当てる実装の閉性・候補への所属を検査する。適用やラムダが残る場合も、[型付き代入](../../verification/lean/Tautic/KernelLink.lean)により展開後のプログラムと型全体の強正規化が得られる。空の帰納型の候補を割り当てた変数を目標にした証明は存在しない。[自然数の環境](../../verification/lean/Tautic/KernelLinkedNat.lean)ではゼロ、後者、単独再帰、二つの相互再帰を一つの環境に登録した。相互再帰を二度適用する高階関数の結果を命題の引数に置き、[Scala の実際の項](../../rust/lean/src/observe/regressions.rs)と一致することを確認している。一般の構成では[部分適用](../../verification/lean/Tautic/KernelNative.lean)と[整数・文字列の組み込み演算](../../verification/lean/Tautic/KernelCurried.lean)も扱える。

### 再帰と添字付き帰納型

[再帰呼び出しの制限](../../verification/lean/Tautic/KernelStages.lean)は、入力からコンストラクタを取り出したときに、どの子に再帰できるかを表す。`Below U` は、入力をどの順序で簡約しても、得られるコンストラクタが許された範囲 `U` に入ることを要求する。`Next U` はすべての再帰的な子が `Below U` に入ることを要求する。範囲は子孫を取り出す操作と簡約について閉じている。未決定の変数はどの範囲にも入る。

- [単独・相互再帰の規則](../../verification/lean/Tautic/KernelStagedRecursion.lean)では、本体に渡す再帰関数が `Below U` 上で使えるとき、本体を `Next U` 上で使えることを示す。`Body.normal` は再帰変数を開いたままの本体の強正規化を導く。`single` と `group_members` は宣言した型の強正規化と、本体が上記の条件を満たすことから、再帰を結んだ後のすべての呼び出しの正しさを導く。相互再帰では各本体を検査できる引数が必要になる。
- [依存再帰](../../verification/lean/Tautic/KernelMotive.lean)では返り値の候補が添字と入力に依存できる。[自然数の再帰](../../verification/lean/Tautic/KernelNaturalRec.lean)では零の場合に `P 0`、後続の場合に `P n` から `P (S n)` を得ることで、任意の入力 `x` に対して `P x` が得られる。
- [添字付き帰納型](../../verification/lean/Tautic/KernelIndexed.lean)では、各コンストラクタに許される結果の添字と、各再帰フィールドに必要な添字を同時に検査する。[自然数](../../verification/lean/Tautic/KernelNumbers.lean)と[長さ付きベクトル](../../verification/lean/Tautic/KernelVectors.lean)では、閉じた項の添字が一意である。`build` は長さ `n` のベクトルを作り、`size` は第2引数のベクトルを再帰的にたどって長さを数える。[round_trip](../../verification/lean/Tautic/KernelVectorSize.lean) は、任意の自然数 `n` で `size n (build n)` が強正規化し、`n` に簡約でき、到達する正規形がすべて `n` であることを示す。前提は簡約規則の安定性、閉性の保存、両帰納型のパラメータ数が0であること。

### 宣言から依存型の検査まで

[宣言の復元](../../verification/lean/Tautic/KernelSizedFamily.lean)は、パラメータと添字のない `Type(0)` の帰納型を一つ扱う。コンストラクタのフィールドはその帰納型、整数、文字列、これらの関数型で書ける。正性を検査し、元のフィールド列を再構築して照合する。呼び出し側が渡した証明フィールドの印や単元性には依存しない。

[再帰の検査器](../../verification/lean/Tautic/KernelSizedInfer.lean)は減少引数、そこから取り出した子、制約のない値を区別する。関数型の引数では包含の向きを逆にする。`let` で別名を付けても子の情報を保持し、`Lim(f)` のような関数フィールドからは `f(i)` を取り出せる。[相互再帰の証明](../../verification/lean/Tautic/KernelSizedSound.lean)は選択された関数を含む全メンバーの検査から、各本体、各宣言型、再帰群の強正規化を導く。[元の項との照合](../../verification/lean/Tautic/KernelSizedRaw.lean)には枝ごとの束縛数、再帰位置、メンバー順序が含まれる。

[環境の構築](../../verification/lean/Tautic/KernelDynamicProgram.lean)は閉じたコンストラクタや再帰定義を項と型から集め、検査済みの解釈だけを依存積の文脈に追加する。[定義列の検査](../../verification/lean/Tautic/KernelImport.lean)では宣言順の参照を検査し、[透明な定義の展開](../../verification/lean/Tautic/KernelInlineCheck.lean)では元の簡約を展開後の簡約で模倣する。局所的な型の別名も扱い、実際の `let` の値と型を強正規化の対象に残す。

[簡約器](../../verification/lean/Tautic/KernelNormal.lean)は `Kernel.Step` の全構文に対応する。`normal_iff` は一歩も進めないことと正規形であることの同値を示す。`normal_form` は強正規化する任意の入力で、上限のない計算が到達する正規形と、十分に大きな燃料を与えた計算の一致を示す。異なる簡約戦略の一致には別途証明が要る。

[計算を含む添字の検査](../../verification/lean/Tautic/KernelDynamicConversion.lean)は、片側にある閉じた計算とその簡約結果を使って、もう一方のデータを展開する。検査に通った展開後の項と型から入力に戻る簡約列があり、`False` 自体は書き換えない。`convert_sound` は宣言、定義列、項、型の強正規化と `False` の排除を示す。[高階関数の例](../../verification/lean/Tautic/KernelComputedIndex.lean)では再帰関数を合成した `client` が零に簡約し、`P(client)` と `P(zero)` の読み替えが両方向に通る。

### 複数の帰納型と添字に依存する分岐

[宣言の検査](../../verification/lean/Tautic/KernelFamilyRead.lean)はパラメータ、添字、フィールドからコンストラクタの型を組み立てる。[登録](../../verification/lean/Tautic/KernelCatalogue.lean)は、後続の型を追加しても先行する型の各フィールドの解釈が変わらないことを確認する。[コンストラクタと射影](../../verification/lean/Tautic/KernelFamilyLayout.lean)の証明は正の位置に現れる再帰フィールドと関数フィールドを扱う。登録に成功すると、型の形成規則、コンストラクタの型、各フィールドと結果添字の強正規化が従う。

[再帰の検査](../../verification/lean/Tautic/KernelGradeInfer.lean)は型の族ごとに候補を分け、指定された引数の族にだけ大きさを付ける。[単独・相互再帰](../../verification/lean/Tautic/KernelGradeSound.lean)は同じ族を減少引数に持つ群を扱い、各メンバーの引数位置は異なってよい。[Graded.total](../../verification/lean/Tautic/KernelGradeProgram.lean) は帰納型と再帰群の生の宣言、順に並べた定義、利用側の項と型から強正規化と空の型の排除を導く。各関数に対する個別の停止性の証明を入力する必要はない。

大きさの検査だけでは、結果の添字が違っていても同じ族に見える。[分岐の検査](../../verification/lean/Tautic/KernelBranchPlan.lean)は Scala の `IndEntry.branchBodyType` に合わせて、フィールドの束縛数だけ動機をシフトし、結果添字とコンストラクタの適用を渡す。コンストラクタの順序と束縛数、対象の型、動機の型、各枝の期待型、結果の累積性を調べる。[Branches.total](../../verification/lean/Tautic/KernelBranchProgram.lean) は強正規化と空の型の排除に加え、各メンバーで生成したすべての検査項目について依存型の導出を与える。[対照例](../../verification/lean/Tautic/KernelBranchTests.lean)では `V (S n)` を返す枝で空ベクトルを返すと、停止性の検査には通るが分岐の検査で拒否される。

この検査の対象は先頭のラムダ列に続く分岐と、依存積の検査器に渡せる枝である。命題からの除去先は命題に限定している。帰納型の解釈は同じ族の全添字に共通の候補を使う。任意の入れ子の分岐の型保存、証明無関連性を含む変換、Scala が受理する全プログラムから上の前提を導くことは残っている。

### 算術証明

[項の比較](../../verification/lean/Tautic/KernelEquality.lean)と[係数表の生成](../../verification/lean/Tautic/KernelLinear.lean)は、項を多項式に展開し、因子が同じ単項式に順序によらず同じ番号を使っても、値が変わらないことを保証する。二つの上界 `p ≤ 0` と `q ≤ 0` の論理積は `-(p * q) ≤ 0` として使える。Scala は、展開した項が 4,096 を超える積を拒否する。[命題の分類](../../verification/lean/Tautic/KernelClaims.lean)と[証明書の判定](../../verification/lean/Tautic/KernelFarkas.lean)を整数係数の定理に結び付けた。照合では線形制約2,400件、比較150件と上界の積216件を、カーネル項からの判定と独立に組んだ係数ベクトルからの判定の両方に通す。

[算術証明項の検査器](../../verification/lean/Tautic/KernelProofTerms.lean)は、仮定の参照と入れ子の `ZFarkas` を扱う。仮定が真なら受理した目標が真であり、空の文脈で `False` を受理することはない。[候補への所属](../../verification/lean/Tautic/KernelEvidence.lean)は、簡約で閉じた証明になる可能性があるときだけ目標の真偽を要求する。強正規化の検査には [simple](../../verification/lean/Tautic/KernelSimple.lean) の構文条件を使う。[具体例](../../verification/lean/Tautic/KernelLinearExample.lean)では `x ≤ 0` から `x + 1 ≤ 1` を導き、さらに `0 < x` と合わせて矛盾を導いた。後者の仮定を使わない証明は Scala と Lean の両方で拒否される。任意の証明項の型推論および NbE を通した目標の正規化との接続は残る。

### 残る範囲

Scala の型検査にはコンストラクタの証明フィールドを無視する変換、一般の帰納型の除去、構造再帰、整数・文字列・算術証明がある。個別の補題から、任意の厳密な全域宣言の受理を前提にした一つの基本定理への接続が残る。外部公理で `False` を仮定できる環境と、`partial def` の実行はその対象に含めない。

## Lean が証明する性質

| 対象 | 示した性質と前提 |
|---|---|
| [宇宙と帰納型](../../verification/lean/Tautic/Rules.lean) | 後継の狭義の上昇、有界性、累積性の推移律、Pi 型のソート、フィールドの上限。Prop から Type に除去する場合は空または許された単一コンストラクタに限られる。分岐列の検査は名前と引数数を含む列の一致と同値。 |
| [変数束縛](../../verification/lean/Tautic/Binding.lean) | 子ごとに任意個の束縛を追加できる木に対し、シフトと同時代入がスコープを保つこと、シフト後の代入で元の木が得られることを示した。添字は自然数として扱う。 |
| [依存積](../../verification/lean/Tautic/Dependent.lean) | 宇宙、依存積、変数、ラムダ、適用、累積性、宣言的な βη 変換を扱う。束縛の追加と型付き同時代入が型付けを保つ。ラムダ本体と実引数の型付けから、代入後の項が依存する結果型を持つことを導く。[依存除去の分岐](../../verification/lean/Tautic/Branches.lean)では、型の付いたフィールド列と分岐本体から、コンストラクタを分解した後の項が実際の添字と値に対応する型を持つことを示す。 |
| [命題論理](../../verification/lean/Tautic/Logic.lean)・[簡約](../../verification/lean/Tautic/Reduction.lean) | 変数、含意、let、論理積、論理和、偽の除去を含む。任意の命題の解釈と真な仮定の下で結論が成立する。空の仮定から偽は導けない。弱化と代入、および β 簡約、let、論理積・論理和の分解で型が保存される。[値呼び評価](../../verification/lean/Tautic/Evaluation.lean)では、型が付いた閉じた証明は有限回で値になり、論理和の証明は左か右の根拠を伴う値になる。 |
| [正性と再帰](../../verification/lean/Tautic/Guards.lean) | 正規化後の形で、負の位置、自己適用の引数、ほかの型への埋め込みを排除する。再帰呼び出しが減少引数まで適用され、根から少なくとも一段下がる。子関係が整礎で、実際の射影がその関係に従うという前提で、相互呼び出しも整礎になる。 |
| [整数証明](../../verification/lean/Tautic/Arithmetic.lean) | 任意の有限次元の整数係数ベクトルと任意精度の重みを使う。仮説を満たす評価に対し、受理された証明書が示す不等式、等式、非等式または矛盾が成立する。等式は両向き、狭義の不等式は整数の差1を検査する。原子の割当てを固定した後の[線形化](../../verification/lean/Tautic/Linearize.lean)と大小・等値比較の変換が意味を保存することも証明した。 |
| [環境](../../verification/lean/Tautic/Environment.lean) | グラフ検査を通ったとき、全関数から部分関数に到達せず、部分関数は不透明で性質にならず、公理に到達する経路があれば公理依存に記録される。循環する依存にも適用できる。依存の過剰な記録を一般に排除する定理ではない。 |

## NbE と型検査の証明範囲

[評価と読み戻し](../../verification/lean/Tautic/NbE.lean)と[型検査](../../verification/lean/Tautic/Checker.lean)は、宇宙・変数・依存積・ラムダ・適用を扱う。成功した計算には既存の `Dependent.Conv` または `Dependent.Typed` による証明が付く。

- `normalize_sound` は読み戻した項が元の項と変換可能で、内部にも β 簡約できる箇所がないことを示す。クロージャの環境を同時代入として解釈し、束縛子の下への移動と引数の代入をそれぞれ証明した。
- `convertible_sound` は判定成功から βη 変換を導く。Π では定義域も比較する。λ 同士で型注釈を比較せず本体を比較できることは、宣言的な η 展開と β 簡約から `relabel` で導いた。変換関係自体は型なしなので、両辺の型検査は別に行う。
- `common_readback` は両辺の読み戻しが同じ項になり、比較の再帰深度が足りるときに判定が成功することを示す。この条件を外した型付きの一般定理が以下の `decides_typed` である。
- [型保存](../../verification/lean/Tautic/BetaReduction.lean)、[評価](../../verification/lean/Tautic/BetaEvaluation.lean)、[読み戻し](../../verification/lean/Tautic/BetaReadback.lean)を組み合わせた `normalize_typed` は、整形式な文脈の型付きの項について、十分な深さ以降に同じ正規形が返り続けることを示す。その正規形には元の項からの β 簡約列と型付けがある。
- [完全性](../../verification/lean/Tautic/BetaDecision.lean)の `decides_typed` は、両辺を独立に型付けできれば、十分な深さで直接比較が必ず真偽値を返し、読み戻し後の比較と一致し、その答えが真であることと宣言的な βη 同値性が同値であることを示す。両辺が同じ型という前提も、正規形が同じ木という前提も要らない。
- [判定器](../../verification/lean/Tautic/BetaAlgorithm.lean)の `decideEqv` は深さ7で読み戻しを始め、必要な間だけ深さを倍にして1を足す。得られた二つの木から比較深度を計算する。`decide_iff` は深度に関する仮定を置かない。`checkedCompare` の深度引数は事前の型検査専用で、検査が通らなければ `none`、比較結果は `some true` または `some false` になる。Scala の有限の燃料や JVM のスタック上限まで保証する定理ではない。
- `infer_sound` と `check_sound` は任意の文脈で推論・検査の成功から型付けを導く。変換先の型形成も再検査する。型の種類の推論では直接宇宙が返る場合を扱う。
- [Π 型の余域の累積性](../../verification/lean/Tautic/Cumulative.lean)は、同値な引数型と再帰的に比較可能な結果型を要求する。変数を一つ導入した適用から元の関数の型付けを得る規則を `Quasi.Full` に加え、その体系でも型保存、強正規化と無矛盾性を示した。[拡張検査器](../../verification/lean/Tautic/CumulativeCheck.lean)は正規化した両辺の型形成も再検査する。

## 評価値の直接比較と読み戻し後の比較

[Direct.lean](../../verification/lean/Tautic/Direct.lean) の `run` は評価値の比較に必要な部分を取り出し、クロージャは比較する時点で開く。Π の定義域を先に比較し、λ 同士では型注釈を調べない。片側だけが λ で、もう一方が適用可能なら、その値を弱化して新しい変数を適用する。例えば `f` と `x => y => f(x, y)` の比較ではこの操作が二回続く。読み戻し関数を直接比較の実装に使っていない。

- `view_reads` と `Reads.eta` は、クロージャを開く操作と η 比較で対応が保たれることを示す。`run_agree` は両辺の読み戻しが成功し、直接比較が真偽値を返し、読み戻し側の比較深度が直接比較側以上なら、両者の答えが一致することを任意の項について示す。偽の場合にも成立するが、宣言的な変換の不可能性は意味しない。
- [TotalComparison.lean](../../verification/lean/Tautic/TotalComparison.lean) の `run_eq` では直接比較の成功を仮定しない。両辺を読み戻せて、二項の `cost` の和以上の比較深度があり、読み戻し側の深度がそれ以上なら、必ず真偽値が返り両方式の答えは一致する。η で適用と変数が増えるので、λ 一つを3と数える。以前の十分条件 `compatible` は不要になった。
- [Spine.lean](../../verification/lean/Tautic/Spine.lean) の `scala_spine_agree` は、範囲内の変数レベルを比べ、引数リストの長さを調べて順に比較する Scala の手順を扱う。個々の引数の値と読み戻しが対応し、読み戻し側の深度が引数の比較深度と左辺の引数数の和を超えれば、左結合の適用列に対する比較と一致する。引数数が異なる場合も扱う。

### 同じ型を持つ項の比較

`P = Prop` とし、`f : (P → P) → P` と `g : Type(0) → P` があるとする。`f(x => x)` と `g(Prop)` は同じ型を持つ。両引数を無条件に比べると λ と宇宙が衝突するため、`compatible` は偽になる。直接比較は先に `f` と `g` の違いを見つけて偽を返す。[TypedComparison.lean](../../verification/lean/Tautic/TypedComparison.lean) の `strict_test_counterexample` は両項の型付けとこの差を証明する。Scala でも両項を型検査し、`direct36` で結果を照合する。

`typed_run_eq` は読み戻しに成功し、二つの正規形が同一文脈で同一型の `Stable` 導出を持ち、前述の深度が足りれば、直接比較が真偽値を返して読み戻し後の比較と一致することを示す。`compatible` は不要。中立な関数部分の比較が真なら引数型の関数構造が一致することを `neutral_unique` から導き、その場合だけ引数を比較する。Π では定義域の比較成功から束縛変数の型の構造が一致することを導く。

`Stable.typed` により各導出は既存の `Typed` の導出になる。`Stable` は Π を矢印、それ以外を基底とみなした型の構造が、適用による結果型への代入と型変換で変わらないことを求める。型変数に関数型を代入して初めて Π が現れる場合には、次の特殊化を使う。元の項の型付けだけから任意の正規形の `Stable` を導く主張はしていない。

### 型引数を代入した後の関数型

[Specialization.lean](../../verification/lean/Tautic/Specialization.lean) の `specialize` は、文脈に加えた `f : Π x : A. B` への適用について、型引数を代入した後の `B[x]` から結果の関数構造を計算する。引数が正規形で `Stable` の導出を持つことを仮定し、`B` と `B[x]` の構造が等しいという制約は置かない。`InstanceAt` は元の依存型の導出と、この使用箇所用の関数構造の導出を組にする。

`type_argument_eta` は `f : Π A : Type(i). A` に Π 型を渡した結果とその η 展開を比較でき、十分な深度で両方式が一致することを示す。`eta_accepts` は η 展開との比較が真を返すことも示す。`direct37` 〜 `direct39` は Scala の開いた文脈で `Prop → Prop` を型引数にした場合の両方向と恒等関数との不一致を確認する。これは文脈中の仮定であり、任意の型の値を返す閉じた関数を構成するものではない。

[Polymorphic.lean](../../verification/lean/Tautic/Polymorphic.lean) の `all_readbacks` は、任意の二つの読み戻し結果から十分な比較深度を計算する。同じ変数の使用回数や各出現での関数構造に条件を課さない。`mixed_instantiations` は同じ `f : Π A : Type(0). A → A` を `Prop` と `Prop → Prop` に特殊化し、両方を一つの関数に渡した項と、両方を η 展開した項について、型付け・比較成功・宣言的な変換を示す。Scala でも両方向を `direct40` と `direct41` で検査する。

以前の Scala では λ と宇宙や Π を比較すると、η 展開で適用できない値を呼び出して例外になった。`canApply` で適用できる先頭を確認し、この場合は偽を返す。`direct42` 〜 `direct45` で両方向を確認する。

### 帰納型と証明フィールド

[DataComparison.lean](../../verification/lean/Tautic/DataComparison.lean) の `data_agree` は、任意の深さに入れ子にした帰納型とコンストラクタについて、直接比較が答えを返せば、証明フィールドを共通の印に置き換えた読み戻し後の比較と答えが一致することを示す。直接比較は位置からパラメータ数を引き、読み戻しはフィールド列の前にパラメータの個数だけ偽を付ける。`mask_skip` でこの位置計算の一致を示す。引数の個数と位置は保たれる。帰納型の添字、型パラメータ、計算に使うフィールドは比較する。`checked_skip` はフィールドのソートから作った印がある場合、比較を省くのがちょうど Prop のフィールドであることを示す。証明そのものをどこでも同一視する規則ではない。

Scala が検査した7コンストラクタについて、各フィールドのソートを先行フィールドを含む文脈で再推論して照合した。12件の比較には証明だけが異なる箱、箱を包んだ値、関数フィールドや添字の違いも含む。証明欄の印を消したりデータ欄を証明としたりすると、印と比較結果の両方の検査が失敗することも確認した。

対応の前提は検査済みのフィールド情報、値の木の忠実な書き出し、葉にある依存積の断片の値と項の対応。フィールド情報欠落時の Scala の代替処理は対象外。

### コンストラクタの η 比較

[ConstructorEta.lean](../../verification/lean/Tautic/ConstructorEta.lean) は λ を開いた先がコンストラクタや帰納型の適用列になる場合を扱う。直接比較は既存の引数を弱化し、末尾に新しい変数を追加する。読み戻し側は証明欄を消去済みの列を弱化し、追加位置が証明なら共通の印を追加する。`extend_read` で両操作が可換であることを、`constructor_eta` で直接比較が答えを返す場合の一致を任意段の λ について示す。Scala では外側の変数を捕捉する箱、捕捉したデータの違い、証明欄への定数の使用、二段の展開を検査する。

### 停止した match と再帰

[Stuck.lean](../../verification/lean/Tautic/Stuck.lean) の `stuck_agree` は開いた本体を含む先頭部と任意長の操作列について、先頭・長さ・各操作を順に比べる結果と、操作ごとに項を入れ子にして読み戻した比較結果の一致を示す。直接比較が真偽値を返し、葉の比較深度が読み戻し側で不足しないことを仮定する。`fresh_index` と `capture_index` は分岐や相互再帰を開くときの変数の順序と外側の変数の移動を示す。

[blocked.rs](../../rust/lean/src/observe/blocked.rs) は Rust のカーネルの値から分岐と再帰本体を開き、別経路で実際の正規形を分解する。Lean で両者の再構成結果を照合し、実際の真偽値を個別定理として検査する。二つの分岐変数、外側の変数、連続する match、match 後の適用、単独再帰の減少引数、相互再帰の選択位置と相方の本体を含む。分岐の引数数と選択位置を書き換えると読み戻しの定理が失敗することも確認した。

`stuck_agree` はすでに開いた本体の構造比較を扱う。内部の異種の構造をまたぐ任意の η 比較は対象外。開く操作と再帰の展開には次の定理を使う。

## クロージャの評価と再帰の展開

この節と次の節の Scala についての定理は、すべての引数をすぐに計算する以前のカーネルのもの。Rust のカーネルの結果は、これらの定理が扱う評価のモデルと比べる。β 適用、複数の束縛子を開く操作、分岐への引数の代入、単独・相互再帰の展開を扱う。次の定理は入力の大きさや再帰の段数を固定しない。

- [Control](../../verification/lean/Tautic/Control.lean) と [Execution](../../verification/lean/Tautic/Execution.lean) では、環境を作る順序、展開条件、評価後の引数の再適用を仕様と照合する。[ScalaControl](../../verification/lean/Tautic/ScalaControl.lean) の `lower_correct` が生成対象の Scala 式の意味を保存することを示す。`all_calls` は任意の呼び出し元で、この置き換えを再帰呼び出しにも適用できることを示す。
- [Closure](../../verification/lean/Tautic/Closure.lean) と [Steps](../../verification/lean/Tautic/Steps.lean) は、レベルとリスト環境を使う評価を、添字と関数環境を使う NbE と結ぶ。範囲外の添字は Scala と同じ負のレベルに写す。`reflects` は束縛が正しい項で変数参照が範囲内に収まることを、β 適用先でも捕捉環境との対応から導く。
- [Correspondence](../../verification/lean/Tautic/Correspondence.lean) の `opening_correspondence` は、対応する整形式の捕捉環境とスコープ内の本体について、任意個の束縛子を開いた後に得られる読み戻し結果が双方向に一致することを示す。対象は宇宙・変数・Π・λ・適用。Scala の消費回数と Lean の再帰深度は単位が違うため、それぞれ成功する予算の存在を比べる。`open_initial` は空の捕捉環境から始める場合。
- `opening_exact` は生成した操作の任意の成功結果から、対応する整形式の値と消費回数を復元する。逆に `opening_threshold` は Lean の評価成功から、ある値と消費回数 `cost` を導く。どの初期予算でも、成功の必要十分条件は `cost < fuel` で、返るのはその値の符号化、残量は `fuel - cost` となる。最後の一手で残量がゼロになると Scala は予算切れを返すため、等号は含まない。この `cost` は評価の消費回数であり、比較深度とは別の量。
- `branch_rule` はパラメータを除いたフィールドを逆順で捕捉環境に積む。`unfolding_complete` は選択された定義が存在し、適用の一手を消費できるとき、操作列が適用だけで減少引数がコンストラクタなら全メンバーの自己参照を逆順に積み、本体を評価し、全引数を元の順に適用することを示す。それ以外は操作列を保持して停止する。
- [Recursive](../../verification/lean/Tautic/Recursive.lean) と [Fuel](../../verification/lean/Tautic/Fuel.lean) を使う `complete_runtime` は、評価・適用・分岐のいずれも有限予算に対して値または失敗と残量が一致し、証明用の深度制限には達しないことを示す。`complete_control` は各操作を独立に記述した仕様と結ぶ。再帰の本体がさらに再帰呼び出しを行う場合も含む。

以前の JVM のカーネルでは、10項について、成功する最小予算とその一つ手前の計20回を照合した。最後の相互再帰の例では63で予算切れ、64で残り1となる。照合用ファイルのコピーで結果のコンストラクタと残量を別々に改変すると、対応する2定理が失敗した。

## 手書きの Scala から制御処理への引数の受け渡し

たとえば `NMutualFix(defs, selectedIndex)` を適用するとき、どの本体を評価するかは `selectedIndex` が決める。展開してよいかを調べる引数の位置は、そのメンバーの `recursiveArgIndex` が決める。どちらも Scala の `Int` なので、取り違えても Scala の型検査だけでは見つからない。

[CallerNamed.lean](../../verification/lean/Tautic/CallerNamed.lean) の `named_iff` は、任意の呼び出し、再帰深度、予算、候補結果について、名前で取り出した値を使う実行がその結果になることと、既存のディスパッチャの仕様がその結果を返すことが同値だと示す。`named_execution` は任意の有限予算について、証明用の再帰深度を予算より一つ多く取れば値または失敗と残量が必ず得られ、両者が一致することを示す。

| 段階 | 証明したこと |
|---|---|
| [レコードの参照](../../verification/lean/Tautic/CallerProjection.lean) | `paths_correct` は任意の[型付きの参照式](../../verification/lean/Tautic/CallerSyntax.lean)について、宣言順に並べた値からフィールド名で引く結果が一意で、型付きの射影と一致することを示す。 |
| [クロージャの作成と選択](../../verification/lean/Tautic/CallerExtraction.lean) | `branch_correct` は帰納型名の照合、登録済みパラメータ数と未登録時の代替値、最初に名前が一致する分岐と欠落時の失敗を扱う。`mutual_correct` と `fix_correct` は本体、捕捉環境、減少引数、追加後の操作列、再帰先を照合する。 |
| [評価](../../verification/lean/Tautic/CallerExecution.lean)と[再帰](../../verification/lean/Tautic/CallerRuntime.lean) | `Creation.correct` はメンバーの型を評価する順序と失敗を含む。`arbitrary_site` と `arbitrary_creation` は、表示用の名前を消した後の代表元の選び方に結果が依存しないことを示す。`full_runtime` は各段でこの処理を使う評価・適用・分岐を仕様に結ぶ。 |
| [読み戻しと比較](../../verification/lean/Tautic/CallerOpening.lean) | 1変数を開く場合、分岐のフィールド数、相互再帰のメンバー数を区別する。長さ検査後に左右で共有する個数、深さの更新、η 比較の適用順、短絡評価を扱う。[caller_readback と caller_threshold](../../verification/lean/Tautic/CallerBridge.lean) は対応する環境とスコープ内の依存積断片について、読み戻しの双方向の一致と成功予算の必要十分条件まで示す。 |
| [局所環境と Π 型](../../verification/lean/Tautic/CallerContext.lean) | `locals_correct` は `let` を含む環境の構築を扱う。`applyType_correct` は呼び出し側の環境で引数を評価し、捕捉環境で余域を評価する。`traverse_correct` は任意段の Π の移動を、定義域検査を引数に取って示す。 |
| [証明フィールド](../../verification/lean/Tautic/CallerLayout.lean) | `flag_eq` は引数位置からパラメータ数を引く計算、登録情報の欠落時の型の先頭の確認まで含めて比較省略マスクと照合する。`built` は各フィールドのソート推論結果から順にフラグを作ったとき、ちょうど Prop の位置を省略することを示す。 |

以前は `CallerCheck.lean` がこの参照式から Scala のテキストを組み立て、ファイルと照合していた。今の照合の対象は[上の節](#rust-のカーネルとの照合)の Rust のファイルである。

## 閉包の評価と定義的同値性

[KernelVariance](../../verification/lean/Tautic/KernelVariance.lean)、[KernelGenericList](../../verification/lean/Tautic/KernelGenericList.lean)、[KernelGenericCompute](../../verification/lean/Tautic/KernelGenericCompute.lean) は多相リストと長さ・連結の計算を扱う。

[KernelConfluence](../../verification/lean/Tautic/KernelConfluence.lean) では強正規化する項に対し、規則の整合性 `Join.Coherent` のもとで合流性と正規形の一意性を証明した。[KernelConversion](../../verification/lean/Tautic/KernelConversion.lean) の `Convertible` はこの領域で簡約を両方向にたどって得る同値関係。予算付き比較の `none` は判定保留を表す。

[KernelMachineCorrect](../../verification/lean/Tautic/KernelMachineCorrect.lean) の `Machine.decides` は、閉包を評価して束縛子の下まで読み戻した正規形の一致と、この同値関係が必要十分であることを示す。[KernelMachineProgram](../../verification/lean/Tautic/KernelMachineProgram.lean) の `Branches.decides` は検査済みの二つのプログラムから適用条件を導く。文字列の比較は同じ文字列に真を返すと仮定する。

この判定は計算規則に限る。η、累積性、証明無関連性はこの関係に含まない。Scala の不透明な定義の扱い、組み込み演算を簡約する条件、値同士の直接比較を含む判定全体との対応は引き続き検証が必要。

## 実装との対応

- [ScalaContext.lean](../../verification/lean/Tautic/ScalaContext.lean) は Scala の `LocalCtx.lookupType` と `Term.shift` を写した関数が Lean の逐次的な弱化による検索と一致することを、任意の文脈と添字で示す。let のない環境でレベルから添字への復元と束縛追加の式も証明した。添字は自然数で、機械整数の桁あふれは扱わない。
- [observe.rs](../../rust/lean/src/observe.rs) は Rust のカーネルの推論型、期待型、正規形、同値判定の両辺を束縛名を消して `.lake/Observed.lean` に出力する。多相恒等関数への適用、外側の変数を捕捉する β 簡約、両方向の η 比較、累積性などを含む。Lean カーネルが `decide +kernel` で正規形の一致、推論型の正規形の一致、検査と比較の成功を確認し、`correspondence` から各組の型付け、β 正規性、変換可能性を導く。推論型や正規形を壊した対照も検査する。Rust からの書き出しの忠実性は前提。
- 同じ出力の `direct0` 〜 `direct45` はカーネルの `convertible` の結果と、実際の値から正規形を介さず抽出した比較用の構造を記録する。`observed` は元の項を Lean で評価してその構造を照合し、直接比較と読み戻し後の比較がともに記録された真偽値になることを示す。自由変数、異なる引数位置、二段の η 展開と引数を入れ替えた反例も含む。判定値の反転、変数添字の改変で個別定理が失敗することも別途確認した。


- [Policy.lean](../../verification/lean/Tautic/Policy.lean) の判定を Lean では真偽値、[生成器](../../verification/lean/Generate.lean)では Rust の式として解釈する。[Bridge.lean](../../verification/lean/Tautic/Bridge.lean) はこの判定と仕様の対応を示す。カーネルは [policy.rs](../../rust/kernel/src/policy.rs) を利用する。意図して規則を変更したときは `verification/lean` で `lake env lean --run Generate.lean --write` を実行して差分を確認する。通常の検証はファイルを上書きしない。
- [Replay.lean](../../verification/lean/Replay.lean) と [replay.rs](../../rust/lean/src/replay.rs) が16系統、4,734件を照合する。命題論理で受理された項は実装で正規化し、元の型での再検査と、もう一度正規化しても変わらないことも調べる。添字付き帰納型では1〜8個のフィールドを用意し、どのフィールドを結果添字に使っても、分解後の証明が正しい値と型を持つことを照合する。
- [graph.rs](../../rust/lean/src/graph.rs) はプロジェクトの各ファイルを検査し、カーネルの依存収集関数とは別の走査で型・項・証明書から辺を収集する。[Audit.lean](../../verification/lean/Audit.lean) が各グラフ、変数の束縛の深さと添字、帰納型のフィールド・正性・添字・単一性、match の分岐列を検査する。`Classical` を使うファイルには、その 3 つの公理だけを許す。公理を含む対照環境を加え、厳密検証で公理集合が空になる場合以外も試す。集計は import や同じ部分項の出現を含む延べ件数。
- [Assumptions.lean](../../verification/lean/Assumptions.lean) はコンパイルした定理の公理依存を調べる。Lean 標準の `propext`、`Quot.sound`、`Classical.choice` だけを許可し、独自公理と `sorryAx` への間接依存も拒否する。

## 残る検証境界

呼び出し元と生成した制御式の意味は Lean に定義した Rust の部分言語に基づく。値からの入力の取り出しと受け渡しをこの意味論で証明した。具体構文への出力、項の配列に参照式のとおりの内容が入っていること、対象箇所を囲む構文の解釈、Rust の標準ライブラリとコンパイラがこの意味論に従うことは信頼する。ファイル全体の文字列の一致は、検証対象外として挟んだコードの意味を保証しない。機械整数の範囲、正しい束縛と定義情報を前提にする。評価回数やスタックが足りないとき、カーネルは項を拒否する。定数展開や個々の組み込み演算の実装はこの再帰評価モデルの対象外。実行を速くする関数の表（[program.rs](../../rust/kernel/src/program.rs)）は、プログラムの実行だけで使う。証明の検査では常に空なので、検証の対象に影響しない。

Rust が `policy.rs` のブール判定への入力を正しく計算すること、Lean から Rust への式出力、型の正規化、不透明な項から線形化の原子への対応付け、実環境の書き出しは信頼境界に残る。例えば帰納型の検査はカーネルが返した正規形と再推論した型を使う。全入力での Rust の実装と Lean モデルの同値性、依存型を含む全言語の型保存・無矛盾性・強正規化、Rust のコンパイラの正しさは未証明。
