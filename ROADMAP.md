# Tautic 開発ロードマップ

**目標は、証明した状態遷移を実際の入出力と組み合わせ、失敗後も安全に処理を再開できる言語にすること。** 最初の利用例は、進捗をファイルに保存する CLI とする。次に同じプログラムを異なる実行環境に移し、最後に長時間の実行や複数の処理を扱う。

現在の基盤は [状態と副作用の検証](docs/ja/VERIFIED_EFFECTS.md) に記載した。新しい公理を加えず、証明、モデル検査、実行テストの結果を分けて記録する。以下の番号は開発順を示す。日付や公開バージョンはまだ固定しない。

**2026年12月17日現在**　第22段階まで進めた。[逐次処理と途中の yield](docs/ja/QUICK_SYNTAX.md) と [並行する子の早期終了](examples/EarlyYield.taut) を追加した。

## 第6段階　非同期入出力

`Async` を `FileSys` から分けて要求する。二つの独立した読み取りを同時に進め、指定した順で結果を返す。どちらかが失敗した場合は部分的な結果を公開しない。

完了条件は、片方が待機している間にもう片方を開始でき、左右を入れ替えた入力、空ファイル、欠損、不正な UTF-8 で 3 実行系の結果が一致すること。実行時間だけでは並行性の根拠にしない。

## 第7段階　構造化並行処理

親が二つの子の生存期間を管理する。最初の失敗で他方に中止を要求する。中止要求と資源解放を区別し、子が終了してから親の継続を呼び出す。

完了条件は、[終了順序のモデル](examples/ScopeLifecycle.taut)で正常終了と中止の両方に到達し、親が先に戻る経路がないこと。実行時には兄弟の失敗と親スレッドの割り込みを注入し、後始末を終えてから制御が戻ることを確認する。

## 第8段階　資源の所有権を型で検査する

[ReadScope](stdlib/Scope.taut) の型に登録済みの読み取り数と合流の有無を持たせる。ファイルハンドルとスレッドを操作できるのは実行系だけとし、プログラムが受け取れるのは読み取り結果だけにする。

完了条件は、未合流、二重合流、過剰登録、権限不足を拒否し、合流を含む正しい計画が `readBoth` と等価であることを公理なしで証明すること。

## 第9段階　読み手を待たせる非同期ストリーム

[AsyncStreams.taut](examples/AsyncStreams.taut) と[設計・再現手順](docs/ja/ASYNC_STREAMS.md)を追加した。親が入力順に集計し、子ごとのキューが 4 行になると先読みを止める。行の上限は 65,536 バイト。実行中の読み手数と行長と累積値を固定すれば、入力行数を増やしてもキューが増えないことを完了条件とする。

WSL の Ubuntu で C 版の親を遅くした試験（のちに廃止）を実行した。同時実行数 3、ファイル数 7。正常終了時の最大 RSS は合計 7 万行で 2,196 KiB、70 万行で 2,192 KiB。キュー満杯をそれぞれ 18,898 回、180,056 回観測した。正常終了と中止の両方で子の残数、ファイル記述子の増分、最終回収後の管理ヒープはゼロ。各ファイル 1 万行の試験は AddressSanitizer と UndefinedBehaviorSanitizer でも通った。

## 第10段階　任意個の子を持つタスク群

[Tasks.Batch と Tasks.Then](stdlib/TaskGroup.taut) を実装した。ファイルごとに一つの読み取りを登録でき、同時に動かす数は 1〜64。入れ子は先の群が合流した後に次の群へ進む。空入力、並列度を超える入力、読み取り失敗、長すぎる行、集計側の中止を 3 実行系で照合する。実行対象は現在ファイル読み取りに限る。

## 第11段階　局所的な所有権の移動と借用

`move` と `release` を明示するこの段階と第13、第14、第20段階の規則は、[所有権の検査](docs/OWNERSHIP.md)に置き換えて削除した。

`withOwner` の中で `move` 後の旧所有者の使用を拒否し、`borrow` が返せる値は `BigInt` に制限する。分岐ごとに `release` を要求する。移動後の再利用、借用中の移動、捕捉、未解放の分岐を[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/GroupSuite.scala)に含めた。検査対象は範囲内の名前であり、一般的な別名解析は含まない。

### 第9〜第11段階の検査（2026年12月13日）

全体テスト 177 件が合格した。その後、借用中の別名と再移動の検査を強化し、親の割り込み試験を追加した。変更後に `GroupSuite` と `ScopeSuite` の 7 件を再実行し、すべて合格した。`verify-project . --strict` は全 57 ファイルで合格し、`AsyncStreams.taut` は `--strict --total` で 83 件の性質を検証した。入れ子の群の先頭で中止した際は、Linux の `strace` で後続のファイルを開かないことも確認した。

## 第12段階　副作用を持つ子タスクを並行実行する

[Parallel](stdlib/Parallel.taut) の子は任意の既存の副作用を組み合わせられる。群には Async と SharedIO の証拠が必要で、ファイルの読み取りと変更は実行時に共有・排他ロックで調停する。[入力待ちと保存](examples/ParallelEffects.taut)、[同じ世代への比較付き更新](examples/ParallelCommit.taut)を実装した。結果の順序、失敗の伝播、中止と合流、逐次スケジュールでの証明の範囲は[設計と再現手順](docs/ja/PARALLEL_EFFECTS.md)に記載した。

## 第13段階　関数間で所有権と借用を検査する

所有権を受け取って返す単項関数に @owned、借用して数値を返す関数に @borrowed を付ける。定義本体と呼び出し側を検査する。[回帰試験](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/ParallelSuite.scala)には、別モジュールからの呼び出し、移動後の再利用、借用の持ち出し、関数名の隠蔽を含めた。

### 第12・第13段階の検査（2026年12月13日）

厳密検査は全60ファイルに合格した。全体テストの再実行では185件中183件が通った。残った2件は純粋な main の C 出力における改行の不具合と、プロセス間更新テストの30秒の時間切れ。改行の修正後に NativeIntegerSuite と ParallelSuite の6件、続いて StreamAndConcurrencySuite の5件を再実行し、すべて合格した。

[比較付き更新の試験](scripts/check_parallel.py)では、Windows の JVM とネイティブ版、Linux の C 版で各20回、勝者は毎回1人で、再実行しても更新は起きなかった。Linux では AddressSanitizer と UndefinedBehaviorSanitizer を有効にした。これらは観測した実行結果で、全スケジュールの証明ではない。

## 第14段階　引数ごとに所有権と借用を指定する

複数引数の例では二つの所有者、一つの借用、通常の数値を同時に渡す。引数をまとめて検査し、移動と借用が重なる呼び出しを拒否する。分岐ごとに手放す所有者を明示し、複数の所有者を積にまとめて返すこともできる。

## 第15段階　領域の外で作られた別名を追跡する

[別名解析](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/main/scala/tautic/elab/Aliases.scala)が、局所束縛、クロージャ、分岐、大域定義を通じて値の出所を追う。領域から戻った後に古い別名を使うと E095 になる。引数を消費する名前付き関数の呼び出し元にも検査を適用する。

## 第16段階　資源ごとに共有と占有を検査する

[Resources](stdlib/Resources.taut) の Job の型には操作に使うキーと権限が入る。Group は全兄弟との分離証明を要求する。[共有入力を別々の出力に保存する例](examples/OwnedFiles.taut)と[拒否例を含む試験](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/ResourceOwnershipSuite.scala)を追加した。検査対象は同一の管理ディレクトリ内の論理キー。ファイルの別名に関する前提と並行書き込みの再現手順は[設計書](docs/ja/RESOURCE_OWNERSHIP.md)に記載した。

### 第14〜第16段階の検査（2026年12月13日）

全体テスト191件に合格した。その後、複数の所有者をまとめて返す検査と、競合したキー・権限を示す診断を含めて ResourceOwnershipSuite、ParallelSuite、GroupSuite の13件を再実行し、すべて合格した。厳密検査は全63ファイルで合格した。MultiOwnership の実行結果はインタープリタ、JVM、Windows ネイティブ版でいずれも second だった。

並行書き込み試験（のちに廃止）では Linux の C 版に公開直前のバリアを入れ、空ファイルと150万バイトの両方で二つの子が書き終わってから公開できることを確認した。入力がなくなった場合は既存の両出力を維持した。AddressSanitizer と UndefinedBehaviorSanitizer を有効にして実行した。

## 第17段階　人と生成ツールが同じ構文で書き、検査する

[通常の入出力](examples/QuickEffects.taut)では関数の返り値から権限を推論する。[並行コピー](examples/QuickTasks.taut)では各操作から資源の列を作り、分離証明をカーネルで検査する。[所有権の例](examples/QuickOwnership.taut)では引数ごとに移動と借用を指定する。エディタの補完と `syntaxGuide` で例を共有し、`checkSource` でセッションに登録する前に診断を取得できる。

[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/QuickSyntaxSuite.scala)で、低水準の項との等しさ、権限不足や競合の拒否、実ファイルへの書き込み、失敗の伝播を確認する。[使い方と制約](docs/ja/QUICK_SYNTAX.md)も参照。

## 第18段階　実行時に決まるキーの分離を証明してから群を起動する

[引数でコピー先を指定する例](examples/CheckedCopies.taut)では、`parallel.map(names, limit = 2) { dest => copy(dest) }` で引数の数だけ子を作る。子の起動前に全員の資源を検査する。目標は、後続の子に競合や不正なキーが一つでもあれば、先頭の子も含めて入出力を開始しないこと。

[CheckedTasks](stdlib/CheckedTasks.taut) は動的検査の成功から `Group.Add` に必要な等式を得る。拒否時に標準の終了処理が仮想世界を変えないことを証明した。[実行系の試験](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/CheckedTasksSuite.scala)では拒否時の呼び出し回数、既存ファイルの保全、成功時の順序と内容を照合する。[設計と再現方法](docs/ja/CHECKED_TASKS.md)を参照。

### 第18段階の検査（2026年12月16日）

`sbt test` は209件、`verify-project . --strict` は69ファイルすべてに合格。Windows で[追加試験](scripts/check_checked_tasks.py)を実行し、インタープリタ、JVM、ネイティブ版で並行度2、65件のコピー結果と順序が一致した。66件目で先頭と同じ出力先を指定すると全実行系が起動前に群を拒否し、出力ファイルは0件だった。

## 第19段階　入れ子のタスク群のワーカー数を外側の幅に収める

[内側の群](stdlib/Nested.taut)は呼び出し元で順に実行し、各子を開始する前に直前の子の成功を確認する。ワーカー内の行ストリームと2ファイルの読み取りにも同じ枠を使う。[例](examples/NestedWorkers.taut)では外側の幅2、内側の幅64で結果の順序と失敗の伝播を検証する。生成したCの計測（のちに廃止）では3件の子が最大2ワーカーで動き、内側で起動したスレッドは0本、合流後の稼働数は0本だった。

## 第20段階　多相関数とコールバックに所有権契約を付ける

[多相の選択関数](examples/GenericOwnership.taut)に、観測する関数と所有権を受け取る関数を渡せる。単項の `takes` と `observes` を追加し、関数名、契約を引き継ぐ引数、直接渡すラムダを検査する。[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/NestedOwnershipSuite.scala)では契約違反、所有者の捕捉、二重移動、型を明示した呼び出し後の別名の使用を拒否する。[設計と再現方法](docs/ja/NESTED_OWNERSHIP.md)も参照。

### 第19・第20段階の検査（2026年12月16日）

`sbt test` は215件、`verify-project . --strict` は72ファイルすべてに合格した。スレッドの検査を対象のワーカーに限定した後、`NestedOwnershipSuite` の4件も再実行して合格した。Windows で両方の例をインタープリタ、JVM、ネイティブ版で実行し、それぞれの出力が一致した。

## 第21段階　並行に動く単位を式で表す

固定個の子を `parallel(limit = 2)(a, b)`、リストの各要素を `parallel.map(names, limit = 2) { dest => copy(dest) }` で指定する。各子の逐次処理は `do { ... yield 値 }` と書く。固定個と一覧を混ぜる場合は `parallel.checked` で全体を検査する。従来の書き方も読み込める。[移行例](docs/ja/QUICK_SYNTAX.md)と補完を更新した。

## 第22段階　yield で現在のブロックを抜ける

[通常の do](examples/QuickEffects.taut) と [並行処理の子](examples/EarlyYield.taut) の中で `if (条件) yield 値` と書ける。最初に実行した `yield` がそのブロックの結果を決め、後続の副作用を飛ばす。兄弟の子は続行する。早期終了で飛ばせる操作も資源の競合検査には含める。

## 第23段階　複数の群で空きワーカーを共有する

[pooled](stdlib/Pooled.taut) が内側の群から順に子を選び、各群の上限を守りながら外側の枠を使う。合流ごとに配分を更新する。[ログ集計](examples/LogPeaks.taut)で外側の上限を4に固定し、同時に読み取れる件数を比較した。従来の `nested` は2件、各群の上限が2の `pooled` は4件、各群の上限が1なら2件になった。ネイティブ版で10万行のログ4本を読む中央値は155.15 msから95.05 msに短縮し、100行では10.85 msから11.46 msになった。[再現方法と制限](docs/ja/POOLED.md)を参照。

## 第24段階　複数引数のコールバックの所有権を検査する

`takes f: (own x: A, borrow y: B) => A` のように位置ごとに移動と借用を指定できる。`observes` は複数の借用を受け取って `BigInt` を返す。[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/PoolSuite.scala)で多相関数への転送、ラムダ、個数や契約の不一致、二重移動、捕捉を検査する。

### 第23・第24段階の検査（2026年12月17日）

`verify-project . --strict` は75ファイルすべてに合格した。全体テストで待ち合わせ中のキャンセルを記録し損ねることが分かり、`ScopeSuite` の同期を修正した。再実行した `sbt test` は227件すべてに合格した。

## 第25段階　空いたワーカーへ次の子を割り当てる

[dynamicPool](stdlib/Pooled.taut) では、群ごとの上限を守りながら子が終わるたびに次の仕事を選ぶ。固定幅の空き位置を埋める子は作らない。結果は宣言順で、子の失敗時には配分を止めて合流する。[ShardAudit](examples/ShardAudit.taut) が同じ12ファイルを固定幅と動的配分の両方で処理する。[負荷に偏りがある場合の比較と再現手順](docs/ja/DYNAMIC_MEMORY.md)を参照。

## 第26段階　可変メモリの所有者を一つに限定する

[Region](stdlib/Region.taut) の読み書きを [localMemory](stdlib/Effect.taut) で実行する。専用の固定長配列は1回の評価だけが所有し、外へ渡せるのは不変値に限る。[PrivateMemory](examples/PrivateMemory.taut) で外部状態の保存と再実行時の独立性を証明し、[実行系のテスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/DynamicSuite.scala) で並行実行や範囲外の添字を確認する。

### 第25・第26段階の検査（2026年12月17日）

`sbt test` は236件、`verify-project . --strict` は78ファイルすべてに合格した。Windows のネイティブ版で総計612,000行を10回ずつ測定した。偏りがある場合の中央値は固定幅325.17 ms、動的221.37 ms。均等な場合は固定幅172.79 ms、動的195.45 msだった。

## 第27段階　日常の構文と検証用の記法をそろえる

[基本構文](docs/ja/QUICK_SYNTAX.md)と [ScalaStyle](examples/ScalaStyle.taut) で、`object`、複数引数の関数型、末尾のラムダ、文字列とリストのメソッドを扱う。リストの値は `[a, b]` と `[]`、条件式は `if (条件) a else b` と書く。`do` は最初に実行した `yield` で抜ける。`parallel.group` と `Region` のブロックは既存の効果と検証規則を使う。[ScalaStyleSuite](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/ScalaStyleSuite.scala) で入門記事の各例を個別に検査する。

## 第28段階　関数本体と証明の記法を統一する

`def` の本体を単一式でも `{ ... }` で囲む。任意精度の符号付き整数は `BigInt` と書く。旧版からの移行例は[基本構文](docs/ja/QUICK_SYNTAX.md)を参照。論理積と論理和は `A and B`、`A or B` と書き、[ProofValues](examples/ProofValues.taut) のように構築と分解で同じ名前を使う。カーネルの論理規則と証明消去は維持する。

## 第29段階　信頼カーネルを独立してビルドする

[ビルド定義](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/build.sbt)で `root` が `kernel` に依存し、テストを集約する。[カーネル](docs/ja/KERNEL.md)は JDK と Scala 標準ライブラリだけでコンパイルできる。単体検査は `sbt kernel/test`、全体の検査は `sbt test` で行う。

## 第30段階　演算子の宣言と構文用インターフェース

[演算子と構文用インターフェース](docs/ja/SURFACE_OPERATORS.md)を `root` に実装した。演算子は固定で、`not`、`and`、`or` は Prelude の関数を呼ぶ。ヘッダだけで構文上の import を解決し、`tautic surface examples/Logic.taut --json` で一覧を取得できる。`.tauti` は自動生成する構文用キャッシュで、型検査と証明検査は本体を使って行う。

## 第31段階　記号演算子と英字名

[Symbols.taut](examples/Symbols.taut) のように `prefix` と `infix` の記号には `alias` で英字名を必ず付ける。import した記号を含めて最長一致で解析し、英字名の関数に展開する。構文表、補完、キャッシュは両方の表記を扱う。

## 第32段階　Lean 4 によるカーネル検証

[検証報告](docs/ja/KERNEL_VERIFICATION.md)と、それを再実行するコマンド（今の `verification/verify.sh`）を追加した。命題論理の無矛盾性と型保存、束縛、再帰、帰納型、算術証明、公理と部分関数の依存を扱う。依存積の型付き代入と β 簡約も検証した。型付きのコンストラクタ引数を分岐本体へ代入する際の型保存も示した。依存積の断片で NbE の β 正規性・変換判定の健全性と型推論・検査の健全性を証明した。Scala の変数検索を写したモデルの対応を示し、実装の出力24件を Lean の個別定理として再検査する。値の直接比較と読み戻し後の比較の一致を、依存積の断片について読み戻し・適用可能性・深度の条件付きで証明した。型の関数構造を保つ導出では、短絡評価を使って正規形の型付けから比較の適用可能性を示した。帰納型とコンストラクタの入れ子について、証明フィールドの比較省略と読み戻し後の比較の一致も証明した。型引数の代入で新たに現れる関数型の使用箇所ごとの特殊化、コンストラクタの η 比較、停止した match・単独再帰・相互再帰の構造比較まで拡張した。

## 第33段階　多相変数の比較と再帰評価の対応

直接比較の適用可能性を、読み戻し成功と十分な比較深度から示した。同一変数の特殊化ごとに関数構造が変わってもよい。生成した Scala の制御処理をカーネルで使い、[クロージャを開いた結果の双方向の一致と、単独・相互再帰の展開、予算切れを含む評価の対応](verification/lean/Tautic/Correspondence.lean)を証明した。[検証範囲と再現手順](docs/ja/KERNEL_VERIFICATION.md)を参照。

## 第34段階　NbE の呼び出し元からの対応証明

[名前による情報抽出](verification/lean/Tautic/CallerNamed.lean)から制御処理を呼ぶ場合と Lean の仕様の対応を、失敗と予算の残量を含めて証明した。クロージャ作成、分岐探索、相互再帰の選択、読み戻しと比較、局所環境、証明フィールドの位置を扱う。照合のコマンドに手書きソースの照合、10種類の変更を検出する対照と JVM の呼び出し12件を追加した。[証明範囲](docs/ja/KERNEL_VERIFICATION.md)を参照。次は Π の余域の累積性、不透明な項の原子への対応付けを進める。

## 第35段階　無矛盾性と強正規化

宣言途中の証明フラグを利用して閉じた矛盾と発散する自己適用を作れる問題を修正した。Lean で旧入力の無限簡約、宣言中の参照制限、全項の同時代入とスコープ保存を証明した。自然数の宇宙階層、非可述な命題、累積性と βη 変換を含む `Dependent.Typed` 全体の[強正規化](verification/lean/Tautic/SemanticFundamental.lean)と[無矛盾性](verification/lean/Tautic/SemanticConsistency.lean)を証明した。通常の Lean 検査器から直接導出できる。空の帰納型、空の除去、let、定数展開まで簡約を模倣し、帰納型と再帰では任意の自然数に対する単独・相互再帰を検証した。Π 型の余域の累積性にも対応した。[依存型の NbE 判定器](verification/lean/Tautic/BetaAlgorithm.lean)は型付きの入力での停止性と βη 同値性判定の健全性・完全性を備える。[検査した環境への代入](verification/lean/Tautic/KernelPackage.lean)で高階・依存型から自然数の再帰を利用したときの強正規化を示した。[再帰本体の強正規化](verification/lean/Tautic/KernelStagedRecursion.lean)、[長さ付きベクトルの構築と再帰](verification/lean/Tautic/KernelVectorSize.lean)、[入れ子の整数証明](verification/lean/Tautic/KernelProofTerms.lean)まで拡張した。パラメータと添字を持たない帰納型について、[相互再帰の本体検査](verification/lean/Tautic/KernelSizedSound.lean)と[依存型の添字の計算を含む検査](verification/lean/Tautic/KernelDynamicConversion.lean)を接続した。複数の帰納型について、[パラメータと添字を持つ宣言](verification/lean/Tautic/KernelCatalogue.lean)、[再帰群の停止性](verification/lean/Tautic/KernelGradeSound.lean)、[分岐ごとの依存型検査](verification/lean/Tautic/KernelBranchProgram.lean)を接続した。次は任意の帰納型と再帰本体の意味を Scala の受理条件から導き、組み込み証明を含む変換と結ぶ。[証明の前提と範囲](docs/ja/KERNEL_VERIFICATION.md)を参照。

## 第36段階　計算による同値性判定とエディタ連携

多相リストの長さと連結を扱い、強正規化する項について閉包評価と読み戻しで計算上の同値性を判定できることを示した。[前提と未検証範囲](docs/ja/KERNEL_VERIFICATION.md)を参照。Scala の型検査器全体との対応は継続中。

[Zed と VS Code 用の拡張](docs/ja/EDITORS.md)を追加した。両方から既存の `tautic lsp` を起動し、診断、ホバー、補完、文書シンボルを利用できる。

## 第37段階　大きな入力に耐える検査と、まとめて出るエラー

- 検査器は関数適用のたびに引数を評価していたため、`def main` の検査がプログラム全体の実行になり、10 万要素のリストでスタックが尽きていた。結果の型が引数に依存しない場合は評価を省く。型検査は省かない。この変更は信頼するカーネルに含まれるため、[引数によらず結果の型が同じになること](verification/lean/Tautic/Binding.lean)を Lean で証明し、[呼び出し元の対応証明](verification/lean/Tautic/CallerContext.lean)も更新した。
- 独立したエラーを一度にすべて報告する。壊れた名前を参照する宣言は検査を省く。構文エラーの後は次の宣言から再開する。
- 検査の上限に達したときは、例外で終了せず、宣言の位置と `E034` を表示する。
- `run`、ネイティブ、JAR のメインスレッドを 1 GiB のスタックで実行し、10 万要素の非末尾再帰を 3 実行系で確認した（[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/DeepRecursionSuite.scala)）。

残る制約は、`val` に束縛した閉じた計算を検査中に評価すること、並列処理の子タスクが既定のスタックで動くこと。

## 第38段階　名前の管理と整形

- `private` と `import M as S` を追加した。`private` な名前はファイルごとに区別するので、別のファイルと重なってもよい。
- `tautic fmt` とエディタの整形を追加し、リポジトリの全 `.taut` を整形した。CI でも確認する。
- `Nat` リテラルの出力をループに変えた。200 程度のリテラルで JAR の生成が失敗する問題と、大きなリテラルで C のコンパイルに数分かかる問題がなくなった。

残る制約は、型と演算子を `private` にできないこと、公開名の衝突を別名で避けられないこと、`import` の選択子が名前を絞り込まないこと。公開名の衝突はパッケージの段階で扱う。

## 第39段階　実行時の値の所有権

- [`tautic own`](docs/ja/OWNERSHIP.md) を追加した。証明と型を消した後のコードで、値の移動と借用、関数を呼べる回数を検査する。渡し方は推論するので注釈は要らない。
- `clone` と [Rc](stdlib/Rc.taut) を標準ライブラリに加えた。標準ライブラリと例題は、検査を通るように書き換え、CI で確認する。
- カーネルは変えていない。検査は証明の受理に影響しない。

残る制約は、検査の健全性を証明していないこと、公開関数の渡し方をソースに書いて固定できないこと、`parallel` のジョブを 1 回だけ実行される関数として扱えないこと。次は、この検査を通ったコードから LLVM IR を出力する。

## 第40段階　GC を使わない LLVM 出力

- `tautic compile --backend llvm` を追加した。所有権の検査が決めた移動、借用、複製をそのまま LLVM IR にし、値を所有者のスコープの終わりで解放する。[使い方と測定結果](docs/ja/NATIVE_AND_MODEL_CHECKING.md)。
- 値の表現、多倍長整数、文字列、入出力、並行処理のランタイムを新しくした。乱数で作った整数と文字列の演算を評価器と照合し、解放漏れと二重解放を CI で検査する。
- 所有権の検査は、整数と文字列の演算の引数が同じ値を読んで移動する場合も調べるようにした。
- 本体が関数を返す定義が、C と JAR の出力で実行時に失敗する不具合を直した。

`native` は C 出力のまま残した。Windows で LLVM 出力を確かめた後に切り替え、C 出力を廃止する。LLVM からの Wasm 出力は未着手。変換が意味を変えないことの証明もまだない。

## 第41段階　デバッグ情報

- 式のソース上の位置を、カーネルの項の外にある表に記録し、証明の消去、所有権の検査、LLVM 出力まで引き継ぐようにした。カーネルは変えていない。
- `tautic compile --backend llvm --debug` で、行、関数、変数の情報を付ける。[値の読み方](docs/ja/NATIVE_AND_MODEL_CHECKING.md)。
- 所有権のエラーは、原因の式の位置に出る。以前は、位置を推測できないときに定義の先頭に出していた。

確かめたのは Linux の LLDB だけで、macOS と Windows では実行していない。

## 第42段階　LLVM 出力の高速化

- 小さなブロックをスレッドごとの空きリストから割り当てる。ランタイムとプログラムを 1 つのモジュールにしてから最適化し、割り当てと解放をインライン展開する。
- 変数の最後の使用を見つけ、文字列の連結はその場で伸ばし、`clone` は移動に変える。所有権の検査と `tautic own` の結果は変わらない。
- 構築子の中の再帰呼び出しをループにした。50 万要素の `map` や `merge` がスタックを使わない。
- 文字列は参照数を持ち、ASCII だけかどうかを記録する。長い部分文字列は元の文字列を共有する。
- 多倍長の乗算と十進変換を 64 ビット単位にし、ファイルの行読みをまとめ読みにした。

Go、Rust と比べた 16 本の時間の比は、幾何平均で Go の 3.0 倍から 1.1 倍、Rust の 4.1 倍から 1.5 倍になった（同じデータ構造どうし、5 回の中央値）。Go に大差で勝つ `strbuild` は Go 側が文字列を毎回複製するためなので、これを除いた Go との比は 1.6 倍になる。配列やハッシュマップを使う普通の Go、Rust と比べると、まだ 3.8 倍と 4.9 倍かかる。次は、標準ライブラリに配列とハッシュマップを加える。

## 第95段階　`Nat` を `BigUInt` に改名し、大きさの上限をなくす

- 負にならない整数の型 `Nat` を `BigUInt` に改めた。`bigIntToBigUInt` などの関数とモジュールの名前もそろえた。古い名前も使えるが警告 `W002` を出し、エディタでまとめて直せる。[変更の一覧](docs/ja/COMPATIBILITY.md#以前の版からの変更)。
- 実行時は、`tautic run`、LLVM、WebAssembly のどれでも `BigInt` と同じ任意精度の整数で計算する。以前は、LLVM 出力が 2^62 で止まり、ほかの出力は `Succ` の連なりを作っていた。
- 証明の中では、これまでどおり `Zero` と `Succ` で帰納法を使える。カーネルは変えていない。
- リテラルの 1000000 の上限をなくした。それより大きなリテラルは二進の桁を持つ一つの定数になり、`omega` で値を扱える。

## 第94段階　リバースプロキシの後ろの Web サービス

- [Proxy](stdlib/Proxy.taut) の `clientAddress` は、`X-Forwarded-For` から利用者のアドレスを求める。利用者が偽の値を送っても結果が変わらないことを証明した。
- [利用者ごとの作業リスト](examples/private-tasks/README.ja.md)を、nginx などの後ろで動かせる。ログインを試せる回数は利用者のアドレスごとに数えるので、1 人が使い切っても、ほかの人はログインできる。

## 第93段階　失敗しうる入出力を `do` で続けて書く

- [Attempt](stdlib/Attempt.taut) の `attempt(do { … })` では、データベースの文のように失敗しうる処理を 1 行ずつ並べて書ける。最初のエラーでブロックが終わり、その後の処理は実行されないことを証明した。[使い方](docs/ja/DATA_LIBRARY.md#失敗しうる処理を続けて書く)。
- [サイトの監視](examples/site-watch/README.ja.md)と[利用者ごとの作業リスト](examples/private-tasks/README.ja.md)から、`dbThen` の深い入れ子をなくした。

## 第92段階　標準ライブラリで書き直した例題

- [サイトの監視](examples/site-watch/README.ja.md)、[利用者ごとの作業リスト](examples/private-tasks/README.ja.md)、[売上サーバー](examples/sales-server/README.ja.md)などの例題を、メソッドと `do` で書き直した。設定を読む入れ子の関数が、1 行に 1 項目の並びになった。
- 書き直しで足りなかったものを加えた。JSON の項目を読む `field`、`fieldOr`、`onlyFields`、`Option` と `Result` の間の変換、条件に合わない値をエラーにする `filterOr`、重複を除く `distinctBy`、最初のエラーで止まる `foldResult`、余分な 0 や空白を断る `parseExactBigInt`、エラーを表示して終了コードを 1 にする `failWith`。[一覧](docs/ja/DATA_LIBRARY.md#リスト文字列辞書のメソッド)。
- 例題のサーバーは、ポート番号が数でないとき、0 番とみなさずにエラーを表示する。

## 第91段階　Redis のように使えるサーバー

[キーと値のサーバー](examples/key-value-server/README.ja.md)を書き、LLVM 出力で足りなかったものを加えた。乱数で作った約 7.5 万件の命令を本物の Redis にも送り、途中で強制終了しながら、答えがすべて同じことを確かめた。

- `dictAlter` と `dictTake` は、辞書の中のリストや表を複製せずに変える。長さに比例していたリストへの追加が、長さによらなくなった。
- LLVM 出力は、配列や辞書から取り出した要素を読むだけなら複製しない。
- `appendBytes`、`moveFile`、`syncFile` で、壊れないファイルを書ける。
- `dictFold` は、辞書を複製せずにすべての要素をたどる。渡した関数が要素を読むだけなら、要素も複製しない。`arrayFold` も同じ。
- 所有権の検査は、フィールドの中のフィールドを個別に追い、関数が捕捉するのは使うフィールドだけとする。

## 第90段階　リスト、文字列、辞書のメソッド

- `xs.sum`、`xs.foldLeft(0, (sum, x) => …)`、`s.split(",").join("-")`、`d.put("a", 1)` のように、標準ライブラリの関数を値の後ろに書ける。[一覧](docs/ja/DATA_LIBRARY.md#リスト文字列辞書のメソッド)。
- 読み込んでいないモジュールの関数やメソッドを使うと、エラーが必要な `import` を示す。
- エディタの補完に、`@method` の付いた名前が出る。

## 第89段階　時間のかかる処理の間も応答する HTTP サーバー

- [HttpServer](stdlib/HttpServer.taut) の `httpServeTurns` では、時間のかかる処理を短く区切り、その合間にほかの利用者に応答できる。スレッドは増やさない。区切りを待つ処理がいくつあっても、1 周で進めるのは 1 つだけなので、ほかの利用者の待ち時間は増えない。[使い方](docs/ja/DATA_LIBRARY.md#http-のサーバーとクライアント)。
- [Passwords](stdlib/Passwords.taut) は、パスワードの計算を約 5 ミリ秒ずつに分けられる。分けて計算しても結果が同じになることを証明した。
- [利用者ごとの作業リスト](examples/private-tasks/README.ja.md)で 3 人が同時にログインする間、ほかのページの応答は最大 946 ミリ秒から 19 ミリ秒になった（LLVM 出力）。
- `tautic test` の要求は、前の要求に応答した後に届く。サーバーが次の接続を待っているときは、応答の前でも届く。

## 第88段階　macOS と Windows での HTTPS

LLVM 出力のサーバーが、macOS と Windows でも TLS を受けられる。使うのは OS の Secure Transport(TLS 1.2 まで)と Schannel で、関数と失敗の文字列は Linux と同じ。鍵の置き場所などの違いは[副作用の説明](docs/ja/EFFECTS.md)にある。

試験は、遅い客、TLS を知らない客、証明書の更新、対になっていない鍵、中間証明書の送信を、三つの OS で確かめる。

## 第87段階　書きやすさ

- 呼び出しの結果に期待される型を、引数を読む前に伝える。`append([1], [2])` は `List[BigInt]` にもなる。
- 接尾辞のない数は、`def` と `val` の型が `Nat` で合わなければ `BigInt` として読む。`property` の主張は変わらない。[規則](docs/ja/REFERENCE.md#接尾辞のない数)。
- `@method(map, option)` で、型ごとに同じ名前のメソッドを付けられる。`Option` と `Result` は `map` や `flatMap` を持ち、`AppIO` と同じファイルで `do` を使える。[規則](docs/ja/REFERENCE.md#メソッド)。
- `(k, v) => …` で組の部分に名前を付け、`s"${xs.length}"` のように `Nat` を文字列に入れられる。

## 第86段階　JARの配列と辞書

JAR では、標準ライブラリの `Array`、`Dict`、`IntDict` をリストではなく木で表す。`Array` は Scala の `Vector`、辞書は、キーを加えた順番を覚えるハッシュの木(`OrderedMap`)にする。所有権の検査に通らないプログラムも JAR にできるので、古い値はそのまま使える。

- 20 万回の辞書の更新(約 5 万種類のキー)と 2 万個の整列が、67.6 秒から 0.57 秒になった。
- その後、`Bytes` も詰めた配列にした。JAR にしたキーと値のサーバーは、30 KB の値で 40 秒ほどかかっていた試験を、3 MB の値で 14 秒で終える。
- 辞書の構成子やフィールドを直接使うプログラムと、同じ名前のファイルを自分で持つプログラムは、これまでどおりリストで動く。
- 乱数で作った操作の列、順序になっていない比較関数での整列、範囲外の添字、古い値の利用で、評価器と結果が同じことを試験で確かめる。

## 第85段階　警告、エラーコード、必要な版

- どの値も届かない `case` に警告 `W001` を出す。`check`、エディタ、MCP などが、エラーとは別に警告を表示する。[警告](docs/ja/TOOLING.md#警告)。
- 無関係な問題が同じエラーコードを使っていた所を分けた。[変更の一覧](docs/ja/COMPATIBILITY.md#以前の版からの変更)。
- `tautic.toml` に `tautic = "0.1.10"` のように、必要な Tautic の版を書ける。

## 第84段階　利用者とセッションのある Web サービス

- 登録、ログイン、SQLite のある[利用者ごとの作業リスト](examples/private-tasks/README.ja.md)を書き、足りなかったものを標準ライブラリに加えた。セッションのない要求が作業に触れないこと、利用者が自分の作業だけを扱えること、別のサイトからの要求を拒否することを証明した。
- [Passwords](stdlib/Passwords.taut) はパスワードの保存と照合、[Cookies](stdlib/Cookies.taut) は Cookie と別のサイトからの要求の判定を受け持つ。[使い方](docs/ja/DATA_LIBRARY.md#利用者とセッション)。
- LLVM 出力でも SHA-256、HMAC、PBKDF2 を C で計算する。60 万回の PBKDF2 は、約 20 秒から約 0.3 秒になった。
- [Web](stdlib/Web.taut) は属性の値、題名、ボタンのラベルをエスケープする。以前は、利用者の文字列をここに入れるとスクリプトを埋め込めた。
- `tautic test` は要求にヘッダーを付け、応答のヘッダーと本文の一部を確かめられる。

## 第83段階　標準ライブラリと衝突しない名前

- プロジェクトは、標準ライブラリにある名前を、自分の関数、型、モジュール、演算子に付けられる。両方が見えるときは自分の宣言が優先され、ライブラリの側は `List.length` のように書く。[名前の規則](docs/ja/REFERENCE.md#ファイルと名前)。
- 名前の扱いは、どのモジュールを読み込んだかによらない。ライブラリに関数を加えても、既存のプログラムは変わらない。
- `Bool`、`Nat`、`List` など、リテラルや `if` が使う 13 の型は例外。自分で宣言するモジュールは、ライブラリのその部分と一緒には使えない。
- 生成コードは元の名前を使う。ライブラリの同名の関数も含まれるときだけ、プロジェクトの側が `length_own` のようになる。

## 第82段階　データベースを使うプログラムのシナリオテスト

- `tautic test` で、SQLite を使うプログラムを動かせる。本物のライブラリを使うので、SQL の動作は実行時と同じになる。データベースはケースごとに新しく作って消し、手元のファイルには触れない。[使い方](docs/ja/TOOLING.md#入出力のテスト開発版)。
- 開始前の内容を `databases` に、終了後の行を `expectRows` に書く。[サイトの監視](examples/site-watch/README.ja.md)に例がある。

## 第81段階　リダイレクトと接続の使い回し

- [HttpClient](stdlib/HttpClient.taut) は、`redirects` に上限を入れるとリダイレクトをたどる。認証のヘッダーを別のサイトに送らないこと、`https` から `http` に移らないこと、残りの回数が 1 つずつ減ることを証明した。[使い方](docs/ja/DATA_LIBRARY.md#http-のサーバーとクライアント)。
- `httpSendAll` と `HttpPool` は、同じサイトへの要求に接続を使い回す。使い回しの途中で接続が閉じたとき、送り直すのは GET や PUT など、2 回届いても結果が変わらない要求だけとする。

## 第80段階　言語仕様と互換性の案

- [言語仕様](docs/ja/REFERENCE.md)に、字句、構文、演算子の順位、名前の規則、注釈、ディレクティブをまとめた。表と例は、テストで処理系と照合する。
- 後から直すと互換性を壊す挙動を、先に直した。知らない注釈と効かない注釈（`P095`）、引数やパターンの名前の重複（`P096`）、モジュールにない名前の `import`、知らない名前への `#axioms` と `#print` はエラーになる。`import Nat.{add}` は、書いた名前だけを読み込む。
- [1.0 からの互換性の規則](docs/ja/COMPATIBILITY.md)を案として書いた。採用するかどうかと 1.0 の時期は決めていない。
- 次は、案に挙げた「1.0 の前に決めること」を順に片付ける。最初は、プロジェクトと標準ライブラリの名前の衝突。

## 第79段階　HTTPS のサーバー

- [HttpServer](stdlib/HttpServer.taut) の `httpStartTls` に証明書と秘密鍵を渡すと、`https` で要求を受け付ける。Linux の LLVM 出力、JAR、`tautic run` では、手前にプロキシを置かずに外部へ公開できる。[使い方](docs/ja/DATA_LIBRARY.md#http-のサーバーとクライアント)。
- 何も送らない客や TLS を使わない客が、ほかの客を待たせない。サーバーを止めずに証明書を替えられる。

## 第78段階　サーバーの TLS

- `netServeTls` を呼ぶと、待ち受けた接続を TLS で受ける。鍵の取り決めは要求を待つ間に進むので、遅いクライアントがほかを待たせない。証明書は、動かしたまま更新できる。[使い方](docs/ja/EFFECTS.md#tls)。
- Linux の LLVM 出力と JAR で使える。macOS と Windows の LLVM 出力は、まだ `unavailable` を返す。

## 第77段階　関数値の所有権の照合

- 関数値を、保持する値を持つ構築子と、呼び分けの定義に変換し、証明済みの検査器にかける。標準ライブラリと例題の 1,600 個以上の関数が通り、対象外は 387 個から 5 個に減った。[範囲と残り](docs/ja/OWNERSHIP.md#証明していること)
- 検査器が分岐ごとに同じ移動を重ねて数えていたのを直し、証明もそれに合わせた。

## 第76段階　HTTP の要求を同時に送る

- [HttpClient](stdlib/HttpClient.taut) の `httpSendAll` と `httpSendEach` は、上限を決めて複数の要求を同時に送る。プログラムは 1 つのスレッドのままで、接続だけを実行時部品が裏で進める。応答しない相手や TLS の開始に時間のかかる相手が、ほかの要求を待たせない。結果のリストが要求のリストと同じ長さになることを証明した。
- `netDial` と `netDialed` で、自分のプログラムからも多数の接続を同時に開ける。`loopUntil` は、終わるまで繰り返して最後の状態を返す。
- [サイトの監視](examples/site-watch/README.ja.md) は、10 個までのサイトを同時に確認する。

## 第75段階　裏での接続

- ホストへの要求 `Dial` と `Dialed` を加えた。名前の検索、接続、TLS の開始を裏のスレッドが進めるので、プログラムは 1 スレッドのまま、多くの接続を同時に準備できる。答えないサーバーがあっても、ほかの接続は待たない。
- LLVM 出力、JAR、評価器、シミュレーションで同じように動く。
- 次は、これを使って標準ライブラリから複数の HTTP の要求を同時に送れるようにする。

## 第74段階　書くときの不便を減らす

- `ns.map { n => Pair(m => m, n) }` のように関数の中に書いた関数で、引数の型を省ける。これまでは「Undefined identifier 'm'」と報告していた。
- `discriminate`、`contradiction` が、`Some(Up) === Some(Down)` や `[a, 1] === [a, 2]` のように、同じ構築子の内側にある矛盾も見つける。
- 保存する関数の中で `clone` を書いても遅い場合に、E120 が正しい位置を案内する。

## 第73段階　サイトの監視

- [サイトの監視](examples/site-watch/README.ja.md) は、Web サイトを HTTPS で定期的に確認し、SQLite に記録して、変化を Webhook に知らせる。通知を繰り返さず、最後の通知が必ず今の状態を表すことを証明した。
- 書いてみて足りなかったものを加えた。`sleepMillis` は指定した時間だけ待つ。`decodeFieldOr` は省略できる JSON の項目を読み、`decodeOnly` は知らない項目を拒否する。
- `do` を関数の引数の中で使うと、外側で決まるはずの型が決まらずエラーになることがあったのを直した。

## 第72段階　大きなファイルの集計

- `foldFile` は、ファイルを 1 行ずつ処理し、辞書や数値など任意の型の状態に集計する。`AppIO` と `Eff` の両方で使える。[使い方](docs/ja/EFFECTS.md#大きなファイルの集計)。
- LLVM 出力では、2,000 万行（176 MB）の単語を約 1.3 秒、3.4 MB のメモリで数える。

## 第71段階　所有権の検査の健全性

- 移動と借用を明示した実行時のコードについて、検査を通れば二重解放、解放後の使用、漏れが起きないことを Lean で証明した（[OwnedHeap](verification/lean/Tautic/OwnedHeap.lean)）。推論をする検査は信頼せず、その出力を小さな検査器で調べ直す。
- 標準ライブラリと例題のうち、対象になる 1,230 個の関数がすべて通る。Rust と Lean の判定は `verification/verify.sh` で照合する。[範囲と残り](docs/ja/OWNERSHIP.md#証明していること)。
- 次は、関数値と `Rc` をモデルに加える。

## 第70段階　真偽値の配列

- LLVM 出力で、`arrayFill` で作った `Bool` の配列は要素を 1 バイトずつ持つ。引数のない構築子だけの型も、構築子が 256 個までなら同じ。ふるいの時間は約 6 割、メモリは 4 分の 1 になった。
- 型を引数に取る関数の中で作った配列と、`--debug` の配列は、今までどおり 1 要素に 8 バイトを使う。

## 第69段階　実行時のハッシュ計算

- `tautic run`、`tautic test`、JAR で、[Hash](stdlib/Hash.taut) の `sha256`、`hmacSha256`、`pbkdf2Sha256` を Java の機能で計算する。証明の検査では、これまでどおり Tautic の定義を使う。結果が定義と一致することは、テストで確かめる。
- これまで制限時間に間に合わなかった、パスワードを使う PostgreSQL へのログインが、JAR と `tautic run` でも終わる。

## 第68段階　ほかのプログラムの実行

- `runCommand` は、引数、標準入力、環境変数、フォルダー、制限時間を指定してほかのプログラムを実行し、終了コードと出力を返す。シェルは使わない。`Eff` では専用の権限 `Execute` が必要になる。[使い方](docs/ja/EFFECTS.md#ほかのプログラムの実行)。
- シミュレーションと `tautic test` でも、ほかのプログラムの結果を用意し、実行したコマンドを確かめられる。[ReleaseCheck](examples/ReleaseCheck.taut) は、テストが失敗したときに公開しないことを、シミュレーションの中で証明する。
- `f(x).copy(...)` が `f(x)` を項目ごとに計算していたのを、1 回にした。

## 第67段階　既定の出力を LLVM に

- `tautic compile` は、`--backend` を省くと LLVM で実行ファイルを作る。clang 15 以降がないときは、今までどおり C か JAR を選ぶ。[詳細](docs/ja/NATIVE_AND_MODEL_CHECKING.md)。
- 所有権の検査に通らないときは、直す箇所と、検査の要らない出力の選び方を示す。

## 第66段階　HTTPS と PostgreSQL の暗号化

- [HttpClient](stdlib/HttpClient.taut) で `https` のアドレスを使える。[使い方](docs/ja/DATA_LIBRARY.md#http-のサーバーとクライアント)。
- [Postgres](stdlib/Postgres.taut) は、`sslmode=require` で接続を暗号化する。証明書を必ず確かめ、暗号化できなければ接続しない。[使い方](docs/ja/DATA_LIBRARY.md#postgresql)。
- `given` のように Scala の予約語と同じ名前を `case` で使うと JAR を作れない不具合を直した。

## 第65段階　SQLite

- [Sqlite](stdlib/Sqlite.taut) は、ファイルに置いたデータベースを使う。C のライブラリを `foreign` で呼び出し、引数のある文、トランザクション、多数の行の一括登録を扱う。[使い方](docs/ja/DATA_LIBRARY.md#sqlite)。
- 値、行、エラーの型を [Sql](stdlib/Sql.taut) に分け、PostgreSQL と共通にした。
- 同じプログラムを LLVM 出力、JAR、評価器で動かし、結果がそろうことを確かめる。

## 第64段階　コンピューター全体のシミュレーション

- [Simulation](stdlib/Simulation.taut) は、ファイル、時計、環境変数、通信を持つコンピューターを値として表す。サーバーも含めてプログラム全体を中で実行し、結果を `property` で証明できる。[使い方](docs/ja/EFFECTS.md#コンピューター全体のシミュレーション)。
- `effWP` で証明した条件がどのシミュレーションでも成り立つことを、`simulationKeepsOutcome` で証明した。
- `tautic test` で、`Eff` のプログラムと、HTTP の要求と応答を試せる。実際のネットワークには接続しない。[書き方](docs/ja/TOOLING.md#入出力のテスト開発版)。
- 同じプログラムをライブラリと `tautic test` の両方で実行し、結果が一致することをテストで確かめる。
- CI は、Tautic の速さとメモリを同じマシンの Go、Rust と比べ、記録した比より大きく悪くなると失敗する。[上限](benchmarks/README.ja.md)。

## 第63段階　売上サーバー

- [売上サーバー](examples/sales-server/README.ja.md) は、CSV を取り込み、集計を HTTP で返す。ファイルに保存し、起動し直しても続きから動く。配布物の `examples` に入る。
- 店ごとの合計の和が期間内の売上の合計と一致することを、任意のリストと期間について証明した。
- LLVM 出力では、10 万件の売上を約 0.2 秒と約 30 MB で読み込んで起動する。1 回の集計は約 5 ミリ秒。

## 第62段階　TLS

- `netStartTls` は、TCP の接続を途中から暗号化する。LLVM 出力はシステムのライブラリ（OpenSSL、Secure Transport、Schannel）を、JAR と `tautic run` は Java の機能を使う。[使い方](docs/ja/EFFECTS.md#tls)。
- サーバーの証明書を必ず確かめる。検査を止める方法はない。
- 対応しているのはクライアント側だけ。次は、HTTP と PostgreSQL のクライアントで使えるようにする。

## 第61段階　C の関数を呼ぶ

- `foreign` で宣言すると、SQLite のような C のライブラリを呼び出せる。`tautic run`、JAR、LLVM 出力で結果がそろう。[使い方](docs/ja/C_FUNCTIONS.md)と[例](examples/SqliteNotes.taut)。
- プログラムはアドレスを持たない。閉じたポインタの使用は失敗の値になり、終了時に開いているものは自動で閉じる。
- カーネルは変えず、公理も増やさない。
- `match` で、複数の部分を同時に調べる `case` の後に、残りを受ける `case` を書けるようにした。以前は `E071` で拒否された。

## 第60段階　PostgreSQL

- [Postgres](stdlib/Postgres.taut) は、C のライブラリを使わずに PostgreSQL と通信する。引数のある文、トランザクション、多数の行の一括登録を扱う。[使い方](docs/ja/DATA_LIBRARY.md#postgresql)。
- ログインでは、サーバーが本物であることも確かめる。暗号化しない接続でパスワードをそのまま送ることはない。
- 本物の PostgreSQL を起動するテストを、LLVM 出力、JAR、評価器で動かす。

次は TLS。

## 第59段階　証明の検査の省略

- `check`、`run`、`compile` などは、import したファイルで一度通った証明を次から省く。[使い方と条件](docs/ja/TOOLING.md#一度通った証明の省略)。`--strict` と `verify-project` は、すべての証明を毎回検査する。
- 小さなプログラムの 2 回目の検査は、1.9 秒から 1.0 秒になった。

## 第58段階　有理数、数論、線形代数

- [Field](stdlib/Field.taut) は、順序と体の `trait` を定める。[Rational](stdlib/Rational.taut) は分数の商として有理数を作り、順序体であることを証明する。
- [NumberTheory](stdlib/NumberTheory.taut) は、素数が無限にあること、ベズーの等式、ユークリッドの補題、素数の平方根が無理数であることを、公理なしで証明する。
- [LinearAlgebra](stdlib/LinearAlgebra.taut) は、行列の積の結合法則、行列式の積、ケイリー・ハミルトンの定理などを、任意の可換環や体の上で証明する。[一覧](docs/ja/MATHEMATICS.md#数と行列)。
- `omega` は `Nat` の事実を `BigInt` に移して証明する。引き算、`~(a === b)`、積も扱う。`ring` は、展開した式を整列して比べるので、3 次の行列式の積も証明できる。
- `@opaque` を付けた関数の `ensures` を証明できるようにした。以前は、本体を隠してから証明しようとして失敗した。

## 第57段階　HTTP のサーバーとクライアント

- [HttpServer](stdlib/HttpServer.taut) は、1 つのスレッドで多数の接続を扱う。`WebApp` の `handle` 関数を、ネイティブの実行ファイルのサーバーとして動かせる。[使い方](docs/ja/DATA_LIBRARY.md#http-のサーバーとクライアント)と[例](examples/NoteServer.taut)。
- 接続の数、待ち時間、要求の大きさに上限がある。遅いクライアントがいても、ほかの接続は止まらない。
- [HttpClient](stdlib/HttpClient.taut) は、要求を送って応答を読む。

次は TLS。

## 第56段階　TCP の通信

- [Net](stdlib/Net.taut) は、TCP で接続し、待ち受け、バイト列を読み書きする。LLVM 出力、JAR、`tautic run` で動く。[使い方](docs/ja/EFFECTS.md#tcp-の接続)。
- `netReady` を使うと、1 つのプログラムで多数の接続を同時に扱える。例は [EchoServer](examples/EchoServer.taut)。
- `loopIO` を使うと、待ち受けを続けるサーバーも `partial def` なしで書ける。
- LLVM 出力の `Bytes` は連続したメモリになり、ほかに参照がなければその場で伸びる。

次は、この上で HTTP のサーバーを動かす。TLS は未対応。

## 第55段階　多項式と環

- `omega` は、`BigInt` の多項式の等式と、2 つの不等式の積を使う不等式を証明する。カーネルの `ZFarkas` の判定を、項を多項式に展開してから線形に組み合わせる形に広げた。展開で値が変わらないことと、受理した主張が成り立つことは [Lean](verification/lean/Tautic/KernelLinear.lean) で証明した。
- [Ring](stdlib/Ring.taut) は可換環の `trait` を定める。`ring` は、可換環の法則だけから導ける等式を、どの可換環でも証明する。[使い方](docs/ja/MATHEMATICS.md#環と-ring)。

`/` と `%` の性質と、`BigInt` の帰納法はまだない。

## 第54段階　HTTP のメッセージ

- [Http](stdlib/Http.taut) は、HTTP/1.1 の要求と応答をバイト列から読み、バイト列に書く。[使い方](docs/ja/DATA_LIBRARY.md#http)。
- 途中で切れて届く入力、`chunked` の本文、大きさの上限に対応する。読み方があいまいな要求は拒否する。
- [Bytes](stdlib/Bytes.taut) はバイト列の型で、どの出力でもリストとして動く。

## 第53段階　古典論理と商

- [Classical](stdlib/Classical.taut) は、関数の外延性、命題の外延性、選択の 3 つの公理を宣言し、排中律を証明する。[Quotient](stdlib/Quotient.taut) は、その上に商を作る。カーネルは変えていない。[使い方](docs/ja/MATHEMATICS.md#古典論理と商)と[例](examples/ClassicalLogic.taut)。
- `--strict` は今までどおり公理を拒否する。`--classical` を付けると、主張まで一致するこの 3 つだけを許可する。
- 公理の値を計算する `main` は、実行とコンパイルの前にエラーになる。
- `apply` は、補題の型に現れる定義を展開せずに照合する。`cases` は、型引数を省いた式も受け取る。

## 第52段階　日付と時刻

- [Time](stdlib/Time.taut) は、時刻付きの日付、RFC 3339 と HTTP の日付、`1h30m` のような時間の長さを読み書きする。[使い方](docs/ja/DATA_LIBRARY.md#時刻)。
- [Calendar](stdlib/Calendar.taut) に、日数や月数を足す関数と、通し番号から日付を求める関数を加えた。1 年から 9999 年までのすべての日付が `java.time` と一致する。

タイムゾーンの名前は扱わない。

## 第51段階　宇宙多相

- `List[Type]`、型どうしの等式、型の上の `Monoid` や圏のように、型を値として扱える。`Type` に対して書いた定義と `trait` を、そのまま使える。[書き方](docs/ja/LANGUAGE.md#値としての型宇宙)と[例](examples/Universes.taut)。
- 必要な場所でだけ、宇宙を引き上げた写しを作り、カーネルが検査する。カーネルは変えていない。
- `enum`、`case class`、`trait` の宇宙を省くと、収まる最も低い宇宙になる。
- 型を引数に取る関数をデータに入れて呼ぶと、ネイティブコードで引数の数が合わなくなる誤りを直した。

`auto` は、引き上げた宇宙の等式をまだ使えない。Scala と JVM への出力では、高階の型を持つ関数にキャストが必要で、これも残っている。

## 第50段階　正規表現

- [Regex](stdlib/Regex.taut) は、パターンによる検索、置き換え、分割を行う。[使い方](docs/ja/DATA_LIBRARY.md#正規表現)。
- 1 回の検索の時間は、どのパターンでも、文字列の長さとパターンの大きさの積に比例する。
- `regexChecked` のパターンの間違いは、コンパイルエラーになる。
- LLVM 出力は、長い文字列で最後に使った位置を覚える。日本語を含む長い文字列を、添字で順に読んでも遅くならない。

## 第49段階　文字列の符号化、ハッシュ、上限のない読み取り

- [CodePoints](stdlib/CodePoints.taut) は文字列の大小比較、整列、英字の大文字と小文字の変換を、[Encoding](stdlib/Encoding.taut) は UTF-8、16 進、Base64、URL の符号化を扱う。整列の結果が順序どおりに並ぶことを証明した。
- [Json](stdlib/Json.taut) を作り直した。大きさと深さの上限がなくなり、小数、`\u` の文字、エラーの位置に対応した。[使い方](docs/ja/DATA_LIBRARY.md#json)。
- [Hash](stdlib/Hash.taut) は SHA-256、HMAC、CRC-32 を計算する。[Bits](stdlib/Bits.taut) のビット演算は普通の算術で定義し、LLVM 出力だけ機械語の命令に置き換える。カーネルは変えていない。
- `Config`、`CsvTable`、`Web` の 128 個の上限をなくした。`urlDecode` はすべての文字を読み、二重に変換しない。

## 第48段階　標準ライブラリの整列とリスト操作

- [Ordering](stdlib/Ordering.taut) の `listSortBy` は、どの型のリストも n log n 回の比較で整列する。結果が順序どおりに並ぶことと、要素が増減しないことを証明した。[使い方](docs/ja/DATA_LIBRARY.md#整列)。
- `Sequence`、`String`、`Option` に、畳み込み、範囲、分割、行と単語、桁揃えなどの関数を加えた。
- [Division](stdlib/Division.taut) の `divMod` は、割り算の結果を検査してから返す。返った値については、割り算の法則を証明に使える。
- 標準ライブラリの公開関数に `borrow`、`own`、`once` を書いた。`Array`、`Dict` と、格納して 1 回だけ呼ぶ関数の引数は残っている。

カーネルには `/` と `%` の一般の法則がないので、`divMod` が None を返さないことは証明できない。

## 第47段階　型クラス

- `trait` で演算と法則をまとめ、`given` で型ごとの実装を与える。`using` の引数は、呼び出し側で省ける。[書き方](docs/ja/LANGUAGE.md#型クラスtraitgivenusing)と[例](examples/Traits.taut)。
- 省いた引数は処理系が補い、カーネルは普通の引数として検査する。カーネルは変えていない。
- `x.combine(y)` のように、`trait` の演算をメソッドの形で呼べる。
- 前のフィールドを参照するフィールドを `m.left` のように取り出すと、証明の型が合わずに失敗する誤りを直した。

ネイティブコードは `trait` の値を使うたびに複製する。型ごとに関数を特殊化して複製をなくすことが残っている。

## 第46段階　入れ子と相互の帰納型

- `List[Rose[A]]` のように、自身を別の型の中に持つ型と、`mutual` の中で互いに参照する `enum` と `case class` を定義できる。[書き方](docs/ja/LANGUAGE.md#入れ子と相互の型)と[例](examples/NestedTypes.taut)。
- 型ごとの関数と証明を `mutual` に書くと、カーネルが再帰と帰納法を検査する。`folder.items` のような射影も、小さい部分として渡せる。
- 正性の判定と、型の組の上の再帰が止まることを Lean で証明した。[検証の範囲](docs/ja/KERNEL_VERIFICATION.md#入れ子と相互の帰納型)。
- `mutual` の中の `requires` と `ensures` は、これまで検査されずに無視されていた。今はエラーになる。

`children.map(size)` のような呼び出しと、リストの要素についての仮定を作る `induction` は、まだない。

## 第45段階　公開関数の渡し方

- 引数の前に `borrow`、`own`、`once` と書くと、値の渡し方が関数の約束になる。本体を変えても、約束を守る限り呼び出し側は通る。[規則](docs/ja/OWNERSHIP.md)。
- `tautic own --api` は、渡し方を書いていない公開の引数を報告する。
- 引数の前の `own` と `borrow` は、`takes` か `observes` の引数がある関数を除いて、この約束を表すようになった。`move` と `release` を使う従来の規則には、`@owned` と `@borrowed` を付ける。

コールバック自身の引数の渡し方は、まだ書けない。標準ライブラリの公開関数にも、まだ書いていない。

## 第44段階　パッケージ

- 別の Git リポジトリのライブラリを使えるようにした。`tautic add` が依存を `tautic.toml` に書き、`tautic.lock` がコミットとファイルの SHA-256 を固定する。[使い方](docs/ja/TOOLING.md)。
- パッケージごとに名前を分けた。プロジェクトや別のパッケージに同じ名前があっても衝突しない。[規則](docs/ja/LANGUAGE.md#パッケージ)。
- `import Module as M` で、`M.Box(...)` や `M.Color.Blue` のように構築子も書けるようにした。
- JavaScript と TypeScript への抽出で、引数のない定義が呼ばれず、2 引数の関数を値として渡すと誤った結果になる不具合を直した。

中央のレジストリと検索はない。プロジェクト自身の公開名は、読み込んだ標準ライブラリの公開名と今も衝突する。ダウンロードしたパッケージの中のファイルをエディタで開いたとき、そのパッケージ自身の依存は解決されない。

## 第43段階　配列と辞書

- 標準ライブラリに `Array` と `Dict` を加えた。定義はリストで書き、読み書きの性質を証明した。LLVM 出力では、連続したメモリとハッシュ表に置き換え、その場で書き換える。カーネルは変えていない。[使い方](docs/ja/DATA_LIBRARY.md)。
- `Nat` の四則と比較は、LLVM 出力では 1 命令程度になった。`natToBigInt` と `bigIntToNat` を加えた。
- `strSplit` が 128 個で打ち切る制限をなくした。
- `f(if (c) n else n + 1)` のような引数を持つループが、LLVM 出力でスタックを使い続ける不具合を直した。

置き換えた実装と定義の一致は、乱数の操作で照合しただけで、証明していない。文字列の大小比較はカーネルに演算がないため、まだない。

### 並行処理と可変配列で次に検証すること

- 入力順で処理する場合と完了順で処理する場合の遅延を測り、どの集計に完了順を許すかを決める。
- 実行中に生成された群にも親の上限を引き継ぎ、複数階層で動的に配分する。
- 可変配列の要素型を一般化し、配列を使う処理の静的な範囲検査を進める。

### 第6〜第8段階の実装と検査（2026年12月13日）

[ParallelRead.taut](examples/ParallelRead.taut) が最初の実装例。片側だけ成功しても出力しない。3 実行系で順序、空ファイル、不正なバイト列、片側の欠損を確認した。入れ子のリストパターンで同じ構築子のフィールド名が衝突し、右のパスを二度渡す問題も修正した。引数から出力までが仮想実行の証明対象になっている。

[ScopeSuite](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/ScopeSuite.scala) で不正な計画と権限の拒否、子処理の重なり、失敗・割り込み時の終了待ちを検査した。モデル検査は 27 状態・216 遷移を全探索し、正常終了と中止の両方に到達した。Linux での追加試験（のちに廃止）は両方の子を同期点まで進め、300 回の合流後に毎回ファイル記述子数が元に戻ることを確認した。

`verify-project . --strict` は全 55 ファイルで合格。`sbt test` は 174 件中 173 件が通り、既存のプロセス間競合試験が 30 秒でタイムアウトした。制限やコードは変更せず、`sbt "testOnly tautic.backend.StreamAndConcurrencySuite"` で再実行すると全 5 件が通った。該当試験の再実行は 11.9 秒だった。

## これまでのロードマップ

## 第1段階　有限状態の全探索

**問い**　既定の深さ 5 では見えない不具合や、同じ状態に戻る遷移を検出できるか。

- 引数なし、Bool、値を持たない列挙型の操作を全列挙し、新しい到達状態がなくなるまで幅優先探索する。
- 全探索を要求したとき、引数のサンプリング、状態数の上限、判定不能な命題による調べ残しを合格扱いしない。
- ソース、CLI、RPC で同じ判定を得る。深さ 6 以降の最短反例、循環、上限超過、目標への到達と未到達を回帰テストにする。

完了条件は、検査した範囲を結果から読み取れ、列挙できる有限モデルで状態数・遷移数・反例が手計算と一致すること。

## 第2段階　失敗しても再開できる CLI

**問い**　書き込みの途中で失敗したとき、最後に確定した進捗から再開できるか。

- 通常の書き込みを残し、同一ディレクトリでの一時ファイル作成と原子的な置換を一つの操作として提供する。原子的に置換できなければ失敗を返す。
- 権限を型で制限し、成功と拒否の両方を仮想実行と `effWP` で扱う。進捗の範囲を証明し、別プロセスで読み直しても進められる例を作る。
- インタープリタ、JVM、C で実行する。正常な置換、不正な保存値、置換失敗、後始末を確認する。

完了条件は、第1段階の全探索と組み合わせた実行例があり、失敗時に成功を通知せず、既存データを壊さないケースを実際のファイルでも確認できること。対象は単一の書き手とローカルファイル。停電後の永続性と競合解決は別に扱う。

## 第3段階　実行環境が変わっても計算結果を保つ

当初、C 版の `BigInt` は 64 ビットで、文字列の添字はバイト単位だった。範囲外の整数を暗黙に丸めたり、文字の途中を切り出したりすると、保存した値が証明の前提から外れる。まず境界値の差分テストを作り、表現できない場合は明示的にエラーを返す。次に任意精度の整数と Unicode の添字規則をそろえる。

完了条件は、64 ビット境界の前後、負数の除算・剰余、日本語、補助文字、空文字を含む共通の入力で、3 実行系の結果とエラーが仕様に一致すること。

## 第4段階　長時間の入出力と資源管理

第3段階で決めた値表現に合わせ、C 版のクロージャと文字列の生存期間を管理する。ファイル全体を読み込まずに処理できるストリーム操作と、成功・失敗の両方で資源を閉じる規則を導入する。

完了条件は、同じ処理を 1 万回と 10 万回繰り返して最大メモリと処理時間を記録し、使用中のデータ量が一定なら未解放メモリやファイル数が反復回数に比例して増えないこと。途中で失敗させるテストも含める。

## 第5段階　並行処理と競合の検証

第1段階の探索器で、二つの処理が同じ状態を読み書きする順序を列挙する。第2段階のファイル置換だけでは防げない更新の消失を再現し、世代番号による競合検出と再試行を設計する。キャンセル時の資源解放には第4段階の規則を使う。

完了条件は、対策前の反例を再生でき、対策後は同じ有限モデルで更新の消失がなく、実際の二つの書き手による競合試験で両方の結果を説明できること。

## 進捗の記録

実装を進めるたびに、完了した条件、再現コマンド、残る制約をここに記録する。テストの基準は `sbt test`、全体の公理検査は `sbt "run verify-project . --strict"` とする。新しい標準ライブラリと実行例には `--total` も適用する。既存の `AdvancedRecursion.taut` は意図的に部分関数を含む。

### 第1〜第5段階の検証結果（2026年12月13日）

Windows で `sbt test` の全 168 件が通り、`verify-project . --strict` は全 52 ファイルで合格した。`stdlib/Effect.taut`、`examples/VerifiedCheckpoint.taut`、`examples/StreamSum.taut`、`examples/ConcurrentCounter.taut` はそれぞれ `check` に `--strict --total` を指定して、公理と部分関数を使っていないことも確認した。

### 2026年12月13日　全探索と進捗の保存

[VerifiedCheckpoint.taut](examples/VerifiedCheckpoint.taut) で 0 から 8 まで進む処理を実装した。8 で再実行しても 8 にとどまる。保存に成功したときだけ進捗を出力する。

- **証明**　`saveNextValid` は、正しい進捗を渡した場合に、保存成功時の戻り値が 0 から 8 に収まり、失敗時には指定のエラーを返すことを示す。仮想実行では `writeRejected` で、拒否されたときのファイルと出力が変化しないことも確かめた。
- **全探索**　`oneStep` は全 9 状態・9 遷移で成立した。完了への最短経路は 8 手。[探索器のテスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/verify/ModelCheckerSuite.scala)には、別の 9 状態・54 遷移のモデルと、深さ 6 で初めて破れる性質も含めた。`--exhaustive` でも状態数の上限は既定で 200。新しい状態を調べきれない場合は `inconclusive` を返す。
- **実行**　[保存のテスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/CheckpointSuite.scala)で再開、不正値の拒否、置換失敗時の後始末を確認した。Windows で既存ファイルの置換をロックで阻むと、インタープリタ、JVM、C のすべてが成功を表示せずに終了し、元の値 2 が残った。解除後は 3 に進んだ。WSL の Ubuntu でも生成した C を GCC でビルドし、再開、NUL を含む入力の拒否、置換失敗を確認した。

PowerShell で以下を実行すると、全探索の結果が `coverage=exhaustive` になり、続く 2 回の起動で `Stage 0/8`、`Stage 1/8` と表示される。`reset` は指定先を上書きするため、ここでは毎回新しいパスを使う。

```powershell
.\bin\tautic.cmd model-check examples\VerifiedCheckpoint.taut Progress --mode step --predicate oneStep --exhaustive --json
.\bin\tautic.cmd compile examples\VerifiedCheckpoint.taut --strict --backend jvm -o target\checkpoint.jar
$file = Join-Path target ([guid]::NewGuid().ToString() + ".stage")
java -jar target\checkpoint.jar $file reset
java -jar target\checkpoint.jar $file
```

### 第3段階　実行系の一致

Windows で比較した。C 版は当初、`9223372036854775808z` を負の数に変換していた。範囲を超えると停止する暫定措置を経て、現在は 64 ビットに収まる値を直接保持し、大きな値だけを多倍長で計算する。整数演算（のちに廃止）は標準 C のみで動く。加減算は桁数に比例し、筆算による乗除算は最大桁数の二乗に比例する。

| 式 | 変更前のインタープリタ・JVM | 変更前の C | 現在の 3 実行系 |
| --- | ---: | ---: | ---: |
| `9223372036854775808z` | 9223372036854775808 | -9223372036854775808 | 9223372036854775808 |
| `(0z - 7z) / 3z` | -2 | -2 | -2 |
| `strLen("")` | 0 | 0 | 0 |
| `strLen("あ😀")` | 3 | 7 | 2 |
| `strIndexOf("あ😀x", "x")` | 3 | 7 | 2 |

長さ・検索・切り出しの単位は Unicode コードポイントとした。以前の UTF-16 やバイト単位の添字を保存している場合は再計算が必要になる。[実行系の仕様](docs/ja/NATIVE_AND_MODEL_CHECKING.md)と[差分テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/NativeIntegerSuite.scala)に、負数とゼロの除算・剰余、空文字、補助文字も含めた。別途、Linux で境界値と最大 1,000 ビットの整数を含む 2,121 組について C の加減乗除、剰余 2 種類、比較を Python の整数演算と照合し、全件一致した。

### 第4段階　ストリームと資源の解放

[StreamSum.taut](examples/StreamSum.taut) は `foldLines` で各行を加算する。途中で不正な行に出会うと読み取りを中止し、合計は出力しない。実行系は正常終了・中止・読み取り失敗のいずれでもファイルを閉じる。仮想実行の既定の上限は 128 行で、`simulateBounded` で変更できる。実ファイルにこの上限はない。

C のメモリ管理（のちに廃止）では、副作用の処理前と行ごとのコールバックの前に、現在の処理・引数・累積値を起点に生存中の値をたどる。処理中の行と累積値が大きくなれば、その分のメモリが必要になる。純粋計算の途中では回収しない。

WSL の Ubuntu 22.04、Ryzen 7 8700G、GCC 11.4.0、`-O2 -std=c11` で測定した。各条件 5 回のうち時間はプロセス起動込みの中央値、メモリは最大値。前半は 1 ファイルを通して読み、後半は計測用の C で同じ `foldLines` を毎回開閉して反復した。各行の値は 1。中止のときは指定行数の後に不正な行を追加した。

| 正常な行数 × 開閉回数 | 結果 | 時間 (ms) | 最大 RSS (KiB) | 管理ヒープ最大 (B) |
| --- | --- | ---: | ---: | ---: |
| 10,000 × 1 | 成功 | 9.91 | 1,984 | 266,142 |
| 10,000 × 1 | 中止 | 8.70 | 1,988 | 266,142 |
| 100,000 × 1 | 成功 | 33.16 | 1,984 | 266,142 |
| 100,000 × 1 | 中止 | 32.98 | 1,988 | 266,142 |
| 1 × 10,000 | 成功 | 82.02 | 1,988 | 265,996 |
| 1 × 10,000 | 中止 | 90.64 | 1,988 | 266,051 |
| 1 × 100,000 | 成功 | 848.27 | 1,988 | 265,996 |
| 1 × 100,000 | 中止 | 940.67 | 1,988 | 266,051 |

全条件で最終回収後の管理ヒープは 0 B、起動時からのファイル記述子の増分は 0 だった。管理ヒープにはランタイムの一時バッファや C 標準ライブラリの確保分を含めていない。Linux 上での追加試験では AddressSanitizer と UndefinedBehaviorSanitizer を有効にして、10 万行の正常終了、途中の中止、不正な UTF-8、整数演算、二つの書き手による更新を実行し、診断は出なかった。

### 第5段階　二つの書き手の競合

[ConcurrentCounter.taut](examples/ConcurrentCounter.taut) の `Writers` は、書き手 A と B がそれぞれ 1 回だけ加算するモデル。両方式を同じ状態と操作で比較する。

- 無条件に置換する場合、最短反例は `start(false) → readA → readB → saveA → saveB`。どちらも 0 を読み、どちらも 1 を保存してしまう。
- `compareReplace` は共有ロックを取得し、読んだ世代と現在の内容が同じ場合にだけ置換する。競合した側は読み直して再計算する。全 24 状態・144 遷移で `safePreserved` が成立し、世代 2 への到達も確かめた。
- 同じスナップショット 0 を二つの実プロセスに渡すと、Windows の C 同士・JVM 同士・C と JVM でいずれも `Committed 1` と `Retried 2` が 1 回ずつ出力され、最終値は 2 になった。さらに Windows で外部からロックを保持したところ、C と JVM の両プロセスが待機して値は 0 のままになり、解放後に 2 になった。Linux の C 同士でも 15 組で確認した。

協調する書き手が同じパスを使い、世代番号を再利用しないことが前提。ロックファイルは意図的に残し、ハンドルを閉じてロックを解放する。この検査は電源断、任意個の書き手、公平性、処理の終了を保証しない。[副作用の仕様](docs/ja/EFFECTS.md)と[回帰テスト](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/StreamAndConcurrencySuite.scala)を参照。

### 再現手順

C コンパイラを PATH に置いて実行する。メモリ計測（のちに廃止）と追加試験（のちに廃止）には Linux の GCC と Python 3.10 以上を使う。以下の最後のコマンドは意図的に更新消失の反例を返す。

```powershell
sbt "testOnly tautic.backend.NativeIntegerSuite tautic.backend.StreamAndConcurrencySuite"
.\bin\tautic.cmd check stdlib\Effect.taut --strict --total
.\bin\tautic.cmd check examples\StreamSum.taut --strict --total
.\bin\tautic.cmd check examples\ConcurrentCounter.taut --strict --total
.\bin\tautic.cmd compile examples\StreamSum.taut --strict --backend c -o target\streamsum.c
.\bin\tautic.cmd compile examples\ConcurrentCounter.taut --strict --backend c -o target\counter.c
wsl -d Ubuntu -- python3 scripts/measure_stream.py target/streamsum.c
wsl -d Ubuntu -- python3 scripts/check_native.py
.\bin\tautic.cmd model-check examples\ConcurrentCounter.taut Writers --mode always --predicate safePreserved --exhaustive --json
.\bin\tautic.cmd model-check examples\ConcurrentCounter.taut Writers --mode always --predicate unsafePreserved --exhaustive --json
```
