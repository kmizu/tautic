(() => {
  const CHAPTERS = [
    { num: "01", file: "TUTORIAL.md", group: "manual", title: { en: "Beginner's Tour (15 Minutes)", ja: "Tautic 入門ツアー（最初の 15 分）" }, desc: { en: "Friendly hands-on tour: BigInt, String, |>, case class, = verify, E090 counterexamples, @ground contracts, machine PiggyBank, and tautic run / serve-machine.", ja: "初めての方のための実践ツアー：BigInt・String・|>・case class・= verify・E090 反例・@ground 契約・machine PiggyBank・tautic run / serve-machine。" } },
    { num: "02", file: "GETTING_STARTED.md", group: "manual", title: { en: "Getting Started & Studio", ja: "はじめに・環境構築" }, desc: { en: "Setup, fast CLI launchers, Tautic Studio, first definitions, proofs, and 5-language extraction.", ja: "環境構築、高速 CLI、Studio の起動、最初の定義・検証・5 言語コード抽出。" } },
    { num: "03", file: "PROOFS_FOR_PROGRAMMERS.md", group: "manual", title: { en: "Proofs, Tactics & Ordinary Code", ja: "証明・タクティクと通常コードの関係" }, desc: { en: "Side-by-side function vs. tactic proofs, tactic-to-code map, and how proofs connect to runnable programs.", ja: "通常の関数とタクティクの見比べ、タクティク構文対応表、本番コードへの具体的な効き方。" } },
    { num: "04", file: "LANGUAGE.md", group: "manual", title: { en: "Language Guide", ja: "言語ガイド" }, desc: { en: "Scala 3 brace syntax, enum, case class, mutual, termination_by, partial def, calc, and tactics.", ja: "Scala 3 ブレース構文、enum、case class、mutual、termination_by、partial def、calc、タクティク一覧。" } },
    { num: "05", file: "TACTICS_COOKBOOK.md", group: "manual", title: { en: "Tactic Cookbook", ja: "タクティク・クックブック" }, desc: { en: "Tactic recipes organized by goal shape, programming equivalents, rewriting, cases, and induction.", ja: "ゴールの形・通常コード対応から引くタクティク集、書き換え、ケース分割、帰納法。" } },
    { num: "06", file: "CONTRACTS.md", group: "manual", title: { en: "Contracts, Refinements & Machine Ints", ja: "契約・篩型・マシン整数" }, desc: { en: "Design-by-Contract (requires/ensures), inline assert, refinement types { x: T | P(x) }, Int32/Int64/UInt32/UInt64, Int, and Map.", ja: "requires/ensures 契約、インライン assert、篩型 { x: T | P(x) }、Int32/Int64/UInt32/UInt64、Int、Map。" } },
    { num: "07", file: "EFFECTS.md", group: "manual", title: { en: "Additive Algebraic Effects (T + E!)", ja: "加算的代数的エフェクト（T + E!）" }, desc: { en: "Additive effect rows T + (Console, FileSys)!, least-privilege safety, liftEff, handleFail, MemFS verification, and tautic run.", ja: "T + (Console, FileSys)! 構文、最小権限保証、liftEff、handleFail、MemFS 仮想 FS 検証、tautic run 実実行。" } },
    { num: "08", file: "WEB_APPS.md", group: "manual", title: { en: "Verified Web Apps & Temporal Logic", ja: "検証済み Web アプリと時相論理" }, desc: { en: "Stateful HTTP WebApp[S], HTML builder, LTL (Always/Eventually/Until/Next), universal safety proofs, and live tautic serve-web.", ja: "状態遷移 WebApp[S]、HTML ビルダー、線形時相論理（Always/Eventually/Until/Next）、全セッション安全性証明、tautic serve-web。" } },
    { num: "09", file: "EXTRACTION.md", group: "manual", title: { en: "Verified Code Extraction", ja: "検証済みコード抽出" }, desc: { en: "Prop erasure rules, Scala 3 / TypeScript / JavaScript / Haskell / OCaml output, and --strict / --total gates.", ja: "Prop 消去規則、Scala 3 / TypeScript / JavaScript / Haskell / OCaml 出力、--strict / --total 検証ゲート。" } },
    { num: "10", file: "IO_VERIFICATION.md", group: "manual", title: { en: "Verifying Effectful & IO Programs", ja: "IO・副作用プログラムの形式検証" }, desc: { en: "Zero-axiom Free Monad IO/Eff trees, do-notation, trace semantics, HoareIO invariants, and native runtime runners.", ja: "公理 0 の Free モナド IO/Eff 木、do 構文、トレース意味論、HoareIO 不変条件、各言語の実ランタイム接続。" } },
    { num: "11", file: "TOOLING.md", group: "manual", title: { en: "CLI, Project Workflow, LSP & CI/CD", ja: "実用 CLI・プロジェクト管理・LSP・CI/CD" }, desc: { en: "Fast launchers, tautic init/build/watch/synth/serve-machine, tautic.toml, built-in LSP server, SARIF/JUnit CI reports, and tautic doc.", ja: "高速ランチャー、tautic init/build/watch/synth/serve-machine、tautic.toml、内蔵 LSP サーバ、SARIF/JUnit 出力、tautic doc。" } },
    { num: "12", file: "TROUBLESHOOTING.md", group: "manual", title: { en: "Kernel & Type Error Guide", ja: "カーネル・型エラー解決ガイド" }, desc: { en: "Causes and fixes for E090, E091, K005, K006, K020, K025, K026, K030, K031, T010, and T015.", ja: "E090 / E091 / K005 / K006 / K020 / K025 / K026 / K030 / K031 / T010 / T015 の原因と修正例。" } },
    { num: "13", file: "COC_CIC.md", group: "internals", title: { en: "CoC & CIC: Inside the Program Verifier", ja: "CoC / CIC 入門：プログラム検証器の正体" }, desc: { en: "Curry-Howard, Lambda Cube, Pi types, inductive motives, NbE conversion, the 12 core Term nodes, and why each soundness guard blocks a paradox.", ja: "カリー＝ハワード対応、ラムダキューブ、依存積 Pi、帰納型と motive、NbE 変換規則、たった 12 種のコア Term、各健全性検査とパラドックスの関係。" } },
    { num: "14", file: "KERNEL.md", group: "internals", title: { en: "Trusted Kernel Architecture", ja: "信頼カーネルのアーキテクチャ" }, desc: { en: "Universe stratification, strict positivity, termination, and subsingleton elimination.", ja: "宇宙階層、厳密正性、停止性検査、subsingleton 除去、公理追跡。" } },
    { num: "15", file: "AI_NATIVE.md", group: "internals", title: { en: "AI-Native Verification Language", ja: "AI ネイティブ検証言語設計" }, desc: { en: "@ground contracts, CounterexampleFinder E090, #refute, SpecRetriever, verify { ... }, machine systems, tautic synth --write, and serve-machine.", ja: "@ground 契約、CounterexampleFinder E090、#refute、SpecRetriever、verify { ... }、第一級 machine 状態機械、tautic synth --write、serve-machine。" } },
    { num: "16", file: "AI_AGENT_GUIDE.md", group: "internals", title: { en: "AI Agent Guide", ja: "AI エージェント連携ガイド" }, desc: { en: "Using the NDJSON server for LLM proof synthesis, MCTS, and CLI verification.", ja: "NDJSON サーバによる LLM 証明合成、木探索、CLI 自動検証ワークフロー。" } },
    { num: "17", file: "AI_PROTOCOL.md", group: "internals", title: { en: "JSON-RPC Protocol Reference", ja: "JSON-RPC プロトコル仕様" }, desc: { en: "Method reference for proveGoal, step, batchStep, falsify, autoVerify, diagnose, eval, findSpecs, synthHoles, modelCheck, and extract.", ja: "proveGoal / step / batchStep / falsify / autoVerify / diagnose / eval / findSpecs / synthHoles / modelCheck / extract の仕様一覧。" } },
    { num: "18", file: "NATIVE_AND_MODEL_CHECKING.md", group: "manual", title: { en: "Native Compilation, Model Checking & SInt16/32/64", ja: "直接コンパイル・内蔵モデル検査・固定幅整数" }, desc: { en: "Zero-extract tautic compile (C11 native / JDK 25 JAR), built-in BFS #model_check, SInt8/16/32/64, and Math/Set/Csv/Cli stdlib.", ja: "extract 不要の tautic compile（C11 ネイティブ / JDK 25 JAR）、内蔵 BFS #model_check、SInt8/16/32/64、Math/Set/Csv/Cli 標準ライブラリ。" } },
    { num: "19", file: "EDITORS.md", group: "manual", title: { en: "Zed and VS Code", ja: "Zed と VS Code" }, desc: { en: "Install the extensions and connect to tautic lsp.", ja: "拡張の導入と tautic lsp の接続確認。" } },
    { num: "20", file: "MATHEMATICS.md", group: "manual", title: { en: "Mathematical proofs for Lean users", ja: "Lean ユーザーのための数学の証明" }, desc: { en: "Finite sums, divisibility, Lawvere’s fixed-point theorem and Cantor’s diagonal argument.", ja: "有限和と整除性、Lawvere の不動点定理、カントールの対角線論法。" } },
    { num: "21", file: "OWNERSHIP.md", group: "manual", title: { en: "Ownership of run-time values", ja: "実行時の値の所有権" }, desc: { en: "Moves, borrows, clones and functions that run once, checked with tautic own.", ja: "移動・借用・複製と、1 回だけ呼べる関数を tautic own で検査する。" } },
    { num: "22", file: "DATA_LIBRARY.md", group: "manual", title: { en: "Data library", ja: "実用データ処理の標準ライブラリ" }, desc: { en: "CSV reports, JSON decoding, dates and exact decimals.", ja: "CSV の集計、JSON の読み取り、日付、誤差のない小数。" } },
    { num: "23", file: "EXAMPLES.md", group: "manual", title: { en: "Examples by topic", ja: "目的別のサンプル" }, desc: { en: "Every program in the examples directory, from first proofs to parallel tasks and web applications.", ja: "最初の証明から並行処理、Web アプリまで、examples にあるすべてのプログラム。" } },
    { num: "24", file: "DEVELOPMENT.md", group: "internals", title: { en: "Working on Tautic itself", ja: "Tautic 本体の開発" }, desc: { en: "Building from source, tests, the directories of the repository, benchmarks and the roadmap.", ja: "ソースからのビルド、テスト、ディレクトリ構成、速度比較、ロードマップ。" } },
    { num: "25", file: "TACTIC_SEMANTICS.md", group: "internals", title: { en: "Operational Semantics of Tactics", ja: "タクティクの操作的意味論" }, desc: { en: "Proof states, moves, the machine that runs tactics, and the rules of unification.", ja: "証明の状態、手、タクティクを動かす機械、単一化の規則。" } },
    { num: "26", file: "C_FUNCTIONS.md", group: "manual", title: { en: "Calling C functions", ja: "C の関数を呼ぶ" }, desc: { en: "Use C libraries such as SQLite, with pointers that cannot be used after they are closed.", ja: "SQLite などの C のライブラリを使う。閉じたポインタを誤って使うことはない。" } },
    { num: "27", file: "REFERENCE.md", group: "manual", title: { en: "Language Specification", ja: "言語仕様" }, desc: { en: "Lexical structure, grammar, operator levels, names, annotations and directives.", ja: "字句、構文、演算子の順位、名前の規則、注釈、ディレクティブ。" } },
    { num: "28", file: "COMPATIBILITY.md", group: "manual", title: { en: "Compatibility", ja: "互換性" }, desc: { en: "Proposed rules for version 1.0, and what changed in earlier versions.", ja: "1.0 からの規則の案と、以前の版からの変更。" } }
  ];

  const STDLIB_MODULES = [
    { mod: "stdlib/Foreign.taut", en: "Calls functions of C libraries that a program declares with foreign", ja: "foreign で宣言した C のライブラリの関数を呼ぶ" },
    { mod: "stdlib/Rc.taut", en: "Shared immutable values for ownership checking", ja: "所有権の検査で使う、共有する不変の値" },
    { mod: "stdlib/Algebra.taut", en: "Monoids, groups, rings and fields with cancellation and inverse laws", ja: "モノイド・群・環・体と消去則・逆元の法則" },
    { mod: "stdlib/Diagonal.taut", en: "Lawvere’s fixed-point theorem and Cantor’s diagonal argument", ja: "Lawvere の不動点定理とカントールの対角線論法" },
    { mod: "stdlib/FiniteSum.taut", en: "Finite sums, telescoping, powers and triangular numbers", ja: "有限和、望遠和、べき乗和と三角数" },
    { mod: "stdlib/Divisibility.taut", en: "Divisibility of natural numbers and linear combinations", ja: "自然数の整除性と線形結合" },
    { mod: "stdlib/Prelude.taut", en: "Core logic (Prop, Eq, And, Or, Not, Exists, Subset, Pair, Bool, Either)", ja: "基本論理（Prop, Eq, And, Or, Not, Exists, Subset, Pair, Bool, Either）" },
    { mod: "stdlib/BigUInt.taut", en: "Integers from 0 up, of any size: +, *, -, comparison, commutative semiring & order laws", ja: "負にならない任意の大きさの整数、加算・乗算・減算、比較演算、可換半環と順序の諸性質" },
    { mod: "stdlib/Int.taut", en: "Canonical signed integers (no -0), arithmetic, and 0-axiom group/ring properties", ja: "一意表現の符号付き整数（-0 なし）、四則演算、公理 0 の代数性質" },
    { mod: "stdlib/MachineInt.taut", en: "0-axiom SInt8/SInt16/SInt32/SInt64 & UInt8/UInt16/UInt32/UInt64 over kernel BigInt (overflow-free, checked, saturating, wrapping, widening/narrowing)", ja: "公理 0 の SInt8/SInt16/SInt32/SInt64 および UInt8/UInt16/UInt32/UInt64（オーバーフロー禁止・Checked・飽和・ラップアラウンド・幅変換）" },
    { mod: "stdlib/Math.taut", en: "0-axiom verified integer math (absBigInt, minBigInt, maxBigInt, clampBigInt, signBigInt, powBigInt, isEvenBigInt) with order & bound specifications", ja: "公理 0 の整数数学ユーティリティ（absBigInt, minBigInt, maxBigInt, clampBigInt, signBigInt, powBigInt, isEvenBigInt）と順序・範囲性質" },
    { mod: "stdlib/Set.taut", en: "0-axiom finite StrSet (empty, contains, insert, remove, union, size) with verified membership & size laws", ja: "公理 0 の有限集合 StrSet（empty, contains, insert, remove, union, size）と所属・サイズ性質" },
    { mod: "stdlib/Csv.taut", en: "0-axiom practical CSV row/document parser and encoder", ja: "公理 0 の実用 CSV パーサ＆エンコーダ" },
    { mod: "stdlib/Cli.taut", en: "0-axiom CLI argument parser (--flag, --key=val, positionals) for standalone Tautic apps", ja: "公理 0 の CLI 引数パーサ（--flag, --key=val, 位置引数）" },
    { mod: "stdlib/String.taut", en: "0-axiom String utilities (parseBigInt, strJoin, strRepeat, strLen, strSlice, strContains)", ja: "公理 0 の文字列ユーティリティ（parseBigInt, strJoin, strRepeat, strLen, strSlice, strContains）" },
    { mod: "stdlib/AppIO.taut", en: "0-axiom runnable console & file AppIO (printLine, readLine, readFile, writeFile, getArgs) with pure trace semantics", ja: "公理 0 の実用コンソール＆ファイル AppIO（printLine, readLine, readFile, writeFile, getArgs）と純粋トレース意味論" },
    { mod: "stdlib/Effect.taut", en: "0-axiom additive algebraic effects T + (Console, FileSys, Args, Fail)!, liftEff, handleFail, and MemFS verification", ja: "公理 0 の加算的代数的エフェクト T + (Console, FileSys, Args, Fail)!、liftEff、handleFail、MemFS 検証" },
    { mod: "stdlib/Web.taut", en: "0-axiom HTTP types, composable HTML AST builder, and stateful WebApp[S] served live via tautic serve-web", ja: "公理 0 の HTTP 型、HTML ビルダー、tautic serve-web で実稼働する状態遷移 WebApp[S]" },
    { mod: "stdlib/Temporal.taut", en: "0-axiom Linear Temporal Logic (Always, Eventually, Until, Next) and universal safetyAlways / responseSafety properties", ja: "公理 0 の線形時相論理（Always / Eventually / Until / Next）と全セッション安全性性質 safetyAlways / responseSafety" },
    { mod: "stdlib/Verify.taut", en: "0-axiom loop & collection verification combinators (foldLeft, ForallList, foldInvariant, sumBigIntNonNeg, forallListMap/Filter)", ja: "公理 0 のループ・コレクション検証コンビネータ（foldLeft / ForallList / foldInvariant / sumBigIntNonNeg / forallListMap・Filter）" },
    { mod: "stdlib/Result.taut", en: "0-axiom Result[E, A] error handling with verified Functor & Monad laws", ja: "公理 0 の Result[E, A] エラー処理と検証済みファンクタ則・モナド則" },
    { mod: "stdlib/StrMap.taut", en: "0-axiom String-keyed map with McCarthy select-update specifications", ja: "公理 0 の String キーマップ（StrMap）と McCarthy 選択・更新則" },
    { mod: "stdlib/Json.taut", en: "0-axiom total JSON AST, RFC 8259 encoder, field accessors, and structural parser", ja: "公理 0 の全計算 JSON AST・RFC 8259 エンコーダ・アクセサ・構造パーサ" },
    { mod: "stdlib/Map.taut", en: "Key-value Map with 0-axiom McCarthy select-update and removal properties", ja: "公理 0 の選択・更新・削除法則を備えたキーバリューマップ Map" },
    { mod: "stdlib/List.taut", en: "Polymorphic lists, append, reverse, map, length, reverseReverse, mapFusion", ja: "多相リスト、append / reverse / map / length、reverseReverse、mapFusion" },
    { mod: "stdlib/Vec.taut", en: "Length-indexed dependent vectors and total vecHead without Option", ja: "長さ添字付き依存ベクタ、Option 不要の全関数 vecHead" },
    { mod: "stdlib/Tree.taut", en: "Binary trees, mirror, size, and dual-IH structural induction proofs", ja: "二分木、mirror / size、複数の帰納法仮定を用いる構造的帰納法証明" },
    { mod: "stdlib/Option.taut", en: "Verified Option functor and monad laws", ja: "Option 型のファンクタ則・モナド則の証明" },
    { mod: "stdlib/Queue.taut", en: "Amortized two-stack functional queue with FIFO specification proofs", ja: "2 スタック関数型キューと FIFO 仕様の正当性証明" },
    { mod: "stdlib/Sorting.taut", en: "Insertion sort with Sorted, element-count permutation, and length proofs", ja: "挿入ソートの整列性（Sorted）・多重集合置換・長さ保存の完全証明" },
    { mod: "stdlib/WellFounded.taut", en: "0-axiom Acc, bigUIntWf, strong induction, divBigUInt, modBigUInt, gcd, and quickSort", ja: "公理 0 の Acc・bigUIntWf・完全帰納法、整礎再帰の divBigUInt / modBigUInt / gcd / quickSort" },
    { mod: "stdlib/IO.taut", en: "0-axiom Free Monad IO & Eff trees, runIO trace semantics, monad laws, and HoareIO", ja: "公理 0 の Free モナド IO / Eff 木、runIO トレース意味論、モナド則、HoareIO" }
  ];

  const INDEX_ITEMS = [
    { kind: "tactic", name: "auto_cases", trigger: { en: "Nested if/else, Bool, enum, and record invariants", ja: "入れ子の if/else・Bool・enum・レコード不変条件" }, desc: { en: "Goal-directed case splitting on stuck match scrutinees with automatic omega/refl/tauto discharge (0 axioms).", ja: "ゴール内の未簡約 match 分岐を自動展開し、omega / refl / tauto 等で公理 0 のまま一括検証します。" } },
    { kind: "tactic", name: "verify / verify { ... }", trigger: { en: "Unified zero-axiom verification with smart induct & claim", ja: "統合検証・スマート帰納法 induct・claim・split_on" }, desc: { en: "Injects @ground ensures contracts, runs omega/cc/tauto/auto_cases/induction, and refutes false specs with E090.", ja: "@ground 関数の ensures 契約を自動注入し、omega / cc / tauto / auto_cases / 帰納法を実行、偽の仕様には E090 反例を返します。" } },
    { kind: "tactic", name: "machine { state / invariant / action }", trigger: { en: "First-class verified state machines & LTL safety", ja: "第一級検証済み状態機械と LTL 安全性" }, desc: { en: "Synthesizes state case class, _init, _Inv, action preservation, _step/_run, and _always_valid (0 axioms).", ja: "状態型・_init・_Inv・アクション保存性・_step/_run・LTL 安全性 _always_valid を公理 0 で自動合成・検証します。" } },
    { kind: "tactic", name: "@ground", trigger: { en: "Concrete-transparent / symbolic-opaque contract functions", ja: "具象値展開＋記号不透過＋ensures 自動伝播" }, desc: { en: "Unfolds in O(1) on concrete inputs (refl/#eval/run) while keeping symbolic calls folded with auto-injected ensures.", ja: "具象引数（refl/#eval/run）では展開しつつ、記号呼び出しでは定義を閉じて ensures 契約のみを自動伝播します。" } },
    { kind: "tactic", name: "#refute / synth --write", trigger: { en: "Vacuity checks & kernel-verified in-place hole synthesis", ja: "非空性・反証チェックと検証済み自動パッチ適用" }, desc: { en: "`#refute` confirms a spec is falsifiable/non-vacuous (E091 if unrefuted); `tautic synth --write` patches `?holes` after kernel re-check.", ja: "`#refute` で反証可能性や不変条件の非空性を検査し、`tautic synth --write` で `?hole` をカーネル再検証付きで自動書き戻しします。" } },
    { kind: "tactic", name: "#model_check / compile", trigger: { en: "Built-in BFS bounded model checker & direct standalone compilation", ja: "内蔵 BFS 有界モデル検査＆直接スタンドアロンコンパイル" }, desc: { en: "`#model_check Machine` / `reach(...)` / `always(...)` explores reachable states; `tautic compile` emits C11 native binaries or JDK 25 JARs.", ja: "`#model_check` で到達可能状態を BFS 検査し、`tautic compile` で C11 ネイティブバイナリまたは JDK 25 実行可能 JAR を直接生成します。" } },
    { kind: "tactic", name: "property: ... (anonymous)", trigger: { en: "One-off verified examples without inventing throwaway names", ja: "使い捨て具体例・性質を名前なしで検証" }, desc: { en: "Omit the name on `property:` / `property(x: BigInt):` / `property[A](...):` to kernel-verify without polluting module exports.", ja: "`property:` / `property(x: BigInt):` / `property[A](...):` で名前を省略でき、名前空間を汚さずに信頼カーネルで検証できます。" } },
    { kind: "tactic", name: "|> / case if / val (a, b)", trigger: { en: "Pipelines, guarded patterns, Pair destructuring", ja: "パイプライン・ガード付き match・ペア分割代入" }, desc: { en: "Ergonomic syntax sugar desugared with 0 kernel bloat and strict exhaustiveness checking (E071).", ja: "カーネルを増やさずに簡潔な実務コードを書け、ガード付き match でも網羅性検査（E071）を行います。" } },
    { kind: "tactic", name: "omega / lia", trigger: { en: "Linear BigUInt arithmetic, Le, Lt, ble, blt, contradictions", ja: "線形 BigUInt 算術・Le / Lt / ble / blt・不等式矛盾" }, desc: { en: "Proof-producing linear BigUInt inequality & equality solver (transitivity, cancellation, antisymmetry, 0 axioms).", ja: "推移律・消去・反対称性・背理法を公理 0 の証明項で一括証明する線形 BigUInt ソルバ。" } },
    { kind: "tactic", name: "cc", trigger: { en: "Equality chains, f(a) === f(b), injectivity/disjointness", ja: "等式連鎖・関数合同・単射性/非交性" }, desc: { en: "Proof-producing congruence closure over all local equalities and constructors (0 axioms).", ja: "すべての局所等式とコンストラクタに対する合同閉包を公理 0 の証明項で解決します。" } },
    { kind: "tactic", name: "tauto", trigger: { en: "Intuitionistic propositional logic (=>, and, or, ~, Iff)", ja: "直観主義命題論理（=>, and, or, ~, Iff）" }, desc: { en: "Complete intuitionistic propositional tautology solver (0 axioms).", ja: "直観主義命題論理の恒真式を公理 0 で自動証明します。" } },
    { kind: "tactic", name: "<;> / all / try / repeat / first", trigger: { en: "Multi-subgoal combinators & branching", ja: "複数サブゴールの一括処理・分岐制御" }, desc: { en: "Run a tactic across all generated subgoals (`cases(b) <;> omega`), retry, or try alternatives.", ja: "生成された全サブゴールへの一括適用（`cases(b) <;> omega`）、失敗許容、反復、代替試行を行います。" } },
    { kind: "tactic", name: "rewrite(...) in h / *", trigger: { en: "Rewriting & simp inside hypotheses", ja: "仮定内の書き換え・簡約（in h / in *）" }, desc: { en: "Rewrites or simplifies a specific hypothesis `h` or all hypotheses + goal (`*`) via Eq transport.", ja: "特定の仮定 `h` または全仮定とゴール（`*`）の中身を直接書き換え・簡約します。" } },
    { kind: "tactic", name: "obtain(x, h) = expr", trigger: { en: "Destructuring Exists, And, Pair, Subset, Iff", ja: "Exists / And / Pair / Subset / Iff のフラット分解" }, desc: { en: "Unpacks single-constructor types (including nested pairs/existentials) in one line.", ja: "単一コンストラクタ型（ネスト含む）を 1 行で変数・仮定へ分解します。" } },
    { kind: "tactic", name: "arith / ring", trigger: { en: "BigUInt equality (+, *, 0, Succ)", ja: "BigUInt の等式（+, *, 0, Succ）" }, desc: { en: "Proves commutative semiring BigUInt identities via kernel-checked terms (0 axioms).", ja: "可換半環の恒等式を公理 0 の証明項として一括証明します。" } },
    { kind: "tactic", name: "simp / simp(*)", trigger: { en: "Definitions & @simp rules", ja: "関数定義・@simp 補助性質" }, desc: { en: "Normalizes with NbE and rewrites with @simp rules (and local equalities with *).", ja: "NbE 正規化と @simp 規則（* 指定時は局所等式仮定も含む）で簡約します。" } },
    { kind: "tactic", name: "calc { ... }", trigger: { en: "Multi-step equational chains", ja: "複数段階の等式変形" }, desc: { en: "Readable chain of `=== rhs by { ... }` steps compiled to Eq transitivity.", ja: "`=== rhs by { ... }` の連鎖を推移律のカーネル証明項へ変換します。" } },
    { kind: "tactic", name: "cases(expr, eqHyp)", trigger: { en: "if (cond) / Bool / enum branching", ja: "if (cond) / Bool / enum 分岐" }, desc: { en: "Splits on `expr` while binding `eqHyp : expr === Ctor(...)` in each branch.", ja: "`expr` で分岐し、各分岐に `eqHyp : expr === Ctor(...)` を束縛します。" } },
    { kind: "tactic", name: "induction(x)", trigger: { en: "Recursive proofs on BigUInt, List, Tree", ja: "BigUInt / List / Tree に対する帰納法" }, desc: { en: "Performs structural induction with one IH per recursive constructor field.", ja: "構造的帰納法を実行し、再帰フィールドごとに帰納法の仮定を生成します。" } },
    { kind: "tactic", name: "revert(x)", trigger: { en: "Generalizing before induction / cases", ja: "帰納法・cases 前の一般化" }, desc: { en: "Moves a local variable or hypothesis back into the goal as `forall`.", ja: "局所変数や仮定をゴールの `forall` に戻します。" } },
    { kind: "tactic", name: "auto / tautic", trigger: { en: "Propositional logic & equality", ja: "命題論理・基本等式" }, desc: { en: "Bounded proof search producing a kernel-verified proof term.", ja: "有界探索を行い、カーネル検証済みの証明項を合成します。" } },
    { kind: "tactic", name: "decide", trigger: { en: "Concrete arithmetic, lists, Le(m, n)", ja: "具体的な数値・リスト・Le(m, n)" }, desc: { en: "Closes decidable concrete propositions by normalization.", ja: "決定可能な具体的命題を正規化によって閉じます。" } },
    { kind: "tactic", name: "discriminate(h)", trigger: { en: "Conflicting constructors (0 === Succ(n))", ja: "矛盾するコンストラクタ等式" }, desc: { en: "Closes any goal from an impossible constructor equality.", ja: "異なるコンストラクタ同士の等式仮定から任意のゴールを閉じます。" } },
    { kind: "tactic", name: "injection(h, eq)", trigger: { en: "Equal constructors (Succ(a) === Succ(b))", ja: "同一コンストラクタの等式" }, desc: { en: "Extracts argument equality `eq : a === b` into hypotheses.", ja: "引数同士の等式 `eq : a === b` を仮定として取り出します。" } },
    { kind: "error", name: "K020", trigger: { en: "Termination / recursive call", ja: "停止性検査 / 再帰呼び出し" }, desc: { en: "Pass a structurally smaller pattern-matched subterm (e.g. `tail`, not `Cons(h, rest)`).", ja: "再構成した値ではなく、パターンマッチで得た真に小さい部分項（例: `tail`）を渡してください。" } },
    { kind: "error", name: "E090", trigger: { en: "Counterexample refuted property/contract", ja: "有界探索による反例検出（偽の性質・契約・状態遷移）" }, desc: { en: "CounterexampleFinder found concrete inputs that falsify the property, ensures clause, or machine invariant.", ja: "CounterexampleFinder が性質・ensures 契約・machine 不変条件を破る具象反例を検出しました。" } },
    { kind: "error", name: "E091", trigger: { en: "#refute found no counterexample", ja: "#refute で反例が見つからない（恒真または空虚な前提）" }, desc: { en: "The proposition in `#refute` could not be falsified — it may be valid or its preconditions may be unsatisfiable.", ja: "`#refute` に渡した命題の反例が見つかりませんでした。恒真であるか、前提条件が矛盾している可能性があります。" } },
    { kind: "error", name: "E092", trigger: { en: "#model_check failed (invariant/always violated or target unreachable)", ja: "#model_check 失敗（不変条件・always 違反または reach 到達不能）" }, desc: { en: "The built-in BFS model checker found a shortest counterexample action trace or could not reach the target predicate.", ja: "内蔵 BFS モデル検査器が最短反例アクション列を検出したか、指定条件に到達できませんでした。" } },
    { kind: "error", name: "K006", trigger: { en: "Strict positivity violation", ja: "厳密正性違反" }, desc: { en: "An inductive type cannot appear to the left of `=>` in its own constructor.", ja: "帰納型は自身のコンストラクタ内の `=>` の左辺に現れることができません。" } },
    { kind: "error", name: "K025", trigger: { en: "Prop -> Type elimination", ja: "Prop から Type への除去" }, desc: { en: "Cannot eliminate Or or Exists into Type; use Either or Subset for runtime data.", ja: "Or や Exists は Type へ除去できません。実行時値には Either または Subset を使用してください。" } },
    { kind: "error", name: "K005", trigger: { en: "Universe level exceeded", ja: "宇宙レベル超過" }, desc: { en: "A Type0 inductive cannot store Type0 fields; declare the enum as `: Type1`.", ja: "Type0 の帰納型に Type0 の型は格納できません。`: Type1` を明示してください。" } },
    { kind: "error", name: "K026 / E071", trigger: { en: "Non-exhaustive match", ja: "非網羅的な match" }, desc: { en: "Cover every constructor of the enum or add a `case _ => ...` fallback.", ja: "すべてのコンストラクタを網羅するか、`case _ => ...` を追加してください。" } },
    { kind: "error", name: "K030 / K031", trigger: { en: "partial def in Prop / total caller", ja: "partial def の Prop 返却・全関数からの参照" }, desc: { en: "Keep partial def in Type and isolated from total defs/properties, or use termination_by.", ja: "partial def は Type 返却かつ全関数・性質から隔離するか、termination_by を使用してください。" } },
    { kind: "error", name: "T010 / T015", trigger: { en: "refl / rewrite failed", ja: "refl / rewrite の失敗" }, desc: { en: "Try `simp`, `arith`, `rewriteRev(...)`, or place `?help` to inspect the goal.", ja: "`simp`、`arith`、`rewriteRev(...)` を試すか、`?help` を置いてゴールを確認してください。" } }
  ];

  // The output is what `tautic check` prints for this program.
  const HERO_SOURCE = `def withdraw(
  balance: BigInt, amount: BigInt
): BigInt = { balance - amount }

property neverNegative(
  balance: BigInt, amount: BigInt,
  funded: 0z <= balance
): (0z <= withdraw(balance, amount)) === true
  = verify`;

  const HERO_OUTPUT = `error[E090]: Property refuted by concrete counterexample:
  balance = 0z
  amount = 1z
  evaluates to: false === true`;

  const SAMPLE_SOURCE = `import Prelude.*

@ground
def applyDiscount(price: BigInt, discount: BigInt): BigInt
  requires (0z <= price)
  requires (0z <= discount)
  requires (discount <= price)
  ensures  (out => (0z <= out) and (out <= price)) = { price - discount }

machine PiggyBank {
  state {
    saved: BigInt = 0z
    goal: BigInt = 500z
  }
  invariant {
    0z <= saved
    0z <= goal
  }
  action deposit(amount: BigInt) {
    if (0z < amount) state.copy(saved = saved + amount) else state
  }
  action withdraw(amount: BigInt) {
    if ((0z < amount) && (amount <= saved)) state.copy(saved = saved - amount) else state
  }
}

#refute forall (p: PiggyBank) -> PiggyBank_Inv(p) => False`;

  const SAMPLE_EXTRACTED = `// Generated by Tautic (0 axioms used)
// PiggyBank_Inv, PiggyBank_always_valid, and all ensures proofs erased!
object BeginnerTour {
  def applyDiscount(price: BigInt, discount: BigInt): BigInt =
    price - discount

  final case class PiggyBank(saved: BigInt, goal: BigInt)

  def PiggyBank_init: PiggyBank = PiggyBank(BigInt(0), BigInt(500))

  def PiggyBank_deposit(state: PiggyBank, amount: BigInt): PiggyBank =
    if (BigInt(0) < amount) PiggyBank(state.saved + amount, state.goal)
    else state

  def PiggyBank_withdraw(state: PiggyBank, amount: BigInt): PiggyBank =
    if (BigInt(0) < amount && amount <= state.saved)
      PiggyBank(state.saved - amount, state.goal)
    else state
}`;

  const docCache = new Map();
  const textByLang = new Map();
  let languages = [];
  let outdatedPages = {};
  let currentLang = "en";
  let currentPage = "home";
  let indexKindFilter = "all";

  const $ = (id) => document.getElementById(id);

  function t() {
    return textByLang.get(currentLang).ui;
  }

  // Chapter, tactic and module descriptions fall back to English.
  function local(text) {
    return text[currentLang] || text.en;
  }

  // Japanese text puts a space between a number and its unit. Keep them on one line.
  function keepUnits(text) {
    return text.replace(/(\d) (?=[\u3040-\u30ff\u4e00-\u9fff])/g, "$1\u00a0");
  }

  function chapterText(chapter) {
    const text = textByLang.get(currentLang).chapters[chapter.file] || { title: local(chapter.title), desc: local(chapter.desc) };
    return { title: keepUnits(text.title), desc: text.desc };
  }

  async function fetchJson(path) {
    const res = await fetch(path);
    if (!res.ok) throw new Error(`HTTP ${res.status} (${path})`);
    return res.json();
  }

  // scripts/docs-fonts builds these files. System fonts are used without them.
  function loadFont(lang) {
    const font = { ja: "noto-sans-jp", ko: "noto-sans-kr", "zh-CN": "noto-sans-sc" }[lang];
    const href = `assets/fonts/${font}/index.css`;
    if (!font || document.querySelector(`link[href="${href}"]`)) return;
    const link = document.createElement("link");
    link.rel = "stylesheet";
    link.href = href;
    document.head.append(link);
  }

  async function loadLanguage(lang) {
    loadFont(lang);
    if (!textByLang.has(lang)) textByLang.set(lang, await fetchJson(`assets/i18n/${lang}.json`));
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function docPathFor(file, lang) {
    return lang === "en" ? file : `${lang}/${file}`;
  }

  function inlineCode(text) {
    return escapeHtml(text).replace(/`([^`]+)`/g, "<code>$1</code>");
  }

  // Keeps options such as --strict together when a command wraps.
  function commandHtml(command) {
    return command.split(" ").map((word) => `<span class="word">${escapeHtml(word)}</span>`).join(" ");
  }

  function highlightTautic(code) {
    const escaped = escapeHtml(code);
    const tokenRe =
      /(\/\/[^\n]*|\/\*[\s\S]*?\*\/)|(\?[A-Za-z_][A-Za-z0-9_']*|\?)|(@[A-Za-z_]+|#[A-Za-z_]+)|\b(import|enum|case|class|def|partial|private|mutual|termination_by|decreasing_by|requires|ensures|assert|refine|val|property|spec|axiom|match|if|else|by|calc|using|do|yield|parallel|job|own|borrow|takes|observes|forall|exists|prefix|infix|not|and|or|returning|sorry|true|false|object|final|machine|state|invariant|action|verify)\b|\b(intro|intros|exact|apply|refine|refl|prove|sym|cong|symmetry|trans|rewrite|rewriteRev|congr|induction|induct|cases|by_cases|auto_cases|auto_verify|claim|use|split_on|obtain|rename|revert|exfalso|subst|specialize|split|left|right|contradiction|discriminate|injection|have|unfold|simp|arith|ring|omega|lia|cc|tauto|trivial|decide|auto|tautic|assumption)\b|\b(Prop|Type[0-9]*|String|Int32|Int64|UInt32|UInt64|BigInt|BigUInt|Int|Map|StrMap|Json|Result|Bool|List|Vec|Tree|Option|Queue|Pair|Subset|Eq|Le|Lt|Acc|And|Or|Not|False|True|Unit|Either|IO|AppIO|Eff|WebApp|Always|Eventually|Until|Next|IOResult|HoareIO|Term|Sort)\b|\b([0-9]+z?)\b|(===|!==|\|&gt;|=&gt;|&lt;-|->|\/\\|\\\/|::|\+\+)/g;

    return escaped.replace(tokenRe, (m, comment, hole, meta, kw, tactic, ty, num, op) => {
      if (comment) return `<span class="tok-comment">${comment}</span>`;
      if (hole) return `<span class="tok-hole">${hole}</span>`;
      if (meta) return `<span class="tok-tactic">${meta}</span>`;
      if (kw) return `<span class="tok-kw">${kw}</span>`;
      if (tactic) return `<span class="tok-tactic">${tactic}</span>`;
      if (ty) return `<span class="tok-type">${ty}</span>`;
      if (num) return `<span class="tok-num">${num}</span>`;
      if (op) return `<span class="tok-op">${op}</span>`;
      return m;
    });
  }

  function slugify(text, idx) {
    const base = text
      .toLowerCase()
      .replace(/[^\p{L}\p{N}]+/gu, "-")
      .replace(/^-|-$/g, "");
    return base ? `sec-${base}-${idx}` : `sec-${idx}`;
  }

  // Pages link to each other inside the site and to other repository files on GitHub.
  function linkHtml(label, target, lang) {
    if (/^https?:/.test(target)) return `<a href="${target}" target="_blank" rel="noopener">${label}</a>`;
    const repository = "https://github.com/kmizu/tautic/blob/main/";
    const url = new URL(target, `${repository}docs/${docPathFor("", lang)}`);
    const page = url.pathname.match(/\/docs\/(?:([\w-]+)\/)?([A-Z0-9_]+\.md)$/);
    if (page && CHAPTERS.some((c) => c.file === page[2])) return `<a href="#${currentLang}/${page[2]}">${label}</a>`;
    return `<a href="${url.href}" target="_blank" rel="noopener">${label}</a>`;
  }

  function renderMarkdown(md, lang) {
    const codeBlocks = [];
    const withPlaceholders = md.replace(/(```|~~~)(\w*)\r?\n([\s\S]*?)\1/g, (_, fence, lang, code) => {
      const idx = codeBlocks.length;
      codeBlocks.push({ lang, code: code.replace(/\r?\n$/, "") });
      return `\n@@CODEBLOCK_${idx}@@\n`;
    });

    const lines = withPlaceholders.split(/\r?\n/);
    let html = "";
    let listType = null; // "ul" | "ol" | null
    let inTable = false;
    const headings = [];

    const flushList = () => {
      if (listType) {
        html += `</${listType}>`;
        listType = null;
      }
    };
    const flushTable = () => {
      if (inTable) {
        html += "</tbody></table></div>";
        inTable = false;
      }
    };

    const inlineFmt = (text) => {
      const codeSpans = [];
      const masked = escapeHtml(keepUnits(text)).replace(/`([^`]+)`/g, (_, c) => {
        const i = codeSpans.length;
        codeSpans.push(`<code>${c}</code>`);
        return `@@CODESPAN_${i}@@`;
      });
      return masked
        .replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, (_, label, target) => linkHtml(label, target, lang))
        .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
        .replace(/\*([^*]+)\*/g, "<em>$1</em>")
        .replace(/@@CODESPAN_(\d+)@@/g, (_, idx) => codeSpans[Number(idx)]);
    };

    for (const line of lines) {
      const cbMatch = line.trim().match(/^@@CODEBLOCK_(\d+)@@$/);
      if (cbMatch) {
        flushList();
        flushTable();
        const block = codeBlocks[Number(cbMatch[1])];
        const isTautic = block.lang === "scala" || block.lang === "tautic" || block.lang === "";
        const body = isTautic ? highlightTautic(block.code) : escapeHtml(block.code);
        html += `<div class="code-block-wrap"><button class="copy-code-btn" data-copy-code="${encodeURIComponent(block.code)}">${escapeHtml(t().copy)}</button><pre><code>${body}</code></pre></div>`;
        continue;
      }

      if (line.startsWith("|") && line.endsWith("|")) {
        flushList();
        const cells = line.slice(1, -1).split(/(?<!\\)\|/).map((c) => c.trim().replace(/\\\|/g, "|"));
        if (cells.every((c) => /^[-:\s]+$/.test(c))) continue;
        if (!inTable) {
          inTable = true;
          html += `<div class="table-wrap"><table><thead><tr>${cells.map((c) => `<th>${inlineFmt(c)}</th>`).join("")}</tr></thead><tbody>`;
        } else {
          html += `<tr>${cells.map((c) => `<td>${inlineFmt(c)}</td>`).join("")}</tr>`;
        }
        continue;
      } else {
        flushTable();
      }

      if (line.trim() === "---") {
        flushList();
        html += "<hr />";
      } else if (line.startsWith("### ")) {
        flushList();
        html += `<h3>${inlineFmt(line.slice(4))}</h3>`;
      } else if (line.startsWith("## ")) {
        flushList();
        const rawHeading = line.slice(3).trim();
        const id = slugify(rawHeading, headings.length + 1);
        headings.push({ id, text: rawHeading.replace(/`/g, "") });
        html += `<h2 id="${id}">${inlineFmt(rawHeading)}</h2>`;
      } else if (line.startsWith("# ")) {
        flushList();
        html += `<h1>${inlineFmt(line.slice(2))}</h1>`;
      } else if (line.startsWith("> ")) {
        flushList();
        html += `<blockquote>${inlineFmt(line.slice(2))}</blockquote>`;
      } else if (/^\s*[-*]\s+/.test(line)) {
        if (listType !== "ul") {
          flushList();
          html += "<ul>";
          listType = "ul";
        }
        html += `<li>${inlineFmt(line.replace(/^\s*[-*]\s+/, ""))}</li>`;
      } else if (/^\s*\d+\.\s+/.test(line)) {
        if (listType !== "ol") {
          flushList();
          html += "<ol>";
          listType = "ol";
        }
        html += `<li>${inlineFmt(line.replace(/^\s*\d+\.\s+/, ""))}</li>`;
      } else if (line.trim() === "") {
        flushList();
      } else {
        flushList();
        html += `<p>${inlineFmt(line)}</p>`;
      }
    }

    flushList();
    flushTable();
    return { html, headings };
  }

  async function loadMarkdownFile(file, lang) {
    const path = docPathFor(file, lang);
    if (docCache.has(path)) return docCache.get(path);
    const res = await fetch(path);
    if (res.status === 404 && lang !== "en") {
      const original = { text: (await loadMarkdownFile(file, "en")).text, lang: "en" };
      docCache.set(path, original);
      return original;
    }
    if (!res.ok) throw new Error(`HTTP ${res.status} (${path})`);
    const page = { text: await res.text(), lang };
    docCache.set(path, page);
    return page;
  }

  function renderSidebar() {
    const manual = CHAPTERS.filter((c) => c.group === "manual");
    const internals = CHAPTERS.filter((c) => c.group === "internals");
    const ui = t();

    const chapterBtn = (c) =>
      `<button class="nav-item${currentPage === c.file ? " active" : ""}" data-page="${c.file}">
        <span class="nav-num">${c.num}</span>
        <span>${escapeHtml(chapterText(c).title)}</span>
      </button>`;

    $("sidebar-nav").innerHTML = `
      <div class="sidebar-group">
        <div class="sidebar-heading">${escapeHtml(ui.sidebarOverviewGroup)}</div>
        <button class="nav-item${currentPage === "home" ? " active" : ""}" data-page="home">
          <span>${escapeHtml(ui.sidebarOverview)}</span>
        </button>
      </div>
      <div class="sidebar-group">
        <div class="sidebar-heading">${escapeHtml(ui.sidebarManualGroup)}</div>
        ${manual.map(chapterBtn).join("")}
      </div>
      <div class="sidebar-group">
        <div class="sidebar-heading">${escapeHtml(ui.sidebarInternalsGroup)}</div>
        ${internals.map(chapterBtn).join("")}
      </div>
      <div class="sidebar-group">
        <div class="sidebar-heading">${escapeHtml(ui.sidebarReferenceGroup)}</div>
        <button class="nav-item${currentPage === "index" ? " active" : ""}" data-page="index">
          <span>${escapeHtml(ui.sidebarIndex)}</span>
        </button>
      </div>
    `;

    $("sidebar-nav").querySelectorAll("[data-page]").forEach((btn) => {
      btn.addEventListener("click", () => {
        $("sidebar").classList.remove("open");
        navigate(btn.dataset.page);
      });
    });

    document.querySelectorAll("[data-i18n='sidebarStudioLabel']").forEach((el) => {
      el.textContent = ui.sidebarStudioLabel;
    });
  }

  function renderHome() {
    const ui = t();

    const docRows = CHAPTERS.map(
      (c) => `<tr class="clickable-row" data-goto="${c.file}">
        <td><code>${c.num}</code></td>
        <td><span class="chapter-link">${escapeHtml(chapterText(c).title)}</span></td>
        <td>${escapeHtml(chapterText(c).desc)}</td>
      </tr>`
    ).join("");

    const stdlibRows = STDLIB_MODULES.map(
      (m) => `<tr>
        <td><code>${escapeHtml(m.mod)}</code></td>
        <td>${escapeHtml(local(m))}</td>
      </tr>`
    ).join("");

    $("home-container").innerHTML = `
      <div class="hero">
        <div class="hero-text">
          <h1>${escapeHtml(ui.homeHeadline)}</h1>
          <p>${escapeHtml(ui.homeSubtitle)}</p>
          <div class="hero-actions">
            <button class="hero-btn primary" data-goto="TUTORIAL.md">${escapeHtml(ui.homeTour)}</button>
            <a class="hero-btn" href="./playground/">${escapeHtml(ui.homePlayground)}</a>
          </div>
        </div>
        <div class="hero-demo">
          <pre><code>${highlightTautic(HERO_SOURCE)}</code></pre>
          <div class="hero-answer">
            <div class="hero-answer-label">${escapeHtml(ui.homeAnswer)}</div>
            <pre><code>${escapeHtml(HERO_OUTPUT)}</code></pre>
          </div>
        </div>
      </div>

      <section class="section-block">
        <h2>${escapeHtml(ui.homeStartTitle)}</h2>
        <p>${escapeHtml(ui.homeStartDesc)}</p>
        <div class="cmd-list">
          <div class="cmd-box clickable-row" data-goto="TUTORIAL.md">
            <div class="cmd-box-head"><span class="chapter-link">${escapeHtml(ui.trackBeginnerTitle)}</span></div>
            <div class="cmd-box-desc">${escapeHtml(ui.trackBeginnerDesc)}</div>
          </div>
          <div class="cmd-box clickable-row" data-goto="NATIVE_AND_MODEL_CHECKING.md">
            <div class="cmd-box-head"><span class="chapter-link">${escapeHtml(ui.trackEffectsWebTitle)}</span></div>
            <div class="cmd-box-desc">${escapeHtml(ui.trackEffectsWebDesc)}</div>
          </div>
          <div class="cmd-box clickable-row" data-goto="AI_NATIVE.md">
            <div class="cmd-box-head"><span class="chapter-link">${escapeHtml(ui.trackAiTitle)}</span></div>
            <div class="cmd-box-desc">${escapeHtml(ui.trackAiDesc)}</div>
          </div>
        </div>
      </section>

      <section class="section-block">
        <h2>${escapeHtml(ui.homeQuickStartTitle)}</h2>
        <p>${escapeHtml(ui.homeQuickStartDesc)}</p>
        <div class="cmd-list">
          <div class="cmd-box">
            <div class="cmd-box-head">
              <span>${escapeHtml(ui.cmdRunTour)}</span>
              <button class="copy-btn" data-copy="./bin/tautic run examples/BeginnerTour.taut --strict">${escapeHtml(ui.copy)}</button>
            </div>
            <code>${commandHtml('./bin/tautic run examples/BeginnerTour.taut --strict')}</code>
          </div>
          <div class="cmd-box">
            <div class="cmd-box-head">
              <span>${escapeHtml(ui.cmdServeMachine)}</span>
              <button class="copy-btn" data-copy="./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict">${escapeHtml(ui.copy)}</button>
            </div>
            <code>${commandHtml('./bin/tautic compile examples/BatteriesIncludedApp.taut -o build/app --strict')}</code>
          </div>
          <div class="cmd-box">
            <div class="cmd-box-head">
              <span>${escapeHtml(ui.cmdVerify)}</span>
              <button class="copy-btn" data-copy='sbt "run verify-project . --strict --classical"'>${escapeHtml(ui.copy)}</button>
            </div>
            <code>${commandHtml('sbt "run verify-project . --strict --classical"')}</code>
          </div>
          <div class="cmd-box">
            <div class="cmd-box-head">
              <span>${escapeHtml(ui.cmdStudio)}</span>
              <button class="copy-btn" data-copy='sbt "run studio"'>${escapeHtml(ui.copy)}</button>
            </div>
            <code>${commandHtml('sbt "run studio"')}</code>
          </div>
        </div>
      </section>

      <section class="section-block">
        <h2>${escapeHtml(ui.homeExampleTitle)}</h2>
        <p>${escapeHtml(ui.homeExampleDesc)}</p>
        <div class="code-pair">
          <div class="code-panel">
            <div class="code-panel-bar">
              <span>examples/BeginnerTour.taut</span>
              <button class="copy-btn" data-copy-code="${encodeURIComponent(SAMPLE_SOURCE)}">${escapeHtml(ui.copy)}</button>
            </div>
            <pre><code>${highlightTautic(SAMPLE_SOURCE)}</code></pre>
          </div>
          <div class="code-panel">
            <div class="code-panel-bar">
              <span>BeginnerTour.scala (extracted)</span>
              <button class="copy-btn" data-copy-code="${encodeURIComponent(SAMPLE_EXTRACTED)}">${escapeHtml(ui.copy)}</button>
            </div>
            <pre><code>${highlightTautic(SAMPLE_EXTRACTED)}</code></pre>
          </div>
        </div>
      </section>

      <section class="section-block">
        <h2>${escapeHtml(ui.homeDocsTitle)}</h2>
        <div class="table-wrap"><table>
          <thead>
            <tr>
              <th>${escapeHtml(ui.colSection)}</th>
              <th>${escapeHtml(ui.colGuide)}</th>
              <th>${escapeHtml(ui.colScope)}</th>
            </tr>
          </thead>
          <tbody>${docRows}</tbody>
        </table></div>
      </section>

      <section class="section-block">
        <h2>${escapeHtml(ui.homeStdlibTitle)}</h2>
        <p>${escapeHtml(ui.homeStdlibDesc)}</p>
        <div class="table-wrap"><table>
          <thead>
            <tr>
              <th>${escapeHtml(ui.colModule)}</th>
              <th>${escapeHtml(ui.colSummary)}</th>
            </tr>
          </thead>
          <tbody>${stdlibRows}</tbody>
        </table></div>
      </section>
    `;

    $("home-container").querySelectorAll("[data-goto]").forEach((el) => {
      el.addEventListener("click", () => navigate(el.dataset.goto));
    });
    wireCopyButtons($("home-container"));
  }

  function renderIndex() {
    const ui = t();
    $("index-header").innerHTML = `
      <h1 class="page-title">${escapeHtml(ui.indexTitle)}</h1>
      <p class="muted-note">${escapeHtml(ui.indexLead)}</p>
    `;
    $("index-filter").placeholder = ui.indexFilterPlaceholder;

    $("index-kind-tabs").innerHTML = [
      { id: "all", label: ui.allTab },
      { id: "tactic", label: ui.tacticsTab },
      { id: "error", label: ui.errorsTab }
    ]
      .map((tab) => `<button class="filter-tab${indexKindFilter === tab.id ? " active" : ""}" data-kind="${tab.id}">${escapeHtml(tab.label)}</button>`)
      .join("");

    $("index-kind-tabs").querySelectorAll("[data-kind]").forEach((btn) => {
      btn.addEventListener("click", () => {
        indexKindFilter = btn.dataset.kind;
        renderIndex();
      });
    });

    const q = ($("index-filter").value || "").toLowerCase().trim();
    const rows = INDEX_ITEMS.filter((item) => {
      if (indexKindFilter !== "all" && item.kind !== indexKindFilter) return false;
      if (!q) return true;
      return (
        item.name.toLowerCase().includes(q) ||
        local(item.trigger).toLowerCase().includes(q) ||
        local(item.desc).toLowerCase().includes(q) ||
        item.trigger.en.toLowerCase().includes(q)
      );
    });

    if (rows.length === 0) {
      $("index-table-wrap").innerHTML = `<p class="muted-note">${escapeHtml(ui.noMatches.replace("{q}", () => q))}</p>`;
      return;
    }

    $("index-table-wrap").innerHTML = `
      <div class="table-wrap"><table>
        <thead>
          <tr>
            <th>${escapeHtml(ui.colKind)}</th>
            <th>${escapeHtml(ui.colItem)}</th>
            <th>${escapeHtml(ui.colTrigger)}</th>
            <th>${escapeHtml(ui.colDesc)}</th>
          </tr>
        </thead>
        <tbody>
          ${rows
            .map(
              (item) => `<tr>
                <td><span class="kind-label">${escapeHtml(item.kind === "tactic" ? ui.tacticTag : ui.errorTag)}</span></td>
                <td><code>${escapeHtml(item.name)}</code></td>
                <td>${escapeHtml(local(item.trigger))}</td>
                <td>${inlineCode(local(item.desc))}</td>
              </tr>`
            )
            .join("")}
        </tbody>
      </table></div>
    `;
  }

  function wireCopyButtons(root) {
    root.querySelectorAll("[data-copy-code]").forEach((btn) => {
      btn.addEventListener("click", () => {
        navigator.clipboard?.writeText(decodeURIComponent(btn.dataset.copyCode));
        btn.textContent = t().copied;
        setTimeout(() => (btn.textContent = t().copy), 1200);
      });
    });
    root.querySelectorAll("[data-copy]").forEach((btn) => {
      btn.addEventListener("click", () => {
        navigator.clipboard?.writeText(btn.dataset.copy);
        btn.textContent = t().copied;
        setTimeout(() => (btn.textContent = t().copy), 1200);
      });
    });
  }

  function showPageSection(sectionId) {
    document.querySelectorAll(".page").forEach((p) => p.classList.remove("active"));
    $(sectionId).classList.add("active");
    window.scrollTo({ top: 0 });
  }

  function updateHash() {
    const target = `${currentLang}/${currentPage}`;
    if (window.location.hash !== `#${target}`) {
      history.replaceState(null, "", `#${target}`);
    }
  }

  function normalizePage(page) {
    if (!page) return "home";
    const cleaned = page.replace(/^\/+/, "").replace(/^(?:docs?)\/+/, "");
    if (!cleaned || cleaned === "home") return "home";
    if (cleaned === "finder" || cleaned === "index") return "index";
    return cleaned;
  }

  function renderTranslationNotice(page) {
    const notice = $("translation-notice");
    const outdated = (outdatedPages[currentLang] || []).includes(currentPage);
    notice.hidden = page.lang === currentLang && !outdated;
    if (notice.hidden) return;
    const text = page.lang === currentLang ? t().outdated : t().notTranslated;
    const link = page.lang === currentLang ? ` <a href="#en/${currentPage}">${escapeHtml(t().viewEnglish)}</a>` : "";
    notice.innerHTML = escapeHtml(text) + link;
  }

  async function navigate(pageId) {
    currentPage = normalizePage(pageId);
    updateHash();
    renderSidebar();

    if (currentPage === "home") {
      renderHome();
      showPageSection("page-home");
      return;
    }

    if (currentPage === "index") {
      renderIndex();
      showPageSection("page-index");
      return;
    }

    const chapter = CHAPTERS.find((c) => c.file === currentPage);
    showPageSection("page-markdown");
    $("translation-notice").hidden = true;
    $("article-breadcrumb").textContent = chapter
      ? `${chapter.num} / ${chapterText(chapter).title}`
      : currentPage;
    $("markdown-container").innerHTML = `<p class="muted-note">${escapeHtml(t().loading)}</p>`;
    $("article-toc").innerHTML = "";
    $("chapter-nav").innerHTML = "";

    try {
      const page = await loadMarkdownFile(currentPage, currentLang);
      const { html, headings } = renderMarkdown(page.text, page.lang);
      $("markdown-container").innerHTML = html;
      $("markdown-container").lang = page.lang;
      renderTranslationNotice(page);
      wireCopyButtons($("markdown-container"));

      if (headings.length > 0) {
        $("article-toc").innerHTML = `
          <div class="toc-title">${escapeHtml(t().onThisPage)}</div>
          <ul class="toc-list">
            ${headings.map((h) => `<li><a href="#${h.id}" data-scroll-to="${h.id}">${escapeHtml(h.text)}</a></li>`).join("")}
          </ul>
        `;
        $("article-toc").querySelectorAll("[data-scroll-to]").forEach((link) => {
          link.addEventListener("click", (e) => {
            e.preventDefault();
            const target = $(link.dataset.scrollTo);
            if (target) target.scrollIntoView({ behavior: "smooth", block: "start" });
          });
        });
      }

      const idx = CHAPTERS.findIndex((c) => c.file === currentPage);
      const prev = idx > 0 ? CHAPTERS[idx - 1] : null;
      const next = idx >= 0 && idx < CHAPTERS.length - 1 ? CHAPTERS[idx + 1] : null;
      $("chapter-nav").innerHTML = `
        <div>${
          prev
            ? `<button class="chapter-btn" data-goto="${prev.file}"><span class="chapter-btn-dir">${escapeHtml(t().prev)}</span>${prev.num} ${escapeHtml(chapterText(prev).title)}</button>`
            : ""
        }</div>
        <div>${
          next
            ? `<button class="chapter-btn" data-goto="${next.file}"><span class="chapter-btn-dir">${escapeHtml(t().next)}</span>${next.num} ${escapeHtml(chapterText(next).title)}</button>`
            : ""
        }</div>
      `;
      $("chapter-nav").querySelectorAll("[data-goto]").forEach((btn) => {
        btn.addEventListener("click", () => navigate(btn.dataset.goto));
      });
    } catch (err) {
      $("markdown-container").innerHTML = `<p>${escapeHtml(t().loadFailed)}: <code>${escapeHtml(docPathFor(currentPage, currentLang))}</code> (${escapeHtml(String(err))})</p>`;
    }
  }

  async function runGlobalSearch(query) {
    const q = (query || "").toLowerCase().trim();
    if (!q) {
      navigate(currentPage || "home");
      return;
    }
    const ui = t();
    $("search-heading").textContent = `${ui.searchResults}: "${query.trim()}"`;
    showPageSection("page-search");
    const items = [];

    for (const item of INDEX_ITEMS) {
      if (
        item.name.toLowerCase().includes(q) ||
        local(item.trigger).toLowerCase().includes(q) ||
        local(item.desc).toLowerCase().includes(q) ||
        item.trigger.en.toLowerCase().includes(q)
      ) {
        items.push(`<div class="search-item">
          <div class="search-item-head">
            <code>${escapeHtml(item.name)}</code>
            <span class="kind-label">${escapeHtml(item.kind === "tactic" ? ui.tacticTag : ui.errorTag)}</span>
          </div>
          <div class="search-item-trigger">${escapeHtml(local(item.trigger))}</div>
          <p>${inlineCode(local(item.desc))}</p>
        </div>`);
      }
    }

    for (const ch of CHAPTERS) {
      try {
        const md = (await loadMarkdownFile(ch.file, currentLang)).text;
        const pos = md.toLowerCase().indexOf(q);
        if (pos >= 0) {
          const snippet = md
            .slice(Math.max(0, pos - 40), Math.min(md.length, pos + 140))
            .replace(/\s+/g, " ");
          items.push(`<div class="search-item clickable" data-goto="${ch.file}">
            <div class="search-item-head">
              <strong>${ch.num} ${escapeHtml(chapterText(ch).title)}</strong>
              <span class="kind-label">${escapeHtml(ui.guideTag)}</span>
            </div>
            <p>...${escapeHtml(snippet)}...</p>
          </div>`);
        }
      } catch (_) {}
    }

    $("search-results").innerHTML =
      items.length > 0
        ? `<div class="search-list">${items.join("")}</div>`
        : `<p class="muted-note">${escapeHtml(ui.noMatches.replace("{q}", () => query.trim()))}</p>`;

    $("search-results").querySelectorAll("[data-goto]").forEach((el) => {
      el.addEventListener("click", () => {
        $("doc-search").value = "";
        navigate(el.dataset.goto);
      });
    });
  }

  function applyChromeText() {
    const ui = t();
    document.documentElement.lang = currentLang;
    document.title = ui.pageTitle;
    $("doc-search").placeholder = ui.searchPlaceholder;
    $("mobile-menu-btn").textContent = ui.menu;
    $("brand-link").href = `#${currentLang}/home`;

    $("lang-select").value = currentLang;
    $("lang-select").setAttribute("aria-label", ui.languageLabel);

    const theme = document.documentElement.dataset.theme || "light";
    $("theme-toggle").textContent = theme === "dark" ? ui.themeLight : ui.themeDark;

    $("site-footer").innerHTML = `
      <span>${escapeHtml(ui.footerLeft)}</span>
      <a href="https://github.com/kmizu/tautic" target="_blank" rel="noopener">${escapeHtml(ui.footerRight)}</a>
    `;
  }

  async function setLanguage(lang) {
    await loadLanguage(lang);
    currentLang = lang;
    try {
      localStorage.setItem("tautic-lang", currentLang);
    } catch (_) {}
    applyChromeText();
    navigate(currentPage);
  }

  function setTheme(theme) {
    const next = theme === "dark" ? "dark" : "light";
    document.documentElement.dataset.theme = next;
    try {
      localStorage.setItem("tautic-theme", next);
    } catch (_) {}
    applyChromeText();
  }

  function parseInitialRoute() {
    const raw = window.location.hash.replace(/^#/, "");
    let savedLang = null;
    try {
      savedLang = localStorage.getItem("tautic-lang");
    } catch (_) {}

    const slash = raw.indexOf("/");
    const prefix = slash < 0 ? raw : raw.slice(0, slash);
    if (isLanguage(prefix)) {
      return { lang: prefix, page: normalizePage(slash < 0 ? "" : raw.slice(slash + 1)) };
    }
    return { lang: isLanguage(savedLang) ? savedLang : browserLanguage(), page: normalizePage(raw) };
  }

  function isLanguage(code) {
    return languages.some((l) => l.code === code);
  }

  function browserLanguage() {
    for (const wanted of navigator.languages || [navigator.language || "en"]) {
      // Readers of Traditional Chinese are not sent to the Simplified Chinese pages.
      if (/^zh-(tw|hk|mo|hant)/i.test(wanted)) continue;
      const base = wanted.toLowerCase().split("-")[0];
      const match = languages.find((l) => l.code.toLowerCase().split("-")[0] === base);
      if (match) return match.code;
    }
    return "en";
  }

  async function init() {
    languages = await fetchJson("languages.json");
    // Written when the site is published. Without it, no page is marked as out of date.
    outdatedPages = await fetchJson("translation-status.json").catch(() => ({}));
    // Also written when the site is published, from the version in build.sbt.
    const release = await fetchJson("version.json").catch(() => null);
    if (release) {
      $("site-version").textContent = `v${release.version}`;
      $("site-version").hidden = false;
    }
    let savedTheme = "light";
    try {
      savedTheme = localStorage.getItem("tautic-theme") || "light";
    } catch (_) {}
    document.documentElement.dataset.theme = savedTheme === "dark" ? "dark" : "light";

    const route = parseInitialRoute();
    currentLang = route.lang;
    currentPage = route.page;

    await loadLanguage(currentLang);

    $("lang-select").innerHTML = languages
      .map((l) => `<option value="${l.code}" lang="${l.code}">${escapeHtml(l.name)}</option>`)
      .join("");
    $("lang-select").addEventListener("change", (e) => setLanguage(e.target.value));

    $("theme-toggle").addEventListener("click", () => {
      const cur = document.documentElement.dataset.theme || "light";
      setTheme(cur === "dark" ? "light" : "dark");
    });

    $("brand-link").addEventListener("click", (e) => {
      e.preventDefault();
      navigate("home");
    });

    $("mobile-menu-btn").addEventListener("click", () => {
      const open = $("sidebar").classList.toggle("open");
      $("mobile-menu-btn").setAttribute("aria-expanded", String(open));
    });

    $("index-filter").addEventListener("input", () => renderIndex());

    let searchTimer = null;
    $("doc-search").addEventListener("input", (e) => {
      clearTimeout(searchTimer);
      searchTimer = setTimeout(() => runGlobalSearch(e.target.value), 180);
    });

    window.addEventListener("hashchange", () => {
      const next = parseInitialRoute();
      if (next.lang !== currentLang) {
        currentPage = next.page;
        setLanguage(next.lang);
      } else if (next.page !== currentPage) {
        navigate(next.page);
      }
    });

    applyChromeText();
    navigate(currentPage);
  }

  init();
})();
