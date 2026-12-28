//! What Tautic Studio lists.

/// Name, title, category, description and file of the examples.
pub const EXAMPLES: [[&str; 5]; 40] = [
    [
        "beginner-tour",
        "Beginner's Tour: First 15 Minutes (Functions, Contracts & machine)",
        "Examples",
        "Friendly runnable tour covering BigInt, String, |>, case class, = verify, #refute, @ground, and machine PiggyBank (0 axioms).",
        "examples/BeginnerTour.taut",
    ],
    [
        "batteries-included",
        "Batteries-Included App: SInt16/32/64, #model_check, Math/Set/Csv/Cli",
        "Examples",
        "Standalone-compilable app with SInt16/32/64, built-in BFS #model_check, Math, Set, Csv, and Cli (0 axioms).",
        "examples/BatteriesIncludedApp.taut",
    ],
    [
        "showcase",
        "Showcase: calc, arith, Queue & Sort",
        "Examples",
        "Tour of list literals, calc blocks, one-word arith, and verified Queue.",
        "examples/Showcase.taut",
    ],
    [
        "ai-native-showcase",
        "AI-Native Showcase: @ground, machine & verify { ... }",
        "Examples",
        "Showcases @ground + ensures propagation, bidirectional constructors, first-class verified machine, and verify { induct(...) } (0 axioms).",
        "examples/AiNativeShowcase.taut",
    ],
    [
        "practical-proving",
        "Practical Proving: omega, cc, tauto & <;>",
        "Examples",
        "Linear arithmetic (omega), congruence closure (cc), intuitionistic tauto, and combinators.",
        "examples/PracticalProving.taut",
    ],
    [
        "verified-contracts",
        "Verified Contracts: requires/ensures, assert, Refinements, Int & Map",
        "Examples",
        "Design-by-Contract with automatic precondition/postcondition verification, inline assert, { x: T | P(x) }, Int, and Map.",
        "examples/VerifiedContracts.taut",
    ],
    [
        "verified-machine-int",
        "Verified Machine Integers: Int32, Int64, UInt32 & UInt64",
        "Examples",
        "Overflow-free Int32/Int64/UInt32/UInt64 arithmetic, checked/saturating/wrapping ops, and safe widening/narrowing (0 axioms).",
        "examples/VerifiedMachineInt.taut",
    ],
    [
        "hello-app",
        "HelloApp: Runnable CLI App (String + Int32 + AppIO)",
        "Examples",
        "Real runnable CLI application using String, overflow-free Int32, do-notation AppIO, and verified stdout properties.",
        "examples/HelloApp.taut",
    ],
    [
        "verified-quota",
        "Verified Quota: transitions and effect contracts",
        "Examples",
        "Check each reservation step, prove the file write contract and simulate the complete CLI.",
        "examples/VerifiedQuota.taut",
    ],
    [
        "verified-effects",
        "Verified Effects: T + (Console, FileSys, Fail)! & MemFS",
        "Examples",
        "Additive algebraic effects with least-privilege capability checks, liftEff, handleFail, MemFS formal proofs, and live tautic run.",
        "examples/VerifiedEffects.taut",
    ],
    [
        "verified-web-app",
        "Verified Web App: HTTP Server + LTL Temporal Logic",
        "Examples",
        "Live HTTP Task Board (HTML + JSON API) with universal Always/No5xx safety proofs, 401 auth safety, and LTL Until/Eventually.",
        "examples/VerifiedWebApp.taut",
    ],
    [
        "verified-ecommerce-app",
        "Verified E-Commerce App: Inventory, Payment & Refund Ledger",
        "Examples",
        "Live HTTP E-Commerce app proving zero overselling, exact money conservation, no unpaid shipping, and no double-refund (0 axioms).",
        "examples/VerifiedEcommerceApp.taut",
    ],
    [
        "verified-escrow-app",
        "Verified Double-Entry Bank & Escrow App",
        "Examples",
        "Live HTTP banking & escrow ledger proving exact double-entry conservation, daily transfer limits, and no double-release (0 axioms).",
        "examples/VerifiedEscrowApp.taut",
    ],
    [
        "verified-booking-app",
        "Verified Seat Booking & Refund-Fee App",
        "Examples",
        "CLI and HTTP reservations with proved replay safety, seat and funds conservation, and at most one charge and refund per booking.",
        "examples/VerifiedBookingApp.taut",
    ],
    [
        "verified-payroll",
        "Verified Batch Payroll & Ledger",
        "Examples",
        "Payroll ledger using s\"...\" interpolation, .copy(...), foldInvariantSimple, and auto_cases (0 axioms).",
        "examples/VerifiedPayroll.taut",
    ],
    [
        "verified-task-tracker",
        "Verified Task Tracker + JSON REST App",
        "Examples",
        "Full-stack HTTP Task Tracker with JSON API, query params, URL-decoded forms, match guards, XSS escaping, and LTL Always proof (0 axioms).",
        "examples/VerifiedTaskTrackerApp.taut",
    ],
    [
        "tactic-free-proofs",
        "Tactic-Free Short Proofs (Zero by { ... })",
        "Examples",
        "Short proofs written as plain functions: refl, prove, sym/trans/cong, expression calc, and flow-sensitive if.",
        "examples/TacticFreeProofs.taut",
    ],
    [
        "tactic-gallery",
        "Tactic Gallery: one proof per tactic",
        "Examples",
        "Seventeen small proofs covering intros, obtain, exists, discriminate, calc, arith, omega, cc, tauto, and induction on your own functions.",
        "examples/TacticGallery.taut",
    ],
    [
        "verified-io",
        "Verified IO: do-notation, HoareIO & Sorting Pipeline",
        "Examples",
        "Zero-axiom Free Monad IO, balance conservation, Hoare cap invariant, and verified IO sorting pipeline.",
        "examples/VerifiedIO.taut",
    ],
    [
        "advanced-recursion",
        "Mutual, Well-Founded (div/gcd/quickSort) & partial def",
        "Examples",
        "Mutual structural recursion, fuel-free termination_by, and sound isolated partial def.",
        "examples/AdvancedRecursion.taut",
    ],
    [
        "hello",
        "Hello Proof (Gentle Intro)",
        "Examples",
        "Your first inductive proofs, automation, and #eval.",
        "examples/HelloProof.taut",
    ],
    [
        "verified-sort",
        "Verified Insertion Sort",
        "Examples",
        "Running insertion sort with full sortedness & permutation proofs.",
        "examples/VerifiedSort.taut",
    ],
    [
        "safe-vec",
        "Safe Length-Indexed Vectors",
        "Examples",
        "Total vecHead without Option or null — unreachable Nil discharged.",
        "examples/SafeVec.taut",
    ],
    [
        "stdlib-io",
        "stdlib/IO.taut",
        "Stdlib",
        "0-axiom Free Monad IO & Eff trees, runIO trace semantics, monad laws, and HoareIO.",
        "stdlib/IO.taut",
    ],
    [
        "stdlib-wellfounded",
        "stdlib/WellFounded.taut",
        "Stdlib",
        "0-axiom Acc, bigUIntWf, strong induction, divBigUInt, modBigUInt, gcd, and quickSort.",
        "stdlib/WellFounded.taut",
    ],
    [
        "stdlib-sorting",
        "stdlib/Sorting.taut",
        "Stdlib",
        "Full insertion sort correctness (Sorted + count permutation + length).",
        "stdlib/Sorting.taut",
    ],
    [
        "stdlib-queue",
        "stdlib/Queue.taut",
        "Stdlib",
        "Verified amortized two-stack functional Queue.",
        "stdlib/Queue.taut",
    ],
    [
        "stdlib-tree",
        "stdlib/Tree.taut",
        "Stdlib",
        "Verified binary trees with dual induction hypotheses.",
        "stdlib/Tree.taut",
    ],
    [
        "stdlib-nat",
        "stdlib/BigUInt.taut",
        "Stdlib",
        "Natural numbers, arithmetic semiring laws, and ordering.",
        "stdlib/BigUInt.taut",
    ],
    [
        "stdlib-machine-int",
        "stdlib/MachineInt.taut",
        "Stdlib",
        "0-axiom Int32, Int64, UInt32, UInt64 over primitive BigInt with overflow-free, checked, saturating, and wrapping arithmetic.",
        "stdlib/MachineInt.taut",
    ],
    [
        "stdlib-list",
        "stdlib/List.taut",
        "Stdlib",
        "Polymorphic lists, reverseReverse, mapFusion, and length laws.",
        "stdlib/List.taut",
    ],
    [
        "stdlib-verify",
        "stdlib/Verify.taut",
        "Stdlib",
        "0-axiom foldLeft, ForallList, foldInvariant, and collection preservation properties.",
        "stdlib/Verify.taut",
    ],
    [
        "stdlib-result",
        "stdlib/Result.taut",
        "Stdlib",
        "0-axiom Result[E, A] error handling with verified functor & monad laws.",
        "stdlib/Result.taut",
    ],
    [
        "stdlib-strmap",
        "stdlib/StrMap.taut",
        "Stdlib",
        "0-axiom String-keyed map with McCarthy select-update specifications.",
        "stdlib/StrMap.taut",
    ],
    [
        "stdlib-json",
        "stdlib/Json.taut",
        "Stdlib",
        "0-axiom total JSON AST, RFC 8259 encoder, field accessors, and structural parser.",
        "stdlib/Json.taut",
    ],
    [
        "stdlib-string",
        "stdlib/String.taut",
        "Stdlib",
        "0-axiom String primitives (strIndexOf, strReplace, strTrim, strStartsWith, strSplit, htmlEscape, jsonEscape).",
        "stdlib/String.taut",
    ],
    [
        "stdlib-web",
        "stdlib/Web.taut",
        "Stdlib",
        "0-axiom HTTP types, URL/query/form parsing, XSS-safe HTML builders, and WebApp[S].",
        "stdlib/Web.taut",
    ],
    [
        "stdlib-option",
        "stdlib/Option.taut",
        "Stdlib",
        "Verified Option functor and monad laws.",
        "stdlib/Option.taut",
    ],
    [
        "stdlib-vec",
        "stdlib/Vec.taut",
        "Stdlib",
        "Length-indexed dependent vectors.",
        "stdlib/Vec.taut",
    ],
    [
        "stdlib-prelude",
        "stdlib/Prelude.taut",
        "Stdlib",
        "Core logic (Prop, Eq, And, Or, Exists, Subset, Pair, Bool).",
        "stdlib/Prelude.taut",
    ],
];

/// Name, title and file of the documents.
pub const ENGLISH: [[&str; 3]; 15] = [
    ["tutorial", "00 Beginner's Tour (First 15 Minutes)", "docs/TUTORIAL.md"],
    ["getting-started", "01 Getting Started", "docs/GETTING_STARTED.md"],
    ["proofs-for-programmers", "02 Proofs, Tactics & Ordinary Code", "docs/PROOFS_FOR_PROGRAMMERS.md"],
    ["language", "03 Language Guide", "docs/LANGUAGE.md"],
    ["tactics", "04 Tactic Cookbook", "docs/TACTICS_COOKBOOK.md"],
    ["contracts", "05 Contracts, Refinements & Stdlib", "docs/CONTRACTS.md"],
    ["erasure", "06 Proof Erasure", "docs/ERASURE.md"],
    ["io-verification", "07 Verifying Effectful & IO Programs", "docs/IO_VERIFICATION.md"],
    ["troubleshooting", "08 Kernel & Type Error Guide", "docs/TROUBLESHOOTING.md"],
    ["coc-cic", "09 CoC & CIC: Inside the Program Verifier", "docs/COC_CIC.md"],
    ["kernel", "10 Trusted Kernel Architecture", "docs/KERNEL.md"],
    ["ai-guide", "11 AI Agent Guide", "docs/AI_AGENT_GUIDE.md"],
    ["ai-protocol", "12 JSON-RPC Protocol Reference", "docs/AI_PROTOCOL.md"],
    ["ai-native", "13 AI-Native Verification Language", "docs/AI_NATIVE.md"],
    ["native-mc", "14 Native Compilation, Model Checking & SInt16/32/64", "docs/NATIVE_AND_MODEL_CHECKING.md"],
];
pub const JAPANESE: [[&str; 3]; 15] = [
    ["tutorial", "00 Tautic 入門ツアー（最初の 15 分）", "docs/ja/TUTORIAL.md"],
    ["getting-started", "01 はじめに", "docs/ja/GETTING_STARTED.md"],
    ["proofs-for-programmers", "02 証明・タクティクと通常コードの関係", "docs/ja/PROOFS_FOR_PROGRAMMERS.md"],
    ["language", "03 言語ガイド", "docs/ja/LANGUAGE.md"],
    ["tactics", "04 タクティク・クックブック", "docs/ja/TACTICS_COOKBOOK.md"],
    ["contracts", "05 契約・篩型・検証済み標準ライブラリ", "docs/ja/CONTRACTS.md"],
    ["erasure", "06 証明の消去", "docs/ja/ERASURE.md"],
    ["io-verification", "07 IO・副作用プログラムの形式検証", "docs/ja/IO_VERIFICATION.md"],
    ["troubleshooting", "08 カーネル・型エラー解決ガイド", "docs/ja/TROUBLESHOOTING.md"],
    ["coc-cic", "09 CoC / CIC 入門：プログラム検証器の正体", "docs/ja/COC_CIC.md"],
    ["kernel", "10 信頼カーネルのアーキテクチャ", "docs/ja/KERNEL.md"],
    ["ai-guide", "11 AI エージェント連携ガイド", "docs/ja/AI_AGENT_GUIDE.md"],
    ["ai-protocol", "12 JSON-RPC プロトコル仕様", "docs/ja/AI_PROTOCOL.md"],
    ["ai-native", "13 AI ネイティブ検証言語設計", "docs/ja/AI_NATIVE.md"],
    ["native-mc", "14 直接コンパイル・モデル検査・固定幅整数", "docs/ja/NATIVE_AND_MODEL_CHECKING.md"],
];

/// What an error means, for people who are new to proofs.
pub fn advice(code: &str) -> &'static str {
    match code {
        "K005" => {
            "Universe safety: a Type0 data type cannot store Type0 types inside itself. Try declaring the enum as `: Type1`."
        }
        "K006" => {
            "Positivity safety: an inductive type cannot appear to the left of `=>` in its own constructor (this prevents Curry's paradox)."
        }
        "K020" => {
            "Termination safety: recursive functions must pass a strictly smaller pattern-matched subterm on each recursive call (e.g. `pred` from `case BigUInt.Succ(pred)`)."
        }
        "K025" => {
            "Proof erasure safety: `Prop` types with multiple constructors (`Or`, `Exists`) cannot produce computational `Type` values. Use `Subset` or `Either` for computational witnesses."
        }
        "K026" | "E071" => {
            "Exhaustiveness safety: every constructor of the matched enum must be handled (or add a `case _ => ...` fallback)."
        }
        "K030" => {
            "Partial soundness: `partial def` cannot return a `Prop` type and properties cannot be marked `partial`."
        }
        "K031" => {
            "Total/partial isolation: total definitions and properties cannot call `partial def` functions. Use `termination_by { ... }` for kernel-verified well-founded recursion."
        }
        "E042" | "K011" => {
            "Type mismatch: check the expected vs found types above. For equalities, try `simp`, `arith`, or `rewrite(...)`."
        }
        "T010" => {
            "Reflexivity (`refl`) only closes goals that are already equal by computation. Try `simp`, `arith`, or `rewrite(...)` first."
        }
        "T015" => {
            "Rewrite pattern not found in the goal: check whether `simp` needs to unfold a definition first, or try `rewriteRev(...)` for the opposite direction."
        }
        "E020" => {
            "Some proof goals remain open — inspect the remaining goal(s) or place `?todo` to see tailored tactic suggestions."
        }
        "E090" => {
            "Falsified specification: the bounded counterexample finder discovered concrete inputs that violate this property, ensures contract, or machine invariant. Inspect the counterexample bindings and fix the specification or code."
        }
        "E091" => {
            "#refute did not find a counterexample: the proposition may be valid, or its preconditions may be unsatisfiable (vacuous)."
        }
        "E092" => {
            "#model_check failed. Inspect the reported counterexample, search scope, or input error."
        }
        "E093" => {
            "#model_check could not complete its search. Inspect the report for an exhausted limit or a predicate or transition the checker could not evaluate."
        }
        _ => {
            "Tip: You can replace an unfinished proof step with `?help` to inspect the exact hypotheses, goal type, and suggested tactics."
        }
    }
}
