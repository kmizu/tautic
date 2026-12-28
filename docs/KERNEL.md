# Tautic Trusted Kernel Architecture

[Lean 4 verification](../verification/lean/README.md) distinguishes typed βη conversion, computational conversion with inductives and comparison with the kernel in Rust. Run `verification/verify.sh` to reproduce the checks.

*New to dependent type theory? Start with [CoC & CIC: Inside the Program Verifier](COC_CIC.md) for a self-contained explanation of Curry-Howard, `Pi` types, inductive motives, NbE conversion, and why each soundness guard blocks a concrete paradox.*

Tautic follows the **de Bruijn criterion**: all surface elaboration, metavariable unification, pattern compilation, tactic scripts, automated proof search (`auto`), and AI agent sessions are **untrusted**. Every declaration and proof term must pass through the small, independent Trusted Kernel (`tautic.kernel`) before entering `KernelEnv`.

## sbt module boundary

The dependency runs from `root` to `kernel`. Sources in `kernel/src/main/scala/tautic/kernel/` compile against the Scala standard library and the JDK alone. A reference from the kernel to the parser, elaborator or backends fails at `kernel/compile`. The Scala package remains `tautic.kernel`.

- `sbt kernel/test` runs `KernelSoundnessSuite`, which builds core terms directly.
- `sbt kernel/package` produces a standalone kernel JAR under `kernel/target/`.
- `sbt test` runs both modules. `AdversarialSoundnessSuite` exercises the kernel through Tautic source files and the standard library, so it runs as an integration test in `root`.

Run `verification/verify.sh` to check the [Lean 4 proofs, kernel replay and environment audit](../verification/lean/README.md). See the [Japanese verification report](ja/KERNEL_VERIFICATION.md) for counterexamples and remaining proof obligations.

## Seven kernel checks

1. **Universe Stratification (`Term.scala` / `TypeChecker.scala`)**
   - `Prop : Type(0)` and `Type(i) : Type(i + 1)` with cumulative subtyping `Type(i) <= Type(j)` for `i <= j`.
   - `Type(i) : Type(i)` is rejected, preventing Girard's / Russell's paradox.
   - Predicativity of `Type(k)` inductives: constructor fields of a `Type(k)` inductive cannot live in `Type(j)` for `j > k`.
   - The kernel has no universe variables. The elaborator makes a copy such as `List^1` for a larger universe, and the kernel checks it like any other declaration. Axioms are never copied.

2. **Strict Positivity (`Positivity.scala`)**
   - Inductive types cannot appear to the left of an arrow (`=>`) in any constructor field, nor inside arbitrary applications or their own result indices.
   - Types can be declared as a block (`checkInductives`). The rule then covers every type of the block. The types share their parameters and universe (`K037`).
   - A type of the block may be a parameter of an earlier type, as in `List[Rose[A]]`. The constructors of the outer type are checked again with that parameter filled in. The outer type must live in the same universe, and its parameters cannot depend on other fields.
   - Transparent definitions (like `def Not(P: Prop): Prop = { P => False }`) are expanded prior to positivity checking, preventing hidden negative occurrences and Curry's paradox.

3. **Subsingleton `Prop` Elimination (`TypeChecker.scala`)**
   - `Prop` is impredicative for `Pi` types and proof-irrelevant.
   - Eliminating a `Prop` inductive into `Type(k)` is allowed **only** when the inductive is a subsingleton (0 constructors like `False`, or 1 constructor whose every field lives in `Prop` or is forced directly by a result index, like `Eq`, `True`, and `Acc`). Nested and mutual propositions never qualify.
   - Eliminating `Or` or `Exists` into `Type` is rejected (`K025`), restricting dependence of computational results on proof branching.

4. **Structural & Mutual Termination Checking (`Termination.scala`)**
   - Every recursive `Fix` and mutually recursive `MutualFix` must have an inductive decreasing parameter at `recArgIdx`. Mutual definitions decrease on one type, on types of one block, or on such a type and the types it is nested in.
   - Every recursive call must be fully applied up to `recArgIdx` with a structurally strictly smaller subterm obtained from pattern matching on the decreasing parameter (including higher-order recursive fields such as `Acc.Intro`, which enables 0-axiom well-founded recursion via `termination_by`).
   - A match on data, such as the projection `folder.items`, counts as a subterm when every branch returns one. Recursion on proofs does not use this rule or nested types.
   - Lean proves that values of a block of types, including the types it is nested in, have no infinite descent ([`Blocks.calls_wf`](../verification/lean/Tautic/Blocks.lean)). That the Scala checker follows this model is tested, not proved.
   - Unapplied or non-decreasing recursive references are rejected (`K020`), preventing `def loop(n: BigUInt): False = { loop(n) }` and mutual non-terminating cycles.
   - During NbE (`NbE.scala`), `Fix` and `MutualFix` only unfold when their decreasing argument is a constructor value (`VCtor`). Termination of the full normalizer remains unproved.
   - `NbE.Fuel` can hold a table of faster versions of `@ground` definitions (`natives`). Only running a program fills it, for the digests of [Hash](../stdlib/Hash.taut). The kernel and everything that checks a proof make their own `Fuel` with an empty table, so a proof never depends on these versions.
   - Application typing always checks the argument, but evaluates it only when the result type mentions the bound variable. The same holds for the scrutinee of a `match`. Lean proves that the type is otherwise the same for any argument ([`Binding.inst_unused`](../verification/lean/Tautic/Binding.lean)).

5. **Total / Partial Isolation (`TypeChecker.scala`, `Env.scala`)**
   - `partial def` declarations may use unrestricted recursion, but cannot return a `Prop` type or universe sort (`K030`), are stored opaque in `KernelEnv` (never unfolded during type checking), and cannot be referenced by any total `def`, `property`, `enum`, or `axiom` (`K031`).
   - `#eval` evaluates `partial def` under both step and recursion-depth guards (`E033`), and the compiler lists such functions as `partialFunctions` in `ExtractionManifest` (`--total` forbids any partial function).

6. **Exhaustiveness Checking (`TypeChecker.scala`)**
   - Every core `Match` must supply branches covering every constructor of the inductive type in order.
   - Surface matches on indexed families that omit provably unreachable constructors (such as `Vec[A](BigUInt.Succ(n))` omitting `Vec.Nil`) are compiled by the elaborator into discriminating motives and still verified in full by the kernel.

7. **Explicit Axiom & `sorry` Tracking (`Env.scala`)**
   - `KernelEnv` transitively tracks `axiomsUsed` for every checked definition and property.
   - `--strict` checking and compilation fail if any axiom or `sorry` is used anywhere in the dependency cone.
   - `--strict --classical` accepts the three axioms of [Classical](../stdlib/Classical.taut) and no others. They are compared by their statements, so another axiom with the same name fails.
