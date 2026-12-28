# Tautic Language Guide

This guide explains the language with examples. The [specification](REFERENCE.md) defines the syntax, the operators and the rules for names precisely. [Compatibility](COMPATIBILITY.md) lists what changed in earlier versions and what is planned for version 1.0.

Every `def` body requires braces, even for one expression. With `import Prelude.*`, write `def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n }`. This also applies to `partial def` and each definition in `mutual`. Wrap a `do` block as `= { do { ... } }`. Omitting the outer braces raises `P082`. Proofs still use `property ... = by { ... }`.

`BigInt` is the arbitrary-precision signed integer type, with literals such as `42z` and `-1z`. `BigUInt` is an integer of any size that is never negative, so `2 - 5` is `0`. `strToBigInt` gives `0z` for invalid input. Use `parseBigInt` from `String.*` to distinguish invalid input from zero. It returns `Option[BigInt]`.

Tautic uses Scala-style braces and ignores indentation. Write `if (condition) a else b` and use braces for branches with several statements.

## Everyday syntax

```tautic
object Alerts {
  import List.*

  def labels(lines: List[String]): List[String] = {
    lines.filter { line => line.contains("ERROR") }.map { line =>
      val message = line.trim
      "alert: " + message
    }
  }

  def main: List[String] = { labels(["ok", " ERROR timeout "]) }
  property result: main === ["alert: ERROR timeout"] = by { refl }
}
```

- Group declarations in `object Name { ... }`. Group nullary cases as `enum Color { case Red, Green, Blue }`.
- Write `List[A]` for the type and `[a, b]` or `[]` for values. Match with `case []` and `case x :: xs`. Function arguments and list elements can have a trailing comma.
- Pass a final callback as `choose(a, b) { (x, y) => x.length - y.length }`. Its type can be `(String, String) => BigInt` or `(x: String, y: String) => BigInt`. A thunk has type `() => A`. Call it with `f()`. The value `()` denotes `Unit.Mk`.
- Use `+` between strings and `++` between lists. Use `n.toString` for a `BigInt` or interpolate it with `s"count=${n}"`. String methods include `.length`, `.trim`, `.contains(s)`, `.startsWith(s)`, `.indexOf(s)`, `.slice(start, end)` and `.replace(old, replacement)`.
- Write `Eff[Console, String]` for a console computation. The first executed `yield` exits just the enclosing `do` block. In a job, `lines(path, seed) { (acc, line) => ... }` folds a file.
- With `Pooled.*` and `Resources.*`, use `parallel.group(limit = 2)(first, second)` for delayed effects. `parallel.dynamic(groups, limit = 4)` refills each free worker, while `parallel.pooled(limit = 4)(a, b)` joins each round. These forms default to `ResourceRow` and accept an explicit row such as `parallel.dynamic[Row](groups, limit = 4)`. Use `parallel(limit = 2)(...)` for resource-checked jobs.
- Use `localMemory(["old"]) { cells => cells(0) = "new"; cells(0) }` for private mutable cells. `Region { cells => ... }` builds a reusable program. Bind a read with `val old = cells(i)` before using it in a branch or closure. The array itself cannot escape. An invalid index returns `None`.

See [ScalaStyle](../examples/ScalaStyle.taut), [ShardAudit](../examples/ShardAudit.taut) and [PrivateMemory](../examples/PrivateMemory.taut) for checked examples.

## Exports and import aliases

Other files can name a declaration only if `export` stands before it. Each file can use the name of a declaration without `export` for something else.

```tautic
object Report {
  import Prelude.*
  import BigUInt as N

  def twice(n: N.BigUInt): N.BigUInt = { N.add(n, n) }
  export def total(borrow n: N.BigUInt): N.BigUInt = { twice(n) }
  property three: total(3) === 6 = by { refl }
}
```

- `export` goes directly before `def`, `partial def`, `val`, `property`, `spec`, `enum`, `case class`, `trait`, `given`, `axiom`, `machine` or `foreign`, after annotations. In a `mutual` block, write it before each declaration.
- An exported function writes `own`, `borrow` or `once` for its parameters. See [Ownership](OWNERSHIP.md). Without `export`, this is inferred.
- An import does not bring in what the imported module imports. The error names the import to add. To pass a name on, import it and write `export { name, other }`.
- `export` decides about names, not about definitions. Proofs in other files can still unfold an exported function that calls a local one.
- Within a project, exported names share one namespace. Two imported files that export the same name conflict even when one of them has an alias. Names from [packages](#packages) and from the standard library do not conflict.

`import BigUInt as N` makes the exported names of `BigUInt.taut`, including its types, available as `N.add` and `N.BigUInt`. Without a separate `import BigUInt.*`, writing `add` alone is an error (`E061`) and the message suggests `N.add`. Constructors keep their short names. An alias starts with an uppercase letter and must differ from other aliases and from types declared in the file.

`import BigUInt.{add}` leaves out the other names of `BigUInt.taut`, such as `mul` and the type `BigUInt`. Write `BigUInt.mul`, or list them.

`tautic surface FILE` prints the exported declarations of a file with their types, without the bodies.

## Packages

After [`tautic add`](TOOLING.md#use-packages-tautic-add-tautic-fetch), import a module of a package with the name of the package in front:

```scala
import csvkit.Table.*          // every name that Table.taut declares
import csvkit.Table.{parse}    // only parse
import csvkit.Table as T       // T.parse, T.Row, T.Row(1z, "a")
```

- A package has names of its own. Your project may declare `parse` too, and two packages may both have a module `Table`. A name declared in your project comes first.
- If two imported modules declare a name that you use, the error lists both (`E061`). Give one of them an alias and write `T.parse`.
- An import shows what the module itself declares, not what it imports in turn.
- A package sees only its own modules, the packages in its own manifest and the standard library, never your project.
- Declarations of a package or of your project come before those of the standard library with the same name. Write `List.length` for the one of the library.

## Operators

The operators are fixed. A file cannot add one, so it can be parsed from front to back without reading its imports. Import `Prelude.*` for `not A`, `A and B` and `A or B`. The expression `not x === y` means `not (x === y)`, and `not A and B` means `(not A) and B`. Both `and` and `or` associate to the left.

To use `+`, `-`, `*`, `/` or `%` with your own type, give a function the method name `plus`, `minus`, `times`, `div` or `mod`. The type of the left side decides which function is called.

~~~tautic
import Prelude.*

case class Point(x: BigInt, y: BigInt)

@method(plus)
def addPoints(a: Point, b: Point): Point = { Point(a.x + b.x, a.y + b.y) }

property sum: Point(1z, 2z) + Point(3z, 4z) === Point(4z, 6z) = by { refl }
property same(a: Point, b: Point): a + b === addPoints(a, b) = by { refl }
~~~

Logical symbols can be written instead of the words. Both spellings mean the same.

| Symbol | Same as | Symbol | Same as |
| --- | --- | --- | --- |
| `∧` | `and` | `∃` | `exists` |
| `∨` | `or` | `≤` | `<=` |
| `¬` | `not` | `≥` | `>=` |
| `→` | `=>` | `≠` | `!==` |
| `∀` | `forall` | | |

See [Symbols.taut](../examples/Symbols.taut).

## Constructing and matching proofs

A proof of `A and B` contains both proofs. Build it and match it with `And(a, b)`. For `A or B`, use `Or.Left(a)` or `Or.Right(b)`. The tags distinguish the two choices even for `A or A`. The operator `and` binds more tightly than `or`.

~~~tautic
object ProofValues {
  import Prelude.*

  def swap[A: Prop, B: Prop](p: A and B): B and A = {
    p match {
      case And(a, b) => And(b, a)
    }
  }

  def flip[A: Prop, B: Prop](p: A or B): B or A = {
    p match {
      case Or.Left(a) => Or.Right(a)
      case Or.Right(b) => Or.Left(b)
    }
  }
}
~~~

See [ProofValues](../examples/ProofValues.taut) for the equal-type case. The elimination rules for `Prop` still apply. To branch on a tag at runtime, use `Either[A, B]`.

## Declarations

### Inductive Data Types (`enum`)
```tautic
enum BigUInt: Type {
  case Zero
  case Succ(pred: BigUInt)
}

// Indexed inductive family
enum Vec[Element](size: BigUInt): Type {
  case Nil: Vec[Element](BigUInt.Zero)
  case Cons(tailSize: BigUInt, head: Element, tail: Vec[Element](tailSize)): Vec[Element](BigUInt.Succ(tailSize))
}

// Propositions live in Prop (completely erased by the compiler!)
enum Le(lower: BigUInt, upper: BigUInt): Prop {
  case Refl(value: BigUInt): Le(value, value)
  case Step(lower: BigUInt, upper: BigUInt, prev: Le(lower, upper)): Le(lower, BigUInt.Succ(upper))
}
```

### Records (`case class`)
```tautic
case class Pair[First, Second](first: First, second: Second)

def swap[A, B](pair: Pair[A, B]): Pair[B, A] = {
  Pair(pair.second, pair.first)
}
```

### Traits and given values (`trait`, `given`, `using`)

A `trait` names operations and laws that a type can have. A `given` provides them for one type. A `using` parameter receives such a value, and a call names it.

```tautic
import Prelude.*
import List.*

trait Monoid[A] {
  def combine(x: A, y: A): A
  def empty: A
  property left(x: A): combine(empty, x) === x
}

given sum: Monoid[BigInt] {
  def combine(x, y) = x + y
  def empty = 0z
  property left(x) = by { omega }
}

def concat[A](using Monoid[A])(items: List[A]): A = {
  items match {
    case [] => Monoid.empty
    case item :: rest => item.combine(concat(rest))
  }
}

#eval concat(using sum)([1z, 2z, 3z]) // 6
```

- `Monoid.combine(x, y)` and `x.combine(y)` use the value that fits the type. `Monoid.empty[BigInt]` states the type.
- Put `(using ...)` right after the type parameters. Write `(using m: Monoid[A])` to refer to a law as `m.left(x)`.
- A `given` can have parameters of its own, as in `given both[A, B](using Monoid[A], Monoid[B]): Monoid[Pair[A, B]]`.
- A trait can have a field whose type is another trait. A `Group` with a `Monoid` field also serves where a `Monoid` is needed.
- Name the value at the call: `concat(using sum)(items)`, or `concat(using both(using sum, sum))(pairs)`. The compiler never searches the `given`s, so an import cannot change what a call means.
- Inside a function, a call may leave it out when a parameter in scope has the type, as `concat(rest)` does above. Otherwise the call is an error (`E122`) that names the `given`s that fit.

The value is an ordinary argument, and the kernel checks it like any other. Native code clones the value of a trait at each use. See [Traits.taut](../examples/Traits.taut).

### Types as values (universes)

Types can be elements of a list, arguments of a function and sides of an equation. Definitions written for `Type` work there without changes.

```tautic
import Prelude.*
import List.*

def columns: List[Type] = { [String, BigInt] ++ [Bool] }

property columnCount: length(columns) === 3 = by { refl }

property sameLists(left: Type, right: Type, same: left === right): List[left] === List[right] = by {
  rewrite(same)
  refl
}
```

- `Type` itself has the type `Type1`, which has the type `Type2`, and so on. A list of types lives in `Type1`.
- When a use needs a larger universe, the compiler makes a copy of the definition with every universe raised, and the kernel checks it. Messages and goals show the copy as `List^1`. Compiled code has no copies, because types are erased.
- Traits work the same way. A `given` for `Monoid[List[A]]` also joins lists of types.
- `enum`, `case class` and `trait` live in the lowest universe that holds their fields. Write `: Type1` to state it.

`List^1[BigInt]` and `List[BigInt]` are different types. A function such as `f[A, B](xs: List[A], y: B)` therefore cannot take a `List[BigInt]` together with a type for `y`. An axiom holds only in the universe where it was declared. See [Universes.taut](../examples/Universes.taut).

### Recursive Functions (`def`) & Properties (`property` / `spec`)
- Implicit type parameters `[A, B]` are inferred automatically at call sites.
- Decreasing inductive parameters are detected automatically (or specified with `@decreasing(paramName)`).
- Properties can be proved either as direct functional proof terms or with `by { ... }` tactic blocks.

```tautic
import Prelude.*
import BigUInt.*

@simp
property plusZero(value: BigUInt): value + 0 === value = by {
  induction(value) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      simp(ih)
    }
  }
}
```

### Mutual Structural Recursion (`mutual { ... }`)
Mutually recursive functions decreasing structurally on a shared inductive type are verified by the kernel via `MutualFix`:

```tautic
import Prelude.*
import BigUInt.{BigUInt}

mutual {
  def isEven(value: BigUInt): Bool = {
    value match {
      case BigUInt.Zero => true
      case BigUInt.Succ(pred) => isOdd(pred)
    }
  }

  def isOdd(value: BigUInt): Bool = {
    value match {
      case BigUInt.Zero => false
      case BigUInt.Succ(pred) => isEven(pred)
    }
  }
}
```

### Nested and mutual types

A constructor can put its own type inside another type, as in `List[Rose[A]]`. Types that refer to each other go in one `mutual` block. Functions over them go in a separate `mutual` block, with one function for each type:

```tautic
object Folders {
  import Prelude.*
  import List.*

  mutual {
    case class Folder(name: String, items: List[Item])

    enum Item {
      case File(name: String, bytes: BigInt)
      case Sub(folder: Folder)
    }
  }

  mutual {
    def total(folder: Folder): BigInt = { totals(folder.items) }

    def totals(items: List[Item]): BigInt = {
      items match {
        case Nil => 0z
        case Cons(File(_, bytes), rest) => bytes + totals(rest)
        case Cons(Sub(folder), rest) => total(folder) + totals(rest)
      }
    }
  }
}
```

To prove a fact by induction on such types, write one `property` for each type in a `mutual` block. A recursive call on a smaller part is the induction hypothesis. See [NestedTypes.taut](../examples/NestedTypes.taut).

- The types of a block have the same type parameters and the same universe (`K037`).
- A type can be nested only where the outer type uses its parameter positively. `List`, `Option` and `Pair` qualify. A type with a field `A => BigUInt` does not (`K006`).
- A recursive call must receive a part that a pattern or a field gives. `children.map(size)` is not accepted, so write the function over the list.
- The `induction` tactic gives hypotheses only for direct fields such as `Expr`, not for the elements of `List[Expr]` or for the other types of the block.
- `requires`, `ensures` and `termination_by` are not available inside `mutual`.

### Well-Founded Recursion (`termination_by` / `decreasing_by`)
Import `WellFounded.*` to write fuel-free general recursive algorithms (such as Euclidean `gcd`, `divBigUInt`, `modBigUInt`, and `quickSort`) backed by 0-axiom constructive `Acc[BigUInt, Lt]` proofs. All `Acc` and `Lt` proofs live in `Prop` and are completely erased by the compiler:

```tautic
import BigUInt.*
import List.*
import WellFounded.*

def sortDemo(items: List[BigUInt]): List[BigUInt] = {
  items match {
    case [] => []
    case pivot :: rest => {
      val smaller = rest.filter { elem => elem <= pivot }
      val larger = rest.filter { elem => pivot < elem }
      sortDemo(smaller) ++ (pivot :: sortDemo(larger))
    }
  }
} termination_by {
  length(items)
}
```

If an algorithm uses a custom measure decrease, supply an explicit `decreasing_by { ... }` tactic block or annotate a helper property with `@wf`.

### Sound Isolated General Recursion (`partial def`)
For computations whose termination is unknown or unbounded (such as Collatz sequences or event loops), mark a function `partial def`. To preserve logical soundness:
- A `partial def` cannot return `Prop` (`K030`), and properties cannot be marked `partial`.
- Total definitions and properties cannot reference any `partial def` (`K031`).
- `NbE` never unfolds `partial def` during type checking; `#eval` evaluates it with a bounded step limit, and the compiler emits ordinary recursion and lists it under `partialFunctions` in its manifest (rejected when `--total` is passed).

```tautic
import BigUInt.*
import WellFounded.*

partial def collatzSteps(value: BigUInt): BigUInt = {
  if (value <= 1) {
    0
  } else {
    if (modBigUInt(value, 2) == 0) { 1 + collatzSteps(divBigUInt(value, 2)) }
    else { 1 + collatzSteps(3 * value + 1) }
  }
}
```

## Operators & Sugar
| Syntax | Meaning |
|---|---|
| `a === b`, `a !== b` | Propositional equality `Eq` and inequality `Not(Eq)` |
| `P and Q`, `P or Q`, `not P` | Logical `And`, `Or`, `Not` |
| `forall (x: A) => B` | Dependent function / universal quantification (`Pi`) |
| `exists (x: A) => P` | Existential proposition (`Exists`) |
| `a + b`, `a - b`, `a * b` | Arithmetic on `BigUInt` and `BigInt`. On `BigUInt`, `2 - 5` is `0` |
| `a / b`, `a % b` | `BigInt` division, rounded toward zero, and its remainder. Division by zero gives `0` |
| `a == b`, `a != b`, `a <= b`, `a < b` | Comparisons that give a `Bool` |
| `a && b`, `a \|\| b`, `!a` | Boolean operations (`andBool`, `orBool`, `notBool`) |
| `h :: t`, `xs ++ ys`, `[1, 2, 3]`, `[]` | `List.Cons`, `append`, and list literals / list patterns |
| `xs.length`, `pair.first` | UFCS method calls and `case class` field projections |
| `map(bigIntToString, ns)` | A built-in operation as a function value, without a lambda |
| `0, 1, 2`, `true, false` | Number and `Bool` literals. `1` is a `BigInt`, or a `BigUInt` where one is expected, see [Numbers](REFERENCE.md#numbers-without-a-suffix) |
| `1.5`, `2.0e-7`, `x * y / 2.0`, `x < y` | `Float64` literals, `+ - * /` and comparisons, after `import Float.*`. See [Floating point](DATA_LIBRARY.md#floating-point) |
| `do { val x <- act; ... }` | Monadic `do`-notation for `AppIO`, `Option`, `Result` and every type with a [method](REFERENCE.md#methods) or an in-scope function `bind` |

## Monadic `do { ... }` Notation

Inside `do { ... }`, `val x <- action` desugars to `bind(action, x => rest)`, `val x = expr` creates a pure local binding, and a standalone expression statement `action` chains via `bind(action, _ => rest)`. Because `do` is contextual (only active before `{`), identifiers named `do` remain valid everywhere else. See [IO_VERIFICATION.md](IO_VERIFICATION.md) for verified IO programs and `HoareIO` invariants.

## Equational Reasoning (`calc { ... }`) & Tactic-Free Proof Expressions

Inside `calc { ... }`, each step accepts `by { ... }`, `using proofExpr`, `= proofExpr`, or no justification at all when the step holds by computation (`refl`):

```tautic
import List.*

property calcExample[Element](first: List[Element], second: List[Element], third: List[Element]):
  length((first ++ second) ++ third) === length(third) + (length(first) + length(second)) = {
  calc {
    length((first ++ second) ++ third)
    === (length(first) + length(second)) + length(third) by { simp }
    === length(third) + (length(first) + length(second)) using prove
  }
}
```

For short tactic-free proofs (see `examples/TacticFreeProofs.taut`), Tautic also provides contextual expression-level helpers (never shadowing user variables of the same name):
- `refl` — type-inferred `Eq.Refl`
- `prove` — one-word 0-axiom automatic proof expression (`refl` / `arith` / `omega` / `cc` / `tauto` / `simp(*)` / `decide` / `auto`)
- `sym(eq)`, `trans(eq1, eq2)`, `cong(fn, eq)` — type-inferred equality combinators
- Flow-sensitive `if (cond) { ... } else { ... }` in `Prop` positions — automatically supplies `cond === true` / `cond === false` to each branch
- Direct structural recursion in `property` definitions (checked by the kernel's `Termination` checker)

## Built-In Tactics (`by { ... }`)
- **Structure**: `intro(x)`, `intros(x, y)`, `revert(x)`, `rename(old, new)`, `exact(term)`, `apply(term)`, `refine(term)`, `assumption`, `have(name: Type) { ... }`, `specialize(hyp, arg1, ...)`, `obtain(x, h) = expr`
- **Equality**: `refl`, `symmetry`, `trans(mid)`, `rewrite(h1, ...) [in h | in *]`, `rewriteRev(h1, ...) [in h | in *]`, `subst(eq)`, `congr`
- **Inductives**: `induction(x) { case ... => { ... } }`, `cases(expr[, eqHyp]) { case ... => { ... } }`, `by_cases(cond[, h])`, `discriminate`, `injection(h, name)`
- **Logic**: `split`, `left`, `right`, `exists(witness)`, `contradiction`, `exfalso`, `tauto` (complete intuitionistic propositional solver, 0 axioms)
- **Automation**: `unfold(defName)`, `simp[(lem, *)] [in h | in *]`, `arith` / `ring` (polynomial equalities on `BigUInt`, `BigInt` and any type with a `CommRing`), `omega` / `lia` (linear facts on `BigUInt` with subtraction, polynomial equalities and inequalities on `BigInt`), `cc` (congruence closure + injectivity/disjointness), `trivial`, `decide`, `auto` (or `tautic`)
- **Combinators**: `t1 <;> t2`, `all { ... }`, `try { ... }`, `repeat { ... }`, `first { t1 | t2 | ... }`
- **Development**: `?holeName`, `sorry` (explicitly tracked in kernel trust reports!)
