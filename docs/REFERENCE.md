# Tautic Language Specification

This page defines which source text is a Tautic program and what its parts mean. For an introduction with explanations, read the [language guide](LANGUAGE.md). The tables of reserved words, operators, annotations, directives and tactics are compared with the compiler on every change, and every example marked `tautic` is checked.

What may change between versions is described in [Compatibility](COMPATIBILITY.md).

## Lexical structure

A source file is UTF-8 text with the extension `.taut`. Spaces, tabs and line breaks separate tokens. Indentation has no meaning.

**Comments** run from `//` to the end of the line, or from `/*` to `*/`. Block comments nest.

**Identifiers** start with a letter or `_` and continue with letters, digits, `_` and `'`. Letters outside ASCII are allowed. `_` alone is not a name. It stands for something unnamed. `Type0`, `Type1` and so on are universes, not identifiers.

**Reserved words** cannot be used as names:

<!-- table: reserved -->
| Use | Words |
| --- | --- |
| Declarations | `object` `import` `enum` `case` `class` `def` `partial` `mutual` `val` `property` `spec` `axiom` |
| Clauses | `termination_by` `decreasing_by` `returning` |
| Expressions | `match` `if` `else` `by` `calc` `forall` `exists` `true` `false` `sorry` |
| Universes | `Prop` `Type` |

**Contextual words** have a meaning only in certain positions and remain usable as names elsewhere:

<!-- table: contextual -->
| Position | Words |
| --- | --- |
| Start of a declaration | `private` `prefix` `infix` `trait` `given` `foreign` `machine` |
| Inside a declaration or import | `as` `alias` `using` `requires` `ensures` `own` `borrow` `once` `takes` `observes` |
| Start of an expression or statement | `do` `yield` `job` `parallel` `assert` `verify` |

**Literals**

| Form | Type |
| --- | --- |
| `0`, `42`, `1_000` | `BigInt` or `BigUInt`, see [Numbers](#numbers-without-a-suffix). Above 2147483647 it is a `BigUInt` only where one is expected |
| `42z`, `1_000z` | `BigInt` |
| `1.5`, `2.0e-7` | `Float64`, with `import Float.*`. Digits are required on both sides of the point |
| `"text"` | `String`, on one line, with the escapes `\n` `\r` `\t` `\\` `\"` |
| `s"n=${n + 1} of $total"` | `String`. `$$` or `\$` gives a dollar sign |
| `true`, `false` | `Bool` |
| `[a, b]`, `[]` | `List` |
| `()` | `Unit` |

**Symbols** are runs of `! # $ % & * + - / : < = > ? @ \ ^ | ~` and of mathematical, currency and other symbols outside ASCII. A run is split from the left into the longest operators that the file can see.

**Line breaks** end nothing by themselves, with one exception: `(` or `[` at the start of a line begins a new expression. An operator at the start of a line continues the expression before it. A `;` may separate declarations, statements and tactics.

## Files and names

A file contains declarations, usually inside `object Name { ... }`. The name of the file, not of the object, is the name of the module.

```ebnf
import   = "import" module [ "." ( "*" | name | "{" name { "," name } "}" ) | "as" Name ]
module   = [ package "." ] Name
```

- `import M` and `import M.*` bring in the public names of the module `M`.
- `import M.{a, b}` and `import M.a` bring in only these names of the module. Its other names are written `M.c`. A name that the module does not have is an error (`E061`).
- `import M as S` brings in no names. Everything is written `S.a`.
- Names that `M` itself imports come along, except from a [package](LANGUAGE.md#packages).
- Constructors come with their type. Method calls such as `x.f(y)` find every function of the loaded modules.

A name refers to the innermost local variable with that name, then to a declaration. A declaration sees only the declarations above it in the file, itself, and the other members of its `mutual` block. Operators are an exception and can be used above their declaration. Two public declarations of a project cannot have the same name (`K001`).

```tautic
import BigUInt.{BigUInt, add}

def double(n: BigUInt): BigUInt = { add(n, n) }
def square(n: BigUInt): BigUInt = { BigUInt.mul(n, n) }
```

A project or package may use any name of the standard library for its own declarations, modules and operators. Its own meaning comes first in every file that sees both, and a module in front reaches the library:

```tautic
import Prelude.*
import List.*

def length(text: String): BigInt = { text.length + 1 }

property own: length("ab") == 3 = { refl }
property library: List.length([true, false]) === 2 = { refl }
```

Literals, `if`, `===` and the logical operators always mean the types `Bool`, `BigUInt`, `List`, `Eq`, `And`, `Or`, `Not`, `True`, `False`, `Exists`, `Subset`, `Pair` and `Unit`. A module that declares one of these replaces that part of the library. It cannot be loaded together with the library module that declares the same type (`K001`).

## Declarations

```ebnf
declaration = { annotation } [ "private" ] function
            | { annotation } ( type | value | trait | given | axiom | mutual | foreign | machine )
            | directive

function    = ( "def" | "partial" "def" ) name [ types ] { using } { params } [ ":" expr ] { contract }
                "=" block [ "termination_by" "{" expr "}" ] [ "decreasing_by" "{" tactics "}" ]
            | ( "property" | "spec" ) [ name ] [ types ] { using } { params } [ ":" expr ] "=" expr
            | fixity "def" ( name | symbol "alias" name ) [ types ] params [ ":" expr ] "=" block
value       = "val" name [ ":" expr ] "=" expr
type        = "enum" Name [ types ] [ params ] [ ":" universe ] "{" { case } "}"
            | "case" "class" Name [ types ] [ params ] [ ":" universe ]
case        = "case" Name [ params ] [ ":" expr ] | "case" Name { "," Name }
trait       = "trait" Name [ types ] [ ":" universe ] "{" { member ":" expr } "}"
given       = "given" name [ types ] { using } ":" expr ( "=" block | "{" { member [ ":" expr ] "=" expr } "}" )
member      = ( "def" | "property" | "spec" ) name { params }
axiom       = "axiom" name [ types ] { params } ":" expr
mutual      = "mutual" "{" { function | type } "}"

types       = "[" name [ ":" expr ] { "," name [ ":" expr ] } "]"
using       = "(" "using" [ name ":" ] expr { "," [ name ":" ] expr } ")"
params      = "(" [ param { "," param } [ "," ] ] ")"
param       = [ "own" | "borrow" | "once" ] name [ ":" expr ]
contract    = "requires" "(" expr { "," expr } ")"
            | "ensures" "(" [ name "=>" ] expr ")" [ "by" "{" tactics "}" | "using" expr ]
fixity      = "prefix" "(" number ")" | "infix" "(" number "," ( "left" | "right" | "none" ) ")"
```

- The parameters of a `def` need types. The type of the result can be left out unless the function is recursive.
- A parameter list, a list of fields and a pattern cannot use a name twice (`P096`). `_` can be repeated.
- A `mutual` block contains either types or functions.
- A recursive function must be shown to end: by a structurally smaller argument, or by `termination_by`. `partial def` lifts this, and no proof or total function can refer to it.
- `own`, `borrow` and `once` fix how compiled code passes an argument. See [Ownership](OWNERSHIP.md).
- For `foreign`, see [Calling C functions](C_FUNCTIONS.md). For `machine`, see [Model checking](NATIVE_AND_MODEL_CHECKING.md).

### Annotations

An annotation stands before a declaration. An unknown annotation, or one on a declaration that it cannot affect, is an error (`P095`).

<!-- table: annotations -->
| Annotation | Effect |
| --- | --- |
| `@simp` | `simp` rewrites with this equation from left to right |
| `@hint` | `auto` tries to apply this fact |
| `@wf` | The search for a decreasing measure uses this fact |
| `@decreasing(x)` | The recursion is structural on the parameter `x` |
| `@opaque` | Proofs cannot unfold the definition. They use its `ensures` facts |
| `@ground` | The definition is unfolded only for concrete arguments |
| `@method(name)` `@method(name, x)` | `value.name(…)` calls this function for the type of its first parameter, or of the parameter `x`. See [Methods](#methods) |
| `@noextract` | The definition is left out of generated code. Also for `enum` and `case class` |
| `@owned(x)` `@borrowed(x)` `@takes(f)` `@observes(f)` | The older ownership rules with explicit `move` and `release` |

### Directives

A directive asks the compiler something while it checks the file. It declares nothing.

<!-- table: directives -->
| Directive | Result |
| --- | --- |
| `#check e` | The type of `e` |
| `#eval e` | The value of `e` |
| `#print name` | The declaration of `name` |
| `#axioms name` | The axioms that `name` depends on |
| `#refute p` | A counterexample to `p`. Without one, an error |
| `#model_check machine` | Whether the invariants of the machine hold in every state reached |

## Expressions

```ebnf
expr     = [ prefix ] postfix { infix expr } | lambda | binder
postfix  = atom { "." name | "[" exprs "]" | "(" exprs ")" | trailing | match | "." "copy" "(" updates ")" }
trailing = "{" ( name | params ) "=>" statements "}"
match    = "match" [ "returning" expr ] "{" { "case" pattern [ "if" expr ] "=>" expr } "}"
lambda   = ( name | params ) "=>" expr
binder   = ( "forall" [ types ] { params } | "exists" { params } ) "=>" expr
atom     = literal | name | hole | block | "(" expr [ ":" expr ] ")" | "if" "(" expr ")" expr "else" expr
         | "by" "{" tactics "}" | "calc" "{" expr { "===" expr [ reason ] } "}" | "verify" "{" tactics "}"
         | "{" name ":" expr "|" expr "}" | "do" "{" steps "}" | "sorry"
block    = "{" { statement } expr "}"
statement = "val" ( name [ ":" expr ] | "(" name "," name ")" ) "=" expr
         | "assert" "(" expr ")" [ "by" "{" tactics "}" | "using" expr ]
         | expr
hole     = "_" | "?" [ name ]
reason   = "by" "{" tactics "}" | "using" expr | "=" expr
```

### Operators

A larger number binds more tightly. Operators at the same level with different grouping, and operators that do not group, need parentheses (`P087`).

<!-- table: operators -->
| Level | Operators | Grouping |
| --- | --- | --- |
| 80 | `*` `/` `%` | left |
| 70 | `+` `-` | left |
| 65 | `::` `++` | right |
| 60 | `==` `!=` `<` `<=` `>` `>=` | none |
| 55 | `\|>` | left |
| 50 | `===` `!==` | none |
| 46 | `&&` | left |
| 45 | `\|\|` | left |
| 30 | `/\` | left |
| 20 | `\/` | left |
| 10 | `=>` `->` | right |

The prefix operators `-`, `!` and `~` bind at level 90, more tightly than every infix operator and less tightly than a call or a field: `-x.size` is `-(x.size)`. `Prelude` declares `not` at 40, `and` at 30 and `or` at 20. A file can declare its own operators at levels 1 to 99.

- `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||` and `!` give a `Bool`. `===`, `!==`, `and`, `or` and `not` give a `Prop`. `/\`, `\/` and `~` are other spellings of `and`, `or` and `not`.
- `x |> f` is `f(x)`.
- On `BigUInt`, `a - b` is `0` if `b` is larger. `/` and `%` are operations on `BigInt` and `Float64`.
- On `BigInt`, `/` rounds toward zero and `%` has the sign of the left side. Division by zero gives `0`, and so does the remainder.

```tautic
import Prelude.*

property grouping: 1z + 2z * 3z === 7z = by { refl }
property negation: -2z * 3z === -6z = by { refl }
property quotient: -7z / 2z === -3z = by { refl }
property remainder: -7z % 2z === -1z = by { refl }
property noQuotient: 7z / 0z === 0z = by { refl }
```

### Functions and calls

`A => B` is a function type. `(x: A) => B` names the argument, so that `B` can mention it. In a place where a value is expected, `(x: A) => e` is a function. `forall (x: A) => P` is always a type.

A function of several arguments can be applied to fewer: with `def f(a: A, b: B): C`, `f(a)` has the type `B => C`. Parameter lists `(a: A)(b: B)` and `(a: A, b: B)` mean the same.

`x.f(y)` is the field `f` of `x`, the [method](#methods) `f` of its type, or else `f(x, y)`. A last argument that is a function can follow in braces: `xs.map { x => x + 1 }`.

Arguments in brackets are inferred. `f[A](x)` states them.

### Matching

Cases are tried from the top. A `match` must cover every value (`E071`). A case with a guard does not count as covering, because its guard may be false. A case that no value can reach gives the warning `W001`.

```ebnf
pattern = "_" | name | [ Name "." ] Name [ "(" pattern { "," pattern } ")" ]
        | [ "-" ] number | string | "true" | "false" | "[" [ pattern { "," pattern } ] "]" | pattern "::" pattern
```

A name with a capital letter is a constructor, and any other name is a new variable. The pattern `Point(x, y)` takes the fields of `case class Point(x: BigInt, y: BigInt)`, like `Point.Mk(x, y)`.

```tautic
import Prelude.*
import List.*

def describe(numbers: List[BigInt]): String = {
  numbers match {
    case [] => "none"
    case [0] => "only zero"
    case first :: _ if first < 0 => "starts below zero"
    case _ => "some"
  }
}
```

`returning P` states the type of a `match` whose cases have different types. A value cannot be computed from a proof of a `Prop`, except where the proof carries no information, as with `Eq` and `And` ([details](KERNEL.md)).

### Sequencing

In `do { ... }`, `x <- action` or `val x <- action` means `bind(action, x => rest)`, and an expression on its own means `bind(action, _ => rest)`. `yield e` ends the block with `pure(e)`. See [Methods](#methods) for the meaning of `bind` and `pure`, and [Effects](EFFECTS.md) for `job` and `parallel`.

### Methods

`@method(map, option)` before `def mapOption[A, B](once transform: A => B, own option: Option[A])` makes `o.map(f)` mean `mapOption(f, o)` when `o` is an `Option`. The value before the dot is read first, so the function after it needs no types.

- The type is that of the first parameter, or of the parameter that the annotation names. It has to be an `enum`, a `case class`, `BigInt` or `String` (`E078`).
- A type has one method of each name (`E078`). A project can replace a method of the standard library. [Its methods](DATA_LIBRARY.md#methods-of-lists-texts-and-dictionaries).
- A field, and a visible function of the same name whose first parameter has this type, go before a method.
- `bind(action, next)` and `pure(value)`, and so `<-` and `yield`, use the methods `bind` and `pure` of the type that is expected, or of the type of `action`. If that type has none, they are the functions in scope. One file can thus have `do` blocks over `Option`, `Result` and `AppIO`.

### Numbers without a suffix

`5` is a `BigInt` or a `BigUInt` where one of them is expected, and takes the type of the other side in `n + 5` and `n == 5`. Where nothing says it, as in `val n = 5`, a `def` or `val` is read with `BigUInt`. If its types then do not agree, it is read once more with `BigInt` for all such numbers. A `property` is read only with `BigUInt`, so its statement never depends on whether a proof works. Write `5z` to choose `BigInt`.

A `BigUInt` is a whole number from 0 up, of any size. A running program computes with it as with a `BigInt`. In a proof it is `BigUInt.Zero` or `BigUInt.Succ(n)`, that is, `n + 1`, so `match` and `induction` take it apart one step at a time. A recursion that goes down one step at a time still takes as many steps as the number says. A literal above 1000000 is a single opaque constant in a proof: `omega` knows its value, while `refl` does not count up to it.

`(k, v) => e` is a function of two arguments, or of one `Pair` where a function of one pair is expected.

## Types and evaluation

- `Type` contains the types of data and has the type `Type1`, which has the type `Type2`, and so on. `Prop` contains the propositions.
- Two types are the same if they compute to the same type. Unfolding a definition, applying a function, choosing a case and calculating with literals are such steps.
- Total code always ends, so the order of evaluation cannot change its result.
- Compiled code contains no types and no proofs.
- `{ x: A | P }` is the type of the values of `A` for which `P` holds.
- A program without `axiom` and `sorry` relies only on the [kernel](KERNEL.md). `tautic check --strict` rejects both. With `--classical` it accepts the three axioms of `Classical.taut`.

## Tactics

`by { ... }` builds a proof step by step. The first name is the usual one. The others mean the same.

<!-- table: tactics -->
| Group | Tactics |
| --- | --- |
| Steps | `intro` (`intros`), `exact`, `apply`, `refine`, `assumption`, `have`, `specialize`, `obtain`, `revert` (`generalize`), `rename`, `exfalso` |
| Equality | `refl` (`reflexivity`), `symmetry` (`sym`), `trans` (`transitivity`), `rewrite`, `rewriteRev` (`rewriteBack`), `subst`, `congr` (`congruence`), `unfold` |
| Cases | `induction`, `induct`, `cases` (`destruct`), `by_cases` (`byCases`), `discriminate`, `injection`, `contradiction` |
| Logic | `split`, `left`, `right`, `exists` (`witness`) |
| Automation | `simp`, `arith` (`ring`), `omega` (`lia`), `cc` (`congruence_closure`), `tauto`, `decide`, `trivial`, `auto` (`tautic`), `auto_cases` (`autoCases`), `auto_verify` (`autoVerify`) |
| Combination | `try`, `repeat`, `all` (`all_goals`), `first` |

`t <;> u` runs `u` on every goal that `t` leaves. `?name` leaves a goal open and `sorry` accepts it without proof. Both are reported. [Operational Semantics of Tactics](TACTIC_SEMANTICS.md) defines what a tactic does to a proof state, and the [Tactic Cookbook](TACTICS_COOKBOOK.md) shows which one to use.
