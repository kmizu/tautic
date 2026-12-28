# Tautic in one page

Tautic looks like Scala with braces, but every function terminates and every `property` is a proof that the checker verifies. One file is one module, and `import Name.*` loads `Name.taut`.

```tautic
object Shop {
  import Prelude.*
  import List.*
  import String.*

  enum Kind { case Book, Food }

  case class Item(name: String, kind: Kind, price: BigInt)

  def taxRate(kind: Kind): BigInt = {
    kind match {
      case Kind.Book => 0z
      case Kind.Food => 8z
    }
  }

  def total(items: List[Item]): BigInt = {
    items match {
      case [] => 0z
      case item :: rest => item.price + total(rest)
    }
  }

  def label(item: Item): String = {
    val name = item.name.trim
    if (item.price == 0z) name else s"${name}: ${item.price}"
  }

  #eval total([Item("Tea", Kind.Food, 300z)])
  property bookIsFree: taxRate(Kind.Book) === 0z = by { refl }
}
```

## What differs from Scala

- Braces around every `def` body are required: `def f(x: BigInt): BigInt = { x + 1z }`. Wrap a `do` block too: `= { do { ... } }`.
- Write the type of every parameter, result and top-level `val`.
- Other files see only declarations with `export` in front: `export def`, `export enum`, `export case class`, `export property`. An exported function also writes `own`, `borrow` or `once` before its parameters. Import every module that you name: imports do not pass on. `export { a, b }` does.
- A definition must come before its first use. Put helpers first, or put mutually recursive functions in `mutual { ... }`.
- Types that refer to each other also go in a `mutual` block of their own. For `enum Tree { case Node(children: List[Tree]) }`, write one function for `Tree` and one for `List[Tree]` in a `mutual` block. A recursive `f` in `children.map(f)` is rejected.
- Type classes: `trait Show[A] { def show(x: A): String }`, `given showInt: Show[BigInt] { def show(x) = bigIntToString(x) }` and `def f[A](using Show[A])(x: A): String = { x.show }`. Name the value at the call: `f(using showInt)(3z)`. Only a `using` parameter in scope may be left out.
- Types are values: `def columns: List[Type] = { [String, BigInt] }` and `left === right` for types work with the ordinary definitions. Never write a name such as `List^1`, the compiler's copy for a larger universe. An `enum` that stores a `Type` is `: Type1`.
- Classical logic is optional: `import Classical.*` gives `excludedMiddle(P)`, `byContradiction(P, h)`, `funext` and `choose`, and `import Quotient.*` gives quotients. Check with `--strict --classical`.
- There is no `return`, `var`, `while`, `type` alias, tuple syntax, `Map(...)` or `List(...)` constructor call. `if` always needs `else`.
- A list is `[1z, 2z]`, `[]` or `x :: rest`. A pair is `Pair(a, b)` with `.first` and `.second`.
- `case x => ...` patterns allow constructors, literals, `_`, `[]` and `x :: rest`. Matches must cover every case.
- Anonymous functions are `x => x + 1z` or `(a: BigInt, b: BigInt) => a + b`. `xs.map { x => x + 1z }` works.
- `x.f(y)` is `f(x, y)`, or the function that has `@method(f)` for the type of `x`: `map` and `filter` for lists, with `import Sequence.*` also `sum`, `size`, `flatMap`, `foldLeft(start, (acc, x) => ...)`, `find`, `any`, `all`, `take`, `zip`, `get`, `max`, with `Ordering` `sortBy(key)` and `sorted`, with `String` `join(sep)` for lists and `split(sep)` for texts, `get`, `put`, `contains` for dictionaries, `map`, `flatMap`, `filter`, `getOrElse` and `toResult(err)` for options, `map`, `flatMap`, `mapErr`, `filterOr(test, err)`, `getOrElse` and `toOption` for results, `text.parseBigInt` for an `Option[BigInt]`. Use `search` for others.
- `do { val x <- a; yield x + 1 }` works for `Option`, `Result` and `AppIO`.
- `xs.map { (k, v) => ... }` takes a list of pairs apart.

## Numbers, text and comparison

- `BigInt` is the integer to use in programs. Its literals end in `z`: `0z`, `-3z`. The `z` can be left out: `5` is a `BigInt` unless a `BigUInt` is expected. `/` rounds toward zero, `%` takes the sign of the left side, and `bigIntMod` is never negative. Division by zero gives `0z`.
- `BigUInt` (`import BigUInt.*`, formerly `Nat`) is an integer of any size from 0 up. It has literals `0`, `1` and is for structural recursion and induction. `5 - 7` is `0`. `bigUIntToBigInt` and `bigIntToBigUInt` convert, and a negative number becomes `0`.
- `==`, `!=`, `<`, `<=` return `Bool`. `==` works on `BigInt`, `BigUInt` and `String` only. Use `match` for your own types.
- `===`, `!==`, `and`, `or`, `not`, `forall`, `exists` build propositions for `property`. `a <= b` on `BigInt` can stand for the proposition. On `BigUInt`, write `Le(a, b)` and `Lt(a, b)` (`import WellFounded.*`).
- Strings: `"a" + "b"`, `s"n=${n}"`, `.length`, `.trim`, `.contains(t)`, `.startsWith(t)`, `.indexOf(t)`, `.slice(from, until)`, `.replace(old, new)`. In `String.*`: `strSplit(separator, text)`, `strJoin(separator, items)`, `parseBigInt(text): Option[BigInt]`.
- `Option` has `None` and `Some(x)`. `Result[E, A]` (`import Result.*`) has `Ok(x)` and `Err(e)`. `foldLeft(items, init, (acc, x) => ...)` is in `Verify.*`.
- `Array[A]` (`import Array.*`): `arrayOf([a, b])`, `arrayGet(xs, i): Option[A]`, `arraySet`, `arrayUpdate`, `arrayPush`, `arrayPop`, `arrayFold(xs, init, (acc, x) => ...)`, `arraySort(xs, (x, y) => x comes first)`, `arraySortIntegers`, `arraySize`. `Dict[V]` has `String` keys and keeps the order of insertion (`import Dict.*`): `dictEmpty[V]`, `dictGet(d, key): Option[V]`, `dictPut`, `dictUpdate`, `dictRemove`, `dictToList`. `IntDict[V]` (`import IntDict.*`) has the same functions for `BigInt` keys: `intDictPut` and so on. Every change returns the new value.

## Recursion

Recursion must go to a part of an argument taken out by `match`, such as `rest` or `n` in `BigUInt.Succ(n)`. For anything else, use a measure:

```tautic
import Prelude.*
import BigUInt.*
import WellFounded.*

def halve(n: BigUInt): BigUInt = {
  if (n <= 1) 0 else 1 + halve(n - 2)
} termination_by { n }

def repeatText(count: BigUInt, text: String): String = {
  count match {
    case BigUInt.Zero => ""
    case BigUInt.Succ(n) => text + repeatText(n, text)
  }
}
```

`BigInt` has no smaller part, so recurse on a `BigUInt` or a list. `partial def` skips the termination check. A total function or a property cannot use it, and `--total` rejects it.

## Next

Read `proofs` before proving anything, `programs` before writing a `main`.
