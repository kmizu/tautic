# Compatibility

> **Proposal.** This page describes the rules that Tautic would follow from version 1.0. They are not in force yet. When 1.0 is released has not been decided.

## Until 1.0

Any 0.x release can change the language, the library and the tools. [Changes in earlier versions](#changes-in-earlier-versions) lists the changes that need an edit to existing programs.

## The promise from 1.0

A project that builds with version 1.x builds with every later 1.y, and its programs behave the same. Only a new major version may break this, apart from the [exceptions](#exceptions).

The promise covers:

- **Language**: what the [specification](REFERENCE.md) describes.
- **Standard library**: the names, types and contracts of public declarations, and what the functions compute.
- **Commands**: the commands and options in [Tooling](TOOLING.md), their exit codes, and `tautic.toml`.
- **Data for programs**: the fields of `--json` output, the [JSON-RPC protocol](AI_PROTOCOL.md) and the MCP tools. New fields may appear, so readers should ignore fields that they do not know.
- **Error codes**: a code such as `E061` keeps its meaning and is not used again for something else.

It does not cover:

- the wording of messages, the layout of output for people, and the order of suggestions
- how a definition of the library is written. Prove facts about library functions from their stated properties. A proof that unfolds the function can break when a faster version replaces it
- generated C, LLVM and other source code, compiled files, and caches under `target/`
- speed and memory use, which are [measured on every change](../benchmarks/README.md) instead
- anything marked experimental

## Proofs

A proof made of steps such as `intro`, `rewrite`, `apply`, `cases`, `induction`, `refl` and `exact` keeps working.

`simp`, `auto`, `omega` and the other searching tactics may find different proofs or need a different amount of time. A release should still close every goal that the previous one closed. A goal that no longer closes counts as a bug, but the promise above does not cover it. Naming the facts, as in `simp(addZeroRight)`, makes a proof less dependent on the search.

## Changes that are compatible

- accepting programs that were rejected before
- new declarations and modules in the standard library, new commands and new tactics. [A project's own names come first](REFERENCE.md#files-and-names)
- new words that have a meaning only in certain positions. Version 1 adds no reserved words
- new warnings, as long as they do not change the exit code
- a more precise error in place of another error

## Exceptions

A minor or patch release may reject a program or change its behavior when that is necessary to fix:

- a way to prove a false statement
- an ownership check that lets a program use freed memory
- a security hole
- a difference between the specification and the compiler. If programs may depend on the actual behavior, the specification is changed instead

The release notes name the affected programs and how to change them.

## Removing something

1. A release marks it as deprecated. Its use gives a warning that names the replacement.
2. It stays for at least two minor releases and six months.
3. The next major version may remove it. Where the change is mechanical, `tautic fmt` or a Quick Fix makes it.

## Versions and packages

`MAJOR.MINOR.PATCH` follows the promise above: a patch release only fixes, a minor release adds, and a major release may break. A package from [tautic add](TOOLING.md#use-packages-tautic-add-tautic-fetch) should number its versions in the same way, because a build uses the highest version that any manifest asks for.

The current minor release receives fixes. Fixes for the exceptions above also go to the last minor release of the previous major version for one year.

## Before 1.0

These points would break programs if they changed later, so they have to be settled first:

- [x] `P007`, `P008` and some other error codes stood for unrelated problems.
- [x] A `case` that can never be reached was accepted without a warning.
- [ ] Two sets of ownership rules exist: `own`, `borrow` and `once`, and the older annotations with `move` and `release`.
- [ ] Several tactics have second names. Decide which ones stay.
- [x] A number without a suffix became a `BigUInt` before the expected type arrived, as in `[1, 2].map { x => x + 1 }`.
- [ ] Decide which parts are experimental, such as `foreign`, `machine` and the web library.
- [x] A manifest could not say which version of Tautic it needs.

Still open for the maintainers are the date of 1.0, the length of the periods above, and whether these rules are adopted as written.

## Changes in earlier versions

| Before | Now |
| --- | --- |
| `def f(n: BigInt): BigInt = n` | `def f(n: BigInt): BigInt = { n }`. Every `def` needs braces (`P082`) |
| `module Name { ... }` | `object Name { ... }` (`P090`). VS Code and Zed offer a Quick Fix |
| The type `Z` | `BigInt`. Literals such as `42z` are unchanged |
| `strToZ`, `strIsZ`, `zToString` | `strToBigInt`, `strIsBigInt`, `bigIntToString` |
| `parseZ`, `zMod` | `parseBigInt`, `bigIntMod` |
| `Math` functions ending in `Z` | The same names ending in `BigInt`, such as `absBigInt` |
| `A and B and C` grouped to the right | It groups to the left. Write `A and (B and C)` for the old meaning |
| The type and module `Nat` | `BigUInt`. `Zero` and `Succ` are unchanged. The old name still works and gives the warning `W002`, for which editors offer a Quick Fix |
| Names with `Nat` or `nat`, such as `bigIntToNat`, `natToBigInt`, `divNat` | `bigIntToBigUInt`, `bigUIntToBigInt`, `divBigUInt`. The old names give the same warning |
| A `Nat` literal could be at most 1000000, and compiled code stopped at 2^62 | A `BigUInt` has any size |
| `import Nat.{add}` brought in every name of `Nat` | Only `add`. Write `BigUInt.mul`, or list the other names |
| An unknown annotation such as `@smip` was ignored | It is an error (`P095`) |
| A list of parameters or a pattern could repeat a name | It is an error (`P096`) |
| A name that both a package and the standard library declare was unclear (`E061`) | It means the one of the package. Write `List.length` for the library |
| A project could not declare a name of a library module that it loads (`K001`) | It can. The project's meaning comes first |
| Some error codes stood for several problems | New codes: `E076` and `E077` for constructor patterns, `E124` for the members of a `given`, `P097` for a name that a private declaration or an import alias uses, `T038` for `split`, `T039` for an unknown hypothesis. A missing binder is always `P009`, a missing arrow after it `P010` |
| A file could declare operators with `infix` and `prefix` | The operators are fixed. `@method(plus)` makes `+` work for a type |
| A public function could leave out how it passes an argument, and `@owned` or `@borrowed` marked a file | An exported function writes `own`, `borrow` or `once` (`E121`). `tautic own --write` adds the words |
| A call found the `given` for a `using` parameter by itself | The call names it: `concat(using sum)(items)` |
| Every declaration was public, apart from those with `private` | Other files see only declarations with `export`, and `private` is gone |
| An import also brought in what the module imports | Import each module that you use. A module passes names on with `export { a, b }` |
| The result type of a `def` and the type of a top-level `val` could be left out | They are needed (`E126`). The error shows the type to write |
| `5` was a `BigUInt` when nothing said its type, or a `BigInt` if that did not fit | It is a `BigInt`. Write `val n: BigUInt = 5` for a `BigUInt` |
