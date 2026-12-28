---
name: tautic
description: Write, repair, prove and run Tautic programs (.taut files), a verified language that looks like Scala. Use for any task that reads or changes a .taut file, tautic.toml, or a Tautic proof.
---

# Tautic

Tautic is new. It looks like Scala but is a different language, so do not write it from memory of Scala, Lean or Coq.

## Work in this order

1. Read [language](references/language.md) once. Read another page only when the task needs it.
2. Write the whole file, including its properties, and check it with the `check` tool. Independent errors come back together, so fix all of them before you check again.
3. Leave `?name` where a proof is missing. `check` shows the goal there and tactics that fit.
4. Try several tactic scripts for one goal in one `prove` call, in `attempts`. With no attempts, `prove` looks for a proof or a counterexample itself.
5. Look names up with `search` before you use a library function or theorem.
6. Finish when `check` answers `OK: verified without axioms`. `sorry` and axioms are not a proof. Never weaken a property to make it pass. Say so if it is false.

## Pages

| Page | Read it for |
| --- | --- |
| [language](references/language.md) | Syntax, types, numbers, text, termination |
| [proofs](references/proofs.md) | Properties, contracts, tactics, induction |
| [programs](references/programs.md) | `main`, input and output, files, JSON, tests |
| [services](references/services.md) | HTTP, TCP, PostgreSQL, SQLite, C libraries |
| [ownership](references/ownership.md) | Native builds without a garbage collector |
| [errors](references/errors.md) | What an error code means and how to fix it |

## Tools

The `tautic` MCP server offers `check`, `prove`, `run`, `search` and `guide`. None of them changes a file: `run` keeps written files in memory and shows them.

Without the server, use the command line: `tautic check FILE --strict`, `tautic run FILE`, `tautic search FILE TEXT` and `tautic guide PAGE`. If `tautic` is not found, tell the user to install it as https://github.com/tautic-lang/tautic describes and to put it on the PATH.
