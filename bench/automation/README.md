# What `verify` proves without help

`tasks/` has the properties that people and AI agents write about ordinary programs: sums over lists, prices and limits, records, queues, search trees, remainders. Each one is only stated, and its proof is `verify`.

The files say what a program with the command line of `tautic` has to do. They do not depend on how the search works or on the language that the compiler is written in.

- Everything in `tasks/` is proved.
- `Wrong.taut.txt` has statements that are false. `verify` answers each with a counterexample (`E090`).
- `Open.taut.txt` has true statements that `verify` cannot prove yet (`T030`).

```bash
bench/automation/run.py                       # needs bin/tautic
bench/automation/run.py --tautic path Lists   # another program, one file
```

`sbt test` checks the same expectations in `AutomationSuite`.

## Measuring the rest of the code

`AutomationBench` drops the written proof of every property in a file and lets `verify` find one. It prints the result, the time, and the time that the written proof takes:

```bash
sbt "Test/runMain tautic.tactic.AutomationBench --seconds 8 --jobs 4 stdlib examples bench/ai/tasks"
```

On 2026-12-28, `verify` proved 832 of 1,050 properties this way. The search before it proved 684 of the 1,054 at that time.

## Adding a task

State a property that a proof failed on, with `verify` as its proof. If it is not proved yet, put it into `Open.taut.txt`.
