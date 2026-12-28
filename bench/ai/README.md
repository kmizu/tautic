# How well do AI agents write Tautic?

Twelve small tasks cover functions, proofs, contracts, state machines, input and output, and repairs. An agent gets `task.md`, sometimes a starter file, and an empty folder. The grader then checks its `Solution.taut` with a hidden `Spec.taut`, which states the properties again, or runs it on the inputs in `runs.json`. `sorry`, axioms and partial definitions do not pass.

```bash
python3 bench/ai/run.py --verify                                   # the reference solutions, no agent
python3 bench/ai/run.py --agent claude --model sonnet --out r.json # Claude Code with the plugin
python3 bench/ai/run.py --agent claude --setup cli --out r.json    # with the command line alone
python3 bench/ai/run.py --agent codex --repeat 3 --out r.json      # Codex, three attempts per task
```

A run needs a signed-in `claude` or `codex` command and uses its quota. `--jobs` sets how many tasks run at once.

The report has the number of solved tasks and, per attempt, turns, tokens, cost and time. It also keeps the reason and the file of every failed attempt. Claude Code counts model turns. Codex reports none, so its number is the count of completed steps, and the two are not comparable. Compare versions of Tautic only with the same agent, model and setup.

The reference solutions are in this repository. Claude Code may read only its own folder and the plugin, and the report lists every request that was denied. Codex runs in its own sandbox, which does not stop it from reading them. `--transcripts DIR` keeps what each agent did.

## Results

One attempt per task, with the plugin. One attempt does not show how reliably an agent solves a task.

| Date | Tautic | Agent | Solved | Turns | Input tokens (cached) | Output tokens | Time |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-28 | 0.1.12 | Claude Code 2.1.289, `claude-sonnet-5-6` | 12 of 12 | 9.1 | 13,929 (66,609) | 1,922 | 20.0 s |

Turns, tokens and time are averages per task. The [results](results) have every task.
