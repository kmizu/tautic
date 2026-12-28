#!/usr/bin/env python3
"""Measure how well an AI agent writes Tautic: solved tasks, turns, tokens and time.

  run.py --verify                          check the reference solutions
  run.py --agent claude --model sonnet     let Claude Code solve every task with the plugin
  run.py --agent codex --setup cli         let Codex work with the command line only

Each task runs in an empty folder. The agent sees task.md and, where there is one, the
starter file. The grader then checks Solution.taut with Spec.taut or runs.json, which the
agent never gets, so a weakened property or a `sorry` does not count.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
PLUGIN = REPO / "plugins" / "tautic"
PROMPT = (
    "{task}\n"
    "Work only in the current folder. Tautic is a verified language, and its command line tool is `tautic`. "
    "Stop when `tautic check Solution.taut --strict --total` succeeds without axioms and the file does what is asked."
)


def tautic(*args, cwd, stdin="", timeout=180):
    return subprocess.run(
        [os.environ["TAUTIC"], *args], cwd=cwd, input=stdin, timeout=timeout,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf8",
    )


def grade(task, solution):
    """None when the solution is right, otherwise the first reason why it is not."""
    if not solution.is_file():
        return "Solution.taut is missing"
    try:
        with tempfile.TemporaryDirectory(prefix="tautic-grade-", ignore_cleanup_errors=True) as tmp:
            # Only this one file counts, so other files of the agent can't replace a library module.
            shutil.copy(solution, Path(tmp) / "Solution.taut")
            spec = task / "solution" / "Spec.taut"
            if spec.exists():
                shutil.copy(spec, tmp)
            for file in ["Solution.taut"] + (["Spec.taut"] if spec.exists() else []):
                checked = tautic("check", file, "--strict", "--total", cwd=tmp)
                if checked.returncode:
                    return f"{file}: {(checked.stdout + checked.stderr).strip()[:600]}"
            runs = task / "runs.json"
            for case in json.loads(runs.read_text("utf8")) if runs.exists() else []:
                for name, content in case.get("files", {}).items():
                    (Path(tmp) / name).write_text(content, "utf8")
                ran = tautic("run", "Solution.taut", "--", *case.get("args", []), cwd=tmp, stdin=case.get("stdin", ""))
                if ran.returncode or ran.stdout != case["stdout"]:
                    return f"run {case.get('args', [])}: expected {case['stdout']!r}, got {ran.stdout[:300]!r} {ran.stderr[:300]}"
    except subprocess.TimeoutExpired as slow:
        return f"stopped after {slow.timeout:.0f} s"
    return None


def permission_path(path):
    """An absolute path as Claude Code's permission rules write it: //home/me or //c/Users/me."""
    drive = path.drive.rstrip(":").lower()
    return "//" + "/".join(filter(None, [drive, *path.parts[1:]]))


def claude(prompt, folder, options):
    command = [
        "claude", "-p", "--output-format", "stream-json", "--verbose", "--no-session-persistence",
        "--setting-sources", "project", "--strict-mcp-config", "--permission-mode", "dontAsk",
        "--tools", "Bash,Read,Write,Edit,Glob,Grep,Skill",
        # Reading inside the working folder needs no permission. Everything else, such as the reference solutions, is denied.
        "--allowedTools", "Edit(./**)", "Skill", "Bash(tautic *)", "mcp__plugin_tautic_tautic__*",
        f"Read({permission_path(PLUGIN)}/**)",
    ]
    if options.setup == "plugin":
        command += ["--plugin-dir", str(PLUGIN)]
        command.remove("--strict-mcp-config")
    if options.model:
        command += ["--model", options.model]
    done = run_agent(command, prompt, folder, options)
    events = [json.loads(line) for line in done.splitlines() if line.startswith("{")]
    result = next((e for e in reversed(events) if e.get("type") == "result"), None)
    if not result:
        raise RuntimeError("the agent ended without a result")
    if result.get("is_error"):
        raise RuntimeError(str(result.get("result"))[:300])
    usage = result["usage"]
    return {
        "turns": result["num_turns"],
        "inputTokens": usage["input_tokens"] + usage.get("cache_creation_input_tokens", 0),
        "cachedInputTokens": usage.get("cache_read_input_tokens", 0),
        "outputTokens": usage["output_tokens"],
        "costUsd": result.get("total_cost_usd"),
        "tools": Counter(part["name"] for e in events if e.get("type") == "assistant"
                         for part in e["message"]["content"] if part.get("type") == "tool_use"),
        "denied": [d.get("tool_input") for d in result.get("permission_denials", [])],
    }


def codex(prompt, folder, options):
    command = ["codex", "exec", "--json", "--ephemeral", "--ignore-user-config", "--skip-git-repo-check",
               "--sandbox", "workspace-write"]
    if options.setup == "plugin":
        shutil.copytree(PLUGIN / "skills", folder / ".agents" / "skills")
        command += ["-c", 'mcp_servers.tautic.command="tautic"', "-c", 'mcp_servers.tautic.args=["mcp"]',
                    "-c", 'mcp_servers.tautic.default_tools_approval_mode="approve"']
    if options.model:
        command += ["--model", options.model]
    events = [json.loads(line) for line in run_agent(command + ["-"], prompt, folder, options).splitlines() if line.startswith("{")]
    usages = [event["usage"] for event in events if event.get("type") == "turn.completed"]
    if not usages:
        raise RuntimeError(json.dumps(events[-1:])[:300])
    # Codex reports one turn for the whole task, so count the steps that the model took.
    steps = [e for e in events if e.get("type") == "item.completed" and e["item"].get("type") != "reasoning"]
    cached = sum(u.get("cached_input_tokens", 0) for u in usages)
    return {
        "turns": len(steps),
        "inputTokens": sum(u["input_tokens"] for u in usages) - cached,
        "cachedInputTokens": cached,
        "outputTokens": sum(u["output_tokens"] for u in usages),
        "costUsd": None,
    }


def run_agent(command, prompt, folder, options):
    # The prompt goes through standard input, because a .cmd launcher on Windows cuts it at the first line.
    program = shutil.which(command[0])
    if not program:
        raise RuntimeError(f"{command[0]} is not installed")
    environment = dict(os.environ, PATH=str(Path(os.environ["TAUTIC"]).parent) + os.pathsep + os.environ["PATH"],
                       # The connectors of a claude.ai account would add their tools to every request.
                       ENABLE_CLAUDEAI_MCP_SERVERS="false")
    done = subprocess.run([program, *command[1:]], cwd=folder, env=environment, timeout=options.timeout, input=prompt,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf8")
    if options.transcripts:
        options.transcripts.mkdir(parents=True, exist_ok=True)
        (options.transcripts / f"{folder.name}.jsonl").write_text(done.stdout, "utf8")
    if not done.stdout.strip():
        raise RuntimeError(done.stderr.strip()[:300] or f"{command[0]} printed nothing")
    return done.stdout


def attempt(task, options):
    row = {"task": task.name}
    with tempfile.TemporaryDirectory(prefix=f"tautic-{task.name}-", ignore_cleanup_errors=True) as tmp:
        # Windows can give a short path such as MIZUSH~1, which the permission rules of Claude Code do not match.
        folder = Path(tmp).resolve()
        starter = task / "starter.txt"
        if starter.exists():
            shutil.copy(starter, folder / "Solution.taut")
        started = time.monotonic()
        try:
            prompt = PROMPT.format(task=(task / "task.md").read_text("utf8"))
            row.update({"claude": claude, "codex": codex}[options.agent](prompt, folder, options))
        except subprocess.TimeoutExpired:
            row["agentError"] = f"stopped after {options.timeout} s"
        except (RuntimeError, ValueError, KeyError) as problem:
            row["agentError"] = f"{type(problem).__name__}: {problem}"
        row["seconds"] = round(time.monotonic() - started, 1)
        reason = grade(task, folder / "Solution.taut")
        row["solved"] = reason is None
        if reason:
            row["reason"] = reason
            if (folder / "Solution.taut").exists():
                row["solution"] = (folder / "Solution.taut").read_text("utf8", errors="replace")
    return row


def summary(rows):
    measured = [r for r in rows if "turns" in r]
    total = lambda key: sum(r[key] or 0 for r in measured)
    count = max(len(measured), 1)
    return {
        "solved": sum(r["solved"] for r in rows),
        "attempts": len(rows),
        "agentErrors": sum("agentError" in r for r in rows),
        "turnsPerTask": round(total("turns") / count, 1),
        "inputTokensPerTask": round(total("inputTokens") / count),
        "cachedInputTokensPerTask": round(total("cachedInputTokens") / count),
        "outputTokensPerTask": round(total("outputTokens") / count),
        "secondsPerTask": round(sum(r["seconds"] for r in rows) / max(len(rows), 1), 1),
        "costUsd": round(total("costUsd"), 4) if measured and all(r["costUsd"] is not None for r in measured) else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--verify", action="store_true", help="grade the reference solutions and stop")
    parser.add_argument("--agent", choices=["claude", "codex"])
    parser.add_argument("--model")
    parser.add_argument("--setup", choices=["plugin", "cli"], default="plugin", help="with the plugin, or the command line alone")
    parser.add_argument("--repeat", type=int, default=1, help="attempts per task")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=900, help="seconds per attempt")
    parser.add_argument("--out", type=Path, help="write the results as JSON")
    parser.add_argument("--transcripts", type=Path, help="keep what each agent did in this folder")
    parser.add_argument("tasks", nargs="*", help="task names, all by default")
    options = parser.parse_args()
    if options.verify == bool(options.agent):
        parser.error("give either --verify or --agent")
    os.environ.setdefault("TAUTIC", str(REPO / "bin" / ("tautic.cmd" if os.name == "nt" else "tautic")))

    known = {p.parent.name: p.parent for p in sorted((HERE / "tasks").glob("*/task.md"))}
    unknown = [name for name in options.tasks if name not in known]
    if unknown:
        parser.error(f"unknown tasks: {', '.join(unknown)}. Known: {', '.join(known)}")
    tasks = [known[name] for name in options.tasks or known]

    with ThreadPoolExecutor(options.jobs) as pool:
        if options.verify:
            reasons = list(pool.map(lambda t: grade(t, t / "solution" / "Solution.taut"), tasks))
            for task, reason in zip(tasks, reasons):
                print(f"{'FAIL' if reason else 'ok  '} {task.name}{': ' + reason if reason else ''}")
            return int(any(reasons))
        rows = []
        for row in pool.map(lambda t: attempt(t, options), tasks * options.repeat):
            rows.append(row)
            detail = row.get("agentError") or row.get("reason", "").split("\n")[0]
            print(f"{'ok  ' if row['solved'] else 'FAIL'} {row['task']:<16}{row.get('turns', '-'):>5} turns {row['seconds']:>7} s  {detail}", flush=True)

    version = tautic("--version", cwd=REPO).stdout.strip()
    report = {
        "date": datetime.now(timezone.utc).date().isoformat(), "tautic": version, "agent": options.agent,
        "model": options.model or "default", "setup": options.setup, "summary": summary(rows), "attempts": rows,
    }
    print(json.dumps(report["summary"], indent=2))
    if options.out:
        options.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", "utf8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
