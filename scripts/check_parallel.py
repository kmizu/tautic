"""Run the compiled ParallelCommit example against a fresh, private file."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("artifact", type=Path, help="JAR or native ParallelCommit executable")
parser.add_argument("--runs", type=int, default=20)
args = parser.parse_args()
if args.runs < 1:
    parser.error("--runs must be positive")
program = str(args.artifact.resolve())
command = ["java", "-jar", program] if program.endswith(".jar") else [program]
wins = Counter()
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "state"

    def run():
        result = subprocess.run(
            [*command, str(path)], capture_output=True, text=True, timeout=30, check=True
        )
        if result.stderr or not result.stdout.endswith("\n"):
            raise RuntimeError(result)
        return result.stdout[:-1]

    for _ in range(args.runs):
        path.write_bytes(b"open")
        label = run()
        if label not in ("A", "B", "C") or path.read_bytes() != label.encode():
            raise RuntimeError(f"unexpected winner {label!r}, file {path.read_bytes()!r}")
        wins[label] += 1
        if run() != "" or path.read_bytes() != label.encode():
            raise RuntimeError("a later proposal overwrote the winner")
print(f"{args.runs} races and retries passed, winners {dict(wins)}")
