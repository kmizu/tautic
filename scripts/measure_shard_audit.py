"""Exercise a single native ShardAudit binary with balanced and skewed inputs."""
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

NAMES = ("api", "billing", "search", "web")
SHARDS = 3


def prepare(directory, counts):
    expected = []
    for g, name in enumerate(NAMES):
        errors = []
        for i in range(SHARDS):
            rows = counts[g][i]
            n = rows // 100 + i
            errors.append(n)
            path = directory / f"{name}.{i}.log"
            path.write_bytes(b"ERROR upstream timeout\n" * n + b"INFO request complete\n" * (rows - n))
        expected.append(f"{name} errors={sum(errors)} peak={max(errors)} shard={errors.index(max(errors))}")
    return expected


def measure(binary, directory, mode, expected):
    start = time.perf_counter()
    proc = subprocess.run([binary] + (["waves"] if mode == "waves" else []),
                          cwd=directory, capture_output=True, timeout=60, text=True)
    ms = (time.perf_counter() - start) * 1000
    if proc.returncode or proc.stdout.splitlines() != expected:
        raise RuntimeError(f"{mode}: {proc.returncode} {proc.stdout} {proc.stderr}")
    return ms


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    # Same total input in both layouts. Rotate the heavy service each wave.
    layouts = {"balanced": [[51000] * SHARDS for _ in NAMES],
               "skewed": [[201000 if g == i else 1000 for i in range(SHARDS)]
                          for g in range(len(NAMES))]}
    with tempfile.TemporaryDirectory() as tmp:
        for label, counts in layouts.items():
            directory = Path(tmp)
            expected = prepare(directory, counts)
            times = {"waves": [], "dynamic": []}
            for mode in times:
                measure(binary, directory, mode, expected)
            for i in range(10):
                for mode in (times if i % 2 == 0 else reversed(times)):
                    times[mode].append(measure(binary, directory, mode, expected))
            print(f"{label} {sum(map(sum, counts))} rows")
            for mode, ms in times.items():
                print(f"  {mode} median={statistics.median(ms):.2f} ms "
                      f"min={min(ms):.2f} max={max(ms):.2f}")
            print(f"  reduction={100*(1-statistics.median(times['dynamic'])/statistics.median(times['waves'])):.1f}%")


if __name__ == "__main__":
    main()
