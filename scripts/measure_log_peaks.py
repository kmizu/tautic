"""Compare the same four log scans with nested and pooled native workers."""
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "bin" / ("tautic.cmd" if os.name == "nt" else "tautic")
EXAMPLE = ROOT / "examples" / "LogPeaks.taut"


def build(directory, name, source):
    src = directory / "LogPeaks.taut"
    src.write_text(source, encoding="utf8")
    binary = directory / (name + (".exe" if os.name == "nt" else ""))
    subprocess.run([str(CLI), "compile", str(src), "--strict", "--backend", "native",
                    "-o", str(binary)], cwd=ROOT, check=True, timeout=180)
    return binary


def measure(binary, expected):
    start = perf_counter()
    proc = subprocess.run([str(binary)], cwd=binary.parent, check=True,
                          stdout=subprocess.PIPE, text=True, timeout=120)
    elapsed = perf_counter() - start
    # The baseline may report billing first. Pooled joins in declaration order.
    lines = proc.stdout.splitlines()
    if (lines if binary.stem == "pooled" else sorted(lines)) != expected:
        raise RuntimeError(f"{binary.name}: unexpected output {lines!r}")
    return elapsed * 1000


def main():
    source = EXAMPLE.read_text(encoding="utf8")
    entry = "def main = { withArguments(build) }"
    if source.count(entry) != 1:
        raise ValueError("check the entry point of LogPeaks")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        # Use the two identical sets of logs and the same static outer width.
        programs = [build(directory, name, source.replace(entry, "def main = { " + definition + " }"))
                    for name, definition in [("nested", "baseline"), ("pooled", "demo")]]
        for rows in (100, 100000):
            for i, filename in enumerate(("api.log", "api.log.1", "billing.log", "billing.log.1")):
                count = (i + 1) * (rows // 100)
                (directory / filename).write_bytes(
                    b"ERROR upstream timeout\n" * count + b"INFO request complete\n" * (rows - count))
            expected = [f"ALERT api peak={rows // 50} limit=1",
                        f"ALERT billing peak={rows // 25} limit=0"]
            times = {p.stem: [] for p in programs}
            for p in programs:
                measure(p, expected)
            for i in range(8):
                for p in (programs if i % 2 == 0 else reversed(programs)):
                    times[p.stem].append(measure(p, expected))
            for name, samples in times.items():
                print(f"{rows} rows/file  {name}  median={median(samples):.2f} ms  "
                      f"min={min(samples):.2f}  max={max(samples):.2f}")


if __name__ == "__main__":
    main()
