#!/usr/bin/env python3
"""Builds the programs in Tautic, Go and Rust, compares their output and measures them.

    python3 benchmarks/run.py                 # measure everything, ten runs each
    python3 benchmarks/run.py --only fib,sieve --runs 3
    python3 benchmarks/run.py --check         # small inputs, compare the output only
    python3 benchmarks/run.py --write         # also update RESULTS.md and results.json
    python3 benchmarks/run.py --guard         # fail if Tautic got much slower or larger than in results.json
"""
import argparse
import json
import math
import os
import platform
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "target" / "benchmarks"

# Name, Tautic source, input, small input for --check, description.
PROGRAMS = [
    ("fib", "Fib", 40, 20, "Recursive calls"),
    ("collatz", "Collatz", 2_000_000, 10_000, "Integer division in a loop"),
    ("primes", "Primes", 3_000_000, 10_000, "Remainders in a loop"),
    ("mandelbrot", "Mandelbrot", 1200, 40, "Fixed-point multiplication"),
    ("factorial", "Factorial", 20_000, 200, "Integers with 77,000 digits"),
    ("binarytrees", "BinaryTrees", 18, 8, "Allocating and freeing trees"),
    ("treeinsert", "TreeInsert", 500_000, 5_000, "Insertion into a search tree"),
    ("listsort", "ListSort", 500_000, 5_000, "Merge sort"),
    ("listpipe", "ListPipe", 500_000, 1_000, "map, filter and sum"),
    ("queens", "Queens", 12, 6, "Backtracking"),
    ("interpreter", "Interpreter", 10_000_000, 1_000, "Evaluating a syntax tree"),
    ("matmul", "MatMul", 300, 20, "Matrix product"),
    ("nbody", "NBody", 1_000_000, 1_000, "Floating point numbers in records"),
    ("spectral", "Spectral", 1500, 40, "Floating point numbers in arrays"),
    ("sieve", "Sieve", 20, 10, "Updating flags by index"),
    ("strbuild", "StrBuild", 50_000, 500, "Appending to a string"),
    ("linesum", "LineSum", "numbers", "numbers-small", "Reading a file line by line"),
    ("wordcount", "WordCount", "words", "words-small", "Counting the words of a file"),
]
LANGUAGES = ["tautic", "go", "rust", "tautic_std", "go_std", "rust_std"]
OTHERS = ["go", "rust", "go_std", "rust_std"]


def command(*args, **options):
    done = subprocess.run([str(a) for a in args], capture_output=True, text=True, **options)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, args))} failed:\n{done.stdout}{done.stderr}")
    return done.stdout


def numbers(count, limit, x=42):
    for _ in range(count):
        x = (x * 1103515245 + 12345) % 2147483648
        yield (x >> 8) % limit


def write_inputs():
    def text(name, content):
        (OUT / f"{name}.txt").write_text(content)

    def words(count):
        # Squaring makes some words much more common than others.
        ranks = (n * n // 1000 for n in numbers(count, 1000))
        return "".join(f"w{(r * 7919 + 13) % 100_003} " for r in ranks)

    text("numbers", "".join(f"{n}\n" for n in numbers(1_000_000, 8_000_000)))
    text("numbers-small", "".join(f"{n}\n" for n in numbers(100, 8_000_000)))
    text("words", words(20_000))
    text("words-small", words(200))


def build(tautic, chosen):
    for lang in ("tautic", "go"):
        (OUT / lang).mkdir(parents=True, exist_ok=True)
    write_inputs()
    command(*tautic, "--help")  # The launcher builds the compiler on its first run.
    command("clang", "-O2", "-o", OUT / "measure", HERE / "measure.c")
    command("cargo", "build", "--release", "--locked", "--quiet", "--target-dir", OUT / "cargo", cwd=HERE)

    def program(p):
        name, source = p[:2]
        folder = HERE / "programs" / name
        for taut, exe in ((f"{source}.taut", name), (f"{source}Std.taut", f"{name}_std")):
            if (folder / taut).exists():
                command(*tautic, "compile", folder / taut, "--backend", "llvm", "-o", OUT / "tautic" / exe, cwd=OUT)
        for go in folder.glob("*.go"):
            command("go", "build", "-o", OUT / "go" / go.stem, go)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(program, chosen))


def binary(name, source, lang):
    """The executable, or None if the language has no separate version."""
    base, _, std = lang.partition("_")
    exe = name + ("_std" if std else "")
    code = {"tautic": f"{source}{'Std' if std else ''}.taut", "go": f"{exe}.go", "rust": f"{exe}.rs"}[base]
    if not (HERE / "programs" / name / code).exists():
        return None
    return OUT / {"tautic": "tautic", "go": "go", "rust": "cargo/release"}[base] / exe


def measure(path, size):
    argument = OUT / f"{size}.txt" if isinstance(size, str) else size
    out = OUT / "output.txt"
    wall, cpu, peak = map(int, command(OUT / "measure", out, path, argument).split())
    return out.read_text().strip(), {"wall": wall / 1e9, "cpu": cpu / 1e6, "peak": peak}


def run(chosen, runs, small):
    results = {}
    for name, source, size, small_size, _ in chosen:
        size = small_size if small else size
        paths = {lang: p for lang in LANGUAGES if (p := binary(name, source, lang))}
        samples = {lang: [] for lang in paths}
        outputs = {}
        # The languages take turns, so that a slow moment of the machine affects all of them.
        for _ in range(runs):
            for lang, path in paths.items():
                outputs[lang], sample = measure(path, size)
                samples[lang].append(sample)
        if len(set(outputs.values())) != 1:
            sys.exit(f"{name}: the results differ: {outputs}")
        # Other programs on the machine can only add time, so the fastest run is the closest to the real cost.
        results[name] = {lang: {k: min(s[k] for s in ss) for k in ("wall", "cpu")} | {
                             "peak": statistics.median(s["peak"] for s in ss),
                             "median": statistics.median(s["wall"] for s in ss),
                             "walls": [round(s["wall"], 6) for s in ss]}
                         for lang, ss in samples.items()}
        print(f"{name:12} " + "  ".join(f"{lang} {r['wall']:.3f}s" for lang, r in results[name].items()), flush=True)
    return results


def mean(ratios):
    return math.exp(statistics.fmean(math.log(r) for r in ratios))


def ratios(results, lang, key):
    """Tautic divided by `lang`. Programs without a separate usual version count with the only one."""
    base, _, std = lang.partition("_")

    def pick(r, language):
        return r.get(f"{language}_std", r[language]) if std else r[language]

    return [pick(r, "tautic")[key] / pick(r, base)[key] for r in results.values()]


# How much worse than in results.json each program and the mean of all may become. A processor of another
# kind changes the ratio of a single program much more than the mean.
GUARDS = {"cpu": ("time", 1.6, 1.25), "peak": ("memory", 1.3, 1.1)}


def cost(r, key):
    """Tautic divided by Go and by Rust on the same machine, for each version of the program."""
    return {lang: [r[lang][key] / r[other][key] for other in others] for lang, others in
            (("tautic", ("go", "rust")), ("tautic_std", [o for o in ("go_std", "rust_std") if o in r] or ("go", "rust"))) if lang in r}


def change(key, now, recorded):
    """How much worse the ratios to the other languages became."""
    worse = [a / b for a, b in zip(now, recorded)]
    # Go collects garbage while the program runs, so its own peak can differ by a factor of three between
    # runs. If Tautic needs more memory, it does so compared with every language.
    return min(worse) if key == "peak" else mean(worse)


def regressions(results, before):
    """Texts for the limits that do not hold, and the names of the programs concerned."""
    found, names = [], set()
    for key, (what, one, all_of_them) in GUARDS.items():
        changes = {(name, lang): change(key, now, cost(before[name], key)[lang])
                   for name, r in results.items() if name in before
                   for lang, now in cost(r, key).items() if lang in before[name]}
        for (name, lang), ratio in changes.items():
            if ratio > one:
                found.append(f"{name} ({lang}): {what} {ratio:.2f} times the recorded ratio, limit {one}")
                names.add(name)
        if changes and (ratio := mean(changes.values())) > all_of_them:
            found.append(f"all programs: {what} {ratio:.2f} times the recorded ratio, limit {all_of_them}")
            names |= {name for (name, _), c in changes.items() if c > 1}
        if changes:
            print(f"{what}: {mean(changes.values()):.2f} times the recorded ratios, worst "
                  + ", ".join(f"{name} {c:.2f}" for (name, _), c in sorted(changes.items(), key=lambda e: -e[1])[:3]))
    return found, names


def guard(chosen, results):
    before = json.loads((HERE / "results.json").read_text())["results"]
    found, names = regressions(results, before)
    if found:
        # A busy machine can look like a slower compiler, so the programs concerned get a second chance.
        print("Measuring again: " + ", ".join(sorted(names)))
        results = results | run([p for p in chosen if p[0] in names], 10, False)
        found, _ = regressions(results, before)
    if found:
        sys.exit("Worse than benchmarks/results.json:\n  " + "\n  ".join(found)
                 + "\nIf that is intended, measure again with --write and commit the results.")
    print("No program got much slower or larger.")


def environment():
    cpu = platform.processor()
    if Path("/proc/cpuinfo").exists():
        cpu = next((l.split(": ")[1] for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name")), cpu)
    return {
        "date": command("date", "+%Y-%m-%d").strip(),
        "commit": command("git", "log", "-1", "--format=%h", "--", "src", "kernel", "stdlib", cwd=ROOT).strip(),
        "system": f"{platform.system()} {platform.machine()}, {os.cpu_count()} cores, {cpu}",
        "clang": command("clang", "--version").splitlines()[0],
        "go": command("go", "version").strip(),
        "rust": command("rustc", "--version").strip(),
    }


def report(results, env, runs):
    about = {p[0]: p[4] for p in PROGRAMS}

    def table(key, show):
        yield "| Program | What it does | Tautic | Go | Rust | Tautic, usual | Go, usual | Rust, usual |"
        yield "|---|---|--:|--:|--:|--:|--:|--:|"
        for name, r in results.items():
            cells = [show(r[lang][key]) if lang in r else "" for lang in LANGUAGES]
            yield f"| [{name}](programs/{name}) | {about[name]} | " + " | ".join(cells) + " |"
        most = {name: r for name, r in results.items() if name != "strbuild"}
        for label, rows in (("geometric mean", results), ("without strbuild", most)):
            means = [f"**{mean(ratios(rows, lang, key)):.2f}×**" for lang in OTHERS]
            means.insert(2, "")
            yield f"| **Tautic relative to this column** | {label} | | " + " | ".join(means) + " |"

    def seconds(t):
        return f"{t * 1000:.1f} ms" if t < 0.1 else f"{t:.2f} s"

    return "\n".join([
        "# Results", "",
        "Written by `python3 benchmarks/run.py --write`. [README.md](README.md) explains the columns and the causes.", "",
        f"Measured on {env['date']} with compiler commit `{env['commit']}`. Fastest of {runs} runs, including process start.", "",
        f"- {env['system']}", f"- {env['clang']}", f"- {env['go']}", f"- {env['rust']}", "",
        "## Time", "", *table("wall", seconds), "",
        "The same-structure Go version of `strbuild` copies the whole string at every step and Tautic does not. "
        "That one program lowers the first mean a lot, so the second row leaves it out.", "",
        "With the median run instead of the fastest, the first row is "
        + ", ".join(f"{mean(ratios(results, lang, 'median')):.2f}×" for lang in OTHERS) + ".", "",
        "Times below 10 ms are mostly process start, so the real gap there is larger than the ratio.", "",
        "## Peak memory", "", *table("peak", lambda b: f"{b / 1e6:.1f} MB"), ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", help="comma-separated program names")
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--check", action="store_true", help="run small inputs once and compare the output only")
    parser.add_argument("--guard", action="store_true", help="fail if the ratios to Go and Rust are much worse than in results.json")
    parser.add_argument("--write", action="store_true", help="write RESULTS.md and results.json")
    parser.add_argument("--tautic", default=str(ROOT / "bin" / "tautic"), help="the compiler to measure")
    args = parser.parse_args()
    names = args.only.split(",") if args.only else [p[0] for p in PROGRAMS]
    chosen = [p for p in PROGRAMS if p[0] in names]
    if unknown := set(names) - {p[0] for p in chosen}:
        parser.error(f"unknown program: {', '.join(sorted(unknown))}")
    if args.write and (args.only or args.check):
        parser.error("--write needs a full measurement")
    if args.guard and (args.check or args.write):
        parser.error("--guard cannot be combined with --check or --write")
    if args.runs < 1:
        parser.error("--runs must be positive")

    build([args.tautic], chosen)
    results = run(chosen, 1 if args.check else args.runs, args.check)
    if args.check:
        print(f"All languages agree on {len(results)} programs.")
        return
    if args.guard:
        return guard(chosen, results)
    print("Tautic relative to the other language (geometric mean, time and memory):")
    for lang in OTHERS:
        print(f"  {lang:9} {mean(ratios(results, lang, 'wall')):.2f}  {mean(ratios(results, lang, 'peak')):.2f}")
    if args.write:
        env = environment()
        (HERE / "RESULTS.md").write_text(report(results, env, args.runs))
        (HERE / "results.json").write_text(json.dumps({"environment": env, "runs": args.runs, "results": results}, indent=1) + "\n")


if __name__ == "__main__":
    main()
