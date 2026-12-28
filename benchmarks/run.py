#!/usr/bin/env python3
"""Builds the programs in Tautic, Go and Rust, compares their output and measures them.

    python3 benchmarks/run.py                 # measure everything, ten runs each
    python3 benchmarks/run.py --only fib,sieve --runs 3
    python3 benchmarks/run.py --check         # small inputs, compare the output only
    python3 benchmarks/run.py --write         # also update RESULTS.md and results.json
    python3 benchmarks/run.py --guard         # fail if Tautic got much slower or larger than on origin/main
"""
import argparse
import json
import math
import os
import platform
import shutil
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
    command("clang", "-O2", "-o", OUT / "measure", HERE / "measure.c")
    command("cargo", "build", "--release", "--locked", "--quiet", "--target-dir", OUT / "cargo", cwd=HERE)

    def go(source):
        command("go", "build", "-o", OUT / "go" / source.stem, source)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(go, [f for p in chosen for f in (HERE / "programs" / p[0]).glob("*.go")]))
        list(pool.map(lambda v: command(*compilation(tautic, v, OUT / "tautic"), cwd=OUT), versions(chosen)))


def versions(chosen):
    """The program and the name of the executable for each Tautic source."""
    both = ((p, p[0] + end) for p in chosen for end in ("", "_std"))
    return [(p, exe) for p, exe in both if binary(p[0], p[1], "tautic" + exe[len(p[0]):])]


def compilation(tautic, version, folder):
    (name, source, *_), exe = version
    taut = HERE / "programs" / name / f"{source}{'Std' if exe != name else ''}.taut"
    return [*tautic, "compile", taut, "--backend", "llvm", "-o", folder / exe]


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


# How much worse one program may become than with the earlier compiler on the same machine, and how much worse
# the mean of all programs may become than in results.json. A processor of another kind changes the ratio of one
# program to Go and Rust by up to 2.5 times but hardly changes the mean, so the record says nothing about one program.
GUARDS = {"cpu": ("time", 1.3, 1.25), "peak": ("memory", 1.2, 1.1)}


def cost(r, key):
    """Tautic divided by the mean of Go and Rust on the same machine, for each version of the program.

    Memory counts against Rust alone. The peak of a Go program depends on when its collector runs: the same
    executable of strbuild takes from 18 to 30 MB.
    """
    languages = ("rust",) if key == "peak" else ("go", "rust")
    return {lang: r[lang][key] / mean([r[other][key] for other in others]) for lang, others in
            (("tautic", languages), ("tautic_std", [o + "_std" for o in languages if o + "_std" in r] or languages)) if lang in r}


def creep(results):
    """Texts for the means that are too far above results.json, and the programs that raise them.

    Every change is compared with the one before it, so many small losses would go unnoticed without this."""
    before = json.loads((HERE / "results.json").read_text())["results"]
    found, names = [], set()
    for key, (what, _, limit) in GUARDS.items():
        changes = {(name, lang): now / cost(before[name], key)[lang]
                   for name, r in results.items() if name in before
                   for lang, now in cost(r, key).items() if lang in before[name]}
        if not changes:
            continue
        change = mean(changes.values())
        print(f"{what}: {change:.2f} times the recorded ratios to Go and Rust")
        print("  " + ", ".join(f"{name}{lang[6:]} {c:.2f}" for (name, lang), c in changes.items()))
        if change > limit:
            found.append(f"all programs: {what} {change:.2f} times the recorded ratios, limit {limit}")
            names |= {name for (name, _), c in changes.items() if c > 1}
    return found, names


def build_base(revision, chosen):
    """Compiles the programs with the compiler and the library of `revision`.

    Returns the versions to measure, and whether every executable is the same as before."""
    tree, folder = OUT / "base", OUT / "tautic-base"
    commit = command("git", "rev-parse", "--verify", f"{revision}^{{commit}}", cwd=ROOT).strip()
    if not (tree / ".git").exists() or command("git", "rev-parse", "HEAD", cwd=tree).strip() != commit:
        subprocess.run(["git", "worktree", "remove", "--force", str(tree)], cwd=ROOT, capture_output=True)
        shutil.rmtree(tree, ignore_errors=True)
        command("git", "worktree", "prune", cwd=ROOT)
        command("git", "worktree", "add", "--detach", tree, commit, cwd=ROOT)
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir()
    command("cargo", "build", "--release", "--locked", "--quiet", "--bin", "tautic", "--manifest-path", tree / "rust/Cargo.toml", "--target-dir", OUT / "base-target")
    tautic = [OUT / "base-target/release/tautic"]
    environment = {**os.environ, "TAUTIC_STDLIB": str(tree / "stdlib")}

    def program(version):
        exe = version[1]
        done = subprocess.run([str(a) for a in compilation(tautic, version, folder)], cwd=OUT, env=environment,
                              capture_output=True, text=True)
        if done.returncode:  # A program may use something that the earlier compiler does not have.
            return "new"
        return "same" if (folder / exe).read_bytes() == (OUT / "tautic" / exe).read_bytes() else "changed"

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        states = dict(zip((exe for _, exe in versions(chosen)), pool.map(program, versions(chosen))))
    for state, text in (("same", "Same executable as before"), ("new", "Not compiled by the earlier compiler")):
        if names := [exe for exe, s in states.items() if s == state]:
            print(f"{text}: {', '.join(names)}")
    return [v for v in versions(chosen) if states[v[1]] == "changed"], set(states.values()) == {"same"}


def losses(changed, runs):
    """Measures the executables of both compilers in turns. Returns texts for the limits that do not hold, by version."""
    found = {}
    for (name, source, size, *_), exe in changed:
        samples = {"tautic-base": [], "tautic": []}
        for _ in range(runs):
            for folder, taken in samples.items():
                output, sample = measure(OUT / folder / exe, size)
                taken.append((output, sample))
        before, now = ({key: min(s[key] for _, s in taken) for key in GUARDS} for taken in samples.values())
        if len({output for taken in samples.values() for output, _ in taken}) != 1:
            sys.exit(f"{exe}: the result differs from the earlier compiler")
        print(f"{exe:15} " + "  ".join(f"{what} {now[key] / before[key]:.2f}" for key, (what, _, _) in GUARDS.items()), flush=True)
        texts = [f"{exe}: {what} {now[key] / before[key]:.2f} times the earlier compiler, limit {limit} ({key}: {before[key]:g}, now {now[key]:g})"
                 for key, (what, limit, _) in GUARDS.items() if now[key] > limit * before[key]]
        if texts:
            found[exe] = texts
    return found


def guard(chosen, results, runs, base):
    changed, same = build_base(base, chosen)
    print("Machine: " + "; ".join(environment()[key] for key in ("system", "clang", "go", "rust")))
    print(f"Compared with {base}, for programs whose executable changed:")
    slower = losses(changed, runs)
    means, names = creep(results)
    # A busy machine can look like a slower compiler, so the programs concerned get a second chance.
    if slower:
        print("Measuring again: " + ", ".join(slower))
        slower = losses([v for v in changed if v[1] in slower], 10)
    if means:
        print("Measuring again: " + ", ".join(sorted(names)))
        means, _ = creep(results | run([p for p in chosen if p[0] in names], 10, False))
    if means and same:
        print("Not counted, because every executable is the same as before:\n  " + "\n  ".join(means))
        means = []
    found = [text for texts in slower.values() for text in texts]
    if found and command("git", "diff", "--name-only", base, "--", HERE / "results.json", cwd=ROOT):
        print("Accepted, because results.json has new results:\n  " + "\n  ".join(found))
        found = []
    if found + means:
        sys.exit("Tautic got worse:\n  " + "\n  ".join(found + means)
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
    parser.add_argument("--guard", action="store_true", help="fail if programs are much slower or larger than with --base")
    parser.add_argument("--base", default="origin/main", help="the commit whose compiler --guard compares with (default: origin/main)")
    parser.add_argument("--write", action="store_true", help="write RESULTS.md and results.json")
    parser.add_argument("--tautic", default=str(ROOT / "rust/target/release/tautic"), help="the compiler to measure")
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

    os.environ.setdefault("TAUTIC_STDLIB", str(ROOT / "stdlib"))
    build([args.tautic], chosen)
    results = run(chosen, 1 if args.check else args.runs, args.check)
    if args.check:
        print(f"All languages agree on {len(results)} programs.")
        return
    if args.guard:
        return guard(chosen, results, args.runs, args.base)
    print("Tautic relative to the other language (geometric mean, time and memory):")
    for lang in OTHERS:
        print(f"  {lang:9} {mean(ratios(results, lang, 'wall')):.2f}  {mean(ratios(results, lang, 'peak')):.2f}")
    if args.write:
        env = environment()
        (HERE / "RESULTS.md").write_text(report(results, env, args.runs))
        (HERE / "results.json").write_text(json.dumps({"environment": env, "runs": args.runs, "results": results}, indent=1) + "\n")


if __name__ == "__main__":
    main()
