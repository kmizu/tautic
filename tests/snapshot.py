"""Compares answers of the compiler with the ones in `tests/answers`.

Each file there is a list of `===== QUESTION` lines, each followed by the answer. To accept new answers, run the test with
`--write` and read the difference in Git.
"""
import difflib, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TAUTIC = os.environ.get("TAUTIC", f"{ROOT}/rust/target/release/tautic")
WORDS = [a for a in sys.argv[1:] if a != "--write"]
WRITE = "--write" in sys.argv

# Without what a user has set.
ENV = {**{k: v for k, v in os.environ.items() if not k.startswith("TAUTIC_")}, "TAUTIC_STDLIB": f"{ROOT}/stdlib", "LC_ALL": "C.UTF-8", "TAUTIC_PROOFS": "off"}
VERSION = subprocess.run([TAUTIC, "version"], capture_output=True, env=ENV, check=True).stdout.decode().split()[-1]


def plain(answer):
    """Without the version, the place of the repository and the numbers of unknown types, and as text for Git."""
    answer = answer.replace(ROOT, "<root>").replace("<root>\\", "<root>/").replace(VERSION, "<version>")
    # These depend on how much of the standard library was checked before.
    answer = re.sub(r"\$meta_\d+", "$meta", answer)
    return re.sub(r"[\0-\x08\x0b-\x1f\x7f]", lambda m: f"\\x{ord(m[0]):02x}", answer)


def wanted(question):
    return not WORDS or any(word in question for word in WORDS)


def read(path):
    answers, lines = [], []
    if os.path.exists(path):
        with open(path, encoding="utf-8", newline="") as f:
            for line in f.read().removesuffix("\n").split("\n"):
                if line.startswith("===== "):
                    lines = []
                    answers.append((line[6:], lines))
                else:
                    lines.append(line)
    return [(question, "\n".join(lines)) for question, lines in answers]


def check(name, answers):
    """`answers` are pairs of a question and its answer in a fixed order. With words on the command line, only some are there."""
    path = f"{ROOT}/tests/answers/{name}.txt"
    answers = [(question.replace("\n", "\\n"), plain(answer)) for question, answer in answers]
    expected = [(q, a) for q, a in read(path) if wanted(q)]
    different = 0
    for (question, old), (asked, new) in zip(expected, answers):
        if (question, old) != (asked, new):
            different += 1
            if not WRITE:
                print(f"===== {name}: {asked}" + (f" (expected {question})" if question != asked else ""))
                print("\n".join(line[:300] for line in list(difflib.unified_diff(old.split("\n"), new.split("\n"), "expected", "now", lineterm="", n=1))[2:40]))
    if len(expected) != len(answers):
        different += 1
        print(f"===== {name}: {len(expected)} answers expected, {len(answers)} now")
    print(f"{name}: {len(answers)} answers, {different} with differences")
    if WRITE and different:
        if WORDS:
            changed = dict(answers)
            answers = [(q, changed.get(q, a)) for q, a in read(path)]
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write("".join(f"===== {question}\n{answer}\n" for question, answer in answers))
    return different == 0 or WRITE
