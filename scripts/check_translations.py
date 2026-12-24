#!/usr/bin/env python3
"""Check the translated documentation against its English source.

docs/*.md is the source. docs/<language>/*.md are translations, and
docs/<language>/translations.json records, for each page, a hash of every
English section that the translation was made from. A page is out of date when
those hashes no longer match the English page.

  python3 scripts/check_translations.py                       check everything
  python3 scripts/check_translations.py --strict              also fail on out-of-date pages
  python3 scripts/check_translations.py --diff docs/fr/X.md   show what changed in English
  python3 scripts/check_translations.py --accept docs/fr/X.md record the page as up to date
"""

import argparse
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE_LANGUAGE = "en"
REQUIRED_PAGES = ("TUTORIAL.md", "GETTING_STARTED.md")
RECORD_NAME = "translations.json"

FENCE = re.compile(r"^(```|~~~)(\w*)\s*$")
LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
PROGRAM_LANGUAGES = {"tautic", "scala"}
SHELL_LANGUAGES = {"bash"}


def split_sections(text):
    """Return (title, line number, body) for the preamble and each ## section."""
    sections = [["(introduction)", 1, []]]
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        marker = FENCE.match(line)
        if marker and fence is None:
            fence = marker.group(1)
        elif fence is not None and line.strip() == fence:
            fence = None
        elif fence is None and line.startswith("## "):
            sections.append([line[3:].strip(), number, []])
        sections[-1][2].append(line.rstrip())
    return [(title, number, "\n".join(body).strip()) for title, number, body in sections]


def section_hashes(text):
    return [hashlib.sha256(body.encode()).hexdigest()[:16] for _, _, body in split_sections(text)]


def code_blocks(text, languages):
    """Return the fenced blocks in these languages without comments, which may be translated."""
    blocks = []
    fence = None
    for line in text.splitlines():
        marker = FENCE.match(line)
        if marker and fence is None:
            fence, language = marker.groups()
            lines = []
        elif fence is not None and line.strip() == fence:
            if language in languages:
                blocks.append("\n".join(x for x in lines if x))
            fence = None
        elif fence is not None:
            comment = r"(^|\s)#\s.*$" if language in SHELL_LANGUAGES else r"(^|\s)//.*$"
            line = re.sub(comment, "", line)
            lines.append(line.rstrip())
    return blocks


def link_targets(text):
    """Return link targets outside code, where brackets followed by parentheses are common."""
    prose = []
    fence = None
    for line in text.splitlines():
        marker = FENCE.match(line)
        if marker and fence is None:
            fence = marker.group(1)
        elif fence is not None:
            fence = None if line.strip() == fence else fence
        else:
            prose.append(re.sub(r"`[^`]*`", "``", line))
    return LINK.findall("\n".join(prose))


def changed_sections(recorded, source_text):
    """Describe how the English sections differ from the recorded hashes."""
    sections = split_sections(source_text)
    current = section_hashes(source_text)
    changes = []
    matcher = difflib.SequenceMatcher(None, recorded, current, autojunk=False)
    for tag, old_start, old_end, new_start, new_end in matcher.get_opcodes():
        if tag == "equal":
            continue
        for title, number, _ in sections[new_start:new_end]:
            changes.append((title, number))
        removed = (old_end - old_start) - (new_end - new_start)
        if removed > 0:
            changes.append((f"{removed} section(s) removed", sections[min(new_start, len(sections) - 1)][1]))
    return changes


class Checker:
    def __init__(self, docs):
        self.docs = docs
        self.languages = [x["code"] for x in read_json(docs / "languages.json")]
        self.errors = []
        self.outdated = []

    def error(self, path, message):
        self.errors.append((path, message))

    def run(self):
        for language in self.languages:
            if language != SOURCE_LANGUAGE:
                self.check_language(language)
        self.check_interface_text()

    def check_language(self, language):
        directory = self.docs / language
        record_path = directory / RECORD_NAME
        records = read_json(record_path) if record_path.exists() else {}
        for name in REQUIRED_PAGES:
            if not (directory / name).exists():
                self.error(directory / name, "required page is not translated")
        for name in records:
            if not (directory / name).exists():
                self.error(record_path, f"{name} is recorded but does not exist")
            elif not (self.docs / name).exists():
                self.error(record_path, f"{name} no longer has an English source")
        for path in sorted(directory.glob("*.md")):
            self.check_links(path)
            source = self.docs / path.name
            if not source.exists():
                continue
            if path.name not in records:
                self.error(path, f"not recorded; review it and run: {accept_command(path)}")
                continue
            source_text = read_text(source)
            changes = changed_sections(records[path.name], source_text)
            if changes:
                self.outdated.append((path, source, changes))
            else:
                self.check_code(path, source_text)

    def check_code(self, path, source_text):
        text = read_text(path)
        expected, actual = code_blocks(source_text, PROGRAM_LANGUAGES), code_blocks(text, PROGRAM_LANGUAGES)
        if len(expected) != len(actual):
            self.error(path, f"has {len(actual)} program blocks; the English page has {len(expected)}")
        else:
            for index, (left, right) in enumerate(zip(expected, actual), 1):
                if left != right:
                    self.error(path, f"program block {index} differs from the English page (only comments may differ)")
        # A page may add PowerShell versions or leave out a command, but not change one.
        commands = code_blocks(source_text, SHELL_LANGUAGES)
        for index, block in enumerate(code_blocks(text, SHELL_LANGUAGES), 1):
            if block not in commands:
                self.error(path, f"shell block {index} is not on the English page")

    def check_links(self, path):
        for target in link_targets(read_text(path)):
            if re.match(r"[a-z][a-z0-9+.-]*:|#", target):
                continue
            name = target.split("#")[0]
            if not (path.parent / name).exists():
                self.error(path, f"broken link: {target}")
            elif name.startswith("../") and (path.parent / name[3:]).exists() and name.count("/") == 1:
                self.error(path, f"link to the translated page: {name[3:]} instead of {target}")

    def check_interface_text(self):
        directory = self.docs / "assets" / "i18n"
        expected = read_json(directory / f"{SOURCE_LANGUAGE}.json")["ui"]
        for language in self.languages:
            path = directory / f"{language}.json"
            if not path.exists():
                self.error(path, "interface text is missing")
                continue
            actual = read_json(path)["ui"]
            for key in sorted(expected.keys() ^ actual.keys()):
                self.error(path, f"{'missing' if key in expected else 'unknown'} interface text: {key}")
            for key in expected.keys() & actual.keys():
                if ("{q}" in expected[key]) != ("{q}" in actual[key]):
                    self.error(path, f"placeholder {{q}} does not match the English text: {key}")

    def status(self):
        """Out-of-date pages, for the notice on the documentation site."""
        result = {language: [] for language in self.languages if language != SOURCE_LANGUAGE}
        for path, _, _ in self.outdated:
            result[path.parent.name].append(path.name)
        return result


def read_text(path):
    return path.read_text(encoding="utf-8")


def read_json(path):
    return json.loads(read_text(path))


def shown(path):
    try:
        return path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return str(path)


def accept_command(path):
    return f"python3 scripts/check_translations.py --accept {shown(path)}"


def translated_page(argument):
    path = Path(argument).resolve()
    source = path.parent.parent / path.name
    if not path.exists() or not source.exists() or not (path.parent.parent / "languages.json").exists():
        sys.exit(f"{argument} is not a translation of a page in docs/")
    return path, source


def accept(arguments):
    for path, source in [translated_page(x) for x in arguments]:
        record_path = path.parent / RECORD_NAME
        records = read_json(record_path) if record_path.exists() else {}
        records[path.name] = section_hashes(read_text(source))
        record_path.write_text(json.dumps(records, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Recorded {shown(path)}")


def show_diff(argument):
    """Find the English version that was translated and compare it with today's."""
    path, source = translated_page(argument)
    record_path = path.parent / RECORD_NAME
    recorded = read_json(record_path).get(path.name) if record_path.exists() else None
    if recorded is None:
        sys.exit(f"{argument} is not recorded")
    current = read_text(source)
    if recorded == section_hashes(current):
        print("Up to date")
        return
    name = source.relative_to(ROOT).as_posix()

    def git(*command):
        return subprocess.run(["git", *command], cwd=ROOT, check=True, capture_output=True, encoding="utf-8").stdout

    for commit in git("log", "--format=%H", "--diff-filter=AM", "--", name).split():
        old = git("show", f"{commit}:{name}")
        if section_hashes(old) == recorded:
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(True), current.splitlines(True), f"{name} ({commit[:10]})", name))
            return
    sys.exit("The translated English version is not in the Git history. Compare the whole page.")


def report(checker, strict):
    annotate = os.environ.get("GITHUB_ACTIONS") == "true"
    for path, message in checker.errors:
        print(f"::error file={shown(path)}::{message}" if annotate else f"error: {shown(path)}: {message}")
    for path, source, changes in checker.outdated:
        titles = "; ".join(f"{title} ({shown(source)}:{number})" for title, number in changes)
        message = f"out of date: {titles}"
        level = "error" if strict else "warning"
        print(f"::{level} file={shown(path)}::{message}" if annotate else f"{level}: {shown(path)}: {message}")
    print(f"{len(checker.languages)} languages, {len(checker.errors)} errors, {len(checker.outdated)} out-of-date pages")
    return 1 if checker.errors or (strict and checker.outdated) else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--strict", action="store_true", help="fail when a page is out of date")
    parser.add_argument("--accept", nargs="+", metavar="PAGE", help="record pages as matching the current English text")
    parser.add_argument("--diff", metavar="PAGE", help="show the English changes since the page was translated")
    parser.add_argument("--status", metavar="FILE", help="write the out-of-date pages as JSON")
    options = parser.parse_args()
    if options.accept:
        accept(options.accept)
        return 0
    if options.diff:
        show_diff(options.diff)
        return 0
    checker = Checker(ROOT / "docs")
    checker.run()
    if options.status:
        Path(options.status).write_text(json.dumps(checker.status()) + "\n", encoding="utf-8")
    return report(checker, options.strict)


if __name__ == "__main__":
    sys.exit(main())
