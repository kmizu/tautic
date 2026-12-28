import json
import tempfile
import unittest
from pathlib import Path

from check_translations import Checker, changed_sections, link_targets, section_hashes

ENGLISH = """# Title

Intro with `code`.

## One

```tautic
def one: BigInt = { 1z } // first
```

## Two

```bash
# Build
cargo test
```

See [More](MORE.md).
"""

FRENCH = """# Titre

Introduction avec `code`.

## Un

```tautic
def one: BigInt = { 1z } // premier
```

## Deux

```bash
# Compiler
cargo test
```

Voir [Plus](../MORE.md).
"""


class CheckerTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.docs = Path(directory.name)
        (self.docs / "fr").mkdir()
        self.write("languages.json", json.dumps([{"code": "en"}, {"code": "fr"}]))
        for name in ("TUTORIAL.md", "GETTING_STARTED.md"):
            self.write(name, ENGLISH)
            self.write(f"fr/{name}", FRENCH)
        self.write("MORE.md", "# More\n")
        hashes = section_hashes(ENGLISH)
        self.write("fr/translations.json", json.dumps({"TUTORIAL.md": hashes, "GETTING_STARTED.md": hashes}))
        for language in ("en", "fr"):
            self.write_interface(language, {"copy": "x", "noMatches": "{q}"})

    def write(self, name, text):
        path = self.docs / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def write_interface(self, language, text):
        self.write(f"assets/i18n/{language}.json", json.dumps({"ui": text}))

    def check(self):
        checker = Checker(self.docs)
        checker.run()
        return checker

    def assert_error(self, fragment):
        messages = [message for _, message in self.check().errors]
        self.assertTrue(any(fragment in message for message in messages), messages)

    def test_accepts_translated_comments(self):
        checker = self.check()
        self.assertEqual(checker.errors, [])
        self.assertEqual(checker.outdated, [])

    def test_reports_only_the_changed_section(self):
        self.write("TUTORIAL.md", ENGLISH.replace("cargo test", "cargo check"))
        checker = self.check()
        self.assertEqual(checker.errors, [])
        self.assertEqual([(path.name, changes) for path, _, changes in checker.outdated], [("TUTORIAL.md", [("Two", 11)])])
        self.assertEqual(checker.status(), {"fr": ["TUTORIAL.md"]})

    def test_inserted_section_does_not_mark_later_sections(self):
        updated = ENGLISH.replace("## Two", "## Extra\n\nText.\n\n## Two")
        self.assertEqual([title for title, _ in changed_sections(section_hashes(ENGLISH), updated)], ["Extra"])

    def test_removed_section(self):
        updated = ENGLISH[:ENGLISH.index("## Two")]
        self.assertEqual([title for title, _ in changed_sections(section_hashes(ENGLISH), updated)], ["1 section(s) removed"])

    def test_heading_inside_code_is_not_a_section(self):
        self.assertEqual(len(section_hashes("# A\n\n```bash\n## not a heading\n```\n")), 1)

    def test_rejects_changed_program(self):
        self.write("fr/TUTORIAL.md", FRENCH.replace("{ 1z }", "{ 2z }"))
        self.assert_error("program block 1 differs")

    def test_rejects_changed_command(self):
        self.write("fr/TUTORIAL.md", FRENCH.replace("cargo test", "cargo tset"))
        self.assert_error("shell block 1 is not on the English page")

    def test_rejects_missing_page(self):
        (self.docs / "fr/TUTORIAL.md").unlink()
        self.assert_error("required page is not translated")

    def test_rejects_unrecorded_page(self):
        self.write("fr/MORE.md", "# Plus\n")
        self.assert_error("not recorded")

    def test_rejects_broken_link(self):
        self.write("fr/TUTORIAL.md", FRENCH.replace("../MORE.md", "MORE.md"))
        self.assert_error("broken link: MORE.md")

    def test_prefers_translated_link_target(self):
        self.write("fr/MORE.md", "# Plus\n")
        self.assert_error("link to the translated page: MORE.md")

    def test_ignores_links_inside_code(self):
        self.assertEqual(link_targets("`f[A](x)` [a](B.md)\n\n```scala\ng[A](y)\n```\n"), ["B.md"])

    def test_rejects_incomplete_interface_text(self):
        self.write_interface("fr", {"noMatches": "rien"})
        self.assert_error("missing interface text: copy")
        self.assert_error("placeholder {q}")


if __name__ == "__main__":
    unittest.main()
