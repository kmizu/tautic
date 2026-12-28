"""Projects with packages, and what the repository says about the language: documents, guides, manifests and the axioms of the library."""
import glob, json, os, re, unittest

from native import build, directory, finish
from snapshot import ROOT, TAUTIC, VERSION

UTIL = """object Util {
  import Prelude.*
  import List.*
  export enum Color { case Red; case Blue }
  export case class Box[A](size: BigInt, item: A)
  export def size[A](borrow b: Box[A]): BigInt = { b.size }
  export def grow[A](own b: Box[A], more: BigInt): Box[A] = { b.copy(size = b.size + more) }
  export def combine(a: BigInt, b: BigInt): BigInt = { a + b + 100z }
  def secret: BigInt = { 7z }
  export def reveal: BigInt = { secret }
  export def join(a: BigInt, b: BigInt): BigInt = { a * 10z + b }
  export def positive(n: BigInt): BigInt
    requires (0z <= n)
    ensures (r => 0z <= r) = { n }
  export property sizeGrow(b: Box[BigInt]): size(grow(b, 1z)) === b.size + 1z = by { reflexivity }
}"""
SHAPE = """object Shape {
  import Prelude.*
  import Util.*
  export enum Shape { case Circle(r: BigInt); case Rect(a: BigInt, b: BigInt) }
  export def area(borrow s: Shape): BigInt = { s match { case Circle(r) => r * r * 3z  case Rect(a, b) => combine(a, b) } }
  export def left(borrow s: Shape): BigInt = { area(s) }
  export def paint(borrow c: Color): String = { c match { case Red => "red"  case Blue => "blue" } }
}"""
HELPER = """object Helper {
  import shapes.Util.*
  export def help: BigInt = { size(Box(5z, 1z)) + join(1z, 2z) }
  property kept(n: BigInt, h: 0z <= n): 0z <= positive(n) = { positive_ensures(n, h) }
}"""
MAIN = """object Main {
  import Prelude.*
  import BigUInt.*
  import String.*
  import shapes.Shape.*
  import shapes.Util as U
  import Helper.*

  enum Color { case Red; case Green }
  def combine(a: BigInt, b: BigInt): BigInt = { a + b }
  def mine(c: Color): String = { c match { case Red => "r"  case Green => "g" } }
  property swap(a: Prop, b: Prop, x: a, y: b): b and a = by { split  exact(y)  exact(x) }
  property same: area(Circle(2z)) === 12z = by { reflexivity }
  def main: String = {
    val b = U.Box(3z, "x")
    val c = U.grow(b, 4z)
    s"${area(Shape.Rect(1z, 2z))} ${combine(1z, 2z)} ${U.combine(1z, 2z)} ${c.size} ${U.size(c)} ${U.reveal} ${mine(Red)} ${paint(U.Color.Blue)} ${U.join(1z, 2z)} ${Circle(1z).area} ${help}"
  }
}"""


def text(path):
    with open(f"{ROOT}/{path}", encoding="utf-8", newline="") as f:
        return f.read().replace("\r\n", "\n")


def write(path, content):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(content)


class PackageTest(unittest.TestCase):
    def setUp(self):
        self.where = self.enterContext(directory())
        self.project("shapes", "", Util=UTIL, Shape=SHAPE)
        self.main = self.project("app", 'shapes = { path = "../shapes" }', Helper=HELPER, Main=MAIN)

    def project(self, name, dependencies, **files):
        write(f"{self.where}/{name}/tautic.toml", f'[project]\nname = "{name}"\n[dependencies]\n{dependencies}\n')
        for module, source in files.items():
            write(f"{self.where}/{name}/src/{module}.taut", source)
        return f"{self.where}/{name}/src/Main.taut"

    def check(self, *parts):
        exit, out, err = finish([TAUTIC, "check", self.main])
        self.assertEqual(exit, 1 if parts else 0, out + err)
        for part in parts:
            self.assertIn(part, out + err)

    def test_names_of_packages_stay_apart(self):
        self.check()
        printed = "103 3 103 7 7 7 r blue 12 3 17\n"
        self.assertEqual(finish([TAUTIC, "run", self.main, "--strict", "--total"])[:2], (0, printed))
        self.assertEqual(finish([TAUTIC, "own", self.main])[0], 0)
        self.assertEqual(finish([build(self.main, self.where)])[:2], (0, printed))

    def test_only_imported_names_are_visible(self):
        self.project("other", "", Util="object Util {\n  export def reveal: BigInt = { 1z }\n  export def only: BigInt = { 2z }\n}")
        both = 'shapes = { path = "../shapes" }\nother = { path = "../other" }'
        for source, *parts in [
                ("import shapes.Shape.*\ndef a: BigInt = { reveal }", "Undefined identifier 'reveal'"),
                ("import shapes.Util.{size}\ndef a: BigInt = { reveal }", "Undefined identifier 'reveal'"),
                ("import shapes.Util.*\ndef a: BigInt = { secret }", "Undefined identifier 'secret'"),
                ("import shapes.Util as U\ndef a: BigInt = { reveal }", "Write 'U.reveal'"),
                ("import shapes.Util.*\nimport other.Util.*\ndef a: BigInt = { reveal }", "Ambiguous identifier 'reveal'", "shapes.Util and other.Util declare it"),
                ("import missing.Util.*", "Unknown package 'missing'"),
                ("import shapes.Nothing.*", "Package 'shapes' has no module 'Nothing'"),
                ("import shapes.Util.*\nimport other.Util as O\ndef a: BigInt = { reveal + O.reveal + O.only }",),
                ("import shapes.Util.*\nimport other.Util.*\ndef reveal: BigInt = { 3z }\nproperty own: reveal === 3z = by { reflexivity }",)]:
            with self.subTest(source):
                self.project("app", both, Main=source)
                self.check(*parts)
        # The project may have a module with the same name.
        self.project("app", both, Util="export def reveal: BigInt = { 9z }", Main="import Util.*\nimport shapes.Shape.*\nproperty own: reveal === 9z = by { reflexivity }")
        self.check()

    def test_a_package_uses_only_what_it_declares(self):
        self.project("p", "", Api="import Local.*\nexport def api: BigInt = { local }")
        self.project("app", 'p = { path = "../p" }', Local="export def local: BigInt = { 1z }", Main="import p.Api.*\ndef a: BigInt = { api }")
        self.check("Cannot find module 'Local'")
        self.project("p", "", Api="import q.Api.*")
        self.check("Add it to [dependencies] in the tautic.toml of 'p'")


class DocumentTest(unittest.TestCase):
    def accepted(self, source, *options):
        with directory() as where:
            write(f"{where}/Spec.taut", source)
            exit, out, err = finish([TAUTIC, "check", f"{where}/Spec.taut", *options])
            self.assertEqual(exit, 0, f"{source}\n{out}{err}")

    def test_examples_of_the_reference(self):
        # Other pages also show parts of programs.
        for page in ["LANGUAGE", "REFERENCE", "OWNERSHIP"]:
            examples = re.findall(r"^(```|~~~)tautic\n(.*?)^\1", text(f"docs/{page}.md"), re.M | re.S)
            self.assertTrue(examples)
            for _, example in examples:
                self.accepted(example)

    def test_a_contextual_word_remains_a_name(self):
        table = text("docs/REFERENCE.md").split("<!-- table: contextual -->\n")[1].split("\n\n")[0]
        words = [word for row in table.splitlines()[2:] for word in re.findall(r"`([^`]+)`", row.split(" | ")[1])]
        self.assertGreater(len(words), 15)
        for word in words:
            self.accepted(f"import Prelude.*\ndef f({word}: BigInt): BigInt = {{ val x = {word}\n  x + {word} }}\ndef {word}(n: BigInt): BigInt = {{ n }}\n")

    def test_guides_for_agents(self):
        skill = "plugins/tautic/skills/tautic"
        overview = text(f"{skill}/SKILL.md")
        pages = sorted(os.path.basename(p)[:-3] for p in glob.glob(f"{ROOT}/{skill}/references/*.md"))
        self.assertGreater(len(pages), 3)
        exit, _, err = finish([TAUTIC, "guide", "no-such-topic"])
        self.assertNotEqual(exit, 0)
        for topic in pages:
            exit, page, _ = finish([TAUTIC, "guide", topic])
            self.assertEqual((exit, len(page) < 6500), (0, True), f"{topic} is too long to read in one go")
            self.assertIn(topic, err)
            self.assertIn(f"references/{topic}.md", overview)
            for example in re.findall(r"```tautic\n(.*?)```", page, re.S):
                self.accepted(example, "--strict", "--total")

    def test_plugins(self):
        for tool in ["claude", "codex", "antigravity"]:
            manifest = json.loads(text(f"plugins/tautic/.{tool}-plugin/plugin.json"))
            self.assertEqual((manifest["name"], manifest["version"]), ("tautic", VERSION), tool)
        for file in [".mcp.json", "mcp_config.json"]:
            self.assertEqual(json.loads(text(f"plugins/tautic/{file}")), {"mcpServers": {"tautic": {"command": "tautic", "args": ["mcp"]}}})
        self.assertEqual(json.loads(text(".claude-plugin/marketplace.json"))["plugins"][0]["source"], "./plugins/tautic")
        self.assertEqual(json.loads(text(".agents/plugins/marketplace.json"))["plugins"][0]["source"]["path"], "./plugins/tautic")

    def test_only_the_classical_modules_have_axioms(self):
        exit, out, err = finish([TAUTIC, "verify-project", f"{ROOT}/stdlib", "--strict", "--json"])
        failed = {os.path.basename(f["file"]) for f in json.loads(out)["files"] if not f["ok"]}
        self.assertEqual(failed, {"Classical.taut", "Quotient.taut", "Rational.taut"}, err)


if __name__ == "__main__":
    unittest.main()
