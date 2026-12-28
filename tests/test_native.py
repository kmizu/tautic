"""Native programs in the debugger, floating point numbers against those of Python, and programs that are refused."""
import math, os, random, re, shutil, struct, subprocess, unittest
from decimal import ROUND_HALF_EVEN, Context, Decimal
from fractions import Fraction

from native import PROGRAMS, REQUIRED, build, directory, environment, finish
from snapshot import ROOT, TAUTIC

BLOCKS = """object Blocks {
  import Prelude.*
  import BigUInt.*
  import String.*
  import Rc.*
  def show(part: String, shared: Rc[String], big: BigInt, steps: BigUInt, pair: Pair[Bool, Option[BigInt]], f: BigInt => BigInt): BigInt = {
    val size = part.length + shared.value.length
    f(size + big)
  }
  def main: String = {
    val text = "a long text that is worth keeping: " ++ "日本 and quite a few more words after it"
    val offset = text.length
    bigIntToString(show(strSlice(text, 2, strLen(text)), share("in" ++ "side"), 0z - 123456789012345678901234567890z, 3,
      Pair(true, Some(0z - 7z)), (n: BigInt) => n + offset))
  }
}
"""
TABLES = """object Tables {
  import Prelude.*
  import List.*
  import String.*
  import Array.*
  import Dict.*
  import IntDict.*
  import Float.*
  import Bytes.*
  def show(names: Array[String], none: Array[BigInt], ages: Dict[BigInt], years: IntDict[String], reals: Array[Float64], data: Bytes): BigInt = {
    val size = arraySize(names)
    size + bytesSize(data) + arraySize(none) + arraySize(reals) + dictSize(ages) + intDictSize(years)
  }
  def main: BigInt = {
    val ages = dictPut(dictPut(dictPut(dictEmpty[BigInt], "Ann", 30z), "Bob", 41z), "Eve", 52z)
    show(arrayPush(arrayOf(["x", "y"]), "z" ++ "z"), arrayEmpty[BigInt], dictRemove(ages, "Bob"),
      intDictPut(intDictPut(intDictPut(intDictEmpty[String], 0z, "zero"), 7z, "seven"), 9223372036854775808z, "large"),
      arrayOf([1.5, -0.1, 0.0, 1.0e300, floatNaN]), textBytes("hé"))
  }
}
"""


def compiled(where, name, text, *options):
    """The path of a program made from `text`, and what the compiler answers."""
    file, out = os.path.join(where, f"{name}.taut"), os.path.join(where, name)
    with open(file, "w", encoding="utf-8", newline="") as f:
        f.write(text)
    done = subprocess.run([TAUTIC, "compile", file, "-o", out, *options], env=environment("plain"), capture_output=True, text=True, encoding="utf-8")
    return out, done.returncode, done.stdout + done.stderr


def works(program):
    """On Windows, LLDB can be there without the Python that it needs."""
    return shutil.which(program) is not None and subprocess.run([program, "--version"], capture_output=True).returncode == 0


@unittest.skipUnless(REQUIRED or works("lldb"), "needs LLDB")
class DebuggerTest(unittest.TestCase):
    def setUp(self):
        self.where = self.enterContext(directory())

    def talk(self, program, *commands, script=True):
        commands = [*([f"command script import {ROOT}/editors/lldb/tautic_lldb.py"] if script else []), *commands, "kill"]
        done = subprocess.run(["lldb", "--no-lldbinit", "-b", *(a for c in commands for a in ("-o", c)), program], capture_output=True, text=True, encoding="utf-8")
        return done.stdout + done.stderr

    def program(self, name, text):
        out, exit, log = compiled(self.where, name, text, "--debug")
        self.assertEqual(exit, 0, log)
        return out

    def finds(self, log, *texts):
        for text in texts:
            self.assertIn(text, log)

    def test_source_lines_and_variables(self):
        with open(f"{PROGRAMS}/Debugging.taut", encoding="utf-8") as f:
            program = self.program("Debugging", f.read())
        log = self.talk(program, "b Debugging.taut:12", "b Debugging.taut:19", "b Debugging.taut:24", "run", "frame variable", "bt", "c", "c", "frame variable", "c", "frame variable",
                        "p (const char *)&taut_debug_types")
        self.assertNotIn("locations = 0", log)
        self.assertNotIn("no locations", log)
        self.finds(log, "Debugging.taut:19", '(User) u = User("a", 10)', '(String) upper = "a!"', "Debugging.taut:23", "Debugging.taut:24",
                   # `users` was moved into `map`.
                   "(List[User]) users = <moved or not set>", '(List[User]) older = [User("a!", 11), User("b!", 21)]', "Debugging.taut:12", '(List[User]) rest = [User("b!", 21)]')

    def test_every_kind_of_block(self):
        program = self.program("Blocks", BLOCKS)
        self.finds(self.talk(program, "b Blocks.taut:7", "run", "frame variable"),
                   'part = "long text that is worth keeping: 日本 and quite a few more words after it"', 'shared = Rc("inside")', "big = -123456789012345678901234567890", "steps = 3",
                   "pair = Pair(true, Some(-7))", "f = <function>")
        # `part` shares the bytes of `text`.
        self.finds(self.talk(program, "b Blocks.taut:7", "run", "x/1xb part.word", script=False), ": 0x06")

    def test_arrays_and_dictionaries(self):
        log = self.talk(self.program("Tables", TABLES), "b Tables.taut:12", "run", "frame variable", "frame variable names[2]",
                        "script v = lldb.frame.FindVariable('names'); print('children', v.GetNumChildren(), v.GetChildAtIndex(2), v.GetChildMemberWithName('[2]').GetSummary())")
        self.finds(log, 'names = Array["x", "y", "zz"]', "none = Array[]", 'ages = Dict("Ann": 30, "Eve": 52)', 'years = IntDict(0: "zero", 7: "seven", 9223372036854775808: "large")',
                   'children 3 (String) [2] = "zz" "zz"', 'names[2] = "zz"', "reals = Array[1.5, -0.1, 0.0, 1e+300, nan]", "data = Bytes[68 c3 a9]")


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", math.nan if math.isnan(x) else x))[0]


def number(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


SPECIAL = [0.0, 1.0, 5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, math.inf, math.nan, 2.0 ** 53, 2.0 ** -511, 2.0 ** 513]


def pair(r):
    """The bits of two numbers. Many are special, close to each other or have few digits."""
    def one():
        match r.randrange(7):
            case 0:
                return bits(r.choice(SPECIAL)) ^ r.choice([0, 1 << 63])
            case 1:
                return r.getrandbits(64)
            case 2:
                return bits(r.randrange(1000000) / 10 ** r.randrange(8))
            case 3:
                return bits(float(r.getrandbits(r.randrange(200) + 1)))
            case 4:  # Often halfway between two numbers with three places.
                return bits((r.randrange(40000) - 20000) / 16)
            case 5:
                return r.getrandbits(r.randrange(55) + 1)
            case _:
                return bits(r.gauss(0, 1))
    a = one()
    return a, (a + r.randrange(5) - 2) % 2 ** 64 if r.randrange(4) == 0 else one()


def quotient(x, y):
    if y or math.isnan(x) or math.isnan(y):
        return x / y if y else math.nan
    return math.nan if x == 0 else math.copysign(math.inf, x) * math.copysign(1, y)


def nearest(sign, digits, exponent=0):
    return float(f"{sign * digits}e{exponent}")


def answers(a, b, text):
    """What FloatPairs.taut prints for these numbers, according to Python. `text` is one of its answers, since the shortest text is not unique."""
    x, y = number(a), number(b)
    finite = math.isfinite(x)
    fixed = shown = "NaN" if math.isnan(x) else "Infinity" if x > 0 else "-Infinity"
    if finite:
        assert bits(float(text)) == a, f"{text} instead of {x}"
        length = [len(re.sub(r"e.*|[-.]", "", t).strip("0")) for t in (text.lower(), repr(x))]
        assert length[0] <= length[1], f"{text} instead of {x}"
        shown = text
        fixed = ("-" if a >> 63 else "") + format(Decimal(abs(x)).quantize(Decimal("0.001"), ROUND_HALF_EVEN, Context(prec=400)), "f")
    whole = [str(f(Fraction(x))) if finite else "none" for f in (math.trunc, math.floor, math.ceil)]
    return " ".join(map(str, [
        bits(x + y), bits(x - y), bits(x * y), bits(quotient(x, y)), bits(math.sqrt(x) if x >= 0 or x == 0 else math.nan), bits(-x), bits(abs(x)),
        int(x == y), int(x < y), int(x <= y), int(math.isnan(x)), bits(nearest(1, a)), bits(nearest(-1, a * b)), *whole, shown, fixed, bits(x), bits(nearest(1, a, b % 700 - 350))]))


class FloatTest(unittest.TestCase):
    def test_like_python(self):
        r = random.Random(4)
        file = f"{PROGRAMS}/FloatPairs.taut"
        with directory() as where:
            for command, count in [([TAUTIC, "run", file], 300), ([build(file, where)], 20000)]:
                pairs = [pair(r) for _ in range(count)]
                exit, out, err = finish(command, stdin="".join(f"{a} {b}\n" for a, b in pairs).encode())
                self.assertEqual(exit, 0, err)
                lines = out.splitlines()
                self.assertEqual(len(lines), count + 1, lines[-1])
                for (a, b), line in zip(pairs, lines):
                    self.assertEqual(line, answers(a, b, line.split(" ")[16]), (a, b))


class RefusalTest(unittest.TestCase):
    def refused(self, name, text, *options):
        with directory() as where:
            out, exit, log = compiled(where, name, text, *options)
            self.assertNotEqual(exit, 0, log)
            self.assertFalse(os.path.exists(out))
            return log

    def test_programs_that_cannot_be_compiled(self):
        log = self.refused("Moved", 'object Moved {\n  import Prelude.*\n  def main: Pair[String, String] = { val s = "a" ++ "b"  Pair(s, s) }\n}\n')
        for text in ["E120", "Moved.taut:3", "clone", "tautic run"]:
            self.assertIn(text, log)
        log = self.refused("Wrong", 'object Wrong {\n  import Prelude.*\n  def main: String = { 1z }\n}\n')
        self.assertIn("error[", log)
        self.assertNotIn("tautic run", log)
        log = self.refused("Inside", "object Inside {\n  import Prelude.*\n  import List.*\n  import Array.*\n  def main: BigInt = { countItems(arrayOf([1z, 2z]).items) }\n}\n")
        self.assertIn("Use the functions of stdlib/Array.taut", log)
        self.assertIn("--dev needs --backend llvm", self.refused("Dev", "object Dev {\n  import Prelude.*\n  def main: BigInt = { 1z }\n}\n", "--backend", "wasm", "--dev"))


if __name__ == "__main__":
    unittest.main()
