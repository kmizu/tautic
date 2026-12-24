package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import scala.concurrent.duration.*
import scala.util.Random
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.Erasure
import tautic.runtime.{Runner, RuntimeHost}

class LlvmSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val resources = Paths.get("src/test/resources")

  // The program exits with 3 if a block is still allocated at the end.
  private val checks = "-DTAUT_CHECK" :: (if (sys.env.get("TAUTIC_SANITIZE").contains("true"))
    List("-fsanitize=address,undefined", "-fno-sanitize=alignment", "-fno-sanitize-recover=all") else Nil)

  private def withDir[A](body: Path => A): A = {
    val dir = Files.createTempDirectory("tautic-llvm")
    try body(dir)
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }

  private def execute(command: String*): (Int, String) = {
    val p = new ProcessBuilder(command*).redirectErrorStream(true).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    (p.waitFor(), out)
  }

  private def reference(file: Path): String = {
    val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = _ => ())).fold(e => fail(e), identity)
  }

  private def build(file: Path, out: Path, flags: List[String] = checks, debug: Boolean = false): Path =
    LlvmCompiler.compile(file, paths, out, Erasure.ExtractionOptions(), flags, debug).fold(e => fail(e), identity).outputPath

  /** Compares with the evaluator, and checks that every block was freed exactly once. */
  private def compare(file: Path, dir: Path): Unit = {
    val expected = reference(file) + System.lineSeparator
    // Only the version without checks uses the allocator of the runtime.
    for (flags <- List(checks, Nil)) outputs(build(file, dir.resolve("app"), flags), expected)
  }
  private def outputs(exe: Path, expected: String): Unit = {
    val (exit, out) = execute(exe.toString)
    assertEquals(exit, 0, out.take(2000))
    val at = out.zip(expected).indexWhere(_ != _)
    assert(out == expected,
      s"differs at $at: ${out.slice(at - 40, at + 40)} instead of ${expected.slice(at - 40, at + 40)}")
  }

  private def llvm(name: String)(body: Path => Unit): Unit = test(name) {
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) assert(LlvmCompiler.clang.isRight, "clang 15 is required")
    assume(LlvmCompiler.clang.isRight, "requires clang")
    withLargeStack(body)
  }

  /** The command line also checks programs on a thread with a large stack. */
  private def withLargeStack(body: Path => Unit): Unit = withDir { dir =>
    var result: Option[scala.util.Try[Unit]] = None
    val worker = new Thread(null, () => result = Some(scala.util.Try(body(dir))), "large-stack", 1L << 29)
    worker.start()
    worker.join()
    result.get.get
  }

  llvm("moves, borrows, copies, closures and Rc free every block once")(compare(resources.resolve("LlvmOwnership.taut"), _))

  llvm("reused blocks and texts never change a value that is still in use") { dir =>
    // Git may check the file out with CRLF.
    def lines(text: String) = text.replace("\r\n", "\n")
    val expected = lines(Files.readString(resources.resolve("LlvmReuse.out")))
    for (flags <- List(checks, Nil)) {
      val (exit, out) = execute(build(resources.resolve("LlvmReuse.taut"), dir.resolve("app"), flags).toString)
      assertEquals((exit, lines(out)), (0, expected))
    }
  }

  llvm("arrays, dictionaries and natural numbers match their definitions")(compare(resources.resolve("LlvmCollections.taut"), _))

  llvm("nested and mutual types free every block once, also in a tree with 100,000 levels")(
    compare(resources.resolve("NestedValues.taut"), _))

  llvm("the list, text and sorting functions free every block once")(compare(resources.resolve("DataLibrary.taut"), _))

  llvm("a program that takes an array apart is rejected") { dir =>
    val file = Files.writeString(dir.resolve("Inside.taut"),
      """object Inside {
        |  import Prelude.*
        |  import List.*
        |  import Array.*
        |  def main: BigInt = { countItems(arrayOf([1z, 2z]).items) }
        |}""".stripMargin)
    val result = LlvmCompiler.compile(file, paths, dir.resolve("app"), Erasure.ExtractionOptions())
    assert(result.left.exists(_.contains("Use the functions of stdlib/Array.taut")), result)
  }

  for ((what, name) <- List("a definition whose body returns a function" -> "FunctionResults.taut",
      "nested and mutual types" -> "NestedValues.taut",
      "the list, text and sorting functions" -> "DataLibrary.taut")) test(s"every backend runs $what") {
    withLargeStack { dir =>
      val file = resources.resolve(name)
      val expected = reference(file)
      for (backend <- StandaloneBackends.all) {
        val exe = NativeCompiler.compile(file, paths, dir.resolve("app"), backend).fold(e => fail(e), identity).outputPath.toString
        val cmd = if (backend == CompileBackend.Jvm) List("java", "-jar", exe) else List(exe)
        assertEquals(execute(cmd*), (0, expected + System.lineSeparator), s"$backend $name")
      }
    }
  }

  llvm("tail calls and large structures run and are freed") { dir =>
    assertEquals(execute(build(resources.resolve("ConstantMemory.taut"), dir.resolve("app")).toString),
      (0, "300000 4499998500000 7 6000000 5736" + System.lineSeparator))
  }

  llvm("integers of any size match java.math.BigInteger") { dir =>
    val random = new Random(7)
    def integer(): BigInt = {
      val n = BigInt(random.nextInt(4) match { case 0 => 4 case 1 => 63 case 2 => 65 case _ => random.nextInt(400) + 1 }, random)
      val near = if (random.nextInt(4) == 0) BigInt(1) << (32 * random.nextInt(5) + 30 + random.nextInt(3)) else n
      if (random.nextBoolean()) near else -near
    }
    val pairs = List.fill(300)((integer(), integer()))
    def lit(n: BigInt) = if (n < 0) s"(-${-n}z)" else s"${n}z"
    val calls = pairs.map((a, b) => s"Pair(${lit(a)}, ${lit(b)})").grouped(50).zipWithIndex.toList
    val source =
      s"""object Integers {
         |  import Prelude.*
         |  import List.*
         |  import String.*
         |  def bit(b: Bool): String = { b match { case true => "T" case false => "F" } }
         |  def show(p: Pair[BigInt, BigInt]): String = {
         |    val a = p.first
         |    val b = p.second
         |    strJoin(" ", [bigIntToString(a + b), bigIntToString(a - b), bigIntToString(a * b), bigIntToString(a / b),
         |      bigIntToString(a % b), bit(a < b), bit(a <= b), bit(a == b)])
         |  }
         |${calls.map((g, i) => s"  def part$i: List[Pair[BigInt, BigInt]] = { [${g.mkString(", ")}] }").mkString("\n")}
         |  def lines(xs: List[Pair[BigInt, BigInt]]): String = { xs match { case [] => "" case x :: r => show(x) ++ "\\n" ++ lines(r) } }
         |  def main: String = { ${calls.map((_, i) => s"lines(part$i)").mkString(" ++ ")} }
         |}""".stripMargin
    compare(Files.writeString(dir.resolve("Integers.taut"), source), dir)
  }

  llvm("string operations match the evaluator on Unicode text and NUL") { dir =>
    val random = new Random(5)
    val atoms = Vector("a", "b", "ab", " ", "\\t", "\\n", "\u0000", "あ", "😀", "é", "\u3000", "\u00a0", "\u001f", "-", "+", "1", "20", "\\\\")
    val strings = ("" :: List.fill(30)(List.fill(random.nextInt(7) + 1)(atoms(random.nextInt(atoms.size))).mkString) :::
      List("-1", "+1", " 12 ", "--1", "1 2", "１２", "00012")).map(s => s"\"$s\"")
    val patterns = List("a", "ab", " ", "", "あ", "😀", "1", "\u0000").map(s => s"\"$s\"")
    val source =
      s"""object Strings {
         |  import Prelude.*
         |  import List.*
         |  import String.*
         |  def bit(b: Bool): String = { b match { case true => "T" case false => "F" } }
         |  def num(n: BigInt): String = { bigIntToString(n) ++ "," }
         |  def one(s: String): String = {
         |    num(strLen(s)) ++ bit(strIsBigInt(s)) ++ num(strToBigInt(s)) ++ "[" ++ strTrim(s) ++ "][" ++ strSlice(s, 1z, 3z) ++
         |      "][" ++ strSlice(s, -1z, 99z) ++ "][" ++ strSlice(s, 2z, 1z) ++ "][" ++
         |      strSlice(s, 0z, 100000000000000000000z) ++ "]" ++ num(strLen(strTrim(s))) ++ num(strLen(strSlice(s, 1z, 4z))) ++
         |      num(strCodeAt(s, -1z)) ++ num(strCodeAt(s, 0z)) ++ num(strCodeAt(s, 1z)) ++ num(strCodeAt(s, 100000000000000000000z)) ++
         |      strFromCode(strCodeAt(s, 0z)) ++ num(strLen(strFromCode(strLen(s) + 55295z))) ++ num(strLen(strFromCode(strLen(s) * 100000000000000000000z)))
         |  }
         |  def two(s: String, p: String): String = {
         |    val r = strReplace(s, p, "<é>")
         |    bit(s == p) ++ bit(strContains(s, p)) ++ bit(strStartsWith(s, p)) ++ bit(strEndsWith(s, p)) ++ num(strIndexOf(s, p)) ++
         |      num(strLen(r)) ++ "[" ++ r ++ "]" ++ bit((p ++ s) == (s ++ p)) ++ num(strLen(s ++ p)) ++
         |      bit(strSlice(s ++ p, 0z, strLen(s)) == s)
         |  }
         |  def row(s: String, ps: List[String]): String = { ps match { case [] => "\\n" case p :: r => two(s, p) ++ row(s, r) } }
         |  def rows(xs: List[String], ps: List[String]): String = {
         |    xs match { case [] => "" case x :: r => one(x) ++ row(x, ps) ++ rows(r, ps) }
         |  }
         |  def main: String = { rows([${strings.mkString(", ")}], [${patterns.mkString(", ")}]) }
         |}""".stripMargin
    val file = Files.writeString(dir.resolve("Strings.taut"), source)
    compare(file, dir)
  }

  llvm("a debug build behaves the same and keeps deep tail calls in constant space") { dir =>
    for (name <- List("LlvmOwnership", "FunctionResults", "ConstantMemory", "Debugging")) {
      val file = resources.resolve(s"$name.taut")
      val expected = execute(build(file, dir.resolve("app")).toString)
      assertEquals(execute(build(file, dir.resolve("debug"), debug = true).toString), expected, name)
    }
  }

  llvm("LLDB stops at source lines and sees variables") { dir =>
    assume(NativeCompiler.detect(List(List("lldb"))).isDefined, "requires lldb")
    val exe = build(resources.resolve("Debugging.taut"), dir.resolve("app"), Nil, debug = true).toString
    val commands = List("command script import editors/lldb/tautic_lldb.py", "b Debugging.taut:12", "b Debugging.taut:19", "b Debugging.taut:24", "run", "frame variable", "bt",
      "c", "c", "frame variable", "c", "frame variable", "p (const char *)&taut_debug_types", "kill")
    val (_, log) = execute("lldb" :: "--no-lldbinit" :: "-b" :: commands.flatMap(List("-o", _)) ::: List(exe)*)
    assert(log.contains("locations = 0") == false && log.contains("no locations") == false, log)
    for (text <- List("Debugging.taut:19", "(User) u = User(\"a\", 10)", "(String) upper = \"a!\"", "Debugging.taut:23", "Debugging.taut:24",
        // `users` was moved into `map`.
        "(List[User]) users = <moved or not set>", "(List[User]) older = [User(\"a!\", 11), User(\"b!\", 21)]",
        "Debugging.taut:12", "(List[User]) rest = [User(\"b!\", 21)]"))
      assert(log.contains(text), s"$text is missing in:\n$log")
    val ir = Files.readString(Path.of(exe + ".ll"))
    assert(ir.contains("DISubprogram(name: \"total\"") && ir.contains("@taut_debug_types"))
  }

  llvm("LLDB shows every kind of block") { dir =>
    assume(NativeCompiler.detect(List(List("lldb"))).isDefined, "requires lldb")
    val file = Files.writeString(dir.resolve("Blocks.taut"),
      """object Blocks {
        |  import Prelude.*
        |  import String.*
        |  import Rc.*
        |  def show(part: String, shared: Rc[String], big: BigInt, steps: Nat, pair: Pair[Bool, Option[BigInt]], f: BigInt => BigInt): BigInt = {
        |    val size = part.length + shared.value.length
        |    f(size + big)
        |  }
        |  def main: String = {
        |    val text = "a long text that is worth keeping: " ++ "日本 and quite a few more words after it"
        |    val offset = text.length
        |    bigIntToString(show(strSlice(text, 2, strLen(text)), share("in" ++ "side"), 0z - 123456789012345678901234567890z, 3,
        |      Pair(true, Some(0z - 7z)), (n: BigInt) => n + offset))
        |  }
        |}""".stripMargin)
    val exe = build(file, dir.resolve("blocks"), Nil, debug = true).toString
    val commands = List("command script import editors/lldb/tautic_lldb.py", "b Blocks.taut:7", "run", "frame variable", "kill")
    val (_, log) = execute("lldb" :: "--no-lldbinit" :: "-b" :: commands.flatMap(List("-o", _)) ::: List(exe)*)
    for (text <- List("part = \"long text that is worth keeping: 日本 and quite a few more words after it\"", "shared = Rc(\"inside\")",
        "big = -123456789012345678901234567890", "steps = 3", "pair = Pair(true, Some(-7))", "f = <function>"))
      assert(log.contains(text), s"$text is missing in:\n$log")
    val (_, kinds) = execute("lldb" :: "--no-lldbinit" :: "-b" :: List("b Blocks.taut:7", "run", "x/1xb part.word", "kill").flatMap(List("-o", _)) ::: List(exe)*)
    assert(kinds.contains(": 0x06"), kinds) // `part` shares the bytes of `text`.
  }

  llvm("LLDB shows arrays and dictionaries") { dir =>
    assume(NativeCompiler.detect(List(List("lldb"))).isDefined, "requires lldb")
    val file = Files.writeString(dir.resolve("Tables.taut"),
      """object Tables {
        |  import Prelude.*
        |  import List.*
        |  import String.*
        |  import Array.*
        |  import Dict.*
        |  def show(names: Array[String], none: Array[BigInt], ages: Dict[BigInt]): BigInt = {
        |    val size = arraySize(names)
        |    size + arraySize(none) + dictSize(ages)
        |  }
        |  def main: BigInt = {
        |    val ages = dictPut(dictPut(dictPut(dictEmpty[BigInt], "Ann", 30z), "Bob", 41z), "Eve", 52z)
        |    show(arrayPush(arrayOf(["x", "y"]), "z" ++ "z"), arrayEmpty[BigInt], dictRemove(ages, "Bob"))
        |  }
        |}""".stripMargin)
    val exe = build(file, dir.resolve("tables"), Nil, debug = true).toString
    val commands = List("command script import editors/lldb/tautic_lldb.py", "b Tables.taut:9", "run", "frame variable", "frame variable names[2]",
      "script v = lldb.frame.FindVariable('names'); print('children', v.GetNumChildren(), v.GetChildAtIndex(2), v.GetChildMemberWithName('[2]').GetSummary())",
      "frame variable -P 1 -T names", "frame variable names[0]", "version", "kill")
    val (_, log) = execute("lldb" :: "--no-lldbinit" :: "-b" :: commands.flatMap(List("-o", _)) ::: List(exe)*)
    for (text <- List("names = Array[\"x\", \"y\", \"zz\"]", "none = Array[]", "ages = Dict(\"Ann\": 30, \"Eve\": 52)", "children 3 (String) [2] = \"zz\" \"zz\"",
        "names[2] = \"zz\""))
      assert(log.contains(text), s"$text is missing in:\n$log")
  }

  llvm("a program that uses a moved value is rejected with its position") { dir =>
    val file = Files.writeString(dir.resolve("Moved.taut"),
      "object Moved {\n  import Prelude.*\n  def main: Pair[String, String] = { val s = \"a\" ++ \"b\"  Pair(s, s) }\n}\n")
    val error = NativeCompiler.compile(file, paths, dir.resolve("app"), CompileBackend.Llvm).swap.getOrElse(fail("accepted"))
    assert(error.contains("Moved.taut:3") && error.contains("clone"), error)
    assert(!Files.exists(dir.resolve("app")))
  }
}
