package tautic.backend

import java.net.Socket
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import java.security.KeyStore
import java.security.cert.CertificateFactory
import java.util.concurrent.{CompletableFuture, TimeUnit}
import javax.net.ssl.{SSLContext, SSLSocket, TrustManagerFactory}
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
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

  private def build(file: Path, out: Path, flags: List[String] = checks, debug: Boolean = false, narrow: Boolean = false): Path =
    LlvmCompiler.compile(file, paths, out, Erasure.ExtractionOptions(), flags, debug, narrow).fold(e => fail(e), identity).outputPath

  /** Compares with the evaluator, and checks that every block was freed exactly once. */
  private def compare(file: Path, dir: Path): Unit = {
    val expected = reference(file) + System.lineSeparator
    // Only the version without checks uses the allocator of the runtime.
    for (flags <- List(checks, Nil)) outputs(build(file, dir.resolve("app"), flags), expected)
    // Leaves the fast versions of the functions at every opportunity.
    outputs(build(file, dir.resolve("app"), narrow = true), expected)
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

  llvm("a value of a dictionary moves through a function and back without a copy")(compare(resources.resolve("AlterWalk.taut"), _))

  llvm("an element that is only read stays in its collection")(compare(resources.resolve("LookupWalk.taut"), _))

  llvm("a fold lends the elements of its collection")(compare(resources.resolve("FoldWalk.taut"), _))

  llvm("arrays of flags match their definitions, with elements of one byte or eight")(compare(resources.resolve("FlagWalk.taut"), _))

  llvm("nested and mutual types free every block once, also in a tree with 100,000 levels")(
    compare(resources.resolve("NestedValues.taut"), _))

  llvm("patterns that test several parts at once match the evaluator")(compare(resources.resolve("NestedPatterns.taut"), _))

  llvm("the list, text and sorting functions free every block once")(compare(resources.resolve("DataLibrary.taut"), _))

  llvm("text formats, digests, dates and HTTP messages free every block once") { dir =>
    for (name <- List("TextFormats", "Hashes", "Times", "Messages")) compare(resources.resolve(s"$name.taut"), dir)
  }

  llvm("digests computed in C are those of the definitions, and free every block once") { dir =>
    val file = resources.resolve("HashTalk.taut")
    val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    val expected = new StringBuilder
    Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = s => expected.append(s).append(System.lineSeparator))).left.foreach(e => fail(e))
    assertEquals(expected.result().linesIterator.size, 38)
    for (flags <- List(checks, Nil)) outputs(build(file, dir.resolve("app"), flags), expected.result())
    outputs(build(file, dir.resolve("app"), narrow = true), expected.result())
  }

  llvm("bytes that share or extend their block match their definitions")(compare(resources.resolve("ByteWalk.taut"), _))

  llvm("programs with floating point numbers match the evaluator and free every block once") { dir =>
    compare(resources.resolve("Floats.taut"), dir)
    outputs(build(resources.resolve("Floats.taut"), dir.resolve("app"), debug = true), reference(resources.resolve("Floats.taut")) + System.lineSeparator)
  }

  /** The bits of two numbers. Many are special, close to each other or have few digits. */
  private def floatPair(random: Random): (BigInt, BigInt) = {
    val special = List(0.0, 1.0, Double.MinPositiveValue, java.lang.Double.MIN_NORMAL, Double.MaxValue,
      Double.PositiveInfinity, Double.NaN, math.pow(2, 53), math.pow(2, -511), math.pow(2, 513))
    def one(): Long = random.nextInt(7) match {
      case 0 => java.lang.Double.doubleToLongBits(special(random.nextInt(special.size))) ^ (random.nextLong() & Long.MinValue)
      case 1 => random.nextLong()
      case 2 => java.lang.Double.doubleToLongBits(random.nextInt(1000000) / math.pow(10, random.nextInt(8)))
      case 3 => java.lang.Double.doubleToLongBits(BigInt(random.nextInt(200) + 1, random).toDouble)
      // Often halfway between two numbers with three places.
      case 4 => java.lang.Double.doubleToLongBits((random.nextInt(40000) - 20000) / 16.0)
      case 5 => random.nextLong() & ((1L << (random.nextInt(55) + 1)) - 1)
      case _ => java.lang.Double.doubleToLongBits(random.nextGaussian())
    }
    val a = one()
    val b = if (random.nextInt(4) == 0) a + random.nextInt(5) - 2 else one()
    (BigInt(java.lang.Long.toUnsignedString(a)), BigInt(java.lang.Long.toUnsignedString(b)))
  }
  /** What the program FloatPairs prints for these numbers, according to Java. */
  private def javaFloats(a: BigInt, b: BigInt, text: String): String = {
    val (x, y) = (java.lang.Double.longBitsToDouble(a.toLong), java.lang.Double.longBitsToDouble(b.toLong))
    def bits(d: Double) = java.lang.Long.toUnsignedString(java.lang.Double.doubleToLongBits(d))
    def bit(b: Boolean) = if (b) "1" else "0"
    val finite = !x.isNaN && !x.isInfinite
    val exact = if (finite) new java.math.BigDecimal(x) else java.math.BigDecimal.ZERO
    def whole(mode: java.math.RoundingMode) = if (finite) exact.setScale(0, mode).toBigInteger.toString else "none"
    // Java writes at least two digits, so only the value of its text is compared.
    if (finite) {
      assertEquals(text.toDouble.equals(x), true, s"$text instead of $x")
      val digits = new java.math.BigDecimal(java.lang.Double.toString(x)).stripTrailingZeros.precision
      assert(new java.math.BigDecimal(text).stripTrailingZeros.precision <= digits, s"$text instead of $x")
    } else assertEquals(text, x.toString)
    val fixed = if (!finite) x.toString else
      (if (a.testBit(63)) "-" else "") + exact.abs.setScale(3, java.math.RoundingMode.HALF_EVEN).toPlainString
    List(bits(x + y), bits(x - y), bits(x * y), bits(x / y), bits(math.sqrt(x)), bits(-x), bits(math.abs(x)), bit(x == y), bit(x < y),
      bit(x <= y), bit(x.isNaN), bits(java.lang.Double.parseDouble(a.toString)), bits(java.lang.Double.parseDouble((-(a * b)).toString)),
      whole(java.math.RoundingMode.DOWN), whole(java.math.RoundingMode.FLOOR), whole(java.math.RoundingMode.CEILING), text, fixed, bits(x),
      bits(java.lang.Double.parseDouble(s"${a}e${b.mod(700) - 350}"))).mkString(" ")
  }
  private def checkFloats(pairs: List[(BigInt, BigInt)], lines: List[String]): Unit = {
    assertEquals(lines.size, pairs.size + 1, lines.lastOption)
    for (((a, b), line) <- pairs.zip(lines)) assertEquals(line, javaFloats(a, b, line.split(" ")(16)), s"$a $b")
  }

  test("the definitions of the floating point operations agree with Java") {
    val random = new Random(3)
    val pairs = List.fill(300)(floatPair(random))
    val input = pairs.map((a, b) => s"$a $b").iterator
    val out = List.newBuilder[String]
    withLargeStack { _ =>
      val env = Elaborator.checkFile(resources.resolve("FloatPairs.taut"), ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
      Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = out += _, readInput = () => input.nextOption())).left.foreach(e => fail(e))
    }
    checkFloats(pairs, out.result())
  }

  llvm("floating point instructions agree with Java") { dir =>
    val random = new Random(4)
    val pairs = List.fill(20000)(floatPair(random))
    val input = Files.writeString(dir.resolve("pairs"), pairs.map((a, b) => s"$a $b\n").mkString)
    val out = dir.resolve("out")
    val p = new ProcessBuilder(build(resources.resolve("FloatPairs.taut"), dir.resolve("app")).toString)
      .redirectInput(input.toFile).redirectOutput(out.toFile).redirectError(ProcessBuilder.Redirect.INHERIT).start()
    assertEquals(p.waitFor(), 0)
    checkFloats(pairs, Files.readString(out).linesIterator.toList)
  }

  private def floatProgram(random: Random, functions: Int): String = {
    def pick[A](xs: A*): A = xs(random.nextInt(xs.size))
    val constants = List("0.0", "-0.0", "1.5", "1.0e-310", "3.0e300", "0.1", "floatNaN", "floatInfinity", "7.25", "1.0e-200")
    var calls = List.empty[(String, String) => String]
    def number(depth: Int, names: List[String]): String =
      if (depth == 0) pick((names ::: names ::: constants)*)
      else {
        def n = number(depth - 1, names)
        random.nextInt(10) match {
          case 0 | 1 | 2 => s"($n ${pick("+", "-", "*", "/")} $n)"
          case 3 => pick(s"floatSqrt($n)", s"(-$n)", s"floatAbs($n)", s"floatOf(k * k)")
          case 4 => s"(if ($n ${pick("<", "<=", "==", "!=", ">", ">=")} $n) $n else $n)"
          case 5 => s"at(arrayPush(arrayOf([$n]), $n), ${pick("0", "1", "2", "k")})"
          case 6 => s"head(xs, $n)"
          case 7 => s"{ val v$depth = $n  floatAbs(${number(depth - 1, s"v$depth" :: names)}) }"
          case _ => if (calls.isEmpty) n else pick(calls*)(n, n)
        }
      }
    val definitions = (0 until functions).toList.map { i =>
      val names = List("a", "b")
      def n = number(2, names)
      def arguments = pick(s"$n, b", s"b, $n", s"$n, $n", "a, b")
      val text = random.nextInt(5) match {
        case 0 => s"def f$i(k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { $n }"
        case 1 => s"def g$i(m: BigUInt, k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { m match { case BigUInt.Zero => $n case BigUInt.Succ(l) => " +
          s"g$i(l, ${pick("k + 1", "k * k + 3", "k")}, xs, $arguments) } }\n  def f$i(k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { g$i(5, k, xs, $n, $n) }"
        case 2 => s"def g$i(ys: List[Float64], k: BigInt, xs: List[Float64], b: Float64): List[Float64] = { ys match { case [] => [b] case a :: rest => " +
          s"${pick(n, "a")} :: g$i(rest, k, xs, ${pick(n, "a", "b")}) } }\n  def f$i(k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { sum(g$i(xs, k, xs, $n), $n) }"
        case 3 => s"def g$i(k: BigInt, xs: List[Float64], p: Pair[Float64, Float64], own s: String): Pair[Float64, String] = { p match { case Mk(a, b) => Pair($n, s) } }\n" +
          s"  def f$i(k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { val q = g$i(k, xs, Pair($n, $n), \"s\")  if (q.second == \"s\") q.first else $n }"
        case _ => s"def g$i(f: Float64 => Float64, m: BigUInt, a: Float64): Float64 = { m match { case BigUInt.Zero => f(a) case BigUInt.Succ(l) => g$i(f, l, f(a)) } }\n" +
          s"  def f$i(k: BigInt, xs: List[Float64], a: Float64, b: Float64): Float64 = { g$i((c: Float64) => ${number(2, "c" :: names).replace("xs", "[a, b]")}, 3, $n) }"
      }
      calls ::= ((x, y) => s"f$i(k, xs, $x, $y)")
      text
    }
    val shown = calls.indices.toList.flatMap(i => List.fill(3)(
      s"floatText(f$i(${pick("0", "2", "4611686018427387905")}, [${pick(constants*)}, ${pick(constants*)}], ${pick(constants*)}, ${pick(constants*)}))"))
    s"""object FloatProgram {
       |  import Prelude.*
       |  import List.*
       |  import String.*
       |  import Array.*
       |  import Float.*
       |  def at(a: Array[Float64], i: BigInt): Float64 = { arrayGet(a, i) match { case Option.None => 0.5 case Option.Some(x) => x } }
       |  def head(xs: List[Float64], other: Float64): Float64 = { xs match { case [] => other case x :: _ => x } }
       |  def sum(xs: List[Float64], a: Float64): Float64 = { xs match { case [] => a case x :: rest => sum(rest, a + x) } }
       |  ${definitions.mkString("\n  ")}
       |${shown.zipWithIndex.map((c, i) => s"  def r$i: String = { $c }").mkString("\n")}
       |  def main: String = { strJoin(" ", [${shown.indices.map(i => s"r$i").mkString(", ")}]) }
       |}""".stripMargin
  }
  llvm("random programs with floating point numbers match the evaluator") { dir =>
    val seeds = sys.env.get("TAUTIC_SEEDS").fold(1 to 4) { s => val Array(a, b) = s.split("-").map(_.toInt); a to b }
    for (seed <- seeds) {
      val file = Files.writeString(dir.resolve("FloatProgram.taut"), floatProgram(new Random(seed), 10))
      try compare(file, dir)
      catch { case e: Throwable => fail(s"seed $seed: ${e.getMessage}\n${Files.readString(file)}", e) }
    }
  }

  llvm("patterns and places in long texts free every block once")(compare(resources.resolve("Patterns.taut"), _))

  llvm("matches of random patterns are those of java.util.regex") { dir =>
    val random = new Random(11)
    def pick[A](items: A*): A = items(random.nextInt(items.size))
    case class Pattern(tautic: String, java: String, empty: Boolean)
    def same(s: String, empty: Boolean = false) = Pattern(s, s, empty)
    // In Java, `$` also matches before a last line break, and (?m)^ does not match at the end.
    def pattern(depth: Int): Pattern =
      if (depth == 0) pick(same("a"), same("b"), same("é"), same("[^a]"), same("[ab]"), same("\\w"), same("\\W"), Pattern(".", "[^\n]", false),
        same("\\b", true), same("\\B", true), Pattern("^", "(?<![^\n])", true), Pattern("$", "(?![^\n])", true))
      else {
        val a = pattern(depth - 1)
        def b = pattern(random.nextInt(depth))
        random.nextInt(5) match {
          case 0 => val c = b; Pattern(s"(?:${a.tautic}|${c.tautic})", s"(?:${a.java}|${c.java})", a.empty || c.empty)
          case 1 | 2 => val c = b; Pattern(a.tautic + c.tautic, a.java + c.java, a.empty && c.empty)
          case 3 => Pattern(s"(${a.tautic})", s"(${a.java})", a.empty)
          case _ if a.empty => a
          case _ =>
            val (count, empty) = pick("*" -> true, "+" -> false, "?" -> true, "{2}" -> false, "{1,2}" -> false, "{2,}" -> false)
            val all = count + pick("", "?")
            // Java keeps the groups of a repetition that failed, so repeated parts have no groups here.
            def plain(p: String) = p.replaceAll("\\((?!\\?)", "(?:")
            Pattern(s"(?:${plain(a.tautic)})$all", s"(?:${plain(a.java)})$all", empty)
        }
      }
    val cases = List.fill(600)((pattern(random.nextInt(5)), List.fill(random.nextInt(9))(pick("a", "a", "b", "é", "\n", " ")).mkString))
    val expected = cases.map { (p, text) =>
      java.util.regex.Pattern.compile(p.java).matcher(text).results().toList.asScala.map { m =>
        s"${m.start}:${m.end}" + (1 to m.groupCount).map(i => Option(m.group(i)).fold("-")(g => s"<$g>")).mkString
      }.mkString(" ")
    }
    def quoted(s: String) = "\"" + s.replace("\\", "\\\\").replace("\n", "\\n") + "\""
    val parts = cases.map((p, text) => s"all(${quoted("(?m)" + p.tautic)}, ${quoted(text)})").grouped(50).toList
    val source = Files.readString(resources.resolve("Patterns.taut")).linesIterator.takeWhile(!_.contains("def date")).toList :::
      parts.zipWithIndex.map((g, i) => s"  def part$i: List[String] = { [${g.mkString(", ")}] }") :::
      List(s"  def main: String = { strJoin(\"|\", ${parts.indices.map(i => s"part$i").mkString(" ++ ")}) }", "}")
    val exe = build(Files.writeString(dir.resolve("Patterns.taut"), source.mkString("\n")), dir.resolve("app"))
    val (exit, out) = execute(exe.toString)
    assertEquals(exit, 0, out.take(2000))
    val found = out.stripLineEnd.split("\\|", -1).toList
    assertEquals(found.size, cases.size)
    for (((p, text), (a, b)) <- cases.zip(found.zip(expected))) assertEquals(a, b, s"${p.tautic} in ${quoted(text)}")
  }

  llvm("every date and random points in time are those of java.time") { dir =>
    val random = new Random(3)
    val times = List.fill(400)((random.nextInt(2159) - 1079, random.between(-62000000000000L, 253000000000000L)))
    val source =
      s"""object Dates {
         |  import Prelude.*
         |  import BigUInt.*
         |  import List.*
         |  import String.*
         |  import Option.*
         |  import Calendar.*
         |  import Time.*
         |  import Sequence.*
         |  import AppIO.*
         |  def days(left: BigUInt, day: BigInt, sum: BigInt): BigInt = {
         |    left match {
         |      case BigUInt.Zero => sum
         |      case BigUInt.Succ(fewer) => dateOfDay(day) match {
         |        case Option.None => -1
         |        case Option.Some(d) =>
         |          if (dayNumber(d) != day || !validDate(d)) -2
         |          else days(fewer, day + 1, (sum * 31 + d.year * 10000 + d.month * 100 + d.day + dayOfYear(d) * 7 + isoWeekday(d)) % 1000000007)
         |      }
         |    }
         |  }
         |  def shown(offset: BigInt, millis: BigInt): String = {
         |    dateTimeAt(offset, millis) match {
         |      case Option.None => "none"
         |      case Option.Some(t) => {
         |        val text = formatDateTime(t)
         |        val same = parseDateTime(text) match {
         |          case Option.Some(again) => millisOf(again) == millis
         |          case Option.None => false
         |        }
         |        val http = getOrElse[String](httpDate(millis), "")
         |        val whole = getOrElse[BigInt](parseHttpDate(http), -1) == millis - millisOf(t) + millisOf(t) / 1000 * 1000
         |        s"$${text} $${http} $${formatDateTimeAs("%Y %j %L", t)}" ++ (if (same) "" else " differs") ++ (if (whole || millis < 0) "" else " differs")
         |      }
         |    }
         |  }
         |${times.grouped(50).zipWithIndex.map((g, i) =>
          s"  def part$i: List[String] = { [${g.map((o, m) => s"shown($o, $m)").mkString(", ")}] }").mkString("\n")}
         |  // The count depends on the arguments, because checking the program would run a closed loop.
         |  def main: AppIO[Unit] = {
         |    do {
         |      val args <- getArgs
         |      val sum = days(bigIntToBigUInt(3652059 + listSize[String](args)), 0, 0)
         |      printLine(strJoin("\\n", bigIntToString(sum) :: ${(0 until 8).map(i => s"part$i").mkString(" ++ ")}))
         |    }
         |  }
         |}""".stripMargin
    val (exit, out) = execute(build(Files.writeString(dir.resolve("Dates.taut"), source), dir.resolve("app")).toString)
    assertEquals(exit, 0, out.take(2000))
    import java.time.*
    val sum = Iterator.iterate(LocalDate.of(1, 1, 1))(_.plusDays(1)).take(3652059).foldLeft(0L) { (sum, d) =>
      (sum * 31 + d.getYear * 10000 + d.getMonthValue * 100 + d.getDayOfMonth + d.getDayOfYear * 7 + d.getDayOfWeek.getValue) % 1000000007
    }
    def format(pattern: String) = java.time.format.DateTimeFormatter.ofPattern(pattern, java.util.Locale.ENGLISH)
    val expected = times.map { (offset, millis) =>
      val t = Instant.ofEpochMilli(millis).atOffset(ZoneOffset.ofTotalSeconds(offset * 60))
      val http = t.withOffsetSameInstant(ZoneOffset.UTC).format(format("EEE, dd MMM uuuu HH:mm:ss 'GMT'"))
      val fraction = if (millis % 1000 == 0) "" else ".SSS"
      s"${t.format(format(s"uuuu-MM-dd'T'HH:mm:ss${fraction}XXX"))} $http ${t.format(format("uuuu DDD SSS"))}"
    }
    assertEquals(out.stripLineEnd.linesIterator.toList, sum.toString :: expected)
  }

  llvm("values of traits are cloned where they are used")(compare(resources.resolve("TraitValues.taut"), _))

  llvm("functions that take types and lists of types run")(d => List(resources.resolve("TypesAsValues.taut"), Path.of("examples", "Universes.taut")).foreach(compare(_, d)))

  llvm("a function on the stack outlives the last call that uses it")(compare(resources.resolve("LlvmFrames.taut"), _))

  for (backend <- List(CompileBackend.Llvm, CompileBackend.Jvm)) test(s"requests to the system work with $backend") {
    if (backend == CompileBackend.Llvm) assume(LlvmCompiler.clang.isRight, "requires clang")
    withDir { dir =>
      val file = resources.resolve("HostRequests.taut")
      val out = if (backend == CompileBackend.Llvm) build(file, dir.resolve("app")) else
        NativeCompiler.compile(file, paths, dir.resolve("app"), backend).fold(e => fail(e), identity).outputPath
      val command = if (backend == CompileBackend.Jvm) List("java", "-jar", out.toString) else List(out.toString)
      val builder = new ProcessBuilder((command :+ dir.toString)*)
      builder.environment().put("TAUTIC_TEST_VALUE", "value")
      builder.redirectError(dir.resolve("errors").toFile)
      val p = builder.start()
      p.getOutputStream.write("a\n\nb".getBytes(UTF_8))
      p.getOutputStream.close()
      val text = new String(p.getInputStream.readAllBytes(), UTF_8).replace("\r\n", "\n")
      // Git may check this file out with CRLF.
      assertEquals(text, """3 lines, 1 blank
        |yes some one 二
        |
        |Z,log.txt,é
        |noyesno
        |none
        |none
        |some value, none
        |yes
        |noyes
        |""".stripMargin.replace("\r\n", "\n"))
      assertEquals(p.waitFor(), 3)
      assertEquals(Files.readString(dir.resolve("errors")).trim, "problem: 日本")
    }
  }

  for (backend <- List(CompileBackend.Llvm, CompileBackend.Jvm)) test(s"a file is extended, synced and moved with $backend") {
    if (backend == CompileBackend.Llvm) assume(LlvmCompiler.clang.isRight, "requires clang")
    withDir { dir =>
      val file = resources.resolve("FileSteps.taut")
      val command = if (backend == CompileBackend.Llvm) List(build(file, dir.resolve("app"), checks).toString) else
        List("java", "-jar", NativeCompiler.compile(file, paths, dir.resolve("app"), backend).fold(e => fail(e), identity).outputPath.toString)
      val (exit, out) = execute(command :+ dir.toString *)
      assertEquals(exit, 0, out)
      assertEquals(out.linesIterator.map(_.trim).toList, List("yes yes yes no", "yes yes no yes no no", "none 0,255,10,13"))
    }
  }

  for (backend <- List("the evaluator", "Llvm", "Jvm")) test(s"files of any size are folded line by line with $backend") {
    if (backend == "Llvm") assume(LlvmCompiler.clang.isRight, "requires clang")
    withDir { dir =>
      val random = new Random(9)
      val large = List.fill(60000)(List.fill(random.nextInt(9))(List("a", "é", "漢", "😀", " ", "\r")(random.nextInt(6))).mkString)
      // The parts of a file end after 262144 bytes, so some lines begin and end there.
      val exact = "x" * 262143 + "\n" + "y" * 262142 + "\r\n" + "z" * 600000 + "\nend"
      val small = List("" -> "0 0 0", "\n" -> "1", "\n\n" -> "2", "a\r\nb\rc\r\n\r" -> "3", "one" -> "1", "a\nstop\nb" -> "none", "a\u0000b\n" -> "none", "é漢\n😀" -> "2")
      val texts = (small.map((s, start) => s.getBytes(UTF_8) -> start) :+ (Array[Byte]('a', '\n', -61, '\n') -> "none")) ++
        (if (backend == "the evaluator") Nil else List(exact.getBytes(UTF_8) -> "4", large.mkString("\n").getBytes(UTF_8) -> large.reverse.dropWhile(_.isEmpty).size.toString))
      val names = texts.zipWithIndex.map { case ((bytes, _), i) => Files.write(dir.resolve(s"in$i"), bytes).toString } ++ List(dir.resolve("missing").toString, dir.toString)
      val file = resources.resolve("FileFold.taut")
      val lines = if (backend == "the evaluator") {
        val out = List.newBuilder[String]
        withLargeStack { _ =>
          val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
          Runner.runEnv(env.kernelEnv, RuntimeHost.live(names).copy(printLine = out += _)).left.foreach(e => fail(e))
        }
        out.result()
      } else {
        val exe = if (backend == "Llvm") build(file, dir.resolve("app"), checks) else
          NativeCompiler.compile(file, paths, dir.resolve("app"), CompileBackend.Jvm).fold(e => fail(e), identity).outputPath
        val (exit, out) = execute((if (backend == "Jvm") List("java", "-jar", exe.toString) else List(exe.toString)) ++ names *)
        assertEquals(exit, 0, out)
        out.linesIterator.toList
      }
      assertEquals(lines.size, names.size, lines)
      for ((line, start) <- lines.zip(texts.map(_._2) ++ List("none", "none"))) assert(line == start || line.startsWith(start + " "), s"$line instead of $start")
    }
  }

  private val networkOutput = """40 rounds
    |written 3 255 not text 32 random refused
    |error: in use
    |peers 127.0.0.1 127.0.0.1
    |ok
    |<héllo>
    |< wörld>
    |error: timeout
    |error: invalid
    |5 bytes, 255 200
    |3 ready
    |0 ready
    |1 sent
    |<last!>
    |error: closed
    |error: timeout
    |error: closed
    |error: refused
    |error: invalid
    |error: unknown host
    |""".stripMargin.replace("\r\n", "\n")

  for (backend <- List(CompileBackend.Llvm, CompileBackend.Jvm)) test(s"programs exchange bytes over TCP with $backend") {
    if (backend == CompileBackend.Llvm) assume(LlvmCompiler.clang.isRight, "requires clang")
    withDir { dir =>
      for ((name, expected) <- List("Network" -> networkOutput, "NetworkEffect" -> "2\n1\nok\n4 bytes\n")) {
        val file = resources.resolve(s"$name.taut")
        val out = if (backend == CompileBackend.Llvm) build(file, dir.resolve(name)) else
          NativeCompiler.compile(file, paths, dir.resolve(name), backend).fold(e => fail(e), identity).outputPath
        val command = if (backend == CompileBackend.Jvm) List("java", "-jar", out.toString) else List(out.toString)
        val (exit, text) = execute((command :+ dir.resolve("data").toString)*)
        assertEquals((exit, text.replace("\r\n", "\n")), (0, expected), name)
      }
    }
  }

  test("programs exchange bytes over TCP in the evaluator") {
    withDir { dir =>
      val env = Elaborator.checkFile(resources.resolve("Network.taut"), ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
      val out = new StringBuilder
      val host = RuntimeHost.live(List(dir.resolve("data").toString)).copy(printLine = s => out.append(s).append('\n'))
      assert(Runner.runEnv(env.kernelEnv, host).isRight)
      assertEquals(out.result(), networkOutput)
    }
  }

  private def tlsOutput(sum: Int) = s"""error: untrusted
    |error: untrusted
    |error: invalid
    |error: invalid
    |error: failed
    |error: timeout
    |ok
    |error: invalid
    |0 ready
    |error: timeout
    |1 ready
    |<hé>
    |1 ready
    |<llo>
    |0 ready
    |1 ready
    |ok
    |<sum $sum>
    |<>
    |1 ready
    |ok
    |ok
    |<sum $sum>
    |<>
    |1 ready
    |ok
    |<cut>
    |error: closed
    |1 ready
    |""".stripMargin.replace("\r\n", "\n")

  for ((name, backend) <- List("LLVM" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None))
    test(s"programs use TLS with $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withDir { dir =>
        val program = command(resources.resolve("Tls.taut"), dir, backend)
        // Without a slow evaluator, the long message is larger than what the system takes at once.
        val doublings = if (backend.isEmpty) 3 else 15
        val sum = (0 until (100 << doublings)).foldLeft(0L)((s, n) => (s * 31 + (n % 100) * (n % 100) % 251) % 1000003).toInt
        for (protocols <- List(Array("TLSv1.3", "TLSv1.2"), Array("TLSv1.2"))) {
          val server = new TlsServer(dir, protocols)
          try {
            val (exit, text) = execute((program ++ List(server.port.toString, server.openPort.toString, server.authority.toString, doublings.toString))*)
            assertEquals((exit, text.replace("\r\n", "\n")), (0, tlsOutput(sum)), protocols.mkString(", "))
          } finally server.close()
        }
      }
    }

  for ((name, backend) <- List("LLVM" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None))
    test(s"programs serve TLS with $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withDir { dir =>
        val program = command(resources.resolve("ServeTls.taut"), dir, backend)
        val files = new TlsServer(dir, Array("TLSv1.3"))
        files.close()
        val server = new ProcessBuilder((program ++ List(files.certificate, files.key, files.authority, files.secondCertificate, files.secondKey)
          .map(_.toString))*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
          val lines = server.inputReader(UTF_8)
          def line(): String = CompletableFuture.supplyAsync(() => lines.readLine()).get(60, TimeUnit.SECONDS)
          var port = 0
          val said = Iterator.continually(line()).takeWhile { l =>
            if (l != null && l.startsWith("port ")) port = l.drop(5).toInt
            l != null && port == 0
          }.toList
          assertEquals(said, List("error: invalid, error: invalid, ok", "error: failed", "0", "ready ", "ready 2", "error: failed", "ready 2", "ready 1",
            "127.0.0.1", "<welcome>", "ok, error: invalid", "<still here>", "<>", "ready 1", "error: untrusted, refused", "ready 1", "ready 1", "127.0.0.1"))

          val trusted = KeyStore.getInstance("PKCS12")
          trusted.load(null, null)
          trusted.setCertificateEntry("second", CertificateFactory.getInstance("X.509").generateCertificate(Files.newInputStream(files.secondCertificate)))
          val trust = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm)
          trust.init(trusted)
          val context = SSLContext.getInstance("TLS")
          context.init(null, trust.getTrustManagers, null)
          val sent = Array.tabulate(if (backend.isEmpty) 3000 else 1000000)(i => (i * i % 251).toByte)
          val system = sys.props("os.name")
          val newest = if (backend.contains(CompileBackend.Llvm) && system.startsWith("Mac")) "TLSv1.2" else "TLSv1.3"
          for (protocol <- List("TLSv1.2", newest)) {
            val socket = context.getSocketFactory.createSocket("127.0.0.1", port).asInstanceOf[SSLSocket]
            try {
              socket.setSoTimeout(60000)
              socket.setEnabledProtocols(Array(protocol))
              val writing = CompletableFuture.runAsync(() => { socket.getOutputStream.write(sent); socket.getOutputStream.flush() })
              assert(java.util.Arrays.equals(socket.getInputStream.readNBytes(sent.length), sent), protocol)
              writing.get(60, TimeUnit.SECONDS)
              assertEquals(socket.getSession.getProtocol, protocol)
            } finally socket.close()
          }
          assertEquals(line(), "end")
          assertEquals(server.waitFor(), 0)
          // The names of the keys that the program has put into the store of Windows end with "-tautic".
          if (backend.contains(CompileBackend.Llvm) && system.startsWith("Windows")) {
            val (exit, keys) = execute("certutil", "-user", "-csp", "Microsoft Software Key Storage Provider", "-key")
            assert(exit == 0 && !keys.contains("-tautic"), keys)
          }
        } finally server.destroyForcibly()
      }
    }

  for ((name, backend) <- List("LLVM" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None))
    test(s"names of Java and Scala are ordinary names with $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withDir { dir =>
        // The name of the file becomes the name of a class, and it can be the name of a type in the program.
        for (module <- List("ScalaNames", "System", "HostOp")) {
          val file = Files.writeString(dir.resolve(s"$module.taut"),
            Files.readString(resources.resolve("ScalaNames.taut")).replace("object ScalaNames", s"object $module"))
          assertEquals(execute(command(file, dir, backend)*)._2.replace("\r\n", "\n"), "text class yes <450>\n<16>\n<52>\n<8>\n", module)
        }
      }
    }

  for ((name, backend) <- List("LLVM" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None))
    test(s"programs connect in the background with $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withDir { dir =>
        val program = command(resources.resolve("Dial.taut"), dir, backend)
        val server = new TlsServer(dir, Array("TLSv1.3", "TLSv1.2"))
        try {
          val (exit, text) = execute((program ++ List(server.port.toString, server.authority.toString))*)
          assertEquals((exit, text.replace("\r\n", "\n")), (0,
            """error: invalid, error: invalid
              |1 error: refused
              |error: closed
              |error: failed
              |1 127.0.0.1
              |127.0.0.1
              |<plain>
              |error: closed
              |error: pending
              |error: failed
              |0 ready
              |the other
              |127.0.0.1
              |<hello>
              |1 error: untrusted
              |1 error: timeout
              |100 of 100
              |error: closed
              |error: pending
              |""".stripMargin.replace("\r\n", "\n")))
        } finally server.close()
      }
    }

  for ((name, backend) <- List("LLVM" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None))
    test(s"programs run other programs with $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withDir { dir =>
        Files.createDirectory(dir.resolve("work"))
        val javaCommand = Path.of(sys.props("java.home"), "bin", if (java.io.File.separatorChar == '\\') "java.exe" else "java")
        val classes = Path.of(classOf[tautic.ChildProgram].getProtectionDomain.getCodeSource.getLocation.toURI)
        val doublings = if (backend.isEmpty) 6 else 17
        val (exit, text) = execute((command(resources.resolve("Commands.taut"), dir, backend) ++
          List(javaCommand.toString, classes.toString, dir.toString, doublings.toString))*)
        assertEquals((exit, text.replace("\r\n", "\n")), (0,
          s"""first 0 [<a b><><q"uote><back\\><sp ace\\><\\"><$$HOME %PATH% *><é> a=b ö work] 67 0
             |0 [text
             |] 5 0
             |0 [long] ${4 << doublings} 0
             |0 [] 0 0
             |0 [long] 400000 200000
             |0 [not text] 3 0
             |7 [] 0 7
             |error: timeout
             |error: not found
             |error: not found
             |error: invalid
             |error: invalid
             |error: invalid
             |error: no directory
             |ok <>
             |exit 7: no luck
             |""".stripMargin.replace("\r\n", "\n")))
      }
    }

  /** The command that runs a program with this backend, or with the evaluator. */
  private def command(file: Path, dir: Path, backend: Option[CompileBackend]): List[String] = backend match {
    case Some(CompileBackend.Llvm) => List(build(file, dir.resolve("app")).toString)
    case Some(other) =>
      List("java", "-jar", NativeCompiler.compile(file, paths, dir.resolve("app"), other).fold(e => fail(e), identity).outputPath.toString)
    case None => List("java", "-Xss512m", "-cp", sys.props("java.class.path"), "tautic.Main", "run", file.toString, "--")
  }

  private def talkHttp(port: Int, tls: Option[SSLContext] = None): Unit = {
    import java.net.http.{HttpClient, HttpRequest, HttpResponse}
    val builder = HttpClient.newBuilder().version(HttpClient.Version.HTTP_1_1)
    tls.foreach(builder.sslContext(_))
    val client = builder.build()
    val base = if (tls.isEmpty) s"http://127.0.0.1:$port" else s"https://localhost:$port"
    def ask(method: String, path: String, body: String = "", expect: Boolean = false): HttpResponse[String] =
      client.send(HttpRequest.newBuilder(java.net.URI.create(base + path)).expectContinue(expect)
        .timeout(java.time.Duration.ofSeconds(30)).method(method, HttpRequest.BodyPublishers.ofString(body)).build(), HttpResponse.BodyHandlers.ofString())
    /** Sends text on a new connection and returns everything until the server closes it. */
    def raw(parts: String*): String = {
      val socket = tls.fold(new java.net.Socket("127.0.0.1", port))(_.getSocketFactory.createSocket("127.0.0.1", port))
      try {
        socket.setSoTimeout(30000)
        for (part <- parts) { socket.getOutputStream.write(part.getBytes(UTF_8)); socket.getOutputStream.flush(); Thread.sleep(20) }
        new String(socket.getInputStream.readAllBytes(), UTF_8)
      } finally socket.close()
    }
    val first = ask("GET", "/count")
    assertEquals((first.statusCode, first.body), (200, "1"))
    assert(first.headers.firstValue("date").isPresent)
    val echo = ask("POST", "/echo", "héllo" * 10000, expect = true)
    assertEquals((echo.statusCode, echo.body), (201, "POST " + "héllo" * 10000))
    val head = ask("HEAD", "/count")
    assertEquals((head.statusCode, head.body, head.headers.firstValue("content-length").get), (200, "", "1"))
    val moved = ask("GET", "/move")
    assertEquals((moved.statusCode, moved.headers.firstValue("location").get), (303, "/count"))
    assertEquals(ask("GET", "/wrong").statusCode, 500)
    assertEquals(ask("POST", "/echo", "x" * 100001).statusCode, 413)
    // Two requests at once, and the second one in pieces.
    val both = raw("GET /count HTTP/1.1\r\nHost: a\r\n\r\nGET /none HT", "TP/1.1\r\nHost: a\r\nConnec", "tion: close\r\n\r\n")
    assertEquals("HTTP/1\\.1 (\\d+)".r.findAllMatchIn(both).map(_.group(1)).toList, List("200", "404"), both)
    // An idle connection is closed after a second, and invalid input gets an answer.
    assertEquals(raw(), "")
    assert(raw("GET /count HTTP/1.1\r\n\r\n").startsWith("HTTP/1.1 400 "))
    // More connections than the server has places for: the idle ones make room.
    val idle = List.fill(6)(new java.net.Socket("127.0.0.1", port))
    try assertEquals(ask("GET", "/count").statusCode, 200) finally idle.foreach(_.close())
    assertEquals(ask("GET", "/stop").body, "bye")
  }

  for ((name, backend) <- List("LLVM output" -> Some(CompileBackend.Llvm), "a JAR" -> Some(CompileBackend.Jvm), "the evaluator" -> None)) {
    test(s"an HTTP server in $name serves others while an answer is not ready") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withLargeStack { dir =>
        Files.copy(resources.resolve("simulation/TurnTalk.taut"), dir.resolve("TurnTalk.taut"))
        val turns = Files.writeString(dir.resolve("Turns.taut"), "object Turns {\n  import TurnTalk.*\n  def main = { everything }\n}\n")
        val server = new ProcessBuilder(command(turns, dir, backend)*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
          val lines = server.inputReader(UTF_8)
          val port = CompletableFuture.supplyAsync(() => lines.readLine()).get(60, TimeUnit.SECONDS).trim.toInt
          def open(requests: String*): java.net.Socket = {
            val socket = new java.net.Socket("127.0.0.1", port)
            socket.setSoTimeout(30000)
            socket.getOutputStream.write(requests.map(r => s"$r HTTP/1.1\r\nHost: a\r\n\r\n").mkString.getBytes(UTF_8))
            socket
          }
          /** The bodies of answers with these sizes. */
          def bodies(socket: java.net.Socket, sizes: Int*): List[String] = sizes.toList.map { size =>
            val in = socket.getInputStream
            val head = new StringBuilder
            while (!head.endsWith("\r\n\r\n")) { val b = in.read(); assert(b >= 0, head.result()); head.append(b.toChar) }
            assert(head.result().startsWith("HTTP/1.1 200 "), head.result())
            new String(in.readNBytes(size), UTF_8)
          }
          // The second request of this client must wait for the answer to the first.
          val two = open("GET /wait", "GET /state")
          val head = open("HEAD /wait", "GET /state")
          open("GET /wait").close()
          val other = open("GET /state")
          assertEquals(bodies(other, 1), List("0"))
          assertEquals(two.getInputStream.available, 0)
          val sum = open("GET /sum")
          assertEquals(bodies(sum, 4), List("4950"))
          assertEquals(bodies(open("GET /go"), 4), List("gone"))
          assertEquals(bodies(two, 7, 1), List("after 1", "1"))
          assertEquals(bodies(head, 0, 1), List("", "1"))
          assertEquals(bodies(open("GET /stop"), 0), List(""))
          assertEquals(server.waitFor(), 0)
          for (socket <- List(two, head, other, sum)) socket.close()
        } finally server.destroyForcibly()
      }
    }

    test(s"an HTTP server and client in $name work with those of Java") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withLargeStack { dir =>
        val program = command(resources.resolve("HttpTalk.taut"), dir, backend)
        val server = new ProcessBuilder((program :+ "serve")*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
          val lines = server.inputReader(UTF_8)
          talkHttp(CompletableFuture.supplyAsync(() => lines.readLine()).get(60, TimeUnit.SECONDS).trim.toInt)
          assertEquals(lines.readLine(), "9 requests")
          assertEquals(server.waitFor(), 0)
        } finally server.destroyForcibly()

        // The evaluator needs about 0.1 ms for each byte.
        val large = if (backend.isEmpty) 60000 else 1000000
        val other = com.sun.net.httpserver.HttpServer.create(new java.net.InetSocketAddress("127.0.0.1", 0), 0)
        val tls = new TlsServer(dir, Array("TLSv1.3", "TLSv1.2"))
        val secret = com.sun.net.httpserver.HttpsServer.create(new java.net.InetSocketAddress("127.0.0.1", 0), 0)
        secret.setHttpsConfigurator(new com.sun.net.httpserver.HttpsConfigurator(tls.context))
        for (server <- List(other, secret)) server.createContext("/", { exchange =>
          val body = exchange.getRequestBody.readAllBytes()
          val path = exchange.getRequestURI.getPath
          val answer = if (path == "/large") Array.fill(large)('z'.toByte) else (exchange.getRequestMethod + " ").getBytes(UTF_8) ++ body
          // The size 0 makes Java send chunks.
          exchange.sendResponseHeaders(if (path == "/none") 404 else 200, if (path == "/large") 0 else answer.length)
          exchange.getResponseBody.write(answer)
          exchange.close()
        })
        other.start()
        secret.start()
        val port = other.getAddress.getPort
        val secretPort = secret.getAddress.getPort
        try assertEquals(execute((program ++ List("/a?b=c", "/none", "/echo", "/large").map(p => s"http://127.0.0.1:$port$p")
            ++ List("ftp://a/", "http://127.0.0.1:1/", s"https://localhost:$secretPort/", s"roots=${tls.authority}", s"https://localhost:$secretPort/a",
              s"https://localhost:$secretPort/large", s"https://127.0.0.1:$secretPort/", s"https://localhost:$port/", s"http://localhost:$port/"))*)._2.replace("\r\n", "\n"),
          s"200 4 GET \n404 4 GET \n200 11 POST héllo\n200 $large ${"z" * 20}\ninvalid address\nrefused\nuntrusted\n" +
            s"200 4 GET \n200 $large ${"z" * 20}\nuntrusted\nfailed\n200 4 GET \n")
        finally { other.stop(0); secret.stop(0); tls.close() }
      }
    }

    test(s"an HTTPS server in $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withLargeStack { dir =>
        val program = command(resources.resolve("HttpTalk.taut"), dir, backend)
        val files = new TlsServer(dir, Array("TLSv1.3"))
        files.close()
        def trusting(file: Path): SSLContext = {
          val trusted = KeyStore.getInstance("PKCS12")
          trusted.load(null, null)
          trusted.setCertificateEntry("only", CertificateFactory.getInstance("X.509").generateCertificate(Files.newInputStream(file)))
          val trust = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm)
          trust.init(trusted)
          val context = SSLContext.getInstance("TLS")
          context.init(null, trust.getTrustManagers, null)
          context
        }
        def serve(paths: Path*): Process =
          new ProcessBuilder((program ++ ("serve" +: paths.map(_.toString)))*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        // A key that does not fit is a failure at the start.
        for (key <- List(files.secondKey, files.otherKey)) {
          val wrong = serve(files.certificate, key)
          assertEquals(new String(wrong.getInputStream.readAllBytes(), UTF_8).trim, "invalid")
          assertEquals(wrong.waitFor(), 0)
        }

        val server = serve(files.certificate, files.key, files.secondCertificate, files.secondKey)
        try {
          val lines = server.inputReader(UTF_8)
          def line(): String = CompletableFuture.supplyAsync(() => lines.readLine()).get(60, TimeUnit.SECONDS)
          val port = line().trim.toInt
          // Clients that say nothing or do not know TLS hold up nobody.
          val silent = new java.net.Socket("127.0.0.1", port)
          val open = new java.net.Socket("127.0.0.1", port)
          open.getOutputStream.write("GET /count HTTP/1.1\r\nHost: a\r\n\r\n".getBytes(UTF_8))
          val old = trusting(files.authority)
          def fetch(context: SSLContext, path: String): String = {
            val c = java.net.URI.create(s"https://localhost:$port$path").toURL.openConnection().asInstanceOf[javax.net.ssl.HttpsURLConnection]
            c.setSSLSocketFactory(context.getSocketFactory)
            c.setRequestProperty("Connection", "close")
            c.setReadTimeout(30000)
            new String(c.getInputStream.readAllBytes(), UTF_8)
          }
          assertEquals(fetch(old, "/renew"), "new")
          assertEquals(line(), "invalid ok")
          intercept[javax.net.ssl.SSLException](fetch(old, "/count"))
          silent.close()
          open.close()
          talkHttp(port, Some(trusting(files.secondCertificate)))
          assertEquals(line(), "9 requests")
          assertEquals(server.waitFor(), 0)
        } finally server.destroyForcibly()
      }
    }

    test(s"many HTTP requests at the same time in $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withLargeStack { dir =>
        val program = command(resources.resolve("HttpTogether.taut"), dir, backend)
        val tls = new TlsServer(dir, Array("TLSv1.3", "TLSv1.2"))
        val plain = com.sun.net.httpserver.HttpServer.create(new java.net.InetSocketAddress("127.0.0.1", 0), 0)
        val secret = com.sun.net.httpserver.HttpsServer.create(new java.net.InetSocketAddress("127.0.0.1", 0), 0)
        secret.setHttpsConfigurator(new com.sun.net.httpserver.HttpsConfigurator(tls.context))
        val threads = java.util.concurrent.Executors.newCachedThreadPool()
        val meeting = new java.util.concurrent.CyclicBarrier(3)
        val now, most = new java.util.concurrent.atomic.AtomicInteger
        for (server <- List(plain, secret)) {
          server.setExecutor(threads)
          server.createContext("/", { exchange =>
            most.accumulateAndGet(now.incrementAndGet(), math.max)
            val body = exchange.getRequestBody.readAllBytes()
            // Answers only when three requests are here at the same time.
            if (exchange.getRequestURI.getPath == "/meet") meeting.await(60, TimeUnit.SECONDS) else Thread.sleep(50)
            now.decrementAndGet()
            val answer = s"${exchange.getRequestMethod} ${body.length}".getBytes(UTF_8)
            exchange.sendResponseHeaders(200, answer.length)
            exchange.getResponseBody.write(answer)
            exchange.close()
          })
          server.start()
        }
        // Accepts connections and never says anything, so that TLS cannot start.
        val silent = new java.net.ServerSocket(0, 50, java.net.InetAddress.getByName("127.0.0.1"))
        def run(arguments: String*): List[String] = execute((program ++ arguments)*)._2.linesIterator.toList
        try {
          val open = s"http://127.0.0.1:${plain.getAddress.getPort}"
          val hidden = s"https://localhost:${secret.getAddress.getPort}"
          val roots = tls.authority.toString
          val lines = run("10", "10000", roots, s"https://localhost:${silent.getLocalPort}/", s"$open/meet", s"$hidden/meet", s"$open/meet",
            "ftp://a/", "http://127.0.0.1:1/", s"$hidden/echo")
          assertEquals(lines.init, List("timeout", "200 5 GET 0", "200 5 GET 0", "200 5 GET 0", "invalid address", "refused", "200 11 POST 300000"))
          // The connection that never becomes private holds up nobody else.
          val order = lines.last.split(" ").toList
          assertEquals((order.head, order.last, order.tail.sorted), ("ended:", "0", List.tabulate(7)(_.toString)))
          most.set(0)
          assertEquals(run((List("2", "30000", "-") ++ List.fill(6)(s"$open/a"))*).init, List.fill(6)("200 5 GET 0"))
          assertEquals(most.get, 2)
          assertEquals(run((List("0", "30000", "-") ++ List.fill(3)(s"$open/a"))*).last, "ended: 0 1 2")
          assertEquals(run("5", "1000", "-"), List("", "ended:"))
        } finally { plain.stop(0); secret.stop(0); silent.close(); threads.shutdownNow(); tls.close() }
      }
    }

    test(s"redirects and connections that stay open in $name") {
      if (backend.contains(CompileBackend.Llvm)) assume(LlvmCompiler.clang.isRight, "requires clang")
      withLargeStack { dir =>
        val program = command(resources.resolve("HttpFollow.taut"), dir, backend)
        val tls = new TlsServer(dir, Array("TLSv1.3", "TLSv1.2"))
        val here = java.net.InetAddress.getByName("127.0.0.1")
        val first, second = new java.net.ServerSocket(0, 50, here)
        val secret = tls.context.getServerSocketFactory.createServerSocket(0, 50, here)
        val sockets = new java.util.concurrent.ConcurrentLinkedQueue[Socket]
        val requests = new java.util.concurrent.ConcurrentLinkedQueue[String]

        // Answers with the number of the connection and what arrived. The path can ask for something else.
        def serve(listener: java.net.ServerSocket, site: String): Unit = Thread.ofVirtual().start { () =>
          for (number <- Iterator.from(1).takeWhile(_ => !listener.isClosed)) try {
            val socket = listener.accept()
            sockets.add(socket)
            Thread.ofVirtual().start { () =>
              try {
                val in = new java.io.BufferedInputStream(socket.getInputStream)
                def line(): String = Iterator.continually(in.read()).takeWhile(c => c != '\n' && c >= 0).filter(_ != '\r').map(_.toChar).mkString
                for ((start, count) <- Iterator.continually(line()).takeWhile(_.nonEmpty).zipWithIndex) {
                  val headers = Iterator.continually(line()).takeWhile(_.nonEmpty).map(_.split(": ", 2)).map(p => p(0).toLowerCase -> p(1)).toMap
                  val body = new String(in.readNBytes(headers.getOrElse("content-length", "0").toInt), UTF_8)
                  val Array(method, target, _) = start.split(" "): @unchecked
                  requests.add(s"$method $target")
                  if (target == "/drop" && count > 0) socket.close()
                  else {
                    val (status, extra) = target match {
                      case s"/to/$status?$location" => (status, s"Location: $location\r\n")
                      case "/loop" => ("302", "Location: loop\r\n")
                      case "/last" => ("200", "Connection: close\r\n")
                      case _ => ("200", "")
                    }
                    val told = (List(s"$site$number", method, target) ++ List("authorization", "x-own", "content-type").flatMap(headers.get) :+ body).mkString(" ").trim
                    val size = told.getBytes(UTF_8).length
                    val after = if (target == "/junk") "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil" else ""
                    val answer = s"HTTP/1.1 $status Fine\r\n${extra}Content-Length: $size\r\n\r\n" + (if (method == "HEAD") "" else told) + after
                    socket.getOutputStream.write(answer.getBytes(UTF_8))
                    if (target == "/bye" || target == "/last") socket.close()
                  }
                }
              } catch { case _: java.io.IOException => () }
            }
          } catch { case _: java.io.IOException => () }
        }
        serve(first, "a")
        serve(second, "b")
        serve(secret, "s")
        val a = s"http://127.0.0.1:${first.getLocalPort}"
        val b = s"http://127.0.0.1:${second.getLocalPort}"
        val s = s"https://localhost:${secret.getLocalPort}"
        def run(limit: Int, items: String*): List[String] = {
          requests.clear()
          execute((program ++ (limit.toString +: tls.authority.toString +: items))*)._2.linesIterator.toList
        }
        val own = "secret own text/plain"
        try {
          // The first connection to `a` serves all requests there, and the password does not go to `b`.
          assertEquals(run(3, s"GET 0 $a/to/302?/x", s"GET 5 $a/to/302?/x", s"POST 5 $a/to/301?x", s"POST 5 $a/to/307?/x", s"POST 5 $a/to/303?/x",
              s"HEAD 5 $a/to/303?/x", s"PUT 5 $a/to/308?$b/x", s"GET 5 $b/to/302?$a/x", s"GET 2 $a/loop", s"GET 5 $s/to/302?$a/x", s"GET 5 $a/to/302?$s/x",
              s"GET 5 $a/to/302?ftp://x/"), List(
            s"$a/to/302?/x 302 a1 GET /to/302?/x $own",
            s"$a/x 200 a1 GET /x $own",
            s"$a/to/x 200 a1 GET /to/x secret own",
            s"$a/x 200 a1 POST /x $own data",
            s"$a/x 200 a1 GET /x secret own",
            s"$a/x 200 ",
            s"$b/x 200 b1 PUT /x own text/plain data",
            s"$a/x 200 a1 GET /x own text/plain",
            s"$a/loop 302 a1 GET /loop $own",
            s"$s/to/302?$a/x 302 s1 GET /to/302?$a/x $own",
            s"$s/x 200 s1 GET /x own text/plain",
            s"$a/to/302?ftp://x/ 302 a1 GET /to/302?ftp://x/ $own"))

          // A closed connection: noticed after a wait, at once by the answer to a GET, and never by sending a POST twice.
          assertEquals(run(1, s"GET 0 $a/bye", "wait", s"POST 0 $a/x", s"GET 0 $a/drop", s"POST 0 $a/drop", s"GET 0 $a/last", s"GET 0 $a/junk", s"GET 0 $a/x"),
            List(s"$a/bye 200 a2 GET /bye $own", s"$a/x 200 a3 POST /x $own data", s"$a/drop 200 a4 GET /drop $own", s"$a/drop closed",
              s"$a/last 200 a5 GET /last $own", s"$a/junk 200 a6 GET /junk $own", s"$a/x 200 a7 GET /x $own"))
          assertEquals(requests.toArray.toList.count(_ == "POST /drop"), 1)

          // One place for two sites: the older connection makes room.
          assertEquals(run(1, s"GET 0 $a/x", s"GET 0 $b/x", s"GET 0 $a/x").map(_.split(" ")(2)), List("a8", "b2", "a9"))
          val together = run(3, ("all" +: List.tabulate(30)(i => s"GET 1 $a/to/302?/$i"))*)
          assertEquals(together.map(_.split(" ").take(2).toList), List.tabulate(30)(i => List(s"$a/$i", "200")))
          assertEquals(together.map(_.split(" ")(2)).toSet.subsetOf(Set("a10", "a11", "a12")), true, together)
        } finally { first.close(); second.close(); secret.close(); sockets.forEach(_.close()); tls.close() }
      }
    }
  }

  llvm("the sales server keeps what it stored and refuses what it cannot store") { dir =>
    import java.net.URI
    import java.net.http.{HttpClient, HttpRequest, HttpResponse}
    val app = build(Path.of("examples", "sales-server", "src", "Main.taut"), dir.resolve("app")).toString
    val data = Files.createDirectory(dir.resolve("data"))
    val book = data.resolve("sales.csv")

    def serving[A](use: ((String, Option[String]) => (Int, String)) => A): A = {
      val server = new ProcessBuilder(app, book.toString, "0").redirectError(ProcessBuilder.Redirect.INHERIT).start()
      try {
        val line = CompletableFuture.supplyAsync(() => server.inputReader(UTF_8).readLine()).get(60, TimeUnit.SECONDS)
        val base = line.stripPrefix("listening at ").stripSuffix("/totals")
        val client = HttpClient.newHttpClient()
        use { (path, body) =>
          val request = HttpRequest.newBuilder(URI.create(base + path)).timeout(java.time.Duration.ofSeconds(60))
          body.foreach(text => request.POST(HttpRequest.BodyPublishers.ofString(text)))
          val answer = client.send(request.build(), HttpResponse.BodyHandlers.ofString(UTF_8))
          (answer.statusCode, answer.body)
        }
      } finally {
        server.destroyForcibly()
        server.waitFor()
      }
    }

    val totals = (200, """{"total":"1.70","shops":[{"shop":"大阪, 北","total":"2.20"},{"shop":"B","total":"-0.50"}]}""")
    serving { send =>
      assertEquals(send("/totals", None), (200, """{"total":"0.00","shops":[]}"""))
      assertEquals(send("/sales", Some("amount,shop,date\n1.20,\"大阪, 北\",2026-12-01\n-0.5,B,2026-12-02\n1,\"大阪, 北\",2026-12-03\n")),
        (201, """{"added":3}"""))
      assertEquals(send("/totals", None), totals)
      // One bad line refuses the whole file.
      assertEquals(send("/sales", Some("date,shop,amount\n2026-12-01,A,1\n2026-02-29,A,1\n")), (400, """{"error":"record 3: invalid date"}"""))
      assertEquals(send("/sales", Some("date,shop,amount\n")), (400, """{"error":"no sales"}"""))
      assertEquals(send("/totals?since=2026-12-02&until=2026-12-02", None), (200, """{"total":"-0.50","shops":[{"shop":"B","total":"-0.50"}]}"""))
      assertEquals(send("/totals?until=yesterday", None)._1, 400)
      assertEquals(send("/totals", Some(""))._1, 405)
      assertEquals(send("/other", None)._1, 404)
    }
    serving { send =>
      assertEquals(send("/totals", None), totals)
      Files.delete(book)
      Files.createDirectory(book)
      assertEquals(send("/sales", Some("date,shop,amount\n2026-12-01,A,1\n")), (500, """{"error":"cannot write the file"}"""))
      assertEquals(send("/totals", None), totals)
    }
  }

  llvm("a server shows its output through a pipe and answers several connections") { dir =>
    val server = new ProcessBuilder(build(Path.of("examples", "EchoServer.taut"), dir.resolve("app")).toString).start()
    try {
      val line = CompletableFuture.supplyAsync(() => server.inputReader(UTF_8).readLine()).get(60, TimeUnit.SECONDS)
      val clients = List.fill(3)(new Socket("127.0.0.1", line.stripPrefix("listening at port ").toInt))
      for ((client, i) <- clients.zipWithIndex.reverse) {
        client.setSoTimeout(60000)
        client.getOutputStream.write(Array[Byte](i.toByte, -1))
        assertEquals(client.getInputStream.readNBytes(2).toList, List[Byte](i.toByte, -1))
      }
      clients.foreach(_.close())
    } finally server.destroyForcibly().waitFor()
  }

  test("the default backend can answer requests") {
    withDir { dir =>
      val result = NativeCompiler.compile(resources.resolve("HostRequests.taut"), paths, dir.resolve("app"), CompileBackend.Auto)
      assert(result.exists(r => Set("llvm", "jvm")(r.backendUsed)), result)
    }
  }

  test("the default backend is LLVM, and explains a failure of the ownership check") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    withDir { dir =>
      def compile(body: String, debug: Boolean = false) = {
        val file = Files.writeString(dir.resolve("App.taut"), s"object App {\n  import AppIO.*\n  def twice(own s: String): String = { s ++ s.clone }\n" +
          s"  def main: AppIO[Unit] = { val s = \"a\" ++ \"b\" $body }\n}\n")
        NativeCompiler.compile(file, paths, dir.resolve("app"), debug = debug)
      }
      for (debug <- List(false, true)) assertEquals(compile("printLine(twice(s))", debug).map(_.backendUsed), Right("llvm"))
      val moved = compile("do { printLine(twice(s)) printLine(s) }")
      assert(moved.left.exists(e => e.contains("E120") && e.contains("--backend native")), moved)
      val wrong = compile("printLine(1)")
      assert(wrong.left.exists(e => e.contains("error[") && !e.contains("--backend native")), wrong)
    }
  }

  test("the C backends refuse requests that they cannot answer") {
    withDir { dir =>
      val result = NativeCompiler.compile(resources.resolve("HostRequests.taut"), paths, dir.resolve("app"), CompileBackend.C)
      assert(result.left.exists(_.contains("need --backend llvm")), result)
    }
  }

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
      "nested and mutual types" -> "NestedValues.taut", "values of traits" -> "TraitValues.taut",
      "the list, text and sorting functions" -> "DataLibrary.taut",
      "encodings and text formats of any size" -> "TextFormats.taut",
      "bit operations and digests" -> "Hashes.taut", "patterns" -> "Patterns.taut",
      "dates and lengths of time" -> "Times.taut", "HTTP messages" -> "Messages.taut",
      "floating point numbers" -> "Floats.taut", "operations on bytes" -> "ByteWalk.taut")) test(s"every backend runs $what") {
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

  /** Definitions that call themselves and earlier ones, and mix numbers, lists, arrays and moves. */
  private def arithmeticProgram(random: Random, functions: Int): String = {
    def pick[A](xs: A*): A = xs(random.nextInt(xs.size))
    // `calls` are ways to get a number from other functions.
    def number(depth: Int, names: List[String], calls: List[() => String]): String =
      if (depth == 0 || random.nextInt(6) == 0) pick(names(random.nextInt(names.size)), names(random.nextInt(names.size)),
        pick("0z", "1z", "2z", "7z", "(-3z)", "1000003z", "4611686018427387903z", "(-4611686018427387904z)", "9223372036854775807z", "12345678901234567890z"))
      else {
        def n = number(depth - 1, names, calls)
        pick(0, 0, 0, 0, 1, 2, 3, 4) match {
          case 0 => s"($n ${pick("+", "-", "*", "+", "-", "/", "%")} $n)"
          case 1 => s"(if (${test(depth - 1, names, calls)}) $n else $n)"
          case 2 => s"($n % 1009)"
          case 3 => s"{ val t$depth = $n  t$depth + $n }"
          case _ => if (calls.isEmpty) n else calls(random.nextInt(calls.size))()
        }
      }
    def test(depth: Int, names: List[String], calls: List[() => String]): String = {
      def n = number(depth, names, calls)
      pick(s"$n < $n", s"$n <= $n", s"$n == $n", s"$n % 3 == 0", s"$n < $n && $n < 50")
    }
    var calls = List.empty[() => String]
    val vars = List("a", "b")
    val definitions = (0 until functions).map { i =>
      def n = number(2, vars, calls)
      def small = s"(${number(2, vars, calls)} % 10007)"
      def withItem(name: String) = number(2, name :: vars, calls)
      def arguments = pick(s"a + 1, $n", s"$small, b", s"b, a", s"$n, $n")
      val (text, call) = pick(0, 1, 2, 3, 4, 5, 6, 7, 8, 9) match {
        case 0 => (s"def f$i(a: BigInt, b: BigInt): BigInt = { $n }", s"f$i(%s, %s)")
        case 1 => (s"def f$i(k: BigUInt, a: BigInt, b: BigInt): BigInt = { k match { case BigUInt.Zero => $n case BigUInt.Succ(m) => " +
          s"if (${test(1, vars, calls)}) f$i(m, $arguments) else ${pick(s"f$i(m, $arguments)", s"$small + f$i(m, $arguments)", s"{ val r = f$i(m, $arguments)  r - $n }")} } }", s"f$i(4, %s, %s)")
        case 2 => (s"def g$i(k: BigUInt, a: BigInt, b: BigInt): List[BigInt] = { k match { case BigUInt.Zero => [$n] case BigUInt.Succ(m) => $n :: g$i(m, $arguments) } }\n" +
          s"  def f$i(xs: List[BigInt], a: BigInt, b: BigInt): BigInt = { xs match { case [] => $n case x :: rest => " +
          pick(s"f$i(rest, ${withItem("x")}, b)", s"${withItem("x")} + f$i(rest, x, a)", s"if (x < a) f$i(rest, b, x) else x * 2") + " } }", s"f$i(g$i(3, %s, 5z), %s, 1z)")
        case 3 => (s"def g$i(k: BigUInt, xs: Array[BigInt], a: BigInt, b: BigInt): Array[BigInt] = { k match { case BigUInt.Zero => xs case BigUInt.Succ(m) => " +
          pick(s"g$i(m, arraySet(xs, a % 5, $n), $arguments)", s"g$i(m, arrayUpdate(xs, $small, (y: BigInt) => y * 3 + a), $arguments)",
            s"{ val ys = arrayPush(xs, $n)  g$i(m, arraySet(ys, b % 7, a), $arguments) }") + " } }\n" +
          s"  def f$i(a: BigInt, b: BigInt): BigInt = { val xs = g$i(5, arrayOf([1z, 2z, a, b, 5z]), a, b)  " +
          s"arraySize(xs) + (arrayGet(xs, a % 6) match { case Option.None => $n case Option.Some(x) => ${withItem("x")} }) }", s"f$i(%s, %s)")
        case 8 => (s"def g$i(k: BigUInt, d: IntDict[BigInt], a: BigInt, b: BigInt): IntDict[BigInt] = { k match { case BigUInt.Zero => d case BigUInt.Succ(m) => " +
          pick(s"g$i(m, intDictPut(d, a % 5, $n), $arguments)", s"g$i(m, intDictUpdate(d, $n, b, (y: BigInt) => y * 3 + a), $arguments)",
            s"g$i(m, if (intDictHas(d, $n)) intDictRemove(d, b) else intDictPut(d, b, $n), $arguments)") + " } }\n" +
          s"  def f$i(a: BigInt, b: BigInt): BigInt = { val d = g$i(5, intDictPut(intDictEmpty[BigInt], $n, a), a, b)  " +
          s"intDictSize(d) + (intDictGet(d, ${pick("a", "b", "a % 5")}) match { case Option.None => $n case Option.Some(x) => ${withItem("x")} }) }", s"f$i(%s, %s)")
        case 9 => (s"def f$i(a: BigInt, b: BigInt): BigInt = { val xs = arraySort(arrayOf([a, $n, b, $n, 3z, $n]), (x: BigInt, y: BigInt) => ${pick("x < y", "y % 7 < x % 7", s"x * 3 < y + a", "true")})  " +
          s"arrayFold(${pick("xs", "arraySortIntegers(xs)", "arrayPop(xs)")}, $n, (h: BigInt, x: BigInt) => (h * 31 + ${withItem("x")}) % 1000003) }", s"f$i(%s, %s)")
        case 4 => (s"def g$i(a: BigInt, b: BigInt): Pair[BigInt, String] = { Pair($n, bigIntToString($small)) }\n" +
          s"  def f$i(a: BigInt, b: BigInt): BigInt = { val p = g$i(a, $n)  p.first + strLen(p.second) * $small }", s"f$i(%s, %s)")
        case 5 => (s"def g$i(f: BigInt => BigInt, k: BigUInt, a: BigInt): BigInt = { k match { case BigUInt.Zero => f(a) case BigUInt.Succ(m) => g$i(f, m, f(a) + 1) } }\n" +
          s"  def f$i(a: BigInt, b: BigInt): BigInt = { g$i((c: BigInt) => ${number(2, "c" :: vars, calls)} % 100003, 3, $n) }", s"f$i(%s, %s)")
        case 6 => (s"def g$i(k: BigUInt, s: String, a: BigInt, b: BigInt): String = { k match { case BigUInt.Zero => s case BigUInt.Succ(m) => " +
          s"g$i(m, s ++ bigIntToString($small), $arguments) } }\n  def f$i(a: BigInt, b: BigInt): BigInt = { strLen(g$i(4, \"x\", $n, b)) + $n }", s"f$i(%s, %s)")
        case _ => (s"def g$i(o: Option[BigInt], a: BigInt): Option[BigInt] = { o match { case Option.None => Option.Some(a * 3) case Option.Some(b) => " +
          s"if (${test(1, vars, calls)}) Option.None else Option.Some($n) } }\n" +
          s"  def f$i(a: BigInt, b: BigInt): BigInt = { g$i(g$i(Option.Some($n), a), b) match { case Option.None => $n case Option.Some(x) => ${withItem("x")} } }", s"f$i(%s, %s)")
      }
      calls ::= (() => { def v = number(1, List("a", "b"), Nil); String.format(call, v, v) })
      text
    }
    val inputs = List("0z", "1z", "(-5z)", "17z", "3037000500z", "(-4611686018427387905z)", "98765432109876543210z")
    val shown = calls.flatMap(c => List.fill(3)(c().replaceAll("\\ba\\b", inputs(random.nextInt(inputs.size))).replaceAll("\\bb\\b", inputs(random.nextInt(inputs.size)))))
    s"""object Arithmetic {
       |  import Prelude.*
       |  import BigUInt.*
       |  import List.*
       |  import String.*
       |  import Array.*
       |  import IntDict.*
       |  ${definitions.mkString("\n  ")}
       |${shown.zipWithIndex.map((c, i) => s"  def r$i: String = { bigIntToString($c % 1000000007) }").mkString("\n")}
       |  def main: String = { strJoin(" ", [${shown.indices.map(i => s"r$i").mkString(", ")}]) }
       |}""".stripMargin
  }
  llvm("random programs with numbers of any size match the evaluator") { dir =>
    val seeds = sys.env.get("TAUTIC_SEEDS").fold(1 to 6) { s => val Array(a, b) = s.split("-").map(_.toInt); a to b }
    for (seed <- seeds) {
      val file = Files.writeString(dir.resolve("Arithmetic.taut"), arithmeticProgram(new Random(seed), 14))
      // A program may be too much work for the evaluator.
      def heavy = sys.env.contains("TAUTIC_SEEDS") && Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).left.exists(e => Set("K099", "E034")(e.code))
      try if (!heavy) compare(file, dir)
      catch { case e: Throwable => fail(s"seed $seed: ${e.getMessage}\n${Files.readString(file)}", e) }
    }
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
        |  def show(part: String, shared: Rc[String], big: BigInt, steps: BigUInt, pair: Pair[Bool, Option[BigInt]], f: BigInt => BigInt): BigInt = {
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
        |  import IntDict.*
        |  import Float.*
        |  import Bytes.*
        |  def show(names: Array[String], none: Array[BigInt], ages: Dict[BigInt], years: IntDict[String], reals: Array[Float64], data: Bytes): BigInt = {
        |    val size = arraySize(names)
        |    size + bytesSize(data) + arraySize(none) + arraySize(reals) + dictSize(ages) + intDictSize(years)
        |  }
        |  def main: BigInt = {
        |    val ages = dictPut(dictPut(dictPut(dictEmpty[BigInt], "Ann", 30z), "Bob", 41z), "Eve", 52z)
        |    show(arrayPush(arrayOf(["x", "y"]), "z" ++ "z"), arrayEmpty[BigInt], dictRemove(ages, "Bob"),
        |      intDictPut(intDictPut(intDictPut(intDictEmpty[String], 0z, "zero"), 7z, "seven"), 9223372036854775808z, "large"),
        |      arrayOf([1.5, -0.1, 0.0, 1.0e300, floatNaN]), textBytes("hé"))
        |  }
        |}""".stripMargin)
    val exe = build(file, dir.resolve("tables"), Nil, debug = true).toString
    val commands = List("command script import editors/lldb/tautic_lldb.py", "b Tables.taut:12", "run", "frame variable", "frame variable names[2]",
      "script v = lldb.frame.FindVariable('names'); print('children', v.GetNumChildren(), v.GetChildAtIndex(2), v.GetChildMemberWithName('[2]').GetSummary())",
      "frame variable -P 1 -T names", "frame variable names[0]", "version", "kill")
    val (_, log) = execute("lldb" :: "--no-lldbinit" :: "-b" :: commands.flatMap(List("-o", _)) ::: List(exe)*)
    for (text <- List("names = Array[\"x\", \"y\", \"zz\"]", "none = Array[]", "ages = Dict(\"Ann\": 30, \"Eve\": 52)",
        "years = IntDict(0: \"zero\", 7: \"seven\", 9223372036854775808: \"large\")", "children 3 (String) [2] = \"zz\" \"zz\"",
        "names[2] = \"zz\"", "reals = Array[1.5, -0.1, 0.0, 1e+300, nan]", "data = Bytes[68 c3 a9]"))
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
