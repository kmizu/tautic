package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.Erasure

/** Calls functions of C with `tautic run`, a JAR and a native program. */
class ForeignSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val sources = Paths.get("src/test/resources/foreign")
  private val windows = System.getProperty("os.name").startsWith("Windows")
  private val sanitize = sys.env.get("TAUTIC_SANITIZE").contains("true")
  private val checks = "-DTAUT_CHECK" :: (if (sanitize)
    List("-fsanitize=address,undefined", "-fno-sanitize=alignment", "-fno-sanitize-recover=all") else Nil)

  private def check(body: String): Either[String, ElabEnv] =
    Elaborator.checkSource("F.taut", s"object F {\n  import Prelude.*\n  import Bytes.*\n  import Float.*\n  import Foreign.*\n$body\n}", ElabEnv(searchPaths = paths))
      .left.map(d => s"${d.code}: ${d.message}")

  /** Runs a program that can find the libraries in `libraries`. Returns its two outputs. */
  private def execute(libraries: Path, command: String*): (String, String) = {
    val builder = new ProcessBuilder(command*)
    val variable = if (windows) "PATH" else if (System.getProperty("os.name").startsWith("Mac")) "DYLD_LIBRARY_PATH" else "LD_LIBRARY_PATH"
    val old = Option(builder.environment.get(variable)).map(java.io.File.pathSeparator + _).getOrElse("")
    builder.environment.put(variable, libraries.toAbsolutePath.toString + old)
    val errors = Files.createTempFile("foreign", ".err")
    try {
      val p = builder.redirectError(errors.toFile).start()
      val out = new String(p.getInputStream.readAllBytes(), UTF_8)
      val exit = p.waitFor()
      val err = Files.readString(errors)
      assertEquals(exit, 0, out + err)
      (out.replace("\r\n", "\n"), err)
    } finally Files.deleteIfExists(errors)
  }
  private val jvm = Seq(Paths.get(System.getProperty("java.home"), "bin", "java").toString, "--enable-native-access=ALL-UNNAMED")

  private def withLibrary(body: Path => Unit): Unit = {
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) assert(LlvmCompiler.clang.isRight, "clang 15 is required")
    assume(LlvmCompiler.clang.isRight, "requires clang")
    val dir = Files.createTempDirectory("tautic-foreign").toAbsolutePath
    try {
      val lib = dir.resolve(System.mapLibraryName("tauttest"))
      val p = new ProcessBuilder((LlvmCompiler.clang.toOption.get ++ List("-shared", "-D_CRT_SECURE_NO_WARNINGS") ++ (if (windows) Nil else List("-fPIC")) ++
        List(sources.resolve("tauttest.c").toString, "-o", lib.toString))*).redirectErrorStream(true).start()
      val log = new String(p.getInputStream.readAllBytes(), UTF_8)
      assertEquals(p.waitFor(), 0, log)
      body(dir)
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  private def everywhere(dir: Path, name: String): List[(String, (String, String))] = {
    val file = sources.resolve(name)
    val jar = NativeCompiler.compile(file, paths, dir.resolve("app"), CompileBackend.Jvm).fold(e => fail(e), identity).outputPath
    val native = LlvmCompiler.compile(file, paths, dir.resolve("app"), Erasure.ExtractionOptions(), checks ++ List("-L", dir.toString), false, false)
      .fold(e => fail(e), identity).outputPath
    val cp = System.getProperty("java.class.path")
    List("run" -> execute(dir, jvm ++ Seq("-cp", cp, "tautic.Main", "run", file.toString)*),
      "jvm" -> execute(dir, jvm ++ Seq("-jar", jar.toString)*), "llvm" -> execute(dir, native.toString))
  }

  test("numbers, texts, bytes and pointers cross the border in all ways to run a program")(withLibrary { dir =>
    val expected = Files.readString(sources.resolve("Foreigners.out")).replace("\r\n", "\n")
    for ((name, (out, err)) <- everywhere(dir, "Foreigners.taut")) {
      assertEquals(out, expected, name)
      // What the program leaves open is closed at the end, the newest first.
      assertEquals(err, "+first +later -later -first -a ", name)
    }
  })

  test("only one thread at a time uses a pointer")(withLibrary { dir =>
    for ((name, (out, _)) <- everywhere(dir, "Crowd.taut")) assertEquals(out, "0 0 0 0\n", name)
  })

  test("SQLite keeps notes") {
    withLibrary { dir =>
      val file = Paths.get("examples/SqliteNotes.taut")
      val (exe, all) = LlvmCompiler.compile(file, paths, dir.resolve("notes"), Erasure.ExtractionOptions(), checks, false, false) match {
        case Left(log) => assume(!"(?i)cannot find|cannot open|not found|unable to find|could not open".r.findFirstIn(log).isDefined, "requires libsqlite3-dev"); fail(log)
        case Right(r) => (r.outputPath, "1: Buy milk\n2: It's 'quoted'; drop table note\n3: \u2615\nclosed\n")
      }
      assertEquals(execute(dir, exe.toString)._1, all)
      assertEquals(execute(dir, jvm ++ Seq("-cp", System.getProperty("java.class.path"), "tautic.Main", "run", file.toString)*)._1, all)
    }
  }

  test("a missing library or function is a failure of the call, and an error of the linker") {
    val dir = Files.createTempDirectory("tautic-foreign")
    val file = dir.resolve("Gone.taut")
    try {
      Files.writeString(file, """object Gone {
        |  import Prelude.*
        |  import Result.*
        |  import Foreign.*
        |  foreign "surely_not_there" def nothing(): Unit
        |  foreign "c" def surely_not_there(): CInt
        |  def reason[T](own r: Result[String, T]): String = { r match { case Result.Ok(_) => "ok"  case Result.Err(e) => e } }
        |  def main: AppIO[Unit] = {
        |    do {
        |      val a <- callC(nothing)
        |      printLine(reason(a))
        |      val b <- callC(surely_not_there)
        |      printLine(reason(b))
        |    }
        |  }
        |}""".stripMargin)
      val (out, _) = execute(dir, jvm ++ Seq("-cp", System.getProperty("java.class.path"), "tautic.Main", "run", file.toString)*)
      assertEquals(out, "missing\nmissing\n")
      if (LlvmCompiler.clang.isRight) {
        val message = LlvmCompiler.compile(file, paths, dir.resolve("gone"), Erasure.ExtractionOptions(), Nil, false, false).left.toOption.getOrElse("")
        assert(message.contains("needs -lsurely_not_there"), message)
      }
    } finally {
      val files = Files.list(dir)
      try files.forEach(p => Files.deleteIfExists(p)) finally files.close()
      Files.deleteIfExists(dir)
    }
  }

  test("a declaration becomes a definition without axioms") {
    check("""  foreign "m" type Plan closed by plan_free
      |  foreign "m" def cos(x: Float64): Float64
      |  foreign "m" def plan(borrow of: Option[Plan], size: CInt = 3, out made: Plan): CInt = "make_plan"
      |  def described[T](call: CCall[T]): String = { call.function }
      |  def turn: CCall[Float64] = { cos(1.0) }
      |  property written: described(plan(Option.None)) === "m make_plan i32 ?ptr:Plan:plan_free =i32:3 >ptr:Plan:plan_free" = by { refl }
      """.stripMargin).fold(e => fail(e), env => assert(env.kernelEnv.axioms.isEmpty))
  }

  test("declarations that do not fit C are rejected") {
    val invalid = List(
      """foreign sqlite3 def f(): CInt""" -> "Expected the name of a C library in quotes",
      """foreign "-lz" def f(): CInt""" -> "is not the name of a library",
      """foreign "z" def f(n: BigInt): CInt""" -> "Say which integer type",
      """foreign "z" def f(): BigUInt""" -> "Say which integer type",
      """foreign "z" def f(b: Bytes): CInt""" -> "C needs the length of bytes",
      """foreign "z" def f(b: List[CInt]): CInt""" -> "This type cannot be passed to C",
      """foreign "z" def f(n: Option[CInt]): CInt""" -> "Only an address can be NULL",
      """foreign "z" def f(p: CPointer): CInt""" -> "An address can only be a constant",
      """foreign "z" def f(): CPointer""" -> "Declare the pointer",
      """foreign "z" def f(r: Room[CInt]): CInt""" -> "'Room' is for 'out' parameters",
      """foreign "z" def f(): Sized[Bytes, CInt]""" -> "Say which function gives the length",
      """foreign "z" def f(): String sized by g""" -> "'sized by' needs a result of the type Sized",
      """foreign "z" def f(b: Sized[Bytes, String]): CInt""" -> "The length needs an integer type",
      """foreign "z" def f(n: CInt = "x"): CInt""" -> "Expected a whole number",
      """foreign "z" def f(n: CInt = 2147483648): CInt""" -> "does not fit",
      """foreign "z" def f(n: CSize = -1): CInt""" -> "does not fit",
      """foreign "z" def f(own n: CInt = 1): CInt""" -> "A parameter with a constant has no",
      """case class P(n: BigInt)
        |  foreign "z" def f(p: P): CInt""".stripMargin -> "is not a type of C",
      s"""foreign "z" def f(${(1 to 31).map(i => s"a$i: CInt").mkString(", ")}): CInt""" -> "at most 30 parameters")
    for ((source, why) <- invalid) {
      val found = check("  " + source).left.toOption.getOrElse(s"accepted: $source")
      assert(found.contains(why), s"$source\n$found")
    }
  }
}
