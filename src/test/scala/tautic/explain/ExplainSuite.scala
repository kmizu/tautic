package tautic.explain

import java.nio.file.Path
import tautic.lsp.LspServer
import tautic.util.Json

class ExplainSuite extends munit.FunSuite {
  private val stdlib = List(Path.of("stdlib").toAbsolutePath)
  private val overlaps =
    """import Prelude.*
      |def overlaps(aStart: BigInt, aEnd: BigInt, bStart: BigInt, bEnd: BigInt): Bool = {
      |  aStart < bEnd && bStart < aEnd
      |}
      |""".stripMargin
  private val params = "aStart: BigInt, aEnd: BigInt, bStart: BigInt, bEnd: BigInt, validA: aStart < aEnd, validB: bStart < bEnd"
  private val noDoubleBooking =
    s"""property noDoubleBooking($params, free: overlaps(aStart, aEnd, bStart, bEnd) === false
       |): (aEnd <= bStart || bEnd <= aStart) === true = by {
       |  simp in free
       |  by_cases(aEnd <= bStart, before)
       |  refl
       |  by_cases(aStart < bEnd, c)
       |  rewrite(c) in free
       |  omega
       |  omega
       |}
       |""".stripMargin
  private def backToBack(name: String, before: String) =
    s"property $name($params, before: $before): overlaps(aStart, aEnd, bStart, bEnd) === false = verify\n"

  private def explain(text: String) = Explain.of("Meeting.taut", text, stdlib).getOrElse(fail("no report"))
  private def gaps(text: String) = explain(text).functions.flatMap(_.gaps.map(_.change))

  test("a property that is always true for a refusing function has that gap") {
    val report = explain("// 会議の例\n" + overlaps + noDoubleBooking)
    assertEquals(report.functions.flatMap(_.gaps).head.change, "がいつも true を返しても")
    assert(report.short.contains("の答えは false。変えると true"), report.short)
  }

  test("a gap closes when the missing property is written") {
    val one = overlaps + noDoubleBooking + backToBack("after", "aEnd <= bStart")
    assertEquals(gaps(one), List("has `bStart < aEnd` in place of `(aStart < bEnd) && (bStart < aEnd)`"))
    val report = explain(one + backToBack("earlier", "bEnd <= aStart"))
    assertEquals(report.short, "")
    assert(report.functions.head.tried > 0 && report.functions.head.unknown == 0, report.functions.toString)
  }

  test("a statement is read by fixed rules, with an input that meets its conditions") {
    val p = explain(overlaps + noDoubleBooking).properties.head
    assertEquals(p.sentence,
      "Whenever aStart < aEnd, bStart < bEnd, overlaps(aStart, aEnd, bStart, bEnd) is false: aEnd ≤ bStart or bEnd ≤ aStart")
    assert(p.example.exists(_.map(_._1) == List("aStart", "aEnd", "bStart", "bEnd")), p.example.toString)
  }

  test("conditions that no input meets are pointed out") {
    val report = explain("import Prelude.*\nproperty never(x: BigInt, a: x < 0z, b: 0z < x): x === 7z = verify\n")
    assert(report.property("never").exists(_.contains("Found no input")), report.toString)
  }

  test("a counterexample is put into words") {
    val text = "// あ\nimport Prelude.*\nproperty p(x: BigInt, a: 0z < x): (5z < x) === true = verify\n"
    assertEquals(Explain.refuted("P.taut", text, stdlib, text.indexOf("verify"), List("x" -> "1z")),
      Some("0 < 1 なのに、「5 < 1」が成り立ちません"))
  }

  test("the editor shows the statement, the gap and the course of the proof") {
    val server = new LspServer(stdlib)
    val uri = "untitled:Meeting.taut"
    val text = overlaps + noDoubleBooking
    server.handleMessage(Json.obj("method" -> Json.Str("initialize"), "id" -> Json.Num(1), "params" -> Json.obj()))
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj(
      "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(1), "text" -> Json.Str(text)))))
    val (out, _) = server.handleMessage(Json.obj("method" -> Json.Str("textDocument/hover"), "id" -> Json.Num(2), "params" -> Json.obj(
      "textDocument" -> Json.obj("uri" -> Json.Str(uri)),
      "position" -> Json.obj("line" -> Json.Num(4), "character" -> Json.Num(12)))))
    val shown = out.head.field("result").flatMap(_.field("contents")).flatMap(_.field("value")).flatMap(_.asString).getOrElse("")
    assert(shown.startsWith("**Whenever"), shown)
    assert(shown.contains("overlaps always returns true"), shown)
    assert(shown.contains(
      """- split on whether aEnd ≤ bStart
        |  - yes: holds by computation
        |  - no: split on whether aStart < bEnd
        |    - yes: holds by arithmetic
        |    - no: holds by arithmetic""".stripMargin), shown)
  }
}
