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
    assertEquals(report.short.linesIterator.toList.init, List(
      "⚠ overlaps を間違えても、今の property では気づけないことがあります",
      "  A: 1〜3、B: 3〜9",
      "  今の答え: false",
      "  これが「true」に変わっても、証明は通ってしまいます"))
  }

  test("a gap closes when the missing property is written") {
    val one = overlaps + noDoubleBooking + backToBack("after", "aEnd <= bStart")
    assertEquals(gaps(one), List(
      "has `bStart < aEnd` in place of `(aStart < bEnd) && (bStart < aEnd)`",
      "has `aStart ≤ bEnd` in place of `aStart < bEnd`"))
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

  test("Japanese uses the question that the author wrote above the function") {
    val text = overlaps.replace("def overlaps", "// 会議 A と B の時間が重なるか\ndef overlaps") + noDoubleBooking
    val report = explain(text)
    assert(report.short.contains("今の答え: 重ならない\n  これが「重なる」に変わっても"), report.short)
    assertEquals(report.properties.head.sentence,
      "「重ならない」と答えるのは、片方が終わってから、もう片方が始まるときだけ。\n（始まりは、終わりより前とします）")
    val values = List("aStart" -> "0z", "aEnd" -> "5z", "bStart" -> "1z", "bEnd" -> "2z")
    assertEquals(Explain.refuted("M.taut", text, stdlib, text.indexOf("simp in"), values), Some(
      "❌ overlaps の答えが property と合いません\n  A: 0〜5、B: 1〜2\n  今の答え: 重ならない\n  property どおりの答え: 重なる"))
  }

  test("a file that is one object is reported like any other, without its directives") {
    val text = "object Meeting {\n" + overlaps + noDoubleBooking + "#axioms noDoubleBooking\n}\n"
    val checked = new Explain.Checked
    val env = tautic.elab.Elaborator.checkSource("Meeting.taut", text,
      tautic.elab.ElabEnv(searchPaths = stdlib, onImports = checked.hook)).fold(e => fail(e.message), identity)
    assertEquals(checked.report(text, env).toList.flatMap(_.functions).map(_.gaps.size), List(6))
  }

  test("a finished check is enough for the report") {
    val text = overlaps + noDoubleBooking
    val checked = new Explain.Checked
    val env = tautic.elab.Elaborator.checkSource("Meeting.taut", text,
      tautic.elab.ElabEnv(searchPaths = stdlib, onImports = checked.hook)).fold(e => fail(e.message), identity)
    assertEquals(checked.report(text, env), Some(explain(text)))
  }

  test("a verb is negated only if its form is certain") {
    val sure = List("重なる" -> "重ならない", "含まれる" -> "含まれない", "見る" -> "見ない", "入る" -> "入らない", "使う" -> "使わない",
      "空いている" -> "空いていない", "予約できる" -> "予約できない", "一致する" -> "一致しない", "足りる" -> "足りない", "読む" -> "読まない")
    sure.foreach((verb, no) => assertEquals(Japanese.negated(verb), Some(no)))
    List("かえる", "有効", "済んだ", "終わりました", "ない", "いる").foreach(v => assertEquals(Japanese.negated(v), None, v))
    assertEquals(Japanese.answer("この券は有効か", false), "いいえ")
  }

  test("a counterexample is put into words") {
    val text = "// あ\nimport Prelude.*\nproperty p(x: BigInt, a: 0z < x): (5z < x) === true = verify\n"
    assertEquals(Explain.refuted("P.taut", text, stdlib, text.indexOf("verify"), List("x" -> "1z")),
      Some("❌ property が成り立ちません\n  x: 1\n  成り立たないこと: 5 が x より小さい"))
  }

  test("the editor shows the statement, the gap and the course of the proof") {
    val server = new LspServer(stdlib)
    val uri = "untitled:Meeting.taut"
    val text = overlaps + noDoubleBooking
    server.handleMessage(Json.obj("method" -> Json.Str("initialize"), "id" -> Json.Num(1), "params" -> Json.obj()))
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj(
      "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(1), "text" -> Json.Str(text)))))
    def hover() = {
      val (out, _) = server.handleMessage(Json.obj("method" -> Json.Str("textDocument/hover"), "id" -> Json.Num(2), "params" -> Json.obj(
        "textDocument" -> Json.obj("uri" -> Json.Str(uri)),
        "position" -> Json.obj("line" -> Json.Num(4), "character" -> Json.Num(12)))))
      out.head.field("result").flatMap(_.field("contents")).flatMap(_.field("value")).flatMap(_.asString).getOrElse("")
    }
    val first = hover()
    assert(first.startsWith("**Whenever") && first.contains("Looking for mistakes"), first)
    val end = System.currentTimeMillis + 20000
    while (hover().contains("Looking for mistakes") && System.currentTimeMillis < end) Thread.sleep(50)
    val shown = hover()
    assert(shown.startsWith("**Whenever"), shown)
    assert(shown.contains("overlaps always returns true"), shown)
    assert(shown.contains(
      """- if aEnd ≤ bStart: holds by computation
        |- otherwise
        |  - if aStart < bEnd: holds by arithmetic
        |  - otherwise: holds by arithmetic""".stripMargin.replace("\r\n", "\n")), shown)
  }
}
