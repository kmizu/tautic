package tautic.ai

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*
import munit.FunSuite
import tautic.util.Json

/** The pages teach by example, so every example has to be accepted as it stands. */
class GuideSuite extends FunSuite {
  private val skill = Path.of("plugins/tautic/skills/tautic")
  private val tools = new AgentTools(Some(Path.of("stdlib")))

  for ((topic, _) <- Guide.topics) test(s"the examples of the $topic page are accepted") {
    val page = Guide.page(topic).fold(fail(_), identity)
    for (example <- "(?s)```tautic\n(.*?)```".r.findAllMatchIn(page).map(_.group(1))) {
      val answer = tools.call("check", Json.obj("source" -> Json.Str(example))).get
      assert(answer.text.startsWith("OK: verified without axioms"), s"${answer.text}\n$example")
      assert(!answer.text.contains("Not proved to terminate"), answer.text)
    }
  }

  test("every page has a topic, stays short and is named by the skill") {
    val pages = Files.list(skill.resolve("references")).iterator.asScala.map(_.getFileName.toString.stripSuffix(".md")).toSet
    assertEquals(pages, Guide.topics.map(_._1).toSet)
    val overview = Files.readString(skill.resolve("SKILL.md"))
    for (topic <- pages) {
      assert(Guide.page(topic).exists(_.length < 6500), s"$topic is too long to read in one go")
      assert(overview.contains(s"references/$topic.md"), topic)
    }
  }

  test("an unknown topic names the known ones") {
    assert(Guide.page("../plugin").left.exists(_.contains("language, proofs")))
  }
}
