package tautic.ai

import java.nio.charset.StandardCharsets.UTF_8

/** Short language pages for AI agents. The sources are the references of the `tautic` skill. */
object Guide {
  val topics: List[(String, String)] = List(
    "language" -> "syntax, types, imports and the mistakes to avoid. Read this first",
    "proofs" -> "properties, tactics by goal shape, induction, contracts",
    "programs" -> "console and file programs, tests, JSON, state machines, building",
    "services" -> "HTTP, TCP, PostgreSQL, SQLite and C libraries",
    "ownership" -> "rules for native code without a garbage collector",
    "errors" -> "error codes with their usual fix")

  def page(topic: String): Either[String, String] = {
    val known = topics.exists(_._1 == topic)
    Option.when(known)(getClass.getResourceAsStream(s"/guide/$topic.md")).filter(_ != null) match {
      case Some(in) => try Right(new String(in.readAllBytes(), UTF_8).trim) finally in.close()
      case None => Left(s"Unknown topic '$topic'. Topics: ${topics.map(_._1).mkString(", ")}")
    }
  }
}
