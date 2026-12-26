package tautic.runtime

import munit.FunSuite

final class ProgramsSuite extends FunSuite {
  /** The rules by which C and Java programs on Windows split their command line. */
  private def read(line: String): List[String] = {
    val all = List.newBuilder[String]
    var i = 0
    while (i < line.length) {
      val arg = StringBuilder()
      var inside = false
      while (i < line.length && (inside || line(i) != ' ')) {
        val slashes = line.drop(i).takeWhile(_ == '\\').length
        i += slashes
        if (i < line.length && line(i) == '"') {
          arg ++= "\\" * (slashes / 2)
          if (slashes % 2 == 1) arg += '"' else inside = !inside
          i += 1
        } else {
          arg ++= "\\" * slashes
          if (slashes == 0) { arg += line(i); i += 1 }
        }
      }
      all += arg.result()
      i += 1
    }
    all.result()
  }

  test("Windows programs read their arguments back unchanged") {
    val pieces = List("", "a", " ", "\\", "\"", "\\\\", "é")
    val args = for (a <- pieces; b <- pieces; c <- pieces; d <- pieces) yield a + b + c + d
    assertEquals(read(args.map(Programs.quoted).mkString(" ")), args)
    // Java changes nothing in an argument like these.
    for (arg <- args.map(Programs.quoted)) assert(!arg.exists(_ == ' ') || arg.length > 1 && arg.head == '"' && arg.last == '"', arg)
  }
}
