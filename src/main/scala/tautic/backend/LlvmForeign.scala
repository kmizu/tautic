package tautic.backend

import scala.collection.mutable

/** The C functions that a program calls. The runtime finds each one in a table by its name and by the way
  * its values are passed, see `foreign.c`. */
private[backend] final class LlvmForeign {
  private val functions = mutable.LinkedHashSet.empty[(String, String)]
  private val libraries = mutable.LinkedHashSet.empty[String]

  /** What the linker needs. The standard library of C and its mathematics are always there. */
  def flags(windows: Boolean): List[String] =
    libraries.toList.filterNot(l => l == "c" || l == "m" && windows).map("-l" + _)

  private def abi(of: String): Char = of match {
    case "i32" | "u32" => 'w'
    case "i64" | "u64" | "size" => 'l'
    case "long" | "ulong" => if (System.getProperty("os.name", "").toLowerCase.contains("win")) 'w' else 'l'
    case "f64" => 'd'
    case _ => 'p'
  }

  /** Adds the functions of a signature of `Foreign.scala`. */
  def add(signature: String): Unit = signature.split(' ').toList match {
    case library :: symbol :: result :: params =>
      libraries += library
      val passed = params.map(_.stripPrefix("?").stripPrefix("own:")).flatMap { p =>
        if (p.startsWith(">")) "p"
        else if (p.startsWith("=")) abi(p.drop(1).takeWhile(_ != ':')).toString
        else if (p.startsWith("room:")) "pp"
        else if (p.startsWith("sized:")) s"p${abi(p.split(':').last)}"
        else abi(p).toString
      }.mkString
      val returned = result.stripPrefix("?")
      functions += symbol -> ((if (returned == "void") 'v' else abi(returned)).toString + passed)
      returned.split(':') match {
        case Array("sized", _, length, sizer) => functions += sizer -> s"${abi(length)}$passed"
        case _ => ()
      }
      (result :: params).map(_.dropWhile(">?".contains(_)).stripPrefix("own:").split(':')).foreach {
        case Array("ptr", _, closer) if closer != "-" => functions += closer -> "vp"
        case _ => ()
      }
    case _ => ()
  }

  private def llvm(c: Char): String = c match { case 'w' => "i32"; case 'l' => "i64"; case 'd' => "double"; case 'p' => "ptr"; case 'v' => "void" }

  /** The table and what it needs. `module` is the rest of the program, which may declare some functions itself. */
  def emit(module: String): String = {
    val out = new StringBuilder
    val entries = functions.toList.zipWithIndex.map { case ((name, passed), i) =>
      val types = passed.tail.map(llvm).toList
      val key = s"$name:$passed"
      if (functions.find(_._1 == name).exists(_._2 == passed) && !module.linesIterator.exists(l => (l.startsWith("declare ") || l.startsWith("define ")) && l.contains(s"@$name(")))
        out ++= s"declare ${llvm(passed.head)} @$name(${types.mkString(", ")})\n"
      out ++= s"@foreign_name_$i = internal constant [${key.length + 1} x i8] c\"$key\\00\"\n"
      out ++= s"define internal void @foreign_$i(ptr %s) {\n"
      types.zipWithIndex.foreach { (t, k) => out ++= s"  %a$k = getelementptr i64, ptr %s, i64 ${k + 1}\n  %v$k = load $t, ptr %a$k, align 8\n" }
      val call = s"call ${llvm(passed.head)} @$name(${types.zipWithIndex.map((t, k) => s"$t %v$k").mkString(", ")})"
      out ++= (if (passed.head == 'v') s"  $call\n" else s"  %r = $call\n  store ${llvm(passed.head)} %r, ptr %s, align 8\n")
      out ++= "  ret void\n}\n"
      s"{ ptr, ptr } { ptr @foreign_name_$i, ptr @foreign_$i }"
    }
    out ++= s"@taut_foreign_table = constant [${entries.size} x { ptr, ptr }] [${entries.mkString(", ")}]\n"
    out ++= s"@taut_foreign_count = constant i32 ${entries.size}\n"
    out.result()
  }
}
