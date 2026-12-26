package tautic.tooling

import java.nio.file.{Files, Path}
import scala.util.control.NonFatal
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.KernelEnv
import tautic.runtime.{RuntimeHost, Runner}
import tautic.runtime.HostOps.Reply
import tautic.util.Json

/** Each scenario gets a fresh world. Only the checked definitions are shared. */
object AppTests {
  case class Result(name: String, errors: List[String]) {
    def json: Json = Json.obj("name" -> Json.Str(name), "ok" -> Json.Bool(errors.isEmpty),
      "errors" -> Json.Arr(errors.map(Json.Str.apply)))
  }

  private case class Scenario(name: String, args: List[String], stdin: List[String],
    initial: Map[String, String], denied: Set[String], stdout: String, expected: Option[Map[String, String]]) {

    def run(kernel: KernelEnv): Result = {
      val input = stdin.iterator
      val output = new StringBuilder
      var files = initial
      def write(path: String, text: String): Boolean = {
        if (denied(path)) false
        else {
          files = files.updated(path, text)
          true
        }
      }
      val host = RuntimeHost(args, () => input.nextOption().getOrElse(""),
        s => output.append(s), s => output.append(s).append('\n'), p => files.get(p), write,
        readInput = () => input.nextOption(),
        request = {
          case ("PrintError", _) => Reply.of()
          case ("SetExitCode", List(code: String)) => Reply.when(code.toIntOption.exists(n => n >= 0 && n <= 255))
          case ("AppendFile", List(p: String, text: String)) => Reply.when(write(p, files.getOrElse(p, "") + text))
          case _ => Reply.failed("unavailable")
        })
      val errors = List.newBuilder[String]
      Runner.runEnv(kernel, host, appOnly = true) match {
        case Left(err) => errors += err
        case Right(_) =>
          if (output.result() != stdout)
            errors += s"stdout expected ${Json.Str(stdout).compact}, got ${Json.Str(output.result()).compact}"
          expected.foreach { wanted =>
            (wanted.keySet ++ files.keySet).toList.sorted.foreach { key =>
              def show(m: Map[String, String]) = m.get(key).map(s => Json.Str(s).compact).getOrElse("<absent>")
              if (wanted.get(key) != files.get(key))
                errors += s"file ${Json.Str(key).compact} expected ${show(wanted)}, got ${show(files)}"
            }
          }
      }
      Result(name, errors.result())
    }
  }

  private def decode(data: Json): List[Scenario] = {
    def invalid(msg: String): Nothing = throw new IllegalArgumentException(msg)
    def fields(j: Json, where: String): Map[String, Json] = j match {
      case Json.Obj(xs) if xs.toMap.size == xs.size => xs.toMap
      case Json.Obj(_) => invalid(s"$where has duplicate keys")
      case _ => invalid(s"$where must be an object")
    }
    val items = data match {
      case Json.Arr(xs) if xs.nonEmpty => xs
      case _ => invalid("Expected a non-empty array of test cases")
    }
    val keys = Set("name", "args", "stdin", "files", "denyWrites", "stdout", "expectFiles")
    val cases = items.zipWithIndex.map { (item, index) =>
      val at = s"Case ${index + 1}"
      val obj = fields(item, at)
      (obj.keySet -- keys).foreach(k => invalid(s"$at unknown field '$k'"))
      def str(key: String, j: Json): String = j match {
        case Json.Str(s) => s
        case _ => invalid(s"$at requires a string for '$key'")
      }
      def strings(key: String) = obj.getOrElse(key, Json.Arr(Nil)) match {
        case Json.Arr(xs) => xs.map(str(key, _))
        case _ => invalid(s"$at '$key' must be a string array")
      }
      def files(key: String) = obj.get(key).map(j =>
        fields(j, s"$at $key").map((p, v) => p -> str(key, v)))
      val name = str("name", obj.getOrElse("name", Json.Null))
      if (name.trim.isEmpty) invalid(s"$at needs a name")
      Scenario(name, strings("args"), strings("stdin"), files("files").getOrElse(Map.empty),
        strings("denyWrites").toSet, str("stdout", obj.getOrElse("stdout", Json.Null)), files("expectFiles"))
    }
    if (cases.map(_.name).distinct.size != cases.size) invalid("Duplicate test names")
    cases
  }

  def run(file: Path, paths: List[Path], strict: Boolean, total: Boolean, classical: Boolean = false): Either[String, List[Result]] = {
    val suite = file.resolveSibling(file.getFileName.toString.stripSuffix(".taut") + ".test.json")
    try {
      if (!Files.isRegularFile(suite)) Left(s"Missing test cases: $suite")
      else Json.parse(Files.readString(suite)).left.map(e => s"$suite: $e").flatMap { data =>
        val tests = decode(data)
        ProofStore.reuse(ElabEnv(searchPaths = paths), strict)(Elaborator.checkFile(file, _)) match {
          case Left(d) => Left(d.formatHuman(Some(Files.readString(file))))
          case Right(env) =>
            val kernel = env.kernelEnv
            val rejected = tautic.elab.AxiomPolicy.rejected(kernel, strict, classical)
            if (rejected.nonEmpty) Left("Strict test rejected axioms: " + rejected.mkString(", "))
            else if (total && kernel.allPartialDefs.nonEmpty) Left("Total test rejected partial definitions: " + kernel.allPartialDefs.mkString(", "))
            else Right(tests.map(_.run(kernel)))
        }
      }
    } catch {
      case NonFatal(e) => Left(s"$suite: ${e.getMessage}")
    }
  }
}
