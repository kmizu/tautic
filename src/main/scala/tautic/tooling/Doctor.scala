package tautic.tooling

import java.nio.file.Path
import scala.util.control.NonFatal
import tautic.backend.NativeCompiler
import tautic.elab.{ElabEnv, Elaborator}
import tautic.syntax.SurfaceModules
import tautic.util.Json

object Doctor {
  final case class Check(name: String, passed: Boolean, required: Boolean, detail: String) {
    def json: Json = Json.obj("name" -> Json.Str(name), "passed" -> Json.Bool(passed),
      "required" -> Json.Bool(required), "detail" -> Json.Str(detail))
  }

  final case class Report(checks: List[Check]) {
    def ok: Boolean = checks.forall(c => !c.required || c.passed)
    def json: Json = Json.obj("version" -> Json.Str(tautic.Main.Version), "ok" -> Json.Bool(ok),
      "checks" -> Json.Arr(checks.map(_.json)))
    def text: String = (s"Tautic ${tautic.Main.Version}" :: checks.map { c =>
      val status = if (c.passed) "OK" else if (c.required) "FAIL" else "OPTIONAL"
      s"[$status] ${c.name}: ${c.detail}"
    }).mkString("\n")
  }

  def inspect(paths: List[Path], configured: Option[Path], requireNative: Boolean): Report =
    evaluate(paths, configured, requireNative, NativeCompiler.detectCCompiler())

  private[tooling] def evaluate(paths: List[Path], configured: Option[Path], requireNative: Boolean,
                               compiler: Option[List[String]]): Report = {
    val runtime = Runtime.version()
    val supported = runtime.feature() >= 25
    val java = Check("java", supported, true,
      s"$runtime (${sys.props("java.home")})" + (if (supported) "" else " — install JDK 25"))
    // Report an invalid explicit location even when the checkout also provides a fallback.
    val candidates = configured.fold(paths)(p => List(p))
    val prelude = SurfaceModules.find(candidates, "Prelude") match {
      case None =>
        val where = configured.fold("on the search path")(p => s"under $p")
        Check("stdlib", false, true, s"Missing Prelude.taut $where. Set --stdlib or TAUTIC_STDLIB.")
      case Some(path) =>
        try Elaborator.checkFile(path, ElabEnv(searchPaths = paths)) match {
          case Left(d) => Check("stdlib", false, true, s"$path — ${d.code}: ${d.message}")
          case Right(env) =>
            val missing = List("True", "False", "Bool", "Unit").filterNot(env.kernelEnv.inductives.contains)
            Check("stdlib", missing.isEmpty, true, if (missing.isEmpty) path.toString
              else s"$path — missing Prelude types: ${missing.mkString(", ")}")
        } catch {
          case NonFatal(e) => Check("stdlib", false, true, s"$path — ${e.getMessage}")
        }
    }
    val native = Check("native", compiler.isDefined, requireNative,
      compiler.fold("No C compiler detected. Run `tautic toolchain install`, or install clang, gcc or zig.")(_.mkString(" ")))
    Report(List(java, prelude, native))
  }
}
