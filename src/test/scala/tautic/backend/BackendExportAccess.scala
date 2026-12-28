package tautic.backend

import java.nio.file.Path
import tautic.extract.ExtractedModule
import tautic.own.OwnedDef
import tautic.util.{Positions, Span}

/** The output of the code generators for [[tautic.own.BackendExport]]. A message after `!` says why there is none. */
object BackendExportAccess {
  private def attempt(body: => String): String =
    try body catch {
      case e: LlvmEmitter.Unsupported => s"!${e.getMessage}"
      case e: IllegalArgumentException => s"!${e.getMessage}"
      case scala.util.control.NonFatal(e) => "!failed"
    }

  /** One character for each byte. */
  def wasm(module: ExtractedModule): String = attempt(new String(WasmEmitter.emit(module), java.nio.charset.StandardCharsets.ISO_8859_1))

  def requests(module: ExtractedModule): String = NativeCompiler.usesRequests(module).toString

  def llvm(module: ExtractedModule, defs: List[OwnedDef], site: String => Option[Span], positions: Positions, path: Path,
           debug: Boolean, narrow: Boolean, fast: Set[String]): String = attempt {
    val info = Option.when(debug)(new LlvmDebug(module, positions, site, path))
    val emitter = new LlvmEmitter(module, defs, site, info, narrow, fast)
    val ir = emitter.emit()
    ir + "; " + emitter.foreign.flags(false).mkString(" ")
  }
}
