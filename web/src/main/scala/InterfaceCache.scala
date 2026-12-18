package tautic.syntax

import tautic.platform.Path
import tautic.util.Diagnostic

private object InterfaceCache {
  def header(path: Path, text: String, cache: Path): Either[Diagnostic, ModuleHeader] =
    SurfaceHeader.extract(path.toString, text)
  def publish(path: Path, text: String, h: ModuleHeader, cache: Path): Unit = ()
}
