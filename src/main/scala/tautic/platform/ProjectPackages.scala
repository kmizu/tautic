package tautic.platform

import tautic.syntax.Packages

/** Finds the packages of the project that a file belongs to. The browser has its own version. */
object ProjectPackages {
  def of(file: Option[Path]): Packages = file.fold(Packages.none)(tautic.tooling.PackageStore.of)
}
