package tautic.syntax

import tautic.platform.Path

/** The packages that the project of a checked file may use.
  *
  * The empty name stands for the project itself, whose names and those of the standard
  * library stay as written. A build has one version of each package.
  *
  * `outdated` says that the project needs another version of Tautic. No file of the project is checked then.
  */
final case class Packages(project: Option[Path], sources: Map[String, Path], uses: Map[String, Set[String]],
                          problem: Option[String] = None, outdated: Option[String] = None) {
  /** The package that owns a file, or the empty name. */
  def owner(file: Path): String =
    if (sources.isEmpty) ""
    else {
      val dirs = Iterator.iterate(file.toAbsolutePath.normalize().getParent)(_.getParent).takeWhile(_ != null).take(64).toList
      sources.iterator.collect { case (name, dir) if dirs.contains(dir) => (dirs.indexOf(dir), name) }.minOption.fold("")(_._2)
    }

  /** Where a file of `owner` looks for modules. A package never sees modules of the project that uses it. */
  def directories(owner: String, paths: List[Path]): List[Path] =
    if (owner.isEmpty) paths
    else sources(owner) :: paths.filterNot(p => project.exists(root => Packages.inside(p, root)) && !p.toString.endsWith("stdlib"))
}

object Packages {
  val none: Packages = Packages(None, Map.empty, Map.empty)

  private def inside(path: Path, root: Path): Boolean =
    path == root || path.toString.startsWith(root.toString.stripSuffix("/").stripSuffix("\\") + (if (root.toString.contains('\\')) "\\" else "/"))

  /** Lowercase, so that `csvkit.Table` differs from a selected name such as `List.map`. */
  def validName(name: String): Boolean = name.matches("[a-z][a-z0-9_]*") && name.length <= 64

  /** `csvkit.Table` as a package and a module. */
  def split(module: String): Option[(String, String)] = module.indexOf('.') match {
    case -1 => None
    case i => Some((module.take(i), module.drop(i + 1)))
  }

  def key(owner: String, module: String): String = if (owner.isEmpty) module else s"$owner.$module"
}
