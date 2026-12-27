package tautic.platform

/** Virtual paths in the worker. Only editor buffers and bundled sources exist. */
final case class Path private (value: String) {
  override def toString: String = value
  def toAbsolutePath: Path = this
  def normalize(): Path = this
  def getParent: Path = Path.of(value.take(value.lastIndexOf('/')))
  def getFileName: Path = new Path(value.drop(value.lastIndexOf('/') + 1))
  def resolve(child: String): Path = Path.of(value, child)
}
object Path {
  def of(first: String, more: String*): Path =
    Path((first +: more).flatMap(_.split('/')).filterNot(s => s.isEmpty || s == ".").mkString("/", "/", ""))
}
object Files {
  def exists(path: Path): Boolean = false
  def isRegularFile(path: Path): Boolean = false
  def sources(directory: Path): List[(Path, Long)] = Nil
  def readString(path: Path): String = throw new IllegalArgumentException(s"Unknown source $path")
}
object ProjectPackages {
  def of(file: Option[Path]): tautic.syntax.Packages = tautic.syntax.Packages.none
}
