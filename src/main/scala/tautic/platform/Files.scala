package tautic.platform

type Path = java.nio.file.Path
object Path {
  def of(first: String, more: String*): Path = java.nio.file.Path.of(first, more*)
}
object Files {
  def readString(path: Path): String = java.nio.file.Files.readString(path)
  def exists(path: Path): Boolean = java.nio.file.Files.exists(path)
  def isRegularFile(path: Path): Boolean = java.nio.file.Files.isRegularFile(path)
  /** The Tautic files directly in a directory, with the times of their last change. */
  def sources(directory: Path): List[(Path, Long)] =
    Option(directory.toFile.listFiles((_, n) => n.endsWith(".taut"))).toList.flatten.sortBy(_.getName).map(f => f.toPath -> f.lastModified)
}
