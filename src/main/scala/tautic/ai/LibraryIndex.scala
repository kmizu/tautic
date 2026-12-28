package tautic.ai

import java.nio.file.{Files, Path}
import scala.collection.mutable
import scala.jdk.CollectionConverters.*
import scala.util.Using
import tautic.syntax.SurfaceModules

/** Declarations of the modules on the search path, as written in the source.
  * Only parsing is needed, so a search does not check any proof.
  */
private[ai] final class LibraryIndex {
  import LibraryIndex.*

  private val cache = mutable.Map.empty[Path, (String, List[Entry])]

  def modules(paths: List[Path]): List[(String, List[Entry])] = {
    // The first directory wins, as it does for `import`.
    val files = mutable.LinkedHashMap.empty[String, Path]
    for {
      dir <- paths.map(_.toAbsolutePath.normalize()).distinct if Files.isDirectory(dir)
      file <- Using.resource(Files.list(dir))(_.iterator.asScala.toList).sorted
      name = file.getFileName.toString if name.endsWith(".taut") && Files.isRegularFile(file)
    } files.getOrElseUpdate(name.stripSuffix(".taut"), file)
    (BuiltIn -> builtins) :: files.toList.sortBy(_._1).map((name, file) => name -> entries(file, paths))
  }

  private def entries(file: Path, paths: List[Path]): List[Entry] = {
    val source = Files.readString(file)
    cache.get(file) match {
      case Some((`source`, found)) => found
      case _ =>
        val module = file.getFileName.toString.stripSuffix(".taut")
        // A file under edit may not parse. It has nothing to offer until it does.
        val found = SurfaceModules.fromFile(file, paths).fold(_ => Nil, _.signatures.map((n, text, proved) => Entry(module, n, text, proved)))
        cache(file) = (source, found)
        found
    }
  }
}

private[ai] object LibraryIndex {
  /** The module name of the primitive operations. */
  val BuiltIn = "built in"

  private val builtins = SpecRetriever.builtins.filter(_._2 != "Type").map((name, ty) => Entry(BuiltIn, name, s"$name: $ty", false))

  final case class Entry(module: String, name: String, signature: String, isProperty: Boolean)

  /** Entries that contain every word of the query, with matching names first. */
  def matching(entries: List[Entry], query: String): List[Entry] = {
    val words = query.toLowerCase.split("\\s+").toList.filter(_.nonEmpty)
    def rank(e: Entry): Option[Int] = {
      val name = e.name.toLowerCase
      val all = s"${e.module} ${e.signature}".toLowerCase
      if (!words.forall(all.contains)) None
      else if (words.contains(name)) Some(0)
      else if (words.forall(name.contains)) Some(1)
      else if (words.exists(name.contains)) Some(2)
      else Some(3)
    }
    entries.flatMap(e => rank(e).map(_ -> e)).sortBy((r, e) => (r, e.signature.length)).map(_._2)
  }
}
