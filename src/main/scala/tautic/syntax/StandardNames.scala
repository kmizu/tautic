package tautic.syntax

import tautic.platform.{Files, Path}
import scala.util.control.NonFatal

/** The public names of all modules in the standard library, whether a program imports them or not.
  *
  * A project may declare the same names. It then gets other global names, which do not depend on
  * the modules that happen to be loaded.
  */
private[syntax] final case class StandardNames(directory: Path, names: Set[String]) {
  private lazy val modules: Set[String] = Files.sources(directory).map((p, _) => SurfaceModules.stem(p.toString)).toSet

  /** The spellings before a rename, with the present names. They still work outside the library, with the warning `W002`. */
  lazy val former: Map[String, String] = names.iterator.flatMap(n => StandardNames.before(n).map(_ -> n)).toMap -- names
  lazy val formerModules: Map[String, String] = modules.iterator.flatMap(n => StandardNames.before(n).map(_ -> n)).toMap -- modules

  /** The name of a project's module in the whole build. The library's module of the same name stays available to the library. */
  def module(name: String): String = if (modules(name)) LocalNames.owned(name) else name
}

private[syntax] object StandardNames {
  /** `BigUInt` was called `Nat` up to version 0.1.12, also inside the names of functions. */
  private def before(name: String): Option[String] =
    Option(name.replace("BigUInt", "Nat").replace("bigUInt", "nat")).filter(_ != name)

  /** The types behind literals, `if`, `===` and the logical operators. A module that declares one
    * replaces that part of the library, so all its names are used as written.
    */
  val Core: Set[String] = Set("Bool", "BigUInt", "List", "Eq", "And", "Or", "Not", "True", "False", "Exists", "Subset", "Pair", "Unit")

  /** `run` and `serve-web` look for these, so they keep their names. */
  private val Entries = Set("main", "app", "webApp")

  /** The library changes only while someone develops it, so the listing with its times is the key. */
  @volatile private var latest: Option[(List[(Path, Long)], StandardNames)] = None

  /** The library that the search paths reach first. In a browser it is in `sources`. */
  def of(dirs: List[Path], sources: Map[Path, String], cache: Path): Option[StandardNames] =
    SurfaceModules.find(dirs, "Prelude", sources).flatMap { prelude =>
      val directory = prelude.getParent
      try {
        val saved = Files.sources(directory)
        val files = if (saved.nonEmpty) saved
                    else sources.iterator.collect { case (p, text) if p.getParent == directory => p -> text.length.toLong }.toList.sortBy(_._1.toString)
        latest.filter(_._1 == files).map(_._2).orElse {
          val names = InterfaceCache.names(files, cache) {
            files.flatMap((f, _) => SurfaceHeader.extract(f.toString, if (saved.nonEmpty) Files.readString(f) else sources(f)).toOption)
              .flatMap(_.declarations).toSet -- Entries
          }
          val found = StandardNames(directory, names)
          latest = Some(files -> found)
          Some(found)
        }
      } catch { case NonFatal(_) => None }
    }
}
