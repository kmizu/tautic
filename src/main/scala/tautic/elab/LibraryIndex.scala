package tautic.elab

import java.util.concurrent.atomic.AtomicReference
import tautic.platform.{Files, Path}

/** Finds the module of the standard library that a program did not import. Only errors use it, so it reads the text of the files
  * and does not check them.
  */
private[elab] object LibraryIndex {
  /** `methods` has the name of a type and what can follow a dot after its values. */
  private final case class Index(files: List[(Path, Long)], functions: Map[String, List[String]], methods: Map[(String, String), List[String]])
  private val cached = new AtomicReference(Index(Nil, Map.empty, Map.empty))

  private val method = """\s*@method\((\w+)(?:,\s*(\w+))?\)\s*""".r
  private val dataType = """  export (?:case class|enum) (\w+).*""".r
  private val function = """  export def (\w+)(?:\[[^(]*\])?\(?(.*)""".r
  private val parameter = """(?:(?:own|borrow|once) )?(\w+): (\w+)""".r

  private def read(files: List[(Path, Long)]): Index = {
    val found = for {
      (path, _) <- files
      module = path.getFileName.toString.stripSuffix(".taut")
      (notes, name, parameters) <- declarations(Files.readString(path).linesIterator)
    } yield {
      val types = parameter.findAllMatchIn(parameters).map(m => m.group(1) -> m.group(2)).toList
      val methods = (name -> null :: notes).flatMap { (short, value) =>
        (if (value == null) types.headOption else types.find(_._1 == value)).map(owner => (owner._2, short) -> module)
      }
      (name -> module, methods)
    }
    def grouped[K](pairs: List[(K, String)]): Map[K, List[String]] = pairs.groupMap(_._1)(_._2).view.mapValues(_.distinct).toMap
    Index(files, grouped(found.map(_._1)), grouped(found.flatMap(_._2)))
  }

  /** The functions and types of a file with the methods before each. */
  private def declarations(lines: Iterator[String]): List[(List[(String, String)], String, String)] =
    lines.foldLeft((List.empty[(String, String)], List.empty[(List[(String, String)], String, String)])) {
      case ((notes, done), method(name, value)) => ((name, value) :: notes, done)
      case ((_, done), dataType(name)) => (Nil, (Nil, name, "") :: done)
      case ((notes, done), function(name, parameters)) => (Nil, (notes, name, parameters) :: done)
      case (state, _) => state
    }._2.reverse

  private def index(env: ElabEnv): Option[Index] = env.importedFrom.get("Prelude").map { prelude =>
    val files = Files.sources(prelude.getParent)
    val known = cached.get
    if (known.files == files) known
    else {
      val fresh = read(files)
      cached.set(fresh)
      fresh
    }
  }

  private def hint(env: ElabEnv, name: String, modules: List[String]): Option[String] =
    modules.filterNot(env.loadedModules.contains) match {
      case Nil => None
      case missing => Some(s"Add ${missing.sorted.map(m => s"'import $m.*'").mkString(" or ")} for '$name'")
    }

  def functionHint(env: ElabEnv, name: String): Option[String] =
    index(env).flatMap(i => hint(env, name, i.functions.getOrElse(name, Nil)))

  def methodHint(env: ElabEnv, owner: Option[String], name: String): Option[String] =
    for { i <- index(env); ty <- owner; found <- hint(env, name, i.methods.getOrElse((ty, name), Nil)) } yield found
}
