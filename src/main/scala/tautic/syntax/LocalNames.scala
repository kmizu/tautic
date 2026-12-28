package tautic.syntax

import tautic.util.Diagnostic

/** Names that one file spells differently from the global environment.
  *
  * A declaration without `export` in an imported file, and each declaration of a dependency, gets a global name that no
  * source text can spell. Other files neither collide with it nor see it unless they import it.
  *
  * @param pkg     the package of the file, or the empty name
  * @param owner   the module of the file
  * @param aliases other spellings of a module
  * @param renames the global name of each visible name that differs from its spelling
  * @param members the same for the names after `Module.`, with the key of the module
  * @param clashes names that several opened modules declare, with these modules
  * @param unexported the global names of the declarations that only this file can name
  * @param unopened names of the loaded modules that the file did not import
  * @param former  names that the library has changed, with the present ones, except where the file means something else
  */
private[tautic] final case class LocalNames(
  aliases: Map[String, String], pkg: String = "",
  renames: Map[String, String] = Map.empty, members: Map[String, LocalNames.Members] = Map.empty,
  clashes: Map[String, List[String]] = Map.empty, former: Map[String, String] = Map.empty,
  unexported: Set[String] = Set.empty, unopened: Set[String] = Set.empty
) {
  import TokenKind.*

  def isEmpty: Boolean = aliases.isEmpty && renames.isEmpty && members.isEmpty
  private lazy val visible = renames.valuesIterator.toSet

  def global(name: String): String =
    LocalNames.lookup(renames, name).getOrElse(name)

  /** What later sources of the same session can name. */
  def owned: Map[String, String] = renames.filter((_, g) => LocalNames.isOwned(g))

  /** Whether the file may name this global type without its module. */
  def sees(name: String): Boolean = !LocalNames.isLocal(name) || visible(name)

  /** Whether an editor can suggest this global name to the file. */
  def offers(name: String): Boolean = sees(name) && !unopened(name)

  def resolve(tokens: Vector[Token]): Vector[Token] =
    if (isEmpty) tokens
    else {
      def kind(j: Int): TokenKind = if (j >= 0 && j < tokens.length) tokens(j).kind else Eof
      val fields = if (renames.isEmpty) Set.empty[Int] else LocalNames.fields(tokens)
      // `Module.name`, when the module declares the name.
      def member(i: Int): Option[(LocalNames.Members, String)] = (kind(i - 1), kind(i), kind(i + 1), kind(i + 2)) match {
        case (before, Ident(m), Dot, Ident(n)) if before != Dot && before != KwImport =>
          members.get(m).flatMap(ms => LocalNames.lookup(ms.names, n).map(ms -> _))
        case _ => None
      }
      tokens.indices.iterator.map { i =>
        val token = tokens(i)
        def call = kind(i - 1) != Dot || kind(i + 1) == LParen
        val name = token.kind match {
          case Ident(_) if fields(i) => None
          // A project's own constructor, which only happens to have this name.
          case Ident(n) if former.contains(n) && kind(i - 1) == KwCase && kind(i + 1) != Dot => None
          case Ident(_) if member(i).nonEmpty => member(i).map(_._1.key)
          case Ident(_) if member(i - 2).nonEmpty => member(i - 2).map(_._2)
          case Ident(n) if kind(i - 1) != Dot && kind(i + 1) == Dot && aliases.contains(n) => aliases.get(n)
          // `x.size` may be a field of an imported type. `x.size(y)` calls a function.
          case Ident(n) if call && kind(i - 1) != KwImport && kind(i - 1) != KwObject => LocalNames.lookup(renames, n)
          case _ => None
        }
        if (name.isEmpty) token else token.copy(global = name)
      }.toVector
    }
}

object LocalNames {
  /** The names a module declares, with their global names. */
  private[tautic] final case class Members(key: String, names: Map[String, String])

  private[tautic] val none = LocalNames(Map.empty)
  private val Hidden = "$private$"
  private val Packaged = "$pkg$"
  private val Own = "$own$"

  /** The global name of a declaration that only its file can name. */
  private[tautic] def hide(name: String, pkg: String, owner: String): String =
    name + Hidden + (if (pkg.isEmpty) owner else s"${pkg}__$owner").map(c => if (c.isLetterOrDigit) c else '_')

  /** The closing `$` keeps apart a suffix that the elaborator adds, as in `total_ensures`. */
  private[tautic] def packaged(name: String, pkg: String): String =
    if (pkg.isEmpty) name else s"$name$Packaged$pkg$$"

  /** The global name of a project's declaration that the standard library also declares. */
  private[tautic] def owned(name: String): String = name + Own

  /** Also finds the definitions generated for a contract, a measure or a machine. */
  private def lookup(names: Map[String, String], name: String): Option[String] =
    names.get(name).orElse {
      if (names.isEmpty || name.indexOf('_') < 0) None
      else name.indices.reverseIterator.filter(i => i > 0 && name(i) == '_').flatMap { i =>
        val rest = name.drop(i)
        names.get(name.take(i)).filter(_ => name.head.isUpper || rest == "_wf" || rest.startsWith("_ensures")).map(_ + rest)
      }.nextOption()
    }

  /** The fields of constructors, which belong to their type and not to the module. */
  private def fields(tokens: Vector[Token]): Set[Int] = {
    import TokenKind.*
    def kind(j: Int): TokenKind = if (j < tokens.length) tokens(j).kind else Eof
    val found = Set.newBuilder[Int]
    for (i <- tokens.indices if kind(i) == KwClass || kind(i) == KwCase) {
      var j = i + 1
      if (kind(j).isInstanceOf[Ident]) {
        j += 1
        var depth = 0
        if (kind(j) == LBracket) {
          while ({ if (kind(j) == LBracket) depth += 1 else if (kind(j) == RBracket) depth -= 1; j += 1; depth > 0 && kind(j) != Eof }) ()
        }
        if (kind(j) == LParen) {
          val start = j
          while ({ if (kind(j) == LParen) depth += 1 else if (kind(j) == RParen) depth -= 1; j += 1; depth > 0 && kind(j) != Eof }) ()
          var level = 0
          val names = Set.newBuilder[String]
          for (k <- start until j) kind(k) match {
            case LParen | LBracket | LBrace => level += 1
            case RParen | RBracket | RBrace => level -= 1
            case Ident(n) if level == 1 && kind(k + 1) == Colon => names += n
            case _ => ()
          }
          val own = names.result()
          for (k <- start until j) kind(k) match {
            case Ident(n) if own(n) && kind(k - 1) != Dot => found += k
            case _ => ()
          }
        }
      }
    }
    found.result()
  }

  def isPrivate(name: String): Boolean = name.contains(Hidden)
  def isPackaged(name: String): Boolean = name.contains(Packaged)
  /** Whether a project declares the name in place of the standard library's. */
  def isOwned(name: String): Boolean = name.contains(Own)
  /** Whether no source text spells the name. */
  def isLocal(name: String): Boolean = isPrivate(name) || isPackaged(name)

  /** The module of a name that only its file can spell. */
  def owner(name: String): String = name.drop(name.indexOf(Hidden) + Hidden.length).takeWhile(c => c.isLetterOrDigit || c == '_')

  /** The source spelling, also inside a longer text such as a goal. */
  def readable(text: String): String = {
    // Without a regular expression, since the browser build lacks Unicode classes.
    val (at, marker) = List(Hidden, Packaged, Own).map(m => (text.indexOf(m), m)).filter(_._1 >= 0).minOption.getOrElse((-1, ""))
    if (at < 0) text
    else {
      val after = text.drop(at + marker.length)
      def rest = after.dropWhile(c => c.isLetterOrDigit || c == '_')
      text.take(at) + readable(if (marker == Own) after else if (marker == Packaged) rest.stripPrefix("$") else rest)
    }
  }

  /** The text with the names of a project as its source spells them. Other hidden names stay. */
  def written(text: String): String = text.replace(Own, "")

  /** These names in source spelling, in order. One that the library also declares says that it is the project's. */
  def shown(names: Iterable[String]): List[String] =
    names.iterator.map(n => readable(n.replace(Own, " (of this project)"))).toList.distinct.sorted

  def readable(d: Diagnostic): Diagnostic = {
    // `Tree` and `Tree` say nothing, if one is of the project and the other of the library.
    val texts = d.expected.toList ++ d.found
    val words = texts.flatMap(_.split("[^\\w$]+")).toSet
    val alike = words.exists(w => isOwned(w) && words(written(w)))
    def show(text: String) = readable(if (alike) text.replace(Own, " (of this project)") else text)
    d.copy(message = readable(d.message), hint = d.hint.map(show), expected = d.expected.map(show), found = d.found.map(show))
  }
}
