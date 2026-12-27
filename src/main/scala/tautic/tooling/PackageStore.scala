package tautic.tooling

import java.io.IOException
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, LinkOption, Path, StandardCopyOption}
import java.security.MessageDigest
import java.util.concurrent.{ConcurrentHashMap, TimeUnit}
import scala.collection.mutable
import tautic.syntax.Packages
import tautic.util.Json

/** Where a dependency comes from, as written in `tautic.toml`. */
private[tautic] enum Source {
  case Local(path: String)
  case Tag(git: String, tag: String)
  case Commit(git: String, rev: String)

  def spelling: String = this match {
    case Local(p) => s"""{ path = "$p" }"""
    case Tag(g, t) => s"""{ git = "$g", tag = "$t" }"""
    case Commit(g, r) => s"""{ git = "$g", rev = "$r" }"""
  }
}

/** One package in `tautic.lock`. */
private[tautic] final case class Locked(name: String, git: String, tag: Option[String], commit: String, sha256: String) {
  def json: Json = Json.Obj(List("name" -> Json.Str(name), "git" -> Json.Str(git)) ++ tag.map(t => "tag" -> Json.Str(t)) ++
    List("commit" -> Json.Str(commit), "sha256" -> Json.Str(sha256)))
  def label: String = s"$name ${tag.getOrElse(commit.take(12))}"
}

/** Dependencies of a project: the `[dependencies]` of `tautic.toml`, their exact versions in
  * `tautic.lock`, and the downloaded sources. Only `fetch` uses the network.
  */
object PackageStore {
  private final class Problem(message: String) extends RuntimeException(message)
  private def fail(message: String): Nothing = throw new Problem(message)
  private def attempt[A](body: => A): Either[String, A] =
    try Right(body) catch {
      case p: Problem => Left(p.getMessage)
      case e: IOException => Left(s"${e.getClass.getSimpleName}: ${e.getMessage}")
    }

  val LockName = "tautic.lock"
  private val Manifest = "tautic.toml"

  /** Downloaded packages. `TAUTIC_PACKAGES` moves the directory. */
  def home: Path = at.value.getOrElse(Option(System.getenv("TAUTIC_PACKAGES")).filter(_.nonEmpty).map(Path.of(_))
    .getOrElse(Path.of(System.getProperty("user.home"), ".tautic", "packages"))).toAbsolutePath.normalize()
  /** Tests download to a directory of their own. */
  private[tautic] val at = new scala.util.DynamicVariable[Option[Path]](None)
  private[tautic] def forget(): Unit = cache.clear()

  // ---------------------------------------------------------------- Manifest

  /** The dependencies of a manifest. Unlike the other sections, unknown text is an error. */
  private[tautic] def dependencies(manifest: String): Either[String, List[(String, Source)]] = attempt {
    var inside = false
    val found = mutable.LinkedHashMap.empty[String, Source]
    for ((raw, i) <- manifest.linesIterator.zipWithIndex) {
      val line = stripComment(raw).trim
      def bad(why: String) = fail(s"$Manifest:${i + 1}: $why")
      if (line.startsWith("[")) inside = line.stripPrefix("[").stripSuffix("]").trim == "dependencies"
      else if (inside && line.nonEmpty) {
        val eq = line.indexOf('=')
        if (eq < 0) bad("Expected name = { git = \"...\", tag = \"...\" }")
        val name = line.take(eq).trim
        if (!Packages.validName(name)) bad(s"Package name '$name' must start with a lowercase letter and contain only a-z, 0-9 and _")
        if (found.contains(name)) bad(s"Duplicate dependency '$name'")
        found(name) = source(line.drop(eq + 1).trim, bad)
      }
    }
    found.toList
  }

  private def stripComment(line: String): String = {
    var quote = 0.toChar
    line.takeWhile { c =>
      if (quote != 0) { if (c == quote) quote = 0; true }
      else if (c == '"' || c == '\'') { quote = c; true }
      else c != '#'
    }
  }

  private val Field = """\s*([a-z]+)\s*=\s*(?:"([^"\\]*)"|'([^']*)')\s*""".r

  private def source(text: String, bad: String => Nothing): Source = {
    if (!text.startsWith("{") || !text.endsWith("}")) bad("Expected { git = \"...\", tag = \"...\" }, { git = \"...\", rev = \"...\" } or { path = \"...\" }")
    val fields = splitFields(text.drop(1).dropRight(1)).map {
      case Field(k, a, b) => k -> Option(a).getOrElse(b)
      case other => bad(s"Cannot read '${other.trim}'")
    }
    if (fields.map(_._1).distinct.size != fields.size) bad("Duplicate field")
    val m = fields.toMap
    m.keySet match {
      case k if k == Set("path") => Source.Local(m("path"))
      case k if k == Set("git", "tag") =>
        checkUrl(m("git")).foreach(bad)
        if (version(m("tag")).isEmpty) bad(s"Tag '${m("tag")}' is not a version such as v1.2.0. Use rev for other commits")
        Source.Tag(m("git"), m("tag"))
      case k if k == Set("git", "rev") =>
        checkUrl(m("git")).foreach(bad)
        if (!m("rev").matches("[0-9a-f]{40}")) bad("rev must be a full commit hash of 40 characters")
        Source.Commit(m("git"), m("rev"))
      case _ => bad("Expected git with tag, git with rev, or path")
    }
  }

  private def splitFields(text: String): List[String] = {
    val out = List.newBuilder[String]
    val part = new StringBuilder
    var quote = 0.toChar
    for (c <- text) {
      if (quote != 0) { if (c == quote) quote = 0 } else if (c == '"' || c == '\'') quote = c
      if (c == ',' && quote == 0) { out += part.result(); part.clear() } else part += c
    }
    if (part.result().trim.nonEmpty) out += part.result()
    out.result()
  }

  /** Git also accepts `ext::` commands and options as an address. */
  private def checkUrl(url: String): Option[String] =
    Option.unless(url.matches("(https|ssh|file)://[^\\s\"\\\\]+") || url.matches("[A-Za-z0-9_.]+@[A-Za-z0-9.-]+:[^\\s\"\\\\]+"))(
      s"Unsupported address '$url'. Use https://, ssh://, git@host:path or file://")

  /** `v1.2.3` as numbers. */
  private[tautic] def version(tag: String): Option[(Int, Int, Int)] = tag match {
    case s"${a}.${b}.${c}" =>
      for { x <- a.stripPrefix("v").toIntOption if x >= 0; y <- b.toIntOption if y >= 0; z <- c.toIntOption if z >= 0 } yield (x, y, z)
    case _ => None
  }

  /** Versions with the same first number are compatible. Before 1.0, the second number counts too. */
  private def compatible(a: (Int, Int, Int), b: (Int, Int, Int)): Boolean =
    a._1 == b._1 && (a._1 > 0 || a._2 == b._2)

  // ---------------------------------------------------------------- Lock file

  private[tautic] def readLock(root: Path): Either[String, List[Locked]] = {
    val file = root.resolve(LockName)
    if (!Files.isRegularFile(file)) Right(Nil)
    else Json.parse(Files.readString(file)).flatMap { json =>
      def str(j: Json, key: String) = j.field(key).flatMap(_.asString)
      val packages = json.field("packages").flatMap(_.asArr).getOrElse(Nil).map { p =>
        for { n <- str(p, "name"); g <- str(p, "git"); c <- str(p, "commit"); h <- str(p, "sha256")
              if Packages.validName(n) && c.matches("[0-9a-f]{40}") && h.matches("[0-9a-f]{64}") && checkUrl(g).isEmpty
        } yield Locked(n, g, str(p, "tag"), c, h)
      }
      if (!json.field("version").flatMap(_.asInt).contains(1)) Left("written by a newer version of Tautic, or damaged")
      else if (packages.exists(_.isEmpty)) Left("damaged")
      else Right(packages.flatten)
    }.left.map(why => s"Cannot read $file: $why. Run tautic fetch after restoring or deleting it")
  }

  private def writeLock(root: Path, locked: List[Locked]): Unit = {
    val file = root.resolve(LockName)
    val text = Json.obj("version" -> Json.Num(1), "packages" -> Json.Arr(locked.sortBy(_.name).map(_.json))).pretty + "\n"
    if (locked.isEmpty) Files.deleteIfExists(file)
    else if (!Files.isRegularFile(file) || Files.readString(file) != text) replace(file, text)
  }

  private def replace(file: Path, text: String): Unit = {
    val temp = Files.createTempFile(file.toAbsolutePath.getParent, ".tautic-", ".tmp")
    try {
      Files.writeString(temp, text)
      Files.move(temp, file, StandardCopyOption.REPLACE_EXISTING)
    } finally Files.deleteIfExists(temp)
  }

  // ---------------------------------------------------------------- Sources

  /** What a package consists of: its manifest and the `.taut` files of its source directory. */
  private def contents(root: Path): List[(String, Path)] = {
    val src = sourceDir(root)
    if (!Files.isDirectory(src)) fail(s"$root has no source directory '${root.relativize(src)}'")
    val files = Files.list(src)
    val sources = try files.toArray.toList.map(_.asInstanceOf[Path]).filter(p =>
      p.getFileName.toString.endsWith(".taut") && Files.isRegularFile(p, LinkOption.NOFOLLOW_LINKS)) finally files.close()
    val manifest = Option(root.resolve(Manifest)).filter(p => Files.isRegularFile(p, LinkOption.NOFOLLOW_LINKS))
    (manifest.toList ++ sources).map(p => root.relativize(p).toString.replace('\\', '/') -> p).sortBy(_._1)
  }

  private def sourceDir(root: Path): Path = {
    val src = root.resolve(ProjectTooling.loadConfig(root).srcDir).normalize()
    if (!src.startsWith(root)) fail(s"The source directory of $root lies outside the package")
    src
  }

  private def sha256(bytes: Array[Byte]): String =
    java.util.HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))

  /** Hash of the names and contents of the files that a build reads. */
  private[tautic] def digest(root: Path): String =
    sha256(contents(root).map((name, p) => s"${sha256(Files.readAllBytes(p))}  $name\n").mkString.getBytes(UTF_8))

  private def stored(l: Locked): Path = home.resolve(s"${l.name}-${l.sha256.take(16)}")

  private def manifestOf(root: Path): List[(String, Source)] = {
    val file = root.resolve(Manifest)
    outdated(root).foreach(fail)
    if (!Files.isRegularFile(file)) Nil
    else dependencies(Files.readString(file)).fold(e => fail(s"$root: $e"), identity)
  }

  /** Why this version of Tautic cannot check the project or package in `root`. */
  private def outdated(root: Path): Option[String] = outdated(ProjectTooling.loadConfig(root), root, tautic.Main.Version)

  private[tautic] def outdated(config: ProjectConfig, root: Path, current: String): Option[String] =
    config.tautic.flatMap { wanted =>
      // A version under development, such as 0.2.0-SNAPSHOT, already has what its release will have.
      (version(wanted), version(current.takeWhile(_ != '-'))) match {
        case (None, _) => Some(s"${root.resolve(Manifest)}: tautic must be a version such as \"0.2.0\", found '$wanted'")
        case (Some(w), Some(c)) if !atLeast(c, w) =>
          Some(s"'${config.name}' in $root needs Tautic $wanted or later, and this is $current. Install a newer version")
        case _ => None
      }
    }

  // ---------------------------------------------------------------- Use in a build

  private final case class Stamp(manifest: Long, lock: Long, home: Path)
  private val cache = new ConcurrentHashMap[Path, (Stamp, List[(Path, String)], Packages)]

  private def projectOf(file: Path): Option[Path] =
    Iterator.iterate(file.toAbsolutePath.normalize().getParent)(_.getParent).takeWhile(_ != null)
      .find(d => Files.isRegularFile(d.resolve(Manifest)))

  private[tautic] def of(file: Path): Packages = projectOf(file).fold(Packages.none) { root =>
    def time(p: Path) = try Files.getLastModifiedTime(p).toMillis catch { case _: IOException => 0L }
    val stamp = Stamp(time(root.resolve(Manifest)), time(root.resolve(LockName)), home)
    def current(locals: List[(Path, String)]) = locals.forall((p, text) => scala.util.Try(Files.readString(p)).toOption.contains(text))
    Option(cache.get(root)) match {
      case Some((s, locals, packages)) if s == stamp && current(locals) => packages
      case _ =>
        load(root) match {
          case Right((packages, locals)) =>
            cache.put(root, (stamp, locals, packages))
            packages
          // Not cached, since `tautic fetch` in another process may repair it.
          case Left(error) => Packages(Some(root), Map.empty, Map.empty, Some(error), outdated(root))
        }
    }
  }

  /** Follows the manifests without the network, and checks every download against the lock file. */
  private def load(root: Path): Either[String, (Packages, List[(Path, String)])] = attempt {
    val direct = manifestOf(root)
    if (direct.isEmpty) (Packages(Some(root), Map.empty, Map.empty), Nil)
    else {
      val locked = readLock(root).fold(fail, _.map(l => l.name -> l).toMap)
      val roots = mutable.LinkedHashMap.empty[String, Path]
      val uses = mutable.Map("" -> direct.map(_._1).toSet)
      val locals = List.newBuilder[(Path, String)]
      def visit(deps: List[(String, Source)], base: Path): Unit = for ((name, source) <- deps) {
        // The project decides where a package comes from. See `fetch`.
        val chosen = direct.collectFirst { case (`name`, s @ (_: Source.Local | _: Source.Commit)) => (s, root) }.getOrElse((source, base))
        val dir = chosen match {
          case (Source.Local(p), from) => localDir(name, p, from)
          case (wanted, _) =>
            val l = locked.get(name).filter(satisfies(_, wanted)).getOrElse(fail(s"$LockName has no version of '$name' that fits $Manifest. Run tautic fetch"))
            val dir = stored(l)
            if (!roots.contains(name)) {
              if (!Files.isDirectory(dir)) fail(s"Package ${l.label} is not downloaded. Run tautic fetch")
              if (digest(dir) != l.sha256) fail(s"The files of ${l.label} in $dir were changed. Run tautic fetch to restore them")
            }
            dir
        }
        roots.get(name) match {
          case Some(other) if other != dir => fail(s"Package '$name' is both $other and $dir. Add it to the project's [dependencies] to choose one")
          case Some(_) => ()
          case None =>
            roots(name) = dir
            val file = dir.resolve(Manifest)
            if (chosen._1.isInstanceOf[Source.Local] && Files.isRegularFile(file)) locals += file -> Files.readString(file)
            val inner = manifestOf(dir)
            uses(name) = inner.map(_._1).toSet
            visit(inner, dir)
        }
      }
      visit(direct, root)
      (Packages(Some(root), roots.view.mapValues(sourceDir).toMap, uses.toMap), locals.result())
    }
  }

  private def localDir(name: String, path: String, base: Path): Path = {
    // A download must not read other directories of this computer.
    if (base.startsWith(home)) fail(s"The downloaded package in $base asks for '$name' by path. Add '$name' to the project's [dependencies]")
    val dir = base.resolve(path).toAbsolutePath.normalize()
    if (!Files.isDirectory(dir)) fail(s"Package '$name' does not exist at $dir")
    dir
  }

  private def satisfies(l: Locked, wanted: Source): Boolean = wanted match {
    case Source.Tag(git, tag) => l.git == git && l.tag.flatMap(version).exists(v => version(tag).exists(w => compatible(v, w) && atLeast(v, w)))
    case Source.Commit(git, rev) => l.git == git && l.commit == rev
    case Source.Local(_) => true
  }

  private def atLeast(a: (Int, Int, Int), b: (Int, Int, Int)): Boolean = Ordering[(Int, Int, Int)].gteq(a, b)

  // ---------------------------------------------------------------- Download

  /** Chooses versions, downloads what is missing and writes `tautic.lock`.
    *
    * Of the versions that the manifests name, the highest is used, so a new release never changes
    * a build by itself. A `path` or `rev` in the project itself wins over its dependencies.
    */
  def fetch(root: Path, report: String => Unit = _ => ()): Either[String, List[Locked]] = attempt {
    val project = root.toAbsolutePath.normalize()
    if (!Files.isRegularFile(project.resolve(Manifest))) fail(s"No $Manifest in '$project'. Run tautic init first")
    val direct = manifestOf(project)
    val known = readLock(project).fold(fail, identity)
    val fetched = mutable.Map.empty[Source, Locked]
    def download(name: String, source: Source): Locked = fetched.getOrElseUpdate(source, obtain(name, source, known, report))

    // Raise versions until no manifest asks for a higher one.
    var chosen = Map.empty[String, (Source, Path, String)]
    var settled = false
    while (!settled) {
      val next = mutable.LinkedHashMap.empty[String, (Source, Path, String)]
      def visit(deps: List[(String, Source)], base: Path, from: String): Unit = for ((name, source) <- deps) {
        val old = next.get(name).orElse(chosen.get(name))
        val pick = old match {
          case None => (source, base, from)
          case Some(current) => prefer(name, current, (source, base, from))
        }
        if (!next.get(name).contains(pick)) {
          next(name) = pick
          val dir = pick._1 match {
            case Source.Local(p) => localDir(name, p, pick._2)
            case s => stored(download(name, s))
          }
          visit(manifestOf(dir), dir, name)
        }
      }
      visit(direct, project, "")
      settled = next.toMap == chosen
      chosen = next.toMap
    }
    val locked = chosen.toList.collect { case (name, (s @ (_: Source.Tag | _: Source.Commit), _, _)) => download(name, s) }
    writeLock(project, locked)
    cache.remove(project)
    load(project).fold(fail, _ => locked.sortBy(_.name))
  }

  private def prefer(name: String, a: (Source, Path, String), b: (Source, Path, String)): (Source, Path, String) = {
    def by(from: String) = if (from.isEmpty) "this project" else s"'$from'"
    def conflict = fail(s"Package '$name': ${by(a._3)} needs ${a._1.spelling}, ${by(b._3)} needs ${b._1.spelling}. " +
      "Add it to the project's [dependencies] with path or rev to choose one")
    def place(x: (Source, Path, String)) = x._1 match { case Source.Local(p) => Some(x._2.resolve(p).toAbsolutePath.normalize()); case _ => None }
    (a, b) match {
      case _ if a._1 == b._1 && place(a) == place(b) => a
      case ((_: Source.Local | _: Source.Commit, _, ""), _) => a
      case (_, (_: Source.Local | _: Source.Commit, _, "")) => b
      case ((Source.Tag(g, t), _, _), (Source.Tag(h, u), _, _)) if g == h =>
        val (v, w) = (version(t).get, version(u).get)
        if (!compatible(v, w)) conflict else if (atLeast(v, w)) a else b
      case _ if place(a).nonEmpty && place(a) == place(b) => a
      case _ => conflict
    }
  }

  private def obtain(name: String, source: Source, known: List[Locked], report: String => Unit): Locked = {
    val (git, tag, rev) = source match {
      case Source.Tag(g, t) => (g, Some(t), None)
      case Source.Commit(g, r) => (g, None, Some(r))
      case Source.Local(_) => fail("A local package is not downloaded")
    }
    val before = known.find(l => l.name == name && l.git == git && l.tag == tag && rev.forall(_ == l.commit))
    before.filter(l => Files.isDirectory(stored(l)) && digest(stored(l)) == l.sha256).getOrElse {
      report(s"Downloading $name ${tag.getOrElse(rev.get.take(12))} from $git")
      val temp = Files.createTempDirectory("tautic-package-")
      try {
        val work = temp.resolve("checkout")
        run(temp, "init", "--quiet", work.toString)
        val refs = tag.map(t => s"refs/tags/$t").orElse(rev).get
        run(work, "fetch", "--quiet", "--depth", "1", "--no-tags", "--", git, refs)
        run(work, "checkout", "--quiet", "--detach", "FETCH_HEAD")
        val commit = run(work, "rev-parse", "HEAD").trim
        if (rev.exists(_ != commit)) fail(s"$git returned commit $commit instead of ${rev.get}")
        val locked = Locked(name, git, tag, commit, digest(work))
        before.filter(l => l.commit != commit || l.sha256 != locked.sha256).foreach { l =>
          fail(s"The tag ${l.tag.getOrElse("")} of $name moved from commit ${l.commit} to $commit. " +
            s"If that is expected, remove $name from $LockName and run tautic fetch again")
        }
        if (contents(work).forall(_._1 == Manifest)) fail(s"$git contains no .taut files in ${work.relativize(sourceDir(work))}")
        install(work, stored(locked))
        locked
      } finally delete(temp)
    }
  }

  private def install(from: Path, to: Path): Unit = {
    Files.createDirectories(to.getParent)
    val temp = Files.createTempDirectory(to.getParent, ".new-")
    try {
      for ((name, p) <- contents(from)) {
        val out = temp.resolve(name)
        Files.createDirectories(out.getParent)
        Files.copy(p, out)
      }
      if (Files.exists(to)) delete(to)
      try Files.move(temp, to)
      catch { case e: IOException => if (!Files.isDirectory(to)) throw e } // Another process installed it.
    } finally delete(temp)
  }

  private def delete(dir: Path): Unit = if (Files.exists(dir, LinkOption.NOFOLLOW_LINKS)) {
    val all = Files.walk(dir)
    try all.sorted(java.util.Comparator.reverseOrder()).forEach { p =>
      // Git marks its objects as read-only, which stops deletion on Windows.
      p.toFile.setWritable(true)
      Files.deleteIfExists(p)
    } finally all.close()
  }

  /** Every computer must get the same bytes, whatever its line endings. A link becomes a plain file. */
  private val Settings = List("core.autocrlf=false", "core.eol=lf", "core.symlinks=false").flatMap(List("-c", _))

  private def run(dir: Path, args: String*): String = {
    val log = Files.createTempFile("tautic-git-", ".log")
    try {
      val builder = new ProcessBuilder(("git" +: (Settings ++ args))*).directory(dir.toFile)
      val env = builder.environment()
      List("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE").foreach(env.remove)
      env.put("GIT_TERMINAL_PROMPT", "0")
      env.put("GIT_ALLOW_PROTOCOL", "https:ssh:file")
      env.put("LC_ALL", "C")
      builder.redirectErrorStream(true).redirectOutput(log.toFile).redirectInput(ProcessBuilder.Redirect.from(nullDevice))
      val process = try builder.start() catch { case _: IOException => fail("Git is required to download packages. Install git and try again") }
      if (!process.waitFor(5, TimeUnit.MINUTES)) {
        process.destroyForcibly()
        fail(s"git ${args.head} took longer than 5 minutes")
      }
      val out = Files.readString(log)
      if (process.exitValue != 0) fail(s"git ${args.head} failed: ${out.trim.linesIterator.toList.takeRight(3).mkString(" ")}")
      out
    } finally Files.deleteIfExists(log)
  }

  private def nullDevice: java.io.File =
    new java.io.File(if (System.getProperty("os.name").toLowerCase.contains("win")) "NUL" else "/dev/null")

  // ---------------------------------------------------------------- Editing the manifest

  /** The newest release of a repository. */
  private def newest(git: String): String = {
    val tags = run(Path.of("."), "ls-remote", "--tags", "--refs", "--", git).linesIterator.flatMap(_.split("refs/tags/").lift(1)).toList
    tags.filter(version(_).nonEmpty).maxByOption(version(_).get)
      .getOrElse(fail(s"$git has no version tag such as v1.0.0. Pass --rev with a full commit hash"))
  }

  /** Adds or replaces a dependency and fetches it. The manifest is restored if that fails. */
  def add(root: Path, address: String, name: Option[String], tag: Option[String], rev: Option[String],
          report: String => Unit = _ => ()): Either[String, List[Locked]] = attempt {
    val project = root.toAbsolutePath.normalize()
    val file = project.resolve(Manifest)
    if (!Files.isRegularFile(file)) fail(s"No $Manifest in '$project'. Run tautic init first")
    val local = checkUrl(address).nonEmpty && Files.isDirectory(project.resolve(address))
    val source =
      if (local) Source.Local(address.replace('\\', '/'))
      else {
        checkUrl(address).foreach(fail)
        rev.map(Source.Commit(address, _)).getOrElse(Source.Tag(address, tag.getOrElse(newest(address))))
      }
    val key = name.getOrElse {
      val guess = address.replace('\\', '/').stripSuffix("/").stripSuffix(".git").split("[/:]").last.toLowerCase.stripPrefix("tautic-").replace('-', '_')
      if (Packages.validName(guess)) guess else fail(s"Cannot derive a package name from '$address'. Pass --name")
    }
    if (!Packages.validName(key)) fail(s"Package name '$key' must start with a lowercase letter and contain only a-z, 0-9 and _")
    val before = Files.readString(file)
    val after = edit(before, key, source.spelling)
    dependencies(after).fold(fail, identity)
    replace(file, after)
    fetch(project, report) match {
      case Right(locked) => locked
      case Left(error) =>
        replace(file, before)
        fail(error)
    }
  }

  private def edit(manifest: String, name: String, spelling: String): String = {
    val lines = manifest.linesIterator.toVector
    val entry = s"$name = $spelling"
    val header = lines.indexWhere(l => stripComment(l).trim == "[dependencies]")
    val next =
      if (header < 0) lines.reverse.dropWhile(_.isBlank).reverse ++ Vector("", "[dependencies]", entry)
      else {
        val end = lines.indexWhere(_.trim.startsWith("["), header + 1) match { case -1 => lines.size; case i => i }
        val old = (header + 1 until end).find(i => lines(i).takeWhile(_ != '=').trim == name && lines(i).contains('='))
        old.fold {
          val at = (header until end).reverse.find(i => !lines(i).isBlank).get + 1
          lines.patch(at, Vector(entry), 0)
        }(i => lines.updated(i, entry))
      }
    next.mkString("", "\n", "\n")
  }
}
