package tautic.tooling

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, StandardCopyOption}
import java.security.MessageDigest
import scala.collection.mutable
import scala.jdk.CollectionConverters.*
import scala.util.Try
import scala.util.control.NonFatal
import tautic.backend.NativeToolchain
import tautic.elab.{ElabEnv, ProofMemory}
import tautic.kernel.Term

/**
 * Keeps which properties of imported files were proved, in one small file for each history.
 *
 * The directory is as trusted as the program itself. A strict check does not use it. A damaged or
 * unreadable file counts as missing, and a directory that cannot be written changes nothing.
 */
final class ProofStore(dir: Path) extends ProofMemory {
  private type Proved = Map[Int, (String, Set[String])]
  private val known = mutable.Map.empty[String, Proved]
  private val changed = mutable.Set.empty[String]

  def read(history: String, key: String, text: String): String =
    ProofStore.digest(s"$history ${key.length} $key$text")

  private def proved(history: String): Proved =
    known.getOrElseUpdate(history, Try(ProofStore.decode(Files.readString(dir.resolve(history)))).toOption.flatten.getOrElse(Map.empty))

  def recall(history: String, offset: Int, statement: Term): Option[Set[String]] =
    proved(history).get(offset).collect { case (hash, axioms) if hash == ProofStore.digest(statement.toString) => axioms }

  def remember(history: String, offset: Int, statement: Term, axioms: Set[String]): Unit = {
    known(history) = proved(history).updated(offset, ProofStore.digest(statement.toString) -> axioms)
    changed += history
  }

  def save(): Unit = if (changed.nonEmpty) try {
    if (!Files.isDirectory(dir)) {
      Files.createDirectories(dir)
      ProofStore.trim(dir.getParent, keep = 4)
    }
    for (history <- changed) {
      val temp = Files.createTempFile(dir, "new-", ".tmp")
      try {
        Files.writeString(temp, ProofStore.encode(known(history)))
        Files.move(temp, dir.resolve(history), StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
      } finally Files.deleteIfExists(temp)
    }
    changed.clear()
    ProofStore.trim(dir, keep = 4000)
  } catch { case NonFatal(_) => () }
}

object ProofStore {
  /** Runs `check` with the proofs that are already known, or without them if one is needed in full. */
  def reuse[A](env: ElabEnv, strict: Boolean = false)(check: ElabEnv => A): A =
    if (strict) check(env) else reuse(env, directory)(check)

  private[tautic] def reuse[A](env: ElabEnv, dir: Option[Path])(check: ElabEnv => A): A = dir match {
    case None => check(env)
    case Some(d) =>
      val store = new ProofStore(d)
      try {
        try check(env.copy(proofs = Some(ProofMemory.At(store))))
        catch { case ProofMemory.ProofNeeded => check(env) }
      } finally store.save()
  }

  /** The directory for this build of the compiler. TAUTIC_PROOFS=off turns the store off. */
  private lazy val directory: Option[Path] =
    if (sys.env.get("TAUTIC_PROOFS").contains("off")) None
    else Try(build.map(NativeToolchain.home.resolveSibling("proofs").resolve(_))).toOption.flatten

  /** Another compiler can elaborate the same source in another way, so each one has its own directory.
    * The class path is more reliable than the place of a class, which can be a malformed URL for cached classes. */
  private def build: Option[String] = {
    val parts = sys.props("java.class.path").split(java.io.File.pathSeparator).toList.filter(_.nonEmpty).map(Path.of(_))
      .filter(p => Files.isDirectory(p) || p.getFileName.toString.matches("tautic.*\\.jar") && Files.isRegularFile(p))
    val sha = MessageDigest.getInstance("SHA-256")
    for (at <- parts) {
      if (Files.isRegularFile(at)) sha.update(Files.readAllBytes(at))
      else {
        val files = Files.walk(at)
        try for (f <- files.iterator.asScala.filter(Files.isRegularFile(_)).toList.sorted)
          sha.update(s"${at.relativize(f)} ${Files.size(f)} ${Files.getLastModifiedTime(f)}\n".getBytes(UTF_8))
        finally files.close()
      }
    }
    // The compiler and the kernel are two entries. Started in another way, it does without the store.
    Option.when(parts.size >= 2)(java.util.HexFormat.of().formatHex(sha.digest()).take(32))
  }

  private def digest(s: String): String =
    java.util.HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(s.getBytes(UTF_8)))

  private def encode(proved: Map[Int, (String, Set[String])]): String = {
    val lines = proved.toList.sortBy(_._1).map { case (offset, (hash, axioms)) => (offset :: hash :: axioms.toList.sorted).mkString(" ") }
    (digest(lines.mkString("\n")) :: lines).mkString("\n")
  }

  private def decode(text: String): Option[Map[Int, (String, Set[String])]] = {
    val sum :: lines = text.split("\n").toList: @unchecked
    Option.when(sum == digest(lines.mkString("\n")))(lines.map { line =>
      val offset :: hash :: axioms = line.split(" ").toList: @unchecked
      offset.toInt -> (hash -> axioms.toSet)
    }.toMap)
  }

  /** Deletes the oldest entries if there are more than `keep`. */
  private def trim(dir: Path, keep: Int): Unit = {
    def entries(d: Path): List[Path] = { val s = Files.list(d); try s.iterator.asScala.toList finally s.close() }
    val all = entries(dir)
    if (all.size > keep) for (old <- all.sortBy(Files.getLastModifiedTime(_)).take(all.size - keep * 3 / 4)) {
      if (Files.isDirectory(old)) entries(old).foreach(Files.deleteIfExists(_))
      Files.deleteIfExists(old)
    }
  }
}
