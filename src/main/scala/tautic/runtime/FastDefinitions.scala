package tautic.runtime

import java.nio.file.Files
import tautic.elab.ElabEnv
import tautic.kernel.{NbE, Value}

/** Definitions of the standard library that a running program computes with Java. The tests compare
  * them with the definitions, and checking a proof always uses the definitions. */
object FastDefinitions {
  private final case class Fast(function: String, compute: (List[Array[Byte]], Option[BigInt]) => Array[Byte])

  /** The functions of Hash.taut that take lists of bytes, and perhaps a number after them. */
  private val hash: Map[String, Fast] = Map(
    "sha256" -> Fast("sha256", (bytes, _) => Digests.sha256(bytes.head)),
    "hmacSha256" -> Fast("hmac", (bytes, _) => Digests.hmac(bytes(0), bytes(1))),
    "pbkdf2Sha256" -> Fast("pbkdf2", (bytes, rounds) => Digests.pbkdf2(bytes(0), bytes(1), rounds.get.bigInteger)),
    "pbkdf2More" -> Fast("pbkdf2More", (bytes, rounds) => Digests.pbkdf2More(bytes(0), bytes(1), rounds.get.bigInteger)))

  /** Whether `module` is that of the standard library. A program can have its own versions of the
    * library's files. So this file must come from the directory of Prelude.taut, and so must every
    * imported file that this directory has too. */
  def fromLibrary(env: ElabEnv, module: String): Boolean = {
    val from = env.importedFrom
    from.get(module).map(_.getParent).exists { library =>
      from.get("Prelude").exists(_.getParent == library) &&
        from.values.forall(file => file.getParent == library || !Files.exists(library.resolve(file.getFileName)))
    }
  }

  /** A program can have its own functions with these names. */
  private def applies(env: ElabEnv, name: String): Boolean =
    fromLibrary(env, "Hash") && env.kernelEnv.defs.get(name).exists(d => d.groundOnly && d.transparent)

  def evaluator(env: ElabEnv): NbE.Natives =
    for ((name, fast) <- hash if applies(env, name)) yield name -> { (args: List[Value]) =>
      val lists = args.collect { case v @ Value.VCtor("List", _, _) => bytes(v) }
      val number = args.collectFirst { case Value.VZLit(n) => n }
      Option.when(lists.forall(_.isDefined))(list(fast.compute(lists.flatten, number)))
    }

  /** For generated Scala code: the name of the method in `Digests` for each definition. */
  def methods(env: ElabEnv): Map[String, String] =
    for ((name, fast) <- hash if applies(env, name)) yield name -> fast.function

  private def bytes(list: Value): Option[Array[Byte]] = {
    val out = new java.io.ByteArrayOutputStream()
    @scala.annotation.tailrec def loop(v: Value): Boolean = v match {
      case Value.VCtor("List", "Cons", List(_, Value.VZLit(n), rest)) => out.write(n.toInt); loop(rest)
      case Value.VCtor("List", "Nil", _) => true
      case _ => false
    }
    Option.when(loop(list))(out.toByteArray)
  }

  private def list(bytes: Array[Byte]): Value =
    bytes.foldRight[Value](Value.VCtor("List", "Nil", List(Value.VZType))) { (b, rest) =>
      Value.VCtor("List", "Cons", List(Value.VZType, Value.VZLit(BigInt(b & 255)), rest))
    }
}
