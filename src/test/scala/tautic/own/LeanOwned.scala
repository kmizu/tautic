package tautic.own

import java.nio.file.{Files, Path, Paths}
import scala.jdk.CollectionConverters.*
import tautic.extract.Erasure
import Recheck.*
import Exp.*

/** Writes the run-time code of the library and the examples, altered copies of it, and what [[Recheck]] says
  * about each. OwnedReplay.lean compares this with the checker that is proved to be sound. */
object LeanOwned {
  def programs(): List[(Path, Result)] = for {
    file <- List("stdlib", "examples").flatMap(d => Files.list(Paths.get(d)).iterator.asScala.filter(_.toString.endsWith(".taut")).toList).sorted
    p <- OwnershipReport.compile(file, List(Paths.get("stdlib")), Erasure.ExtractionOptions()).toOption
  } yield file -> Recheck(p.module, p.defs, p.check)

  /** Replaces the flags of a function by its place in a table that has only the functions `e` calls. */
  private def local(e: Exp, sig: Vector[List[Boolean]]): (Exp, Vector[List[Boolean]]) = {
    var used = Vector.empty[Int]
    def go(e: Exp): Exp = e match {
      case Own(a, b) => Own(go(a), go(b))
      case Alias(x, b) => Alias(x, go(b))
      case Free(x, b) => Free(x, go(b))
      case Cases(x, bs) => Cases(x, bs.map((n, b) => (n, go(b))))
      case Call(f, as) =>
        if (!used.contains(f)) used :+= f
        Call(used.indexOf(f), as)
      case other => other
    }
    (go(e), used.map(sig))
  }

  /** All copies of `e` with one change that breaks a rule or keeps it. */
  private def altered(e: Exp): List[Exp] = e match {
    case Move(x) => List(Clone(x), Move(x + 1))
    case Clone(x) => List(Move(x), Clone(x + 1))
    case Copy(x) => List(Move(x), Copy(x + 1))
    case Op(k, x :: xs) => List(Op(k, (x + 1) :: xs))
    case Con(c, as) => args(as).map(Con(c, _))
    case Call(f, as) => args(as).map(Call(f, _))
    case Own(a, b) => altered(a).map(Own(_, b)) ++ altered(b).map(Own(a, _))
    case Alias(x, b) => altered(b).map(Alias(x, _))
    case Free(x, b) => b :: Free(x + 1, b) :: Free(x, Free(x, b)) :: altered(b).map(Free(x, _))
    case Cases(x, bs) => Cases(x + 1, bs) :: bs.indices.toList.flatMap(i => altered(bs(i)._2).map(b => Cases(x, bs.updated(i, (bs(i)._1, b)))))
    case _ => Nil
  }
  private def count(e: Exp): Int = e match {
    case Free(_, b) => 1 + count(b)
    case Own(_, b) => count(b)
    case Alias(_, b) => count(b)
    case Cases(_, bs) => bs.map(b => count(b._2)).sum
    case _ => 0
  }
  private def args(as: List[Arg]): List[List[Arg]] = as.indices.toList.flatMap(i => (as(i) match {
    case Arg.Move(x) => List(Arg.Lend(x), Arg.Copy(x), Arg.Move(x + 1))
    case Arg.Lend(x) => List(Arg.Move(x), Arg.Lend(x + 1))
    case Arg.Copy(x) => List(Arg.Move(x), Arg.Copy(x + 1))
    case Arg.Word(_) => List(Arg.Move(0))
  }).map(as.updated(i, _)))

  private def show(a: Arg): String = a match {
    case Arg.Word(n) => s"w $n"
    case Arg.Copy(x) => s"c $x"
    case Arg.Move(x) => s"m $x"
    case Arg.Lend(x) => s"l $x"
  }
  private def show(e: Exp): String = e match {
    case Word(n) => s"W $n"
    case Copy(x) => s"C $x"
    case Move(x) => s"M $x"
    case Clone(x) => s"D $x"
    case Op(k, xs) => (s"O $k ${xs.length}" :: xs.map(_.toString)).mkString(" ")
    case Con(c, as) => (s"K $c ${as.length}" :: as.map(show)).mkString(" ")
    case Own(a, b) => s"B ${show(a)} ${show(b)}"
    case Free(x, b) => s"E $x ${show(b)}"
    case Alias(x, b) => s"A $x ${show(b)}"
    case Cases(x, bs) => (s"S $x ${bs.length}" :: bs.map((n, b) => s"$n ${show(b)}")).mkString(" ")
    case Call(f, as) => (s"F $f ${as.length}" :: as.map(show)).mkString(" ")
    case Fail => "X"
  }
  private def flags(bs: List[Boolean]): String = bs.map(b => if (b) "1" else "0").mkString("/", "", "")

  /** The answer, the flags of the parameters, those of the called functions, and the code. */
  private def line(owned: List[Boolean], sig: Vector[List[Boolean]], e: Exp): String = {
    val answer = check(sig, Ctx(owned.toVector, List.tabulate(owned.length)((_, Nil))), Nil, e)
      .fold("no")(_.map((r, fs) => (r :: fs).mkString(".")).distinct.sorted.mkString("yes,", ",", ""))
    s"$answer|${flags(owned)}|${sig.map(flags).mkString}|${show(e)}"
  }

  def main(args: Array[String]): Unit = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[String]
    var outside, covered = Set.empty[String]
    var frees = 0
    // The variables are freed at the end of their scope, and once more before the last call where possible.
    for ((file, late) <- programs(); r <- List(late, early(late))) {
      if (r.rejected.nonEmpty) sys.error(s"$file: the second check rejects ${r.rejected.mkString(", ")}")
      if (r.unknown > 0) sys.error(s"$file: ${r.unknown} function values are not covered")
      outside ++= r.outside
      frees += r.defs.map(d => count(d.body)).sum
      covered ++= late.defs.map(_.name).filterNot(_.contains(' '))
      for (d <- r.defs) {
        val (e, sig) = local(d.body, r.sig)
        val whole = line(d.owned, sig, e)
        // A definition that only finds the function to call has the same branch many times.
        if (seen.add(whole) && !d.name.startsWith("call ")) altered(e).take(12).foreach(x => seen += line(d.owned, sig, x))
      }
    }
    Files.write(Path.of(args(0)), seen.toList.asJava)
    if (outside.nonEmpty) println(s"Not covered: ${outside.toList.sorted.mkString(", ")}")
    println(s"Wrote ${seen.size} pieces of run-time code; ${covered.size} definitions covered, ${outside.size} not; $frees values freed before a last call")
  }
}
