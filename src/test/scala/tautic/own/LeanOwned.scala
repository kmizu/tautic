package tautic.own

import java.nio.file.{Files, Path, Paths}
import scala.collection.immutable.BitSet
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

  /** Replaces a function by its place in a table that has only the functions `e` calls. */
  private def local(e: Exp): (Exp, Vector[Int]) = {
    var used = Vector.empty[Int]
    def go(e: Exp): Exp = e match {
      case Own(a, b) => Own(go(a), go(b))
      case Alias(x, b) => Alias(x, go(b))
      case Free(x, b) => Free(x, go(b))
      case Cases(x, first, bs) => Cases(x, first, bs.map((n, b) => (n, go(b))))
      case Call(f, as) =>
        if (!used.contains(f)) used :+= f
        Call(used.indexOf(f), as)
      case other => other
    }
    (go(e), used)
  }

  /** The numbers of constructors do not matter for moves. */
  private def plain(e: Exp): Exp = e match {
    case Con(_, as) => Con(0, as)
    case Own(a, b) => Own(plain(a), plain(b))
    case Alias(x, b) => Alias(x, plain(b))
    case Free(x, b) => Free(x, plain(b))
    case Cases(x, _, bs) => Cases(x, 0, bs.map((n, b) => (n, plain(b))))
    case other => other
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
    case Cases(x, first, bs) => Cases(x + 1, first, bs) :: bs.indices.toList.flatMap(i => altered(bs(i)._2).map(b => Cases(x, first, bs.updated(i, (bs(i)._1, b)))))
    case _ => Nil
  }
  private def count(e: Exp): Int = e match {
    case Free(_, b) => 1 + count(b)
    case Own(_, b) => count(b)
    case Alias(_, b) => count(b)
    case Cases(_, _, bs) => bs.map(b => count(b._2)).sum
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
    case Cases(x, first, bs) => (s"S $x $first ${bs.length}" :: bs.map((n, b) => s"$n ${show(b)}")).mkString(" ")
    case Call(f, as) => (s"F $f ${as.length}" :: as.map(show)).mkString(" ")
    case Fail => "X"
    case Lost => "Y"
  }
  private def flags(bs: List[Boolean]): String = bs.map(b => if (b) "1" else "0").mkString("/", "", "")

  /** The answer, the flags of the parameters, those of the called functions, and the code. */
  private def line(owned: List[Boolean], sig: Vector[List[Boolean]], e: Exp): String = {
    val answer = check(sig, Ctx(owned.toVector, List.tabulate(owned.length)((_, Nil))), Nil, e)
      .fold("no")(_.map((r, fs) => (r :: fs).mkString(".")).distinct.sorted.mkString("yes,", ",", ""))
    s"$answer|${flags(owned)}|${sig.map(flags).mkString}|${show(e)}"
  }

  private def constructors(e: Exp): Set[Int] = e match {
    case Con(c, _) => Set(c)
    case Own(a, b) => constructors(a) ++ constructors(b)
    case Alias(_, b) => constructors(b)
    case Free(_, b) => constructors(b)
    case Cases(_, first, bs) => bs.flatMap(b => constructors(b._2)).toSet ++ bs.indices.map(first + _)
    case _ => Set.empty
  }
  /** Where functions can go: the answer, the first function, the sets of the variables, those of the called functions
    * (the result first) and of the constructors, and the code. */
  private def flowLine(flow: Flow, vars: List[BitSet], e: Exp): String = {
    def row(sets: Seq[BitSet]) = sets.map(s => ";" + s.mkString(".")).mkString
    val functions = flow.results.size
    val fields = flow.fields.groupBy(_._1._1).toList.sortBy(_._1).map { case (c, sets) =>
      s"/$c${row((0 to sets.keys.map(_._2).max).map(i => flow.fields.getOrElse((c, i), BitSet.empty)))}"
    }
    val called = (0 until functions).map { f =>
      val at = flow.params.keys.collect { case (`f`, i) => i }.maxOption.getOrElse(-1)
      "/" + row(flow.results(f) +: (0 to at).map(i => flow.params.getOrElse((f, i), BitSet.empty)))
    }
    val answer = flow.check(vars, e).fold("no")(_.mkString("yes,", ".", ""))
    s"$answer|${flow.first}|${row(vars)}|${called.mkString}|${fields.mkString}|${show(e)}"
  }
  /** Copies of `flow` that lack one function in one set. */
  private def smaller(flow: Flow): List[Flow] = {
    def without[K](table: Map[K, BitSet]) = table.toList.collect { case (k, s) if s.nonEmpty => table.updated(k, s - s.head) }
    without(flow.params).map(p => flow.copy(params = p)) ++ without(flow.fields).map(p => flow.copy(fields = p)) ++
      without(flow.results).map(p => flow.copy(results = p))
  }

  def main(args: Array[String]): Unit = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[String]
    var outside, covered = Set.empty[String]
    var frees = 0
    // The variables are freed at the end of their scope, and once more before the last call where possible.
    for ((file, late) <- programs(); early <- List(false, true)) {
      val r = if (early) Recheck.early(late) else late
      if (r.rejected.nonEmpty) sys.error(s"$file: the second check rejects ${r.rejected.mkString(", ")}")
      if (r.unknown > 0) sys.error(s"$file: ${r.unknown} function values are not covered")
      outside ++= r.outside
      frees += r.defs.map(d => count(d.body)).sum
      covered ++= late.defs.map(_.name).filterNot(_.contains(' '))
      val sets = flow(r)
      for (d <- r.defs) {
        val (code, used) = local(d.body)
        val e = plain(code)
        val sig = used.map(r.sig)
        // The same for the sets, which matter only where functions occur.
        val near = constructors(code)
        val here = Flow(sets.first,
          sets.params.collect { case ((f, i), s) if used.contains(f) => (used.indexOf(f), i) -> s },
          used.indices.map(k => k -> sets.results.getOrElse(used(k), BitSet.empty)).toMap,
          sets.fields.filter((k, _) => near(k._1)))
        val vars = d.owned.indices.toList.map(i => sets.params.getOrElse((r.index(d.name), i), BitSet.empty))
        if (!early && (vars ++ here.params.values ++ here.fields.values).exists(_.nonEmpty) && seen.add(flowLine(here, vars, code)))
          smaller(here).take(2).foreach(f => seen += flowLine(f, vars, code))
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
