package tautic.ai

import scala.collection.mutable
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.syntax.LocalNames
import tautic.util.Json

final case class RetrievedSpec(
  name: String,
  signature: String,
  score: Double,
  isEqRule: Boolean
) {
  def toJson: Json = Json.obj(
    "name" -> Json.Str(name),
    "signature" -> Json.Str(signature),
    "score" -> Json.Num(math.round(score * 100.0) / 100.0),
    "isEqRule" -> Json.Bool(isEqRule)
  )
}

/**
 * Relevance-guided verified spec retriever & fuzzy symbol grounding engine for AI agents.
 *
 * 1. `retrieveForTerm`: ranks verified, axiom-free properties in `KernelEnv` by symbol overlap
 *    with a target goal (filtering out ubiquitous logical connectives), enabling `auto_verify`
 *    to automatically discover stdlib/user specs without manual `use(...)` hints.
 * 2. `didYouMean`: Levenshtein + prefix/substring nearest-neighbor matcher for `E061` undefined
 *    identifiers, eliminating symbol-hallucination round-trips.
 */
object SpecRetriever {
  /** Primitive operations. No module declares them. */
  private[ai] val builtins = List(
    "strLen" -> "String => BigInt",
    "strConcat" -> "String => String => String",
    "strContains" -> "String => String => Bool",
    "strSlice" -> "String => BigInt => BigInt => String",
    "strIndexOf" -> "String => String => BigInt",
    "strReplace" -> "String => String => String => String",
    "strTrim" -> "String => String",
    "strStartsWith" -> "String => String => Bool",
    "strCodeAt" -> "String => BigInt => BigInt",
    "strFromCode" -> "BigInt => String",
    "bigIntToString" -> "BigInt => String",
    "strIsBigInt" -> "String => Bool",
    "strToBigInt" -> "String => BigInt",
    "bigIntMod" -> "BigInt => BigInt => BigInt",
    "BigInt" -> "Type",
    "String" -> "Type"
  )

  private val StopSymbols: Set[String] = Set(
    "Eq", "Bool", "And", "Or", "Not", "Iff", "True", "False", "Unit", "Exists", "Subset"
  )

  private def collectSymbols(t: Term, out: mutable.LinkedHashSet[String]): Unit = t match {
    case Term.Const(n)   => if (!StopSymbols.contains(n)) out += n
    case Term.Ind(n)     => if (!StopSymbols.contains(n)) out += n
    case Term.Ctor(i, _) => if (!StopSymbols.contains(i)) out += i
    case Term.App(f, a)  => collectSymbols(f, out); collectSymbols(a, out)
    case Term.Pi(_, d, c) =>
      collectSymbols(d, out); collectSymbols(c, out)
    case Term.Lam(_, d, b) =>
      collectSymbols(d, out); collectSymbols(b, out)
    case Term.Let(_, ty, v, b) =>
      collectSymbols(ty, out); collectSymbols(v, out); collectSymbols(b, out)
    case Term.Match(ind, ps, m, s, brs) =>
      if (!StopSymbols.contains(ind)) out += ind
      ps.foreach(collectSymbols(_, out))
      collectSymbols(m, out)
      collectSymbols(s, out)
      brs.foreach(b => collectSymbols(b.body, out))
    case Term.Fix(n, _, ty, b) =>
      if (!StopSymbols.contains(n)) out += n
      collectSymbols(ty, out)
      collectSymbols(b, out)
    case Term.MutualFix(ds, _) =>
      ds.foreach { d => collectSymbols(d.ty, out); collectSymbols(d.body, out) }
    case Term.ZOp(_, args)   => args.foreach(collectSymbols(_, out))
    case Term.StrOp(_, args) => args.foreach(collectSymbols(_, out))
    case Term.ZFarkas(tgt, _, _) => collectSymbols(tgt, out)
    case _ => ()
  }

  private def peelPiBody(t: Term): (Int, Term) = {
    var cur = t
    var count = 0
    while (cur.isInstanceOf[Term.Pi]) {
      cur match {
        case Term.Pi(_, _, cod) =>
          count += 1
          cur = cod
        case _ => ()
      }
    }
    (count, cur)
  }

  def retrieveForTerm(
    env: ElabEnv,
    localCtx: LocalCtx,
    targetType: Term,
    limit: Int = 6
  ): List[RetrievedSpec] = {
    val normGoal =
      try NbE.normalize(env.kernelEnv, localCtx, targetType)
      catch { case _: Throwable => targetType }

    val goalSyms = mutable.LinkedHashSet.empty[String]
    collectSymbols(normGoal, goalSyms)
    if (goalSyms.isEmpty) return Nil

    val candidates = List.newBuilder[RetrievedSpec]
    for ((name, defEntry) <- env.declared.defs if defEntry.isProperty && defEntry.axiomsUsed.isEmpty &&
         !LocalNames.isLocal(name)) {
      val (arity, body) = peelPiBody(defEntry.ty)
      val bodySyms = mutable.LinkedHashSet.empty[String]
      collectSymbols(body, bodySyms)
      if (bodySyms.nonEmpty) {
        val overlap = bodySyms.count(goalSyms.contains)
        if (overlap > 0) {
          val (head, args) = Term.splitApps(body)
          val isEq = head == Term.Ind("Eq") && args.length == 3
          val precision = overlap.toDouble / bodySyms.size.toDouble
          val recall = overlap.toDouble / goalSyms.size.toDouble
          val eqBonus = if (isEq) 0.25 else 0.0
          val simpBonus = if (env.simpRules.contains(name)) 0.15 else 0.0
          val arityPenalty = math.min(0.25, arity * 0.03)
          val score = (0.55 * precision + 0.45 * recall) + eqBonus + simpBonus - arityPenalty
          if (score > 0.2) {
            val sig = AiDiagnostics.compactShow(defEntry.ty, Nil, 160)
            candidates += RetrievedSpec(LocalNames.written(name), sig, score, isEq)
          }
        }
      }
    }

    candidates.result().sortBy(s => (-s.score, s.name)).take(limit)
  }

  def searchByQuery(env: ElabEnv, query: String, limit: Int = 10): List[RetrievedSpec] = {
    val qTokens = query.trim.toLowerCase.split("[\\s,._()\\[\\]]+").filter(_.nonEmpty).toSet
    if (qTokens.isEmpty) return Nil
    val out = List.newBuilder[RetrievedSpec]
    for ((name, defEntry) <- env.declared.defs if defEntry.isProperty && defEntry.axiomsUsed.isEmpty &&
         !LocalNames.isLocal(name)) {
      val sig = AiDiagnostics.compactShow(defEntry.ty, Nil, 180)
      val nameLower = LocalNames.written(name).toLowerCase
      val sigLower = sig.toLowerCase
      var score = 0.0
      for (tok <- qTokens) {
        if (nameLower == tok) score += 3.0
        else if (nameLower.contains(tok)) score += 1.5
        if (sigLower.contains(tok)) score += 0.8
      }
      if (score > 0.0) {
        val (_, body) = peelPiBody(defEntry.ty)
        val (head, args) = Term.splitApps(body)
        val isEq = head == Term.Ind("Eq") && args.length == 3
        out += RetrievedSpec(LocalNames.written(name), sig, score, isEq)
      }
    }
    out.result().sortBy(s => (-s.score, s.name)).take(limit)
  }

  def levenshtein(a: String, b: String): Int = {
    val m = a.length
    val n = b.length
    if (m == 0) return n
    if (n == 0) return m
    var prev = Array.tabulate(n + 1)(identity)
    var curr = new Array[Int](n + 1)
    var i = 1
    while (i <= m) {
      curr(0) = i
      val ca = a.charAt(i - 1)
      var j = 1
      while (j <= n) {
        val cost = if (ca == b.charAt(j - 1)) 0 else 1
        val del = prev(j) + 1
        val ins = curr(j - 1) + 1
        val sub = prev(j - 1) + cost
        curr(j) = math.min(math.min(del, ins), sub)
        j += 1
      }
      val tmp = prev
      prev = curr
      curr = tmp
      i += 1
    }
    prev(n)
  }

  def didYouMean(
    env: ElabEnv,
    localNames: List[String],
    query: String,
    limit: Int = 5
  ): List[(String, Option[String])] = {
    if (query.isEmpty) return Nil
    val qLow = query.toLowerCase
    val maxDist = math.max(2, math.min(5, (query.length + 1) / 2))

    val scored = mutable.ListBuffer.empty[(Int, String, Option[String])]
    val seen = mutable.HashSet.empty[String]

    def consider(candidate: String, sigOpt: Option[String]): Unit = {
      if (candidate.isEmpty || candidate.startsWith("_") || seen.contains(candidate)) return
      seen += candidate
      val cLow = candidate.toLowerCase
      val dist = levenshtein(qLow, cLow)
      val subMatch = cLow.contains(qLow) || qLow.contains(cLow)
      if (dist <= maxDist || (qLow.length >= 3 && subMatch)) {
        val rank =
          if (cLow == qLow) 0
          else if (cLow.startsWith(qLow) || qLow.startsWith(cLow)) dist
          else if (subMatch) dist + 1
          else dist + 2
        scored += ((rank, candidate, sigOpt))
      }
    }

    for (ln <- localNames) consider(ln, Some("local"))
    for ((bName, bSig) <- builtins) consider(bName, Some(bSig))
    for ((defName, defEntry) <- env.declared.defs if !LocalNames.isLocal(defName)) {
      consider(LocalNames.written(defName), Some(AiDiagnostics.compactShow(defEntry.ty, Nil, 100)))
    }
    for ((indName, indEntry) <- env.declared.inductives) {
      consider(LocalNames.written(indName), Some(s"inductive $indName"))
      for (ctor <- indEntry.constructors) {
        consider(ctor.name, Some(s"$indName.${ctor.name}"))
      }
    }

    scored.toList.sortBy { case (r, n, _) => (r, n.length, n) }.take(limit).map { case (_, n, s) => (n, s) }
  }
}
