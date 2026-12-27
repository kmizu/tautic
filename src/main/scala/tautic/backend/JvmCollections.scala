package tautic.backend

import tautic.elab.ElabEnv
import tautic.extract.{ExtractedExpr, ExtractedModule, Scala3Emitter}
import tautic.runtime.FastDefinitions

/** In a JAR, the arrays and dictionaries of the standard library are trees instead of lists.
  * The definitions of Array.taut, Dict.taut and IntDict.taut say what the functions do. */
private[backend] object JvmCollections {
  private val Vector = "_root_.scala.collection.immutable.Vector"
  private val OrderedMap = "_root_.tautic.runtime.OrderedMap"

  /** Classes that the JAR needs for them. */
  val Helpers: List[String] = List("OrderedMap", "OrderedMap$", "OrderedMap$Entry")

  /** Scala code for a definition, from its type parameters and its parameters. */
  private type Body = PartialFunction[(List[String], List[String]), String]

  private def some(ty: String, value: String) = s"Option.Some[$ty]($value)"
  private def bool(condition: String) = s"if ($condition) Bool.True else Bool.False"
  private def within(a: String, index: String) = s"$index.isValidInt && $a.isDefinedAt($index.toInt)"

  private val array: Map[String, Body] = Map(
    "arrayOf" -> { case (List(t), List(items)) =>
      s"""val all = $Vector.newBuilder[$t]
         |    var rest = $items
         |    var more = true
         |    while (more) rest match {
         |      case List.Cons(x, tail) => all += x; rest = tail
         |      case List.Nil() => more = false
         |    }
         |    all.result()""".stripMargin },
    "arrayToList" -> { case (List(t), List(a)) => s"$a.foldRight[List[$t]](List.Nil[$t]())((x, rest) => List.Cons[$t](x, rest))" },
    "arrayEmpty" -> { case (List(t), _) => s"$Vector.empty[$t]" },
    "arrayFill" -> { case (_, List(count, value)) =>
      s"""var size = 0
         |    var rest = $count
         |    var more = true
         |    while (more) rest match {
         |      case Nat.Succ(n) => size += 1; rest = n
         |      case Nat.Zero => more = false
         |    }
         |    $Vector.fill(size)($value)""".stripMargin },
    "arraySize" -> { case (_, List(a)) => s"scala.BigInt($a.size)" },
    "arrayGet" -> { case (List(t), List(a, index)) => s"if (${within(a, index)}) ${some(t, s"$a($index.toInt)")} else Option.None[$t]()" },
    "arraySet" -> { case (_, List(a, index, value)) => s"if (${within(a, index)}) $a.updated($index.toInt, $value) else $a" },
    "arrayUpdate" -> { case (_, List(a, index, change)) =>
      s"if (${within(a, index)}) $a.updated($index.toInt, $change($a($index.toInt))) else $a" },
    "arrayPush" -> { case (_, List(a, value)) => s"$a.appended($value)" },
    "arrayPop" -> { case (_, List(a)) => s"$a.dropRight(1)" },
    "arrayFold" -> { case (_, List(a, state, step)) => s"$a.foldLeft($state)((s, x) => $step(s)(x))" },
    "arraySort" -> { case (_, List(a, before)) => s"$OrderedMap.sort($a, (x, y) => $before(x)(y) == Bool.True)" },
    "arraySortIntegers" -> { case (_, List(a)) => s"$a.sorted" })

  private def dictionary(key: String): Map[String, Body] = Map(
    "dictEmpty" -> { case (List(t), _) => s"$OrderedMap.empty[$key, $t]" },
    "dictGet" -> { case (List(t), List(d, k)) => s"$d.get($k) match { case scala.Some(v) => ${some(t, "v")} case _ => Option.None[$t]() }" },
    "dictHas" -> { case (_, List(d, k)) => bool(s"$d.contains($k)") },
    "dictPut" -> { case (_, List(d, k, value)) => s"$d.put($k, $value)" },
    "dictUpdate" -> { case (_, List(d, k, first, change)) => s"$d.update($k, $first, $change)" },
    "dictAlter" -> { case (List(t, _), List(d, k, change)) =>
      s"""val old = $d.get($k) match { case scala.Some(v) => ${some(t, "v")} case _ => Option.None[$t]() }
         |    $change(old) match {
         |      case Pair(Option.Some(v), result) => Pair($d.put($k, v), result)
         |      case Pair(_, result) => Pair($d.remove($k), result)
         |    }""".stripMargin },
    "dictRemove" -> { case (_, List(d, k)) => s"$d.remove($k)" },
    "dictSize" -> { case (_, List(d)) => s"scala.BigInt($d.size)" },
    "dictToList" -> { case (List(t), List(d)) =>
      s"$d.foldRight(List.Nil[Pair[$key, $t]]())((k, v, rest: List[Pair[$key, $t]]) => List.Cons[Pair[$key, $t]](Pair[$key, $t](k, v), rest))" })

  private val types: Map[String, (String, Map[String, Body])] = Map(
    "Array" -> (s"$Vector[A]", array),
    "Dict" -> (s"$OrderedMap[java.lang.String, A]", dictionary("java.lang.String")),
    "IntDict" -> (s"$OrderedMap[scala.BigInt, A]", dictionary("scala.BigInt").map((n, body) => s"intD${n.tail}" -> body)))

  /** The replacements for the types of `module` that come from the standard library. A program that uses the
    * constructor or the fields of such a type keeps the list. */
  def replacements(env: ElabEnv, module: ExtractedModule): Scala3Emitter.Replacements = {
    val chosen = types.filter { case (name, (_, bodies)) =>
      module.dataDecls.exists(_.name == name) && FastDefinitions.fromLibrary(env, name) &&
        !module.defDecls.exists(d => !bodies.contains(d.name) && looksInside(d.body, name))
    }
    Scala3Emitter.Replacements(chosen.map { case (name, (ty, _)) => name -> ty }, chosen.values.flatMap(_._2).toMap)
  }

  private def looksInside(e: ExtractedExpr, ind: String): Boolean = {
    import ExtractedExpr.*
    e match {
      case ECtor(name, _, _, args) => name == ind || args.exists(looksInside(_, ind))
      case EMatch(name, value, branches) => name == ind || looksInside(value, ind) || branches.exists(b => looksInside(b._3, ind))
      case ELam(_, _, body) => looksInside(body, ind)
      case EApp(f, a) => looksInside(f, ind) || looksInside(a, ind)
      case ELet(_, value, body) => looksInside(value, ind) || looksInside(body, ind)
      case EZOp(_, args) => args.exists(looksInside(_, ind))
      case EStrOp(_, args) => args.exists(looksInside(_, ind))
      case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EVar(_) | EConst(_, _) => false
    }
  }
}
