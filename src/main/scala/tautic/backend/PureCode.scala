package tautic.backend

import java.util.IdentityHashMap
import scala.collection.mutable
import tautic.extract.{ExtractedExpr, ExtractedType}
import tautic.extract.ExtractedType.TZ
import tautic.kernel.StrPrimOp
import tautic.own.{Code, How, OwnedDef, Var}

/** Finds the expressions that only compute numbers and words. They allocate and move nothing,
  * so that native code can abandon them when a number does not fit into 64 bits. */
private[backend] final class PureCode(defs: Map[String, OwnedDef], isWord: ExtractedType => Boolean, isLookup: String => Boolean,
                                      inRuntime: OwnedDef => Boolean) {
  private val numbers = new IdentityHashMap[Code, java.lang.Boolean]
  private val words = new IdentityHashMap[Code, java.lang.Boolean]
  private val computing = new IdentityHashMap[Code, java.lang.Boolean]
  private val withoutEffects = mutable.Map.empty[String, Boolean]

  private def remember(known: IdentityHashMap[Code, java.lang.Boolean], c: Code)(compute: => Boolean): Boolean = {
    val old = known.get(c)
    if (old != null) old
    else { val r = compute; known.put(c, r); r }
  }

  /** A `BigInt` that can be computed as a plain number. */
  def number(c: Code): Boolean = remember(numbers, c)(c match {
    case Code.Literal(ExtractedExpr.EZLit(v)) => v.isValidLong
    case Code.Use(v, _) => v.ty == TZ
    case Code.Integer(op, args) => !op.returnsBool && args.forall(a => number(a._1))
    case Code.Text(StrPrimOp.Len | StrPrimOp.IndexOf, args) => args.forall(a => borrowed(a._1))
    case Code.Let(v, value, alias, body) => binding(v, value, alias) && number(body)
    case Code.Match(ind, s, branches) => matched(ind, s, branches) && branches.forall(b => number(b._3))
    case Code.Call(name, args) => defs(name).result == TZ && call(name, args)
    case _ => false
  })

  /** A value that is always a word, such as a `Bool`. */
  def word(c: Code): Boolean = remember(words, c)(c match {
    case Code.Use(v, _) => isWord(v.ty)
    case Code.Construct("Nat", _, args) => args.forall(a => word(a._1))
    case Code.Construct(_, _, Nil) => true
    case Code.Integer(op, args) => op.returnsBool && args.forall(a => number(a._1))
    case Code.Text(StrPrimOp.Eq | StrPrimOp.Contains | StrPrimOp.StartsWith | StrPrimOp.IsZ, args) => args.forall(a => borrowed(a._1))
    case Code.Let(v, value, alias, body) => binding(v, value, alias) && word(body)
    case Code.Match(ind, s, branches) => matched(ind, s, branches) && branches.forall(b => word(b._3))
    case Code.Call(name, args) => isWord(defs(name).result) && call(name, args)
    case _ => false
  })

  /** A value that exists already and is only read. */
  private def borrowed(c: Code): Boolean = c match {
    case Code.Literal(ExtractedExpr.EStrLit(_)) => true
    case Code.Use(v, How.Borrow | How.Copy) => v.ty != TZ && v.ty != ExtractedType.TInd("Float64", Nil) // Plain numbers, too.
    case Code.Match(ind, s, branches @ List((_, _, Code.Use(_, _)))) => matched(ind, s, branches) && borrowed(branches.head._3)
    case _ => false
  }
  private def binding(v: Var, value: Code, alias: Boolean): Boolean =
    if (v.ty == TZ) number(value) else if (isWord(v.ty)) word(value) else alias && borrowed(value)

  private def matched(ind: String, s: Code, branches: List[(String, List[Option[Var]], Code)]): Boolean = {
    val fields = branches.flatMap(_._2.flatten)
    def simple(v: Var) = v.ty == TZ || isWord(v.ty)
    ind != "Rc" && (s match {
      case Code.Call(name, args) if isLookup(name) => fields.forall(simple) && arguments(name, args)
      case _ => (word(s) || borrowed(s)) && fields.forall(v => simple(v) || !v.detached)
    })
  }

  private def arguments(name: String, args: List[(Code, Int, Boolean)]): Boolean = {
    val d = defs(name)
    args.size == d.params.size && args.forall { (a, i, own) =>
      val ty = d.params(i)._1.ty
      if (ty == TZ) number(a) else if (isWord(ty)) word(a) else !own && borrowed(a)
    }
  }
  private def call(name: String, args: List[(Code, Int, Boolean)]): Boolean =
    (if (inRuntime(defs(name))) PureCode.Runtime(name) else free(name)) && arguments(name, args)

  /** Whether a definition does nothing but compute its result. It is not recursive, because a
    * long computation should not be repeated. */
  private def free(name: String): Boolean = withoutEffects.getOrElse(name, {
    withoutEffects(name) = false
    val d = defs(name)
    val r = d.params.forall((v, own) => v.ty == TZ || isWord(v.ty) || !own) &&
      (if (d.result == TZ) number(d.body) else isWord(d.result) && word(d.body))
    withoutEffects(name) = r
    r
  })

  /** Whether a definition without effects is short enough to be copied to every call. */
  def small(name: String): Boolean = PureCode.size(defs(name).body, 40) > 0

  /** Whether `c` contains an operation that is faster on plain numbers. */
  def computes(c: Code): Boolean = remember(computing, c)(c match {
    case Code.Integer(_, _) => true
    case Code.Call(name, _) if isLookup(name) || defs(name).params.exists(_._1.ty == TZ) => true
    case _ => LastUse.children(c).exists(computes)
  })
}

private[backend] object PureCode {
  /** What is left of `limit` after counting the nodes of `c`. */
  private def size(c: Code, limit: Int): Int =
    if (limit <= 0) 0 else LastUse.children(c).foldLeft(limit - 1)((left, d) => size(d, left))
  /** Functions of the runtime that only read their arguments and return a word. */
  private val Runtime = Set("add", "mul", "sub", "beq", "ble", "blt", "natToBigInt", "bigIntToNat", "arraySize", "dictSize", "dictHas",
    "intDictSize", "intDictHas")
}
