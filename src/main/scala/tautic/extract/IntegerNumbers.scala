package tautic.extract

import tautic.elab.ElabEnv
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedType.*
import tautic.kernel.ZPrimOp
import tautic.runtime.FastDefinitions
import tautic.util.Positions

/** Represents the library's `BigUInt` as an integer in compiled programs.
  *
  * Proofs see the numbers `Zero`, `Succ(Zero)` and so on, and a compiled program computes with
  * `BigInt`: `Succ(n)` adds 1, a `match` compares with 0 and subtracts 1, and the operations of the
  * library become those of `BigInt`. The results are the same, for numbers of any size. */
object IntegerNumbers {
  private val Name = "BigUInt"
  private val Number = TInd(Name, Nil)
  private val zero = EZLit(0)

  /** The operations of BigUInt.taut and WellFounded.taut that recurse on the number, computed at once. */
  private val operations: Map[String, List[ExtractedExpr] => ExtractedExpr] = Map(
    "add" -> (EZOp(ZPrimOp.Add, _)), "mul" -> (EZOp(ZPrimOp.Mul, _)),
    "beq" -> (EZOp(ZPrimOp.Eq, _)), "ble" -> (EZOp(ZPrimOp.Le, _)), "blt" -> (EZOp(ZPrimOp.Lt, _)),
    "sub" -> (xs => choose(EZOp(ZPrimOp.Le, xs), zero, EZOp(ZPrimOp.Sub, xs))),
    "bigUIntToBigInt" -> (_.head),
    "bigIntToBigUInt" -> (xs => choose(EZOp(ZPrimOp.Le, xs :+ zero), zero, xs.head)))
  private val divisions: Map[String, List[ExtractedExpr] => ExtractedExpr] = Map(
    "divBigUInt" -> (EZOp(ZPrimOp.Div, _)), "modBigUInt" -> (EZOp(ZPrimOp.Rem, _)))

  private def choose(condition: ExtractedExpr, yes: ExtractedExpr, no: ExtractedExpr): ExtractedExpr =
    EMatch("Bool", condition, List(("True", Nil, yes), ("False", Nil, no)))

  /** The program without `BigUInt`. It stays as it is if the program replaces that part of the library. */
  def lower(env: ElabEnv, module: ExtractedModule): ExtractedModule =
    if (!FastDefinitions.fromLibrary(env, Name)) module
    else {
      val fast = operations ++ (if (FastDefinitions.fromLibrary(env, "WellFounded")) divisions else Nil)
      new Lowering(env.positions).module(module, fast)
    }

  private final class Lowering(positions: Option[Positions]) {
    private var count = 0
    private def fresh(): String = { count += 1; s"number$$$count" }

    def module(m: ExtractedModule, fast: Map[String, List[ExtractedExpr] => ExtractedExpr]): ExtractedModule = m.copy(
      dataDecls = m.dataDecls.filter(_.name != Name).map(d =>
        d.copy(constructors = d.constructors.map(c => c.copy(fields = c.fields.map((n, t) => n -> ty(t)))))),
      defDecls = m.defDecls.map { d =>
        val body = fast.get(d.name).fold(expr(d.body)) { f =>
          val e = f(d.valueParams.map((n, _) => EVar(n)))
          positions.foreach(_.copy(d.body, e))
          e
        }
        d.copy(valueParams = d.valueParams.map((n, t) => n -> ty(t)), returnType = ty(d.returnType), body = body)
      })

    private def ty(t: ExtractedType): ExtractedType = t match {
      case Number => TZ
      case TInd(n, args) => TInd(n, args.map(ty))
      case TFun(a, b) => TFun(ty(a), ty(b))
      case _ => t
    }

    private def plus(e: ExtractedExpr, n: BigInt): ExtractedExpr = e match {
      case EZLit(m) => EZLit(m + n)
      case _ => EZOp(ZPrimOp.Add, List(e, EZLit(n)))
    }

    private def expr(e: ExtractedExpr): ExtractedExpr = {
      val result = e match {
        case ECtor(Name, "Zero", _, _) => zero
        case ECtor(Name, _, _, Nil) => val n = fresh(); ELam(n, TZ, plus(EVar(n), 1))
        case ECtor(Name, _, _, _) =>
          // A literal is a long chain of `Succ`.
          var n = BigInt(0)
          var rest = e
          var more = true
          while (more) rest match {
            case ECtor(Name, "Succ", _, List(inner)) => n += 1; rest = inner
            case _ => more = false
          }
          plus(expr(rest), n)
        case EApp(EConst("bigUIntLiteral", _), digits) =>
          def value(d: ExtractedExpr): Option[BigInt] = d match {
            case ECtor("BinaryDigits", "End", _, _) => Some(0)
            case ECtor("BinaryDigits", ctor, _, List(rest)) => value(rest).map(n => 2 * n + (if (ctor == "Odd") 1 else 0))
            case _ => None
          }
          value(digits).fold(EApp(expr(EConst("bigUIntLiteral", Nil)), expr(digits)))(EZLit(_))
        case EMatch(Name, scrutinee, branches) =>
          val value = expr(scrutinee)
          def on(s: ExtractedExpr) = {
            val cases = branches.map { (ctor, names, body) =>
              val inner = expr(body)
              // The smaller number is only computed where it is used.
              ctor -> names.headOption.filter(mentions(body, _)).fold(inner)(n => ELet(n, EZOp(ZPrimOp.Sub, List(s, EZLit(1))), inner))
            }.toMap
            choose(EZOp(ZPrimOp.Eq, List(s, zero)), cases("Zero"), cases("Succ"))
          }
          value match {
            // The branch may bind the name of the number again.
            case EVar(n) if !branches.exists(_._2.contains(n)) => on(value)
            case _ => val n = fresh(); ELet(n, value, on(EVar(n)))
          }
        case EConst(n, types) => EConst(n, types.map(ty))
        case ECtor(ind, ctor, types, args) => ECtor(ind, ctor, types.map(ty), args.map(expr))
        case ELam(n, t, body) => ELam(n, ty(t), expr(body))
        case EApp(f, a) => EApp(expr(f), expr(a))
        case ELet(n, value, body) => ELet(n, expr(value), expr(body))
        case EMatch(ind, value, branches) => EMatch(ind, expr(value), branches.map((c, ns, body) => (c, ns, expr(body))))
        case EZOp(op, args) => EZOp(op, args.map(expr))
        case EStrOp(op, args) => EStrOp(op, args.map(expr))
        case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EVar(_) => e
      }
      if (result ne zero) positions.foreach(_.copy(e, result))
      result
    }
  }

  private def mentions(e: ExtractedExpr, name: String): Boolean = e match {
    case EVar(n) => n == name
    case ELam(n, _, body) => n != name && mentions(body, name)
    case ELet(n, value, body) => mentions(value, name) || (n != name && mentions(body, name))
    case EMatch(_, value, branches) => mentions(value, name) || branches.exists((_, ns, body) => !ns.contains(name) && mentions(body, name))
    case EApp(f, a) => mentions(f, name) || mentions(a, name)
    case ECtor(Name, "Succ", _, List(_)) =>
      var rest = e
      while (rest match { case ECtor(Name, "Succ", _, List(n)) => rest = n; true; case _ => false }) ()
      mentions(rest, name)
    case ECtor(_, _, _, args) => args.exists(mentions(_, name))
    case EZOp(_, args) => args.exists(mentions(_, name))
    case EStrOp(_, args) => args.exists(mentions(_, name))
    case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EConst(_, _) => false
  }
}
