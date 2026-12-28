package tautic.own

import tautic.extract.*
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedType.TInd
import tautic.util.Positions

/** Clones the value of a trait at each use. The compiler passes these values to `using` parameters,
  * so nobody could write the `clone` that the ownership check would ask for. */
private[own] object TraitValues {
  def share(module: ExtractedModule, traits: Set[String], positions: Positions): ExtractedModule =
    if (!module.dataDecls.exists(d => traits(d.name))) module
    else {
      val fields = module.dataDecls.flatMap(d => d.constructors.map(c => (d.name, c.name) -> c.fields.map(_._2))).toMap

      def add(scope: Map[String, ExtractedType], name: String, ty: ExtractedType) = ty match {
        case TInd(t, _) if traits(t) => scope.updated(name, ty)
        case _ => scope - name
      }

      def clone(name: String, ty: ExtractedType) = EApp(EConst(OwnershipCheck.CloneName, List(ty)), EVar(name))

      def function(e: ExtractedExpr, scope: Map[String, ExtractedType]): ExtractedExpr = e match {
        case ELam(n, ty, body) =>
          val result = ELam(n, ty, function(body, add(scope, n, ty)))
          positions.copy(e, result)
          result
        case _ => visit(e, scope)
      }

      def visit(e: ExtractedExpr, scope: Map[String, ExtractedType]): ExtractedExpr = {
        val result = e match {
          case EVar(n) => scope.get(n).fold(e)(clone(n, _))
          // A clone that is written down already.
          case EApp(EConst(OwnershipCheck.CloneName, _), EVar(_)) => e
          case EApp(f, a) => EApp(visit(f, scope), visit(a, scope))
          case EZOp(op, args) => EZOp(op, args.map(visit(_, scope)))
          case EStrOp(op, args) => EStrOp(op, args.map(visit(_, scope)))
          case ECtor(ind, ctor, types, args) => ECtor(ind, ctor, types, args.map(visit(_, scope)))
          case ELam(_, _, _) =>
            // A closure takes what it uses with it, so each one gets a clone of its own.
            val inside = function(e, scope)
            scope.toList.filter((n, _) => mentions(e, n)).sortBy(_._1).foldLeft(inside) { case (f, (n, ty)) => ELet(n, clone(n, ty), f) }
          case ELet(n, value, body) => ELet(n, visit(value, scope), visit(body, scope - n))
          case EMatch(ind, value, branches) =>
            EMatch(ind, visit(value, scope), branches.map { (ctor, names, body) =>
              val inner = names.zip(fields.getOrElse((ind, ctor), Nil)).foldLeft(scope -- names)((s, f) => add(s, f._1, f._2))
              (ctor, names, visit(body, inner))
            })
          case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EConst(_, _) => e
        }
        positions.copy(e, result)
        result
      }

      module.copy(defDecls = module.defDecls.map(d =>
        d.copy(body = visit(d.body, d.valueParams.foldLeft(Map.empty[String, ExtractedType])((s, p) => add(s, p._1, p._2))))))
    }

  private def mentions(e: ExtractedExpr, name: String): Boolean = e match {
    case EVar(n) => n == name
    case EApp(f, a) => mentions(f, name) || mentions(a, name)
    case EZOp(_, args) => args.exists(mentions(_, name))
    case EStrOp(_, args) => args.exists(mentions(_, name))
    case ECtor(_, _, _, args) => args.exists(mentions(_, name))
    case ELam(n, _, body) => n != name && mentions(body, name)
    case ELet(n, value, body) => mentions(value, name) || n != name && mentions(body, name)
    case EMatch(_, value, branches) => mentions(value, name) || branches.exists((_, ns, body) => !ns.contains(name) && mentions(body, name))
    case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EConst(_, _) => false
  }
}
