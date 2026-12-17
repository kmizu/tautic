package tautic.elab

import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.Term
import tautic.syntax.*
import tautic.syntax.SurfaceExpr.*
import tautic.syntax.BlockStatement.LocalVal
import tautic.util.{Diagnostic, Span}

/** Conservative provenance of immutable inputs. IDs denote bindings, not
  * equal strings. A closure or aggregate keeps the roots of its inputs. */
private[elab] object Aliases {
  private val open = Set("withOwner", "withOwners")
  def references(t: Any, names: Set[String]): Boolean = t match {
    case VarExpr(n, _) => names(n)
    case SelectExpr(r, n, _) => names(n) || references(r, names)
    case p: Product => p.productIterator.exists(x => references(x, names))
    case _ => false
  }

  def check(env: ElabEnv, params: List[ParamBinder], body: SurfaceExpr): Either[Diagnostic, List[Boolean]] = {
    val builtins = open.filterNot(env.kernelEnv.contains)
    if (!references(body, builtins ++ env.consuming.keySet)) Right(Nil)
    else boundary {
      type Roots = Set[Int]
      type Scope = Map[String, Roots]
      var id = 0
      def fresh(): Roots = { id += 1; Set(id) }
      def reject(at: Span, why: String): Nothing = break(Left(Ownership.error(at, why)))
      // Top-level values and functions may close over the same constant.
      // Follow kernel references once per declaration, including imports.
      val globals = scala.collection.mutable.Map.empty[String, Roots]
      def global(n: String): Roots = globals.getOrElse(n, {
        globals(n) = Set.empty
        val roots = env.kernelEnv.defs.get(n).filterNot(_.isProperty).map { d =>
          val self = if (d.paramArity == 0 && !d.ty.isInstanceOf[Term.Pi]) fresh() else Set.empty[Int]
          self ++ Term.referencedConsts(d.body).flatMap(global)
        }.getOrElse(Set.empty[Int])
        globals(n) = roots
        roots
      })
      var invalid = Set.empty[Int]
      def independent(roots: Roots): Roots = if (roots.isEmpty) fresh() else roots
      def pattern(t: Any): Set[String] = t match {
        case Pattern.Var(n, _) => Set(n)
        case p: Product => p.productIterator.flatMap(pattern).toSet
        case _ => Set.empty
      }
      def consume(f: String, args: List[SurfaceExpr], scope: Scope, at: Span): Roots = {
        val mask = env.consuming(f)
        if (args.size != mask.size) reject(at, s"Consuming function '$f' requires a complete call")
        val values = args.map(scan(_, scope))
        var moved = Set.empty[Int]
        var kept = Set.empty[Int]
        for ((roots, transfers) <- values.zip(mask)) {
          if (roots.exists(invalid) || roots.exists(moved) || (transfers && roots.exists(kept)))
            reject(at, s"Overlapping arguments in consuming call to '$f'")
          if (transfers) moved ++= roots else kept ++= roots
        }
        invalid ++= moved
        kept ++ fresh()
      }
      def scan(t: Any, scope: Scope): Roots = t match {
        case CallExpr(TypeAppExpr(VarExpr(f, _), types, _), args, at)
            if env.consuming.contains(f) && !scope.contains(f) =>
          if (types.size != env.implicitParamCounts.getOrElse(f, 0))
            reject(at, "Expected exactly the type arguments of a consuming function")
          types.foreach(scan(_, scope))
          consume(f, args, scope, at)
        case CallExpr(VarExpr(f, _), args, at) if env.consuming.contains(f) && !scope.contains(f) =>
          consume(f, args, scope, at)
        case CallExpr(SelectExpr(r, f, _), args, at) if env.consuming.contains(f) =>
          r match {
            case VarExpr(m, _) if env.loadedModules(m) => consume(f, args, scope, at)
            case _ => consume(f, r :: args, scope, at)
          }
        case SelectExpr(_, f, at) if env.consuming.contains(f) =>
          reject(at, s"Use a direct call to consuming function '$f'")
        case VarExpr(f, at) if env.consuming.contains(f) && !scope.contains(f) =>
          reject(at, s"Consuming function '$f' cannot escape as an ordinary value")
        case VarExpr(n, at) =>
          val roots = scope.getOrElse(n, global(n))
          if (roots.exists(invalid)) reject(at, s"Alias '$n' refers to a transferred value")
          roots
        case SelectExpr(VarExpr(module, _), n, at) if env.loadedModules(module) =>
          scan(VarExpr(n, at), Map.empty)
        case CallExpr(VarExpr(f, _), args, at) if builtins(f) && !scope.contains(f) =>
          args.lastOption match {
            case Some(ArrowExpr(bs, inner, false, _)) if bs.size + 1 == args.size =>
              var all = Set.empty[Int]
              args.init.foreach { v =>
                val roots = scan(v, scope)
                if (all.exists(invalid)) reject(v.span, "An earlier argument is no longer live")
                if (roots.exists(all)) reject(v.span, "Multiple owners for the same input")
                all ++= roots
              }
              invalid ++= all
              val local = scope ++ bs.map(b => b.name -> fresh())
              scan(inner, local)
              fresh() // only the returned result gets a fresh usable identity
            case _ => reject(at, "Expected one owner binder per input")
          }
        case BlockExpr(stmts, result, _) =>
          var local = scope
          stmts.foreach {
            case LocalVal(n, ty, value, _) =>
              scan(ty, local)
              local = local.updated(n, independent(scan(value, local)))
            case other => scan(other, local)
          }
          scan(result, local)
        case ArrowExpr(bs, inner, _, at) =>
          val prior = invalid
          val outer = scope.valuesIterator.flatten.toSet
          val bound = scope ++ bs.map(b => b.name -> fresh())
          val deps = scan(inner, bound)
          if (((invalid -- prior) intersect outer).nonEmpty)
            reject(at, "A reusable closure cannot consume a captured owner")
          invalid = prior
          // Include captures used only in intermediate statements.
          deps ++ scope.iterator.collect {
            case (n, roots) if !bs.exists(_.name == n) && references(inner, Set(n)) => roots
          }.flatten
        case IfExpr(c, yes, no, _) =>
          scan(c, scope)
          val before = invalid
          val a = scan(yes, scope)
          val after = invalid
          invalid = before
          val b = scan(no, scope)
          invalid ++= after
          a ++ b
        case MatchExpr(scrut, motive, cases, _) =>
          val roots = independent(scan(scrut, scope))
          scan(motive, scope)
          val before = invalid
          var after = before
          val out = cases.flatMap { c =>
            invalid = before
            val local = scope ++ pattern(c.pattern).map(_ -> roots)
            scan(c.guard, local)
            val deps = scan(c.body, local)
            after ++= invalid
            deps
          }
          invalid = after
          out.toSet
        case CallExpr(VarExpr(f, _), args, _) if !scope.contains(f) &&
            (env.ownership.get(f).exists(!_.transfers) ||
             (Set("strLen", "strIsBigInt", "strToBigInt")(f) && !env.kernelEnv.contains(f))) =>
          args.foreach(scan(_, scope))
          Set.empty // an observation returns a scalar, never the input
        case e: SurfaceExpr =>
          val roots = e.productIterator.flatMap(x => scan(x, scope)).toSet
          if (roots.exists(invalid)) reject(e.span, "An alias is held across an ownership transfer")
          roots
        case p: Product => p.productIterator.flatMap(x => scan(x, scope)).toSet
        case _ => Set.empty
      }
      val inputs = params.map(p => p.name -> fresh())
      scan(body, inputs.toMap)
      Right(inputs.map { (_, roots) => roots.exists(invalid) })
    }
  }
}
