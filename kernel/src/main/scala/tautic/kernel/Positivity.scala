package tautic.kernel

import scala.util.boundary
import scala.util.boundary.break

/**
 * Strict positivity checker for a block of inductive type declarations.
 *
 * Guarantees that no type of the block occurs in a negative position (to the left of an
 * arrow `->`), nor inside an index or an arbitrary application argument, preventing Curry's
 * paradox and non-terminating inhabitants of False.
 *
 * A field may also pass a type of the block to an inductive type registered before, as in
 * `List[Rose[A]]`. The constructors of that container are then checked with its parameters
 * filled in, as if the instance were one more type of the block.
 */
object Positivity {

  /** Instances of containers that one block may use. Bounds the search through types whose parameters grow. */
  private val MaxInstances = 64

  /** Check every constructor of `block`. Returns the names of the containers that it is nested in. */
  def checkBlock(kernelEnv: KernelEnv, block: List[IndEntry]): Either[String, Set[String]] = boundary {
    val containers = Set.newBuilder[String]
    for (inductive <- block) {
      val checker = new Checker(kernelEnv, block, inductive)
      for (constructor <- inductive.constructors)
        checker.constructor(constructor) match {
          case Left(reason) => break(Left(reason))
          case Right(())    => ()
        }
      containers ++= checker.containers
    }
    Right(containers.result())
  }

  private final class Checker(kernelEnv: KernelEnv, block: List[IndEntry], inductive: IndEntry) {
    private val names = block.map(_.name).toSet
    private val paramCtx = LocalCtx.empty.pushBinders(inductive.params)
    /** Containers with their parameters, in the scope of the parameters of `inductive`. */
    private var instances = Set.empty[(String, List[Term])]

    def containers: Set[String] = instances.map(_._1)

    private def mentions(t: Term): Boolean = names.exists(Term.mentionsInd(t, _))

    def constructor(c: CtorEntry): Either[String, Unit] = boundary {
      var fieldCtx = paramCtx
      for (field <- c.fields) {
        positive(fieldCtx, NbE.normalize(kernelEnv, fieldCtx, field.ty)) match {
          case Left(reason) =>
            break(
              Left(
                s"Strict positivity violation in constructor '${inductive.name}.${c.name}', " +
                  s"field '${field.name}': $reason"
              )
            )
          case Right(()) => ()
        }
        fieldCtx = fieldCtx.push(field.name, field.ty)
      }
      for ((resultIndex, position) <- c.resultIndices.zipWithIndex) {
        val normalizedIndex = NbE.normalize(kernelEnv, fieldCtx, resultIndex)
        names.find(Term.mentionsInd(normalizedIndex, _)).foreach { name =>
          break(
            Left(
              s"Inductive type '$name' cannot appear in result index #$position of constructor '${inductive.name}.${c.name}'"
            )
          )
        }
      }
      Right(())
    }

    /**
     * A normal type T is strictly positive in the block iff:
     * 1. no type of the block occurs in T; OR
     * 2. T is `Pi(x: A, B)` where none occurs in A, and B is strictly positive; OR
     * 3. T is `Ind(name)(args...)` with `name` in the block where none occurs in `args`; OR
     * 4. T is an instance of a container that `instance` accepts.
     */
    private def positive(ctx: LocalCtx, fieldType: Term): Either[String, Unit] =
      names.find(Term.mentionsInd(fieldType, _)) match {
        case None => Right(())
        case Some(found) =>
          fieldType match {
            case Term.Pi(name, domain, codomain) =>
              if (mentions(domain)) Left(s"inductive type '$found' occurs in a negative position (to the left of '=>')")
              else positive(ctx.push(name, domain), codomain)
            case other =>
              val (head, args) = Term.splitApps(other)
              head match {
                case Term.Ind(name) if names.contains(name) =>
                  if (args.exists(mentions)) Left(s"inductive type '$found' occurs inside its own type arguments")
                  else Right(())
                case Term.Ind(name) if kernelEnv.inductives.contains(name) =>
                  instance(ctx, kernelEnv.inductives(name), args, found)
                case _ =>
                  Left(s"inductive type '$found' occurs in a non-strictly-positive position inside '${Pretty.show(other, ctx.names)}'")
              }
          }
      }

    private def instance(ctx: LocalCtx, container: IndEntry, args: List[Term], found: String): Either[String, Unit] = boundary {
      val locals = ctx.depth - paramCtx.depth
      val (params, indices) = args.splitAt(container.numParams)
      if (args.length != container.numParams + container.numIndices || indices.exists(mentions))
        break(Left(s"inductive type '$found' occurs in an index of '${container.name}'"))
      if (container.sort != inductive.sort)
        break(Left(s"inductive type '$found' occurs inside '${container.name}', which lives in ${container.sort} and not in ${inductive.sort}"))
      if (params.exists(p => (0 until locals).exists(Term.freeVarOccurs(p, _))))
        break(Left(s"the parameters of '${container.name}' depend on another field, so '$found' cannot occur in them"))
      val outer = params.map(Term.shift(_, -locals))
      if (!instances.contains(container.name -> outer)) {
        val members = container.family.toList.sorted.flatMap(kernelEnv.inductives.get)
        // A member with other parameters is another instance. Members of a block share their parameters.
        instances ++= members.map(_.name -> outer)
        if (instances.size > MaxInstances)
          break(Left(s"inductive type '$found' is nested in too many different instances of '${container.name}'"))
        for (member <- members) {
          def bad(where: String) = Left(s"inductive type '$found' cannot be a parameter of '${container.name}': $where")
          var indexCtx = paramCtx
          for (index <- member.instantiateIndices(outer)) {
            if (mentions(NbE.normalize(kernelEnv, indexCtx, index.ty)))
              break(bad(s"it occurs in the type of index '${index.name}' of '${member.name}'"))
            indexCtx = indexCtx.push(index.name, index.ty)
          }
          for (c <- member.constructors) {
            var fieldCtx = paramCtx
            for (field <- member.instantiateFields(c, outer)) {
              positive(fieldCtx, NbE.normalize(kernelEnv, fieldCtx, field.ty)) match {
                case Left(reason) => break(bad(s"in field '${field.name}' of '${member.name}.${c.name}', $reason"))
                case Right(())    => ()
              }
              fieldCtx = fieldCtx.push(field.name, field.ty)
            }
            if (member.instantiateResultIndices(c, outer).exists(i => mentions(NbE.normalize(kernelEnv, fieldCtx, i))))
              break(bad(s"it occurs in a result index of '${member.name}.${c.name}'"))
          }
        }
      }
      Right(())
    }
  }
}
