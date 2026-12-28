package tautic.tactic

import scala.collection.mutable
import tautic.kernel.*
import tautic.tactic.OmegaTactic.ArithAtom

/**
 * Proves facts about `BigUInt` by proving them about `BigInt`.
 *
 * Every hypothesis and the goal are carried over with the lemmas `bigUIntBig...` of `BigUInt.taut`. Subtraction and
 * inequalities (`!==`) split the proof into two cases each. `ZOmegaTactic` proves the cases.
 */
private[tactic] object BigUIntToInteger {

  private val Lemmas = List(
    "bigUIntToBigInt", "bigUIntBigPlus", "bigUIntBigTimes", "bigUIntBigSucc", "bigUIntBigNonNegative", "bigUIntBigLe", "bigUIntBigLeBack", "bigUIntBigNotLe",
    "bigUIntBigEq", "bigUIntBigEqBack", "bigUIntBigDiffers", "beqFalseToDiffers", "differsToBeqFalse", "bigUIntBigMinus",
    "leToBle", "bleToLe", "leSuccToBleFalse", "leToBltFalse", "bleFalseToLeSucc", "bltFalseToLe", "eqToBeq", "beqToEq"
  )

  /** Every case doubles the work. */
  private val MaxSplits = 5

  /** A numeral takes one step for each unit. */
  private val MaxNumeral = 2000

  private val BigUInt = Term.Ind("BigUInt")
  private val False = Term.Ind("False")
  private val BoolTrue = Term.Ctor("Bool", "True")
  private val BoolFalse = Term.Ctor("Bool", "False")

  def isAvailable(env: KernelEnv): Boolean = Lemmas.forall(env.contains) && env.inductives.contains("Or")

  def solveGoal(env: KernelEnv, ctx: LocalCtx, target: Term): Option[Term] =
    try prove(env, ctx, target).filter(proof => TypeChecker.check(env, ctx, proof, target).isRight)
    catch { case _: TooLarge => None }

  private final class TooLarge extends RuntimeException(null, null, false, false)

  private def lemma(name: String, args: Term*): Term = Term.apps(Term.Const(name), args.toList)
  private def succ(a: Term): Term = Term.App(Term.Ctor("BigUInt", "Succ"), a)
  private def integer(a: Term): Term = lemma("bigUIntToBigInt", a)
  private def equal(ty: Term, a: Term, b: Term): Term = Term.apps(Term.Ind("Eq"), List(ty, a, b))
  private def refl(ty: Term, a: Term): Term = Term.apps(Term.Ctor("Eq", "Refl"), List(ty, a))
  private def holds(op: ZPrimOp, a: Term, b: Term): Term = equal(Term.Ind("Bool"), Term.ZOp(op, List(a, b)), BoolTrue)

  private def flip(flipped: Boolean, test: Term, answer: Term)(h: Term): Term =
    if (flipped) OmegaTactic.mkBoolEqSym(test, answer, h) else h

  private def prove(env: KernelEnv, ctx: LocalCtx, target: Term): Option[Term] = {
    val norm = NbE.normalize(env, ctx, target)
    norm match {
      case Term.Pi(name, dom, False) =>
        prove(env, ctx.push(name, dom), False).map(Term.Lam(name, dom, _))
      case _ =>
        Term.splitApps(norm) match {
          case (Term.Ind("And"), List(p, q)) =>
            for { a <- prove(env, ctx, p); b <- prove(env, ctx, q) } yield Term.apps(Term.Ctor("And", "Intro"), List(p, q, a, b))
          case _ => OmegaTactic.classifyBeqFalse(norm) match {
            case Some((a, b, flipped)) =>
              prove(env, ctx, Term.Pi("_", equal(BigUInt, a, b), False)).map { differs =>
                flip(flipped, lemma("beq", a, b), BoolFalse)(lemma("differsToBeqFalse", a, b, differs))
              }
            case None => translate(env, ctx, target, norm, Nil)
          }
        }
    }
  }

  /** The integer for the BigUInt `term`, multiplied out, and a proof that `bigUIntToBigInt(term)` equals it. */
  private final case class Image(term: Term, value: Term, proof: Term) {
    def shift: Image = Image(Term.shift(term, 1), Term.shift(value, 1), Term.shift(proof, 1))
  }

  /** The value of the difference `a - b` in one case. */
  private final case class Known(image: Image, a: Term, b: Term) {
    def shift: Known = Known(image.shift, Term.shift(a, 1), Term.shift(b, 1))
  }

  /** The value of `a - b` depends on which of them is larger. */
  private final class Subtraction(val term: Term, val a: Image, val b: Image) extends RuntimeException(null, null, false, false)

  private def about(name: String, a: Image, b: Image, more: Term*): Term =
    lemma(name, Seq(a.term, b.term, a.value, b.value, a.proof, b.proof) ++ more*)

  /** `subtractions` holds the differences whose value is known in this case. */
  private def translate(env: KernelEnv, ctx: LocalCtx, target: Term, norm: Term, subtractions: List[Known]): Option[Term] =
    try new Translation(env, ctx, subtractions).prove(target, norm)
    catch {
      case s: Subtraction if subtractions.size < MaxSplits =>
        def case_(order: Term, value: Term): (Term, Term, Term) = (order, equal(Term.ZType, integer(s.term), value), value)
        val enough = case_(holds(ZPrimOp.Le, s.b.value, s.a.value), Term.ZOp(ZPrimOp.Sub, List(s.a.value, s.b.value)))
        val tooSmall = case_(holds(ZPrimOp.Lt, s.a.value, s.b.value), Term.ZLit(0))
        def both(c: (Term, Term, Term)) = Term.apps(Term.Ind("And"), List(c._1, c._2))
        def branch(c: (Term, Term, Term)) = {
          val proof = ZOmegaTactic.buildAndRight(Term.shift(c._1, 1), Term.shift(c._2, 1), Term.Var(0))
          val known = Known(Image(Term.shift(s.term, 1), Term.shift(c._3, 1), proof), Term.shift(s.a.term, 1), Term.shift(s.b.term, 1))
          translate(env, ctx.push("_case", both(c)), Term.shift(target, 1), Term.shift(norm, 1), known :: subtractions.map(_.shift))
        }
        for { left <- branch(enough); right <- branch(tooSmall) }
          yield either(both(enough), both(tooSmall), target, about("bigUIntBigMinus", s.a, s.b), left, right)
      case _: Subtraction => None
    }

  /** Prove `target` from a proof of `p` or `q`. */
  private def either(p: Term, q: Term, target: Term, proof: Term, left: Term, right: Term): Term =
    Term.Match("Or", List(p, q), Term.Lam("_", Term.apps(Term.Ind("Or"), List(p, q)), Term.shift(target, 1)), proof,
      List(MatchBranch("Inl", List("_case"), left), MatchBranch("Inr", List("_case"), right)))

  private final class Translation(env: KernelEnv, ctx: LocalCtx, subtractions: List[Known]) {
    private final case class Fact(prop: Term, proof: Term)
    private final case class Split(left: Term, right: Term, proof: Term)

    private val facts = mutable.ListBuffer.empty[Fact]
    private val splits = mutable.ListBuffer.empty[Split]
    private val atoms = mutable.HashSet.empty[Term]

    def prove(target: Term, norm: Term): Option[Term] =
      goal(target, norm).flatMap { (needed, wrap) =>
        for (i <- ctx.entries.indices; ty <- ctx.lookupType(i)) assume(Term.Var(i), ty, 4)
        for (known <- subtractions) { image(known.a); image(known.b) } // Their parts are not negative.
        if (splits.size > MaxSplits) None else cases(ctx, splits.toList, facts.toList, needed).map(wrap)
      }

    /** What has to be proved about integers, and how the goal follows from it. */
    private def goal(target: Term, norm: Term): Option[(Term, Term => Term)] = {
      def atMost(a: Term, b: Term)(wrap: Term => Term) = {
        val (x, y) = (image(a), image(b))
        Some((holds(ZPrimOp.Le, x.value, y.value), (h: Term) => wrap(about("bigUIntBigLeBack", x, y, h))))
      }
      def same(a: Term, b: Term)(wrap: Term => Term) = {
        val (x, y) = (image(a), image(b))
        Some((equal(Term.ZType, x.value, y.value), (h: Term) => wrap(about("bigUIntBigEqBack", x, y, h))))
      }

      if (norm == False || ZOmegaTactic.isAboutIntegers(env, ctx, norm)) Some((norm, identity[Term]))
      else OmegaTactic.classifyProp(env, ctx, target) match {
        case Some(ArithAtom.ALe(a, b)) => atMost(a, b)(identity)
        case Some(ArithAtom.ALt(a, b)) => atMost(succ(a), b)(lemma("leToBle", succ(a), b, _))
        case Some(ArithAtom.ABle(a, b, true, flipped)) =>
          atMost(a, b)(h => flip(flipped, lemma("ble", a, b), BoolTrue)(lemma("leToBle", a, b, h)))
        case Some(ArithAtom.ABle(a, b, false, flipped)) =>
          atMost(succ(b), a)(h => flip(flipped, lemma("ble", a, b), BoolFalse)(lemma("leSuccToBleFalse", a, b, h)))
        case Some(ArithAtom.ABlt(a, b, true, flipped)) =>
          atMost(succ(a), b)(h => flip(flipped, lemma("ble", succ(a), b), BoolTrue)(lemma("leToBle", succ(a), b, h)))
        case Some(ArithAtom.ABlt(a, b, false, flipped)) =>
          atMost(b, a)(h => flip(flipped, lemma("blt", a, b), BoolFalse)(lemma("leToBltFalse", a, b, h)))
        case Some(ArithAtom.ABeqTrue(a, b, flipped)) =>
          same(a, b)(h => flip(flipped, lemma("beq", a, b), BoolTrue)(lemma("eqToBeq", a, b, h)))
        case Some(ArithAtom.ANatEq(a, b)) => same(a, b)(identity)
        case _ => None
      }
    }

    /** Carry over what `proof` proves, if it is about BigUInt. */
    private def assume(proof: Term, prop: Term, depth: Int): Unit = {
      def atMost(a: Term, b: Term, h: Term): Unit = {
        val (x, y) = (image(a), image(b))
        facts += Fact(holds(ZPrimOp.Le, x.value, y.value), about("bigUIntBigLe", x, y, h))
      }
      def same(a: Term, b: Term, h: Term): Unit = {
        val (x, y) = (image(a), image(b))
        facts += Fact(equal(Term.ZType, x.value, y.value), about("bigUIntBigEq", x, y, h))
      }
      def differs(a: Term, b: Term, h: Term): Unit = {
        val (x, y) = (image(a), image(b))
        splits += Split(holds(ZPrimOp.Lt, x.value, y.value), holds(ZPrimOp.Lt, y.value, x.value), about("bigUIntBigDiffers", x, y, h))
      }
      def notAtMost(a: Term, b: Term, h: Term): Unit = {
        val (x, y) = (image(a), image(b))
        facts += Fact(holds(ZPrimOp.Lt, y.value, x.value), about("bigUIntBigNotLe", x, y, h))
      }
      // `h` rules out ble(a, b) === true.
      def notBle(a: Term, b: Term, h: Term): Unit = {
        val (a1, b1) = (Term.shift(a, 1), Term.shift(b, 1))
        notAtMost(a, b, Term.Lam("_le", Term.apps(Term.Ind("Le"), List(a, b)), Term.App(Term.shift(h, 1), lemma("leToBle", a1, b1, Term.Var(0)))))
      }

      OmegaTactic.classifyProp(env, ctx, prop) match {
        case Some(ArithAtom.ALe(a, b)) => atMost(a, b, proof)
        case Some(ArithAtom.ALt(a, b)) => atMost(succ(a), b, lemma("bleToLe", succ(a), b, proof))
        case Some(ArithAtom.ABle(a, b, true, flipped)) =>
          atMost(a, b, lemma("bleToLe", a, b, flip(flipped, BoolTrue, lemma("ble", a, b))(proof)))
        case Some(ArithAtom.ABle(a, b, false, flipped)) =>
          atMost(succ(b), a, lemma("bleFalseToLeSucc", a, b, flip(flipped, BoolFalse, lemma("ble", a, b))(proof)))
        case Some(ArithAtom.ABlt(a, b, true, flipped)) =>
          atMost(succ(a), b, lemma("bleToLe", succ(a), b, flip(flipped, BoolTrue, lemma("ble", succ(a), b))(proof)))
        case Some(ArithAtom.ABlt(a, b, false, flipped)) =>
          atMost(b, a, lemma("bltFalseToLe", a, b, flip(flipped, BoolFalse, lemma("blt", a, b))(proof)))
        case Some(ArithAtom.ABeqTrue(a, b, flipped)) =>
          same(a, b, lemma("beqToEq", a, b, flip(flipped, BoolTrue, lemma("beq", a, b))(proof)))
        case Some(ArithAtom.ANatEq(a, b)) => same(a, b, proof)
        case Some(_) => ()
        case None =>
          val norm = NbE.normalize(env, ctx, prop)
          (norm, Term.splitApps(norm)) match {
            case (Term.Pi(_, dom, False), _) => OmegaTactic.classifyProp(env, ctx, dom) match {
              case Some(ArithAtom.ANatEq(a, b)) => differs(a, b, proof)
              case Some(ArithAtom.ALe(a, b)) => notAtMost(a, b, proof)
              case Some(ArithAtom.ALt(a, b)) => notBle(succ(a), b, proof)
              case Some(ArithAtom.ABle(a, b, true, false)) => notBle(a, b, proof)
              case _ => ()
            }
            case (_, (Term.Ind("And"), List(p, q))) if depth > 0 =>
              assume(ZOmegaTactic.buildAndLeft(p, q, proof), p, depth - 1)
              assume(ZOmegaTactic.buildAndRight(p, q, proof), q, depth - 1)
            case _ => OmegaTactic.classifyBeqFalse(norm).foreach { (a, b, flipped) =>
              differs(a, b, lemma("beqFalseToDiffers", a, b, flip(flipped, BoolFalse, lemma("beq", a, b))(proof)))
            }
          }
      }
    }

    private def image(term: Term): Image = {
      def combine(op: ZPrimOp, name: String, a: Term, b: Term) = {
        val (x, y) = (image(a), image(b))
        Image(term, Term.ZOp(op, List(x.value, y.value)), about(name, x, y))
      }
      numeral(term) match {
        case (0, Term.Ctor("BigUInt", "Zero")) => Image(term, Term.ZLit(0), refl(Term.ZType, Term.ZLit(0)))
        case (0, Pretty.LargeNumber(n)) if env.contains("bigUIntLiteralToBigInt") =>
          Image(term, Term.ZLit(n), lemma("bigUIntLiteralToBigInt", Pretty.LargeNumber.digits(n)))
        case (0, _) => Term.splitApps(term) match {
          case (head, List(a, b)) if ArithTactic.isAddHead(head) => combine(ZPrimOp.Add, "bigUIntBigPlus", a, b)
          case (head, List(a, b)) if ArithTactic.isMulHead(head) => combine(ZPrimOp.Mul, "bigUIntBigTimes", a, b)
          case (head, args) =>
            val norm = NbE.normalize(env, ctx, term)
            val isMinus = args.size == 2 && (head match { case Term.Const("sub") | Term.Fix("sub", _, _, _) => true case _ => false })
            if (isMinus) subtractions.find(_.image.term == norm) match {
              case Some(known) => known.image.copy(term = term)
              case None => throw new Subtraction(norm, image(args(0)), image(args(1)))
            }
            else if (norm != term) image(norm).copy(term = term)
            else {
              val value = integer(norm)
              if (atoms.add(norm)) facts += Fact(holds(ZPrimOp.Le, Term.ZLit(0), value), lemma("bigUIntBigNonNegative", norm))
              Image(term, value, refl(Term.ZType, value))
            }
        }
        case (n, Term.Ctor("BigUInt", "Zero")) => Image(term, Term.ZLit(n), refl(Term.ZType, Term.ZLit(n)))
        case (n, rest) =>
          val x = image(rest)
          val count = ArithTactic.bigUIntLit(n)
          Image(term, Term.ZOp(ZPrimOp.Add, List(Term.ZLit(n), x.value)),
            lemma("bigUIntBigPlus", count, rest, Term.ZLit(n), x.value, refl(Term.ZType, Term.ZLit(n)), x.proof))
      }
    }

    /** How often `Succ` is applied, and to what. */
    private def numeral(term: Term): (Int, Term) = {
      var (count, rest) = (0, term)
      var more = true
      while (more) rest match {
        case Term.App(Term.Ctor("BigUInt", "Succ"), before) =>
          count += 1
          if (count > MaxNumeral) throw new TooLarge
          rest = before
        case _ => more = false
      }
      (count, rest)
    }

    private def cases(ctx: LocalCtx, splits: List[Split], facts: List[Fact], needed: Term): Option[Term] = splits match {
      case Split(p, q, proof) :: rest =>
        def branch(assumed: Term) = cases(
          ctx.push("_case", assumed),
          rest.map(s => Split(Term.shift(s.left, 1), Term.shift(s.right, 1), Term.shift(s.proof, 1))),
          facts.map(f => Fact(Term.shift(f.prop, 1), Term.shift(f.proof, 1))),
          Term.shift(needed, 1))
        for { left <- branch(p); right <- branch(q) } yield either(p, q, needed, proof, left, right)
      case Nil =>
        val props = facts.zipWithIndex.map((f, i) => Binder(s"_fact$i", Term.shift(f.prop, i)))
        val inner = props.foldLeft(ctx)((c, b) => c.push(b.name, b.ty))
        ZOmegaTactic.solveGoal(env, inner, Term.shift(needed, props.size)).map(proof => Term.apps(Term.lams(props, proof), facts.map(_.proof)))
    }
  }
}
