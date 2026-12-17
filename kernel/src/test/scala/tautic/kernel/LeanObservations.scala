package tautic.kernel

import java.nio.file.{Files, Path}

/** Export closed typing judgments and open or closed conversions in the dependent fragment.
  * Each positive observation becomes a Lean proof obligation, discharged by reduction.
  */
object LeanObservations {
  import Term.*

  private def encode(t: Term): String = t match {
    case USort(Sort.Prop) => "(sort .prop)"
    case USort(Sort.Type(i)) if i >= 0 => s"(sort (.type $i))"
    case Var(i) if i >= 0 => s"(var $i)"
    case Pi(_, a, b) => s"(pi ${encode(a)} ${encode(b)})"
    case Lam(_, a, b) => s"(lam ${encode(a)} ${encode(b)})"
    case App(f, x) => s"(app ${encode(f)} ${encode(x)})"
    case _ => sys.error("Outside dependent fragment: " + t)
  }

  // Inspect Scala values directly, without using quote or normalize.
  private def view(v: Value, depth: Int): String = {
    def body(c: Closure): String = {
      val fresh = Value.VNeutral(NeutralHead.NVar(depth), Nil)
      view(NbE.applyClosure(KernelEnv.empty, c, fresh, new NbE.Fuel()), depth + 1)
    }
    v match {
      case Value.VSort(Sort.Prop) => "(.universe .prop)"
      case Value.VSort(Sort.Type(i)) if i >= 0 => s"(.universe (.type $i))"
      case Value.VPi(_, a, c) => s"(.prod ${view(a, depth)} (fun _ => ${body(c)}))"
      case Value.VLam(_, _, c) => s"(.fn (fun _ => ${body(c)}))"
      case Value.VNeutral(NeutralHead.NVar(l), args) if l >= 0 && l < depth =>
        args.foldLeft(s"(.free ${depth - l - 1})") {
          case (f, Eliminator.EApp(x)) => s"(.spine $f ${view(x, depth)})"
          case _ => sys.error("Non-application spine")
        }
      case _ => sys.error("Unexpected value outside dependent fragment")
    }
  }

  private def dataComparisons(out: StringBuilder): Unit = {
    val p = USort(Sort.Prop)
    val data = Sort.Type(0)
    val witness = Ind("Witness")
    val mark = Ind("Mark")
    val family = List(
      IndEntry("Witness", Nil, Nil, Sort.Prop, List("A", "B").map(CtorEntry(_, Nil, Nil))),
      IndEntry("Other", Nil, Nil, Sort.Prop, List(CtorEntry("A", Nil, Nil))),
      IndEntry("Mark", Nil, Nil, data, List("On", "Off").map(CtorEntry(_, Nil, Nil))),
      IndEntry("Box", List(Binder("P", p)), Nil, data,
        List(CtorEntry("Pack", List(Binder("m", mark), Binder("proof", Var(1)),
          Binder("fn", Pi("x", p, p))), Nil))),
      IndEntry("Wrap", Nil, Nil, data,
        List(CtorEntry("In", List(Binder("b", App(Ind("Box"), witness))), Nil))),
      IndEntry("Indexed", Nil, List(Binder("i", mark)), data, Nil)
    )
    val env = family.foldLeft(KernelEnv.empty) { (e, d) =>
      TypeChecker.checkInductive(e, d).fold(err => sys.error(err.message), identity)
    }
    val box = env.inductives("Box")
    require(box.ctor("Pack").get.fieldIsProp == List(false, true, false))
    out.append("open Tautic.Dependent.NbE.Data\ndef layout : Table := fun f c =>\n")
    for (d <- family; c <- env.inductives(d.name).constructors) {
      val fields = c.fieldIsProp.mkString("[", ", ", "]")
      out.append(s"""  if f = "${d.name}" ∧ c = "${c.name}" then ⟨${d.numParams}, $fields⟩ else\n""")
    }
    out.append("  ⟨0, []⟩\n")
    for ((d, i) <- family.zipWithIndex; (c, j) <- d.constructors.zipWithIndex) {
      var ctx = LocalCtx.empty.pushBinders(d.params)
      val sorts = c.fields.map { field =>
        val sort = TypeChecker.inferSort(env, ctx, field.ty).fold(e => sys.error(e.message), identity)
        ctx = ctx.push(field.name, field.ty)
        sort match {
          case Sort.Prop => ".prop"
          case Sort.Type(level) => s"(.type $level)"
        }
      }.mkString("[", ", ", "]")
      out.append(s"""theorem flags${i}_$j (k : Nat) : skip layout (.ctor "${d.name}" "${c.name}") k = true ↔
        ∃ z, k = ${d.numParams} + z ∧ ($sorts : List Tautic.SortK)[z]? = some .prop :=
  checked_skip (env := layout) (f := "${d.name}") (c := "${c.name}") (sorts := $sorts) (by decide +kernel) k
""")
    }
    def args(xs: List[Value]): String =
      xs.foldRight(".nil")((x, tail) => s"(.cons ${tree(x)} $tail)")
    def tree(x: Value): String = x match {
      case Value.VInd(f, xs) => s"""(.node (.ind "$f") ${args(xs)})"""
      case Value.VCtor(f, c, xs) => s"""(.node (.ctor "$f" "$c") ${args(xs)})"""
      case _ =>
        val t = encode(NbE.quote(env, 0, x))
        s"(.leaf ⟨${view(x, 0)}, $t, by repeat constructor⟩)"
    }
    val on = Ctor("Mark", "On")
    val off = Ctor("Mark", "Off")
    val id = Lam("x", p, Var(0))
    def pack(f: String, m: Term, pr: String, fn: Term = id) =
      apps(Ctor("Box", "Pack"), List(Ind(f), m, Ctor(f, pr), fn))
    val a = pack("Witness", on, "A")
    val b = pack("Witness", on, "B")
    val c = pack("Witness", off, "A")
    def wrap(x: Term) = App(Ctor("Wrap", "In"), x)
    val tests = List(
      (a, b, true), (b, a, true), (a, c, false),
      (a, pack("Other", on, "A"), false),
      (a, pack("Witness", on, "B", Lam("x", p, Pi("y", p, Var(0)))), false),
      (wrap(a), wrap(b), true), (wrap(a), wrap(c), false),
      (App(Ind("Indexed"), on), App(Ind("Indexed"), off), false),
      (App(Ind("Box"), witness), App(Ind("Box"), Ind("Other")), false),
      (Ctor("Witness", "A"), Ctor("Witness", "B"), false),
      (Ctor("Witness", "A"), Ctor("Other", "A"), false),
      (Ind("Box"), App(Ind("Box"), witness), false)
    )
    for (((left, right, expected), i) <- tests.zipWithIndex) {
      def checked(t: Term): Value = {
        TypeChecker.infer(env, LocalCtx.empty, t).fold(e => sys.error(e.message), identity)
        NbE.evaluate(env, Nil, t)
      }
      val l = checked(left)
      val r = checked(right)
      val answer = NbE.areConvertible(env, 0, l, r)
      require(answer == expected, s"Data comparison $i")
      out.append(s"def lhs$i : Tree Arg := ${tree(l)}\ndef rhs$i : Tree Arg := ${tree(r)}\n")
      out.append(s"theorem data$i : syntaxEq 32 32 (read layout lhs$i) (read layout rhs$i) = $answer :=\n")
      out.append(s"  data_agree layout (n := 16) (by decide) lhs$i rhs$i (by decide +kernel)\n")
    }
    // Keep de Bruijn levels for captured arguments until we open each lambda.
    def opened(v: Value, d: Int): String = v match {
      case Value.VLam(_, _, body) =>
        val fresh = Value.VNeutral(NeutralHead.NVar(d), Nil)
        val next = NbE.applyClosure(env, body, fresh, new NbE.Fuel())
        s"(.fn ${opened(next, d+1)})"
      case Value.VCtor(f, c, xs) =>
        val fields = xs.foldRight(".nil") { (x, tail) =>
          val t = x match {
            case Value.VNeutral(NeutralHead.NVar(_), Nil) =>
              s"(.leaf ⟨${view(x, d)}, ${encode(NbE.quote(env, d, x))}, by constructor⟩)"
            case Value.VInd(_, Nil) | Value.VCtor(_, _, Nil) => tree(x)
            case _ => sys.error(s"Unexpected eta argument $x")
          }
          s"(.cons $t $tail)"
        }
        s"""(.head (.ctor "$f" "$c") $fields)"""
      case _ => sys.error("Expected a constructor or its eta expansion")
    }
    val local = LocalCtx.empty.push("m", mark)
    val head = App(Ctor("Box", "Pack"), witness)
    val partial = App(head, Var(0))
    val eta = Lam("pr", witness, App(App(head, Var(1)), Var(0)))
    val changed = Lam("pr", witness, App(App(head, on), Var(0)))
    val constantProof = Lam("pr", witness, App(App(head, Var(1)), Ctor("Witness", "A")))
    val two = Lam("m", mark, eta)
    val etaTests = List((partial,eta,true), (eta,partial,true), (partial,changed,false),
      (changed,partial,false), (partial,constantProof,true), (head,two,true), (two,head,true))
    for (((x,y,expected), i) <- etaTests.zipWithIndex) {
      val ty = TypeChecker.infer(env, local, x).fold(e => sys.error(e.message), identity)
      require(TypeChecker.check(env, local, y, ty).isRight)
      val values = NbE.buildEvalEnv(env, local)
      val left = NbE.evaluate(env, values, x)
      val right = NbE.evaluate(env, values, y)
      val answer = NbE.areConvertible(env, local.depth, left, right)
      require(answer == expected, s"Constructor eta comparison $i")
      out.append(s"""def el$i : Opened Arg := ${opened(left, local.depth)}
def er$i : Opened Arg := ${opened(right, local.depth)}
theorem eta$i : compareQuoted layout 32 32 8 (quoteOpened layout el$i) (quoteOpened layout er$i) = $answer :=
  (constructor_eta layout (n := 16) (m := 32) (by decide) 32 8 el$i er$i $answer (by decide +kernel)).symm
""")
    }
    println(s"Exported ${etaTests.size} constructor eta comparisons")
    println(s"Exported ${tests.size} inductive comparisons")
  }

  def main(args: Array[String]): Unit = {
    val env = KernelEnv.empty
    val ctx = LocalCtx.empty

    val out = new StringBuilder("""import Tautic.Checker
import Tautic.Direct
import Tautic.ConstructorEta
import Tautic.Stuck
import Tautic.Fuel
import Tautic.ScalaControl
import Tautic.CallerNamed
import Tautic.KernelCounterexample
import Tautic.KernelPolyCheck
import Tautic.KernelRawCheck
import Tautic.BetaAlgorithm
import Tautic.KernelNat
import Tautic.KernelComputedIndex
import Tautic.KernelBuiltinTests
import Tautic.KernelLinkedNat
import Tautic.KernelSourceConversion
import Tautic.KernelGenericCompute
import Tautic.KernelBranchTests
import Tautic.KernelLinearExample
open Tautic.Dependent Tautic.Dependent.Tm Tautic.Dependent.Checker
open Tautic.Dependent.NbE.Direct
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
""")
    var comparisons = 0
    def compare(a: Term, b: Term, expected: Boolean, local: LocalCtx = ctx): Unit = {
      val values = NbE.buildEvalEnv(env, local)
      val x = NbE.evaluate(env, values, a)
      val y = NbE.evaluate(env, values, b)
      val answer = NbE.areConvertible(env, local.depth, x, y)
      require(answer == expected, s"Unexpected conversion $a vs $b")
      val fields = s"${view(x, local.depth)} ${view(y, local.depth)} ${encode(a)} ${encode(b)}"
      out.append(s"theorem direct$comparisons : observation $fields $answer 16 32 := by\n")
      out.append("  apply observed (by decide) (by rfl) (by rfl) <;> decide +kernel\n")
      comparisons += 1
    }

    var count = 0
    def observe(t: Term, other: Term, expected: Option[Term] = None): Unit = {
      val ty = TypeChecker.infer(env, ctx, t).fold(e => sys.error(e.message), identity)
      val target = expected.getOrElse(ty)
      val nf = NbE.normalize(env, ctx, t)
      require(TypeChecker.check(env, ctx, t, target).isRight)
      require(TypeChecker.check(env, ctx, other, target).isRight)
      compare(t, other, true)
      val fields = List(t, ty, target, nf, other).map(encode).mkString(", ")
      out.append(s"def row$count : Observation := ⟨$fields⟩\n")
      out.append(s"theorem verified$count : Valid row$count := correspondence (n := 32) (by decide +kernel)\n")
      out.append(s"theorem normalized$count {r} (ok : Tautic.Kernel.Stable r) : ")
      out.append(List("term", "other", "inferredType", "expected").map { field =>
        s"Tautic.Kernel.SN r (Tautic.Kernel.Embed.raw row$count.$field)"
      }.mkString(" ∧ "))
      out.append(s" := Tautic.Dependent.Sem.observation ok verified$count\n")
      out.append(s"#guard Tautic.Dependent.Beta.checkedCompare 32 row$count.term row$count.expected row$count.other row$count.expected == some true\n")
      count += 1
    }

    val p = USort(Sort.Prop)
    def u(i: Int) = USort(Sort.Type(i))
    def id(a: Term) = Lam("x", a, Var(0))
    val poly = Lam("A", u(0), id(Var(0)))
    observe(poly, poly)
    observe(App(poly, p), id(p))
    observe(App(App(poly, p), Pi("P", p, Var(0))), Pi("P", p, Var(0)))
    for (i <- 0 until 3) {
      val a = u(i)
      observe(a, a, Some(u(i+2)))
      observe(App(id(u(i+1)), a), a)
      val funTy = Pi("x", a, a)
      val eta = Lam("f", funTy, Lam("x", a, App(Var(1), Var(0))))
      observe(eta, id(funTy))
      observe(id(funTy), eta)
      val redex = App(id(u(i+1)), a)
      observe(id(redex), id(a), Some(funTy))
      observe(Lam("x", a, App(Lam("y", a, Var(1)), Var(0))), id(a))
      observe(Pi("A", a, Pi("x", Var(0), Var(1))), Pi("T", a, Pi("z", Var(0), Var(1))))
    }
    val propId = Lam("P", p, id(Var(0)))
    val propIdTy = Pi("P", p, Pi("x", Var(0), Var(1)))
    val self = App(App(propId, propIdTy), propId)
    observe(propId, propId, Some(propIdTy))
    observe(self, propId, Some(propIdTy))
    out.append(s"example : ${encode(propId)} = Tautic.Kernel.SystemF.poly := by rfl\n")
    out.append(s"example : ${encode(propIdTy)} = Tautic.Kernel.SystemF.idTy := by rfl\n")
    out.append(s"example : ${encode(self)} = Tautic.Kernel.SystemF.self := by rfl\n")
    val predTy = Pi("x", Var(0), p)
    val px = App(Var(1), Var(0))
    val depId = Lam("A", p, Lam("P", predTy, Lam("x", Var(1), id(px))))
    val depIdTy = Pi("A", p, Pi("P", predTy, Pi("x", Var(1), Pi("h", px, Term.shift(px, 1)))))
    observe(depId, depId, Some(depIdTy))
    out.append(s"example : ${encode(depId)} = Tautic.Kernel.CC.Example.dependentId := by rfl\n")
    out.append(s"example : ${encode(depIdTy)} = Tautic.Kernel.CC.Example.dependentIdTy := by rfl\n")
    val betaTarget = Pi("P", p, Pi("x", Var(0), App(id(p), Var(1))))
    val endo = Pi("P", p, p)
    val functional = Pi("F", endo, p)
    val etaId = Lam("F", functional, Lam("g", endo, id(px)))
    val etaBody = App(Var(2), Lam("P", p, App(Var(2), Var(0))))
    val etaTarget = Pi("F", functional, Pi("g", endo, Pi("h", px, etaBody)))
    val hidden = App(id(p), Pi("x", Var(0), Var(1)))
    val applyHidden = Lam("P", p, Lam("f", hidden, Lam("x", Var(1), App(Var(1), Var(0)))))
    val hiddenTy = Pi("P", p, Pi("f", hidden, Pi("x", Var(1), Var(2))))
    observe(propId, propId, Some(betaTarget))
    observe(etaId, etaId, Some(etaTarget))
    observe(applyHidden, applyHidden, Some(hiddenTy))
    // Check the actual Scala syntax and expected types without annotations.
    for ((term, ty) <- List((propId, propIdTy), (self, propIdTy), (depId, depIdTy),
      (propId, betaTarget), (etaId, etaTarget), (applyHidden, hiddenTy))) {
      out.append(s"example : Tautic.Kernel.CC.certified 32 ${encode(term)} ${encode(ty)} := by decide +kernel\n")
    }
    // The numerical hierarchy is independent of Lean universe parameters.
    // Quantify over types above the range of the older kind rechecker.
    val high = u(64)
    val depHigh = Lam("A", high, Lam("P", predTy, Lam("x", Var(1), id(px))))
    observe(depHigh, depHigh)
    observe(App(depHigh, p), NbE.normalize(env, ctx, App(depHigh, p)))
    val highTy = Pi("A", high, Pi("P", predTy, Pi("x", Var(1), Pi("h", px, Term.shift(px, 1)))))
    observe(highTy, highTy)
    def cumulative(t: Term, expected: Term, answer: Boolean): Unit = {
      val actual = TypeChecker.check(env, ctx, t, expected).isRight
      require(actual == answer, s"Unexpected cumulative comparison for $t against $expected")
      out.append(s"example : Tautic.Dependent.Cumulative.check 32 [] ${encode(t)} ${encode(expected)} = $actual := by decide +kernel\n")
    }
    val constProp = Lam("P", p, p)
    val wide = Pi("P", p, u(8))
    cumulative(constProp, wide, true)
    cumulative(Lam("P", p, Lam("x", Var(0), p)), Pi("P", p, Pi("x", Var(0), u(8))), true)
    cumulative(App(Lam("f", wide, App(Var(0), Pi("P", p, Var(0)))), constProp), u(8), true)
    cumulative(Lam("P", p, u(0)), Pi("P", p, u(0)), false)
    cumulative(constProp, Pi("A", u(0), u(8)), false)
    cumulative(id(p), wide, false)
    require(count == 33)
    compare(p, u(0), false)
    compare(Pi("x", p, p), Pi("x", u(0), p), false)
    compare(Pi("x", p, p), Pi("x", p, u(0)), false)
    val binary = Pi("x", p, Pi("y", p, p))
    val local = ctx.push("f", binary).push("g", binary).push("a", p).push("b", p)
    val call = App(App(Var(3), Var(1)), Var(0))
    compare(call, call, true, local)
    compare(call, App(App(Var(2), Var(1)), Var(0)), false, local)
    compare(call, App(App(Var(3), Var(0)), Var(0)), false, local)
    compare(call, App(App(Var(3), Var(1)), Var(1)), false, local)
    compare(call, App(Var(3), Var(1)), false, local)
    val eta2 = Lam("x", p, Lam("y", p, App(App(Var(5), Var(1)), Var(0))))
    val swap = Lam("x", p, Lam("y", p, App(App(Var(5), Var(0)), Var(1))))
    for ((t, result) <- List(eta2 -> true, swap -> false)) {
      compare(Var(3), t, result, local)
      compare(t, Var(3), result, local)
    }
    val different = ctx.push("g", Pi("T", u(0), p)).push("f", Pi("h", Pi("x", p, p), p))
    val lhs = App(Var(0), id(p))
    val rhs = App(Var(1), p)
    require(List(lhs, rhs).forall(t => TypeChecker.check(env, different, t, p).isRight))
    compare(lhs, rhs, false, different)
    val polyCtx = ctx.push("f", Pi("A", u(0), Var(0)))
    val fn = Pi("x", p, p)
    val specialized = App(Var(0), fn)
    val expanded = Lam("x", p, App(App(Var(1), fn), Var(0)))
    for (t <- List(specialized, expanded, id(p))) {
      require(TypeChecker.check(env, polyCtx, t, fn).isRight)
    }
    compare(specialized, expanded, true, polyCtx)
    compare(expanded, specialized, true, polyCtx)
    compare(specialized, id(p), false, polyCtx)
    val higher = Pi("g", fn, fn)
    val same = ctx.push("f", Pi("A", u(0), Pi("x", Var(0), Var(1))))
      .push("consume", Pi("l", fn, Pi("r", higher, p)))
    def multi(expand: Boolean) = {
      def use(a: Term) =
        if (expand) Lam("x", a, App(App(Var(2), a), Var(0))) else App(Var(1), a)
      apps(Var(0), List(use(p), use(fn)))
    }
    require(List(false, true).forall(e => TypeChecker.check(env, same, multi(e), p).isRight))
    compare(multi(false), multi(true), true, same)
    compare(multi(true), multi(false), true, same)
    for (rigid <- List(p, fn)) {
      compare(id(p), rigid, false)
      compare(rigid, id(p), false)
    }
    require(comparisons == 55)
    require(TypeChecker.check(env, ctx, p, p).isLeft)
    require(TypeChecker.infer(env, ctx, App(p, p)).isLeft)
    out.append("""
#guard Tautic.Dependent.Beta.checkedCompare 32 (sort .prop) (sort (.type 1)) (sort (.type 0)) (sort (.type 1)) == some false
#guard Tautic.Dependent.Beta.checkedCompare 32 (var 0) (sort .prop) (sort .prop) (sort (.type 0)) == none
example : run 0 32 (var 0) (var 0) = none := by decide +kernel
example : run 8 32 (lam (sort .prop) (var 0)) (sort .prop) = some false := by decide +kernel
example : NbE.convertible 32 (sort .prop) (sort (.type 0)) = false := by decide +kernel
example : check 32 [] (sort .prop) (sort .prop) = false := by decide +kernel
example : inferred 32 [] (app (sort .prop) (sort .prop)) = none := by decide +kernel
example : agrees 32 { row0 with inferredType := var 0 } = false := by decide +kernel
example : agrees 32 { row0 with readback := var 0 } = false := by decide +kernel
""")
    dataComparisons(out)
    LeanStuck.emit(out)
    DeclarationRegression.emit(out)
    NatRegression.emit(out)
    GuardRegression.emit(out)
    ProgramRegression.emit(out)
    VectorRegression.emit(out)
    GenericRegression.emit(out)
    ScalarRegression.emit(out)
    ArithmeticRegression.emit(out)
    EmptyRegression.emit(out)
    Files.writeString(Path.of(args.head), out.result())
    println(s"Exported $count Scala dependent kernel observations and $comparisons value comparisons")
  }
}
