package tautic.elab

import munit.FunSuite
import tautic.kernel.*

class UnificationSuite extends FunSuite {
  private val a = Term.Const("A")
  private val f = Term.Const("f")
  private val g = Term.Const("g")
  private val kernel = List(
    "A" -> Term.USort(Sort.Type(0)),
    "f" -> Term.Pi("_", a, a),
    "g" -> Term.Pi("_", a, Term.Pi("_", a, a))
  ).foldLeft(KernelEnv())((env, axiom) => env.addAxiom(AxiomEntry(axiom._1, axiom._2)))
  // x is Var(1) and y is Var(0).
  private val ctx = LocalCtx.empty.push("x", a).push("y", a)
  private val x = Term.Var(1)
  private val y = Term.Var(0)

  private def function(metas: MetaContext, parameters: Int): Term =
    metas.freshMeta(2, (1 to parameters).foldLeft(a: Term)((body, _) => Term.Pi("p", a, body)))

  test("a metavariable applied to distinct variables becomes a function") {
    val metas = new MetaContext()
    val m = function(metas, 2)
    assertEquals(metas.unify(kernel, ctx, Term.apps(m, List(x, y)), Term.apps(g, List(y, x))), Right(()))
    assertEquals(metas.zonk(m, 2), Term.Lam("p", a, Term.Lam("p", a, Term.apps(g, List(Term.Var(0), Term.Var(1))))))
  }

  test("a function that only passes its argument on is not wrapped") {
    val metas = new MetaContext()
    val m = function(metas, 1)
    assertEquals(metas.unify(kernel, ctx, Term.App(m, x), Term.App(f, x)), Right(()))
    assertEquals(metas.zonk(m, 2), f)
  }

  test("an equation waits for the metavariables that it depends on") {
    val metas = new MetaContext()
    val m = function(metas, 1)
    val n = metas.freshMeta(2, a)
    // ?m(?n) is not a pattern until the second argument gives ?n := x.
    val left = Term.apps(g, List(Term.App(m, n), n))
    val right = Term.apps(g, List(Term.apps(g, List(x, y)), x))
    assertEquals(metas.unify(kernel, ctx, left, right), Right(()))
    assertEquals(metas.zonk(m, 2), Term.Lam("p", a, Term.apps(g, List(Term.Var(0), Term.Var(1)))))
  }

  test("an equation that stays undetermined fails and leaves nothing behind") {
    val metas = new MetaContext()
    val m = function(metas, 1)
    val n = metas.freshMeta(2, a)
    val left = Term.apps(g, List(Term.App(m, Term.App(f, x)), n))
    assert(metas.unify(kernel, ctx, left, Term.apps(g, List(y, x))).isLeft)
    assertEquals(metas.unsolvedEntries.length, 2)
    assert(metas.unify(kernel, ctx, Term.App(m, x), Term.App(f, Term.App(m, y))).isLeft)
    assertEquals(metas.unify(kernel, ctx, n, y), Right(()))
  }

  /** `name(u, v)`, which unfolds to `body`. */
  private def folded(name: String, body: Term): (KernelEnv, Term) = {
    val entry = DefEntry(name, Term.Pi("u", a, Term.Pi("v", a, a)), Term.Lam("u", a, Term.Lam("v", a, body)),
      transparent = true, isProperty = false, axiomsUsed = Set.empty)
    (kernel.addDef(entry), Term.Const(name))
  }

  test("an argument that waits is tried again after the other arguments, before the name is unfolded") {
    val (env, second) = folded("second", Term.Var(0))
    val metas = new MetaContext()
    val m = function(metas, 1)
    val n = metas.freshMeta(2, a)
    // Unfolding would compare only the second arguments, and lose ?m.
    val left = Term.apps(second, List(Term.App(m, n), n))
    assertEquals(metas.unify(env, ctx, left, Term.apps(second, List(Term.App(f, x), x))), Right(()))
    assertEquals(metas.zonk(m, 2), f)
  }

  test("arguments that stay undetermined are undone, and the name is unfolded") {
    val (env, constant) = folded("constant", Term.Const("A0"))
    val withConstant = env.addAxiom(AxiomEntry("A0", a))
    val metas = new MetaContext()
    val m = function(metas, 1)
    val n = metas.freshMeta(2, a)
    val left = Term.apps(constant, List(Term.App(m, Term.App(f, x)), n))
    assertEquals(metas.unify(withConstant, ctx, left, Term.apps(constant, List(y, x))), Right(()))
    assertEquals(metas.unsolvedEntries.length, 2)
    assertEquals(metas.unify(withConstant, ctx, n, y), Right(()))
  }
}
