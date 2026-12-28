package tautic.tactic

import java.nio.file.{Files, Paths}
import munit.FunSuite
import scala.jdk.CollectionConverters.*
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.*

class ProofStateSuite extends FunSuite {
  override val munitTimeout = scala.concurrent.duration.Duration(5, "min")

  /** Check the partial proof before and after every tactic of a file. */
  private def validateSteps(file: String): Unit = {
    validateSource(file, Files.readString(Paths.get(file)), required = false)
    ()
  }

  private def validateSource(file: String, source: String, required: Boolean = true): ProofTrace = {
    val trace = new ProofTrace(file)
    val env = ElabEnv(searchPaths = List(Paths.get("examples"), Paths.get("stdlib")), proofTrace = Some(trace))
    Elaborator.checkSource(file, source, env).left.foreach(d => fail(d.formatHuman(None)))
    var checked = 0
    for (block <- trace.entries; step <- block.steps; snapshot <- step.after) {
      snapshot.state.validate(snapshot.env.kernelEnv).left.foreach { error =>
        fail(s"$file:${step.span.start.line} ${step.rule} leaves an invalid state: ${error.code} ${error.message}")
      }
      checked += 1
    }
    // The moves alone must rebuild each finished proof, and the kernel must accept every move.
    for (block <- trace.entries; last <- block.steps.lastOption; snapshot <- last.after) {
      val state = snapshot.state
      val replayed = state.replay(snapshot.env.kernelEnv).fold(
        error => fail(s"$file:${block.span.start.line} cannot be replayed: ${error.code} ${error.message}"), identity)
      assertEquals(replayed.partialProof, state.partialProof)
      assertEquals(replayed.openGoals.map(_.goalId).toSet, state.openGoals.map(_.goalId).toSet)
    }
    assert(checked > 0 || !required, s"No tactic steps recorded in $file")
    trace
  }

  private def sources(directory: String): List[String] = {
    val files = Files.list(Paths.get(directory))
    try files.iterator.asScala.map(_.toString).filter(_.endsWith(".taut")).toList.sorted finally files.close()
  }

  for (file <- sources("stdlib") ++ sources("examples") if Files.readString(Paths.get(file)).contains("by {"))
    test(s"every tactic step in $file keeps a valid partial proof") { validateSteps(file) }

  /** Check the steps of one property, and return the targets after each of its outermost steps. */
  private def targets(body: String, parameters: String, statement: String): List[List[String]] = {
    val source = s"""import Prelude.*
      |import BigUInt.*
      |property chain(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: b === c): a === c = by {
      |  trans(b)
      |  exact(h1)
      |  exact(h2)
      |}
      |property test($parameters): $statement = by {
      |$body
      |}""".stripMargin
    val trace = validateSource("test.taut", source)
    trace.entries.filter(_.parent.isEmpty).last.steps.toList.map(_.after.toOption.get.goals.map(g =>
      Pretty.show(g.targetType, g.localCtx.names)))
  }

  private val equalities = "a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: b === c"

  test("a value given to one goal reaches the statements that name it") {
    assertEquals(targets("apply(chain)\nexact(b)\nexact(h1)\nexact(h2)", equalities, "a === c"),
      List(List("BigUInt", "a === ?b", "?b === c"), List("a === b", "b === c"), List("b === c"), Nil))
    assertEquals(targets("apply(Exists.Intro)\nexact(n)\nrefl", "n: BigUInt", "exists (m: BigUInt) => m === n").last, Nil)
  }

  test("a shared goal can be solved in steps, and inside a combinator or a nested proof") {
    val steps = targets("apply(Exists.Intro)\napply(BigUInt.Succ)\nexact(n)\nrefl", "n: BigUInt", "exists (m: BigUInt) => m === BigUInt.Succ(n)")
    assertEquals(steps.last, Nil)
    assertEquals(targets("apply(chain)\nexact(b)\nall { assumption }", equalities, "a === c").last, Nil)
    targets("have(h: a === c) {\napply(chain)\nexact(b)\nall { assumption }\n}\nexact(h)", equalities, "a === c")
    targets("apply(chain)\nall { try { have(t: 0 === 0) { refl } } }\nexact(b)\nall { assumption }", equalities, "a === c")
  }

  test("all keeps the order of the goals that stay open") {
    assertEquals(targets("split\nall { try { exact(ha) } }\nexact(hb)", "A: Prop, B: Prop, ha: A, hb: B", "A /\\ B"),
      List(List("A", "B"), List("B"), Nil))
    assertEquals(targets("split\nall { intro(p) }\nexact(ha)\nexact(hb)", "A: Prop, B: Prop, ha: A, hb: B", "(A => A) /\\ (B => B)"),
      List(List("A => A", "B => B"), List("A", "B"), List("B"), Nil))
  }

  test("a choice keeps the first alternative that succeeds, and undoes the ones that fail") {
    val either = targets("first { { left; exact(hb) } | { right } }\nexact(hb)", "A: Prop, B: Prop, hb: B", "A \\/ B")
    assertEquals(either, List(List("B"), Nil))
    assertEquals(targets("try { split; exact(hb) }\nsplit\nexact(ha)\nexact(hb)", "A: Prop, B: Prop, ha: A, hb: B", "A /\\ B").head,
      List("A and B"))
  }

  test("a tactic in one case cannot see the goals of the other cases") {
    val failed = Elaborator.checkSource("test.taut", """import Prelude.*
      |property one(b: Bool, P: Prop, p: P): P = by {
      |  cases(b) {
      |    case True => { all { exact(p) } }
      |  }
      |}""".stripMargin, ElabEnv(searchPaths = List(Paths.get("stdlib"))))
    assertEquals(failed.left.toOption.map(_.code), Some("E020"))
  }

  test("a move is checked when it is replayed") {
    val wrong = opened.copy(refinements = List(Refinement(start.root, Term.Lam("h", p, p), Nil)), openGoals = Nil)
    assert(wrong.replay(env).isLeft)
    assertEquals(opened.replay(env).map(_.partialProof), Right(opened.partialProof))
  }

  test("apply finds the function that a lemma quantifies over") {
    val steps = targets("apply(h)\nrefl", "n: BigUInt, h: forall (P: BigUInt => Prop) => P(0) => P(n)", "n + 0 === n")
    assertEquals(steps, List(List("0 + 0 === 0"), Nil))
  }

  test("the examples in the semantics page have the moves that the page shows") {
    val fence = "(?s)```(\\w+)\n(.*?)```".r
    val page = Files.readString(Paths.get("docs/TACTIC_SEMANTICS.md")).replace("\r\n", "\n")
    val blocks = fence.findAllMatchIn(page.drop(page.indexOf("## Examples"))).map(m => (m.group(1), m.group(2).trim)).toList
    val pairs = blocks.grouped(2).toList
    assertEquals(pairs.map(_.map(_._1)), List(List("scala", "text"), List("scala", "text")))
    for (case List((_, source), (_, shown)) <- pairs) {
      val moves = validateSource("page.taut", source).entries.filter(_.parent.isEmpty).last.steps.last.after.toOption.get.state.refinements.reverse
      assertEquals(moves.map { m =>
        val opened = if (m.opened.isEmpty) "" else m.opened.map(g => s"?${g.goalId}").mkString("    opens ", ", ", "")
        s"?${m.goal.goalId} := ${Pretty.show(m.term, m.goal.localCtx.names)}$opened"
      }.mkString("\n"), shown)
    }
  }

  test("refine solves a goal with a term whose holes become goals") {
    assertEquals(targets("refine(chain(a, ?mid, c, ?, h2))\nexact(h1)", equalities, "a === c"),
      List(List("a === b"), Nil))
    assertEquals(targets("refine(chain(a, ?mid, c, ?first, ?second))\nexact(b)\nexact(h1)\nexact(h2)", equalities, "a === c"),
      List(List("BigUInt", "a === ?mid", "?mid === c"), List("a === b", "b === c"), List("b === c"), Nil))
    val underBinder = targets("refine((x: BigUInt) => ?body)\nrefl", "a: BigUInt", "forall (x: BigUInt) => x === x")
    assertEquals(underBinder, List(List("x === x"), Nil))
  }

  private val p = Term.Const("P")
  private val env = KernelEnv().addAxiom(AxiomEntry("P", Term.USort(Sort.Prop)))
  private val start = ProofState.initial(LocalCtx.empty, Term.Pi("h", p, p))
  private val body = ProofGoal(1, "body", LocalCtx.empty.push("h", p), p)
  private val opened = start.replaceHead(List(body), holes => Term.Lam("h", p, holes(1)), 2)

  test("a partial proof is a term with a hole for each open goal") {
    assertEquals(start.partialProof, start.root.hole)
    assertEquals(opened.partialProof, Term.Lam("h", p, body.hole))
    assertEquals(opened.validate(env), Right(()))
    val solved = opened.replaceHead(Nil, _ => Term.Var(0), 2)
    assertEquals(solved.buildProofTerm, Right(Term.Lam("h", p, Term.Var(0))))
    assertEquals(solved.validate(env), Right(()))
  }

  test("validation rejects a step whose term does not prove its goal") {
    assert(start.replaceHead(Nil, _ => Term.Lam("h", p, Term.Var(0)), 1).validate(env).isRight)
    assert(start.replaceHead(Nil, _ => Term.Lam("h", p, p), 1).validate(env).isLeft)
    val wrongContext = start.replaceHead(List(body), holes => holes(1), 2)
    assert(wrongContext.validate(env).isLeft)
  }

  test("filling a hole puts the arguments of the hole in place of the goal's variables") {
    val moved = Holes.replace(Holes.hole(7, 2)) { (_, args) => Some(Term.apps(p, args.reverse)) }
    assertEquals(moved, Term.apps(p, List(Term.Var(0), Term.Var(1))))
    val under = Term.Lam("x", p, Term.shift(Holes.hole(7, 1), 1))
    assertEquals(Holes.fill(under)(_ => Some(Term.Var(0))), Term.Lam("x", p, Term.Var(1)))
    val swapped = Term.apps(Term.splitApps(Holes.hole(7, 2))._1, List(Term.Var(0), Term.Var(1)))
    assertEquals(Holes.fill(swapped)(_ => Some(Term.Lam("x", p, Term.Var(1)))), Term.Lam("x", p, Term.Var(2)))
  }
}
