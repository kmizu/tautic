package tautic.syntax

import tautic.util.Json

/** Concrete insertions shared by editor completion and the proof-session API. */
object SyntaxGuide {
  case class Template(label: String, detail: String, text: String)
  val templates = List(
    Template("def", "Function with a required braced body", "def identity[A](x: A): A = { x }"),
    Template("strToBigInt", "Parse decimal text, returning zero on failure", "strToBigInt(text)"),
    Template("strIsBigInt", "Check for a valid decimal integer", "strIsBigInt(text)"),
    Template("bigIntToString", "Format a signed integer", "bigIntToString(n)"),
    Template("bigIntMod", "Nonnegative remainder, or zero for a zero divisor", "bigIntMod(n, divisor)"),
    Template("operator", "Make + work for a type (also minus, times, div and mod)", "@method(plus) def addPoints(a: Point, b: Point): Point = { Point(a.x + b.x, a.y + b.y) }"),
    Template("And", "Build a proof of A and B", "And(a, b)"),
    Template("Or.Left", "Build a proof of A or B from A", "Or.Left(a)"),
    Template("Or.Right", "Build a proof of A or B from B", "Or.Right(b)"),
    Template("object", "Group declarations in an object", "object Main {\n  import Prelude.*\n}"),
    Template("map", "Transform a list (import List.*)", """["a", "b"].map { s => s.length }"""),
    Template("do", "Sequential console operations (import Effect.*)",
      """do {
        |  name <- readLine()
        |  if (name == "") yield "empty"
        |  printLine(name)
        |  yield name
        |}""".stripMargin),
    Template("foreign", "A function of a C library (import Foreign.*)", "foreign \"m\" def cosine(x: Float64): Float64 = \"cos\""),
    Template("parallel", "One concurrent job per argument (import Resources.*)",
      """parallel(limit = 2)(
        |  do { a <- load("a.txt") yield a },
        |  do { b <- load("b.txt") yield b }
        |)""".stripMargin),
    Template("parallel.map", "One concurrent job per input (import CheckedTasks.*)",
      """parallel.map(names, limit = 2) { key =>
        |  do { text <- load(key) yield text }
        |}""".stripMargin),
    Template("parallel.checked", "Check fixed and mapped jobs together (import CheckedTasks.*)",
      """parallel.checked(limit = 2)(
        |  do { yield "start" },
        |  names.map { key => do { text <- load(key) yield text } }
        |)""".stripMargin),
    Template("withArguments", "Build a parallel program from CLI arguments (import CheckedTasks.*)",
      """withArguments((names: List[String]) => parallel.map(names, limit = 2) { name => do { yield name } })"""),
    Template("job", "Reusable resource-indexed job (import Resources.*)",
      """job {
        |  text <- load("input.txt")
        |  save("output.txt", text)
        |  yield "output.txt"
        |}""".stripMargin),
    Template("parallel.group", "Group delayed effects (import Resources.*)",
      "parallel.group(limit = 2, onComplete = finish)(first, second)"),
    Template("parallel.dynamic", "Refill a worker on completion (import Pooled.* and Resources.*)",
      "parallel.dynamic(groups, limit = 4)"),
    Template("parallel.pooled", "Join each round before starting the next (import Pooled.* and Resources.*)",
      "parallel.pooled(limit = 4)(first, second)"),
    Template("Region", "Build a private memory program (import Region.*)",
      """Region { cells =>
        |  val old = cells(0)
        |  cells(0) = "updated"
        |  old
        |}""".stripMargin),
    Template("localMemory", "Evaluate with fresh cells (import Effect.*)",
      """localMemory(["first", "second"]) { cells =>
        |  cells.swap(0, 1)
        |  cells(0)
        |}""".stripMargin),
    Template("nested", "Join a group on the current worker (import Nested.*)", "nested[Row](group)"),
    Template("own parameter", "The function keeps the value", "own item: String"),
    Template("borrow parameter", "The function only reads the value", "borrow view: String"),
    Template("once parameter", "The function calls the argument at most once", "once f: A => B")
  )

  def json: Json = Json.obj(
    "import" -> Json.Str("import Resources.*"),
    "templates" -> Json.Arr(templates.map(t => Json.obj("label" -> Json.Str(t.label),
      "detail" -> Json.Str(t.detail), "text" -> Json.Str(t.text)))),
    "operations" -> Json.Arr(TaskSyntax.operations.toList.sortBy(_._1).map { case (op, (arity, binds)) =>
      Json.obj("name" -> Json.Str(op), "arity" -> Json.Num(arity), "bind" -> Json.Bool(binds))
    }),
    "rules" -> Json.arr(
      Json.Str("Always enclose the entire def body in braces, even for one expression: def id[A](x: A): A = { x }."),
      Json.Str("Import Prelude.* for not A, A and B and A or B. Construct and match with And(a, b), Or.Left(a), Or.Right(b)."),
      Json.Str("Write lists as [a, b] or []. Use if (condition) a else b. A trailing lambda can use { x => ... }."),
      Json.Str("Use parallel.group for delayed effects. parallel.dynamic and parallel.pooled accept groups with their own limits."),
      Json.Str("Use do { name <- operation(...) yield text } inside parallel or job { ... yield text } for a reusable job."),
      Json.Str("yield exits the current block immediately. Use if (condition) yield value to skip the remaining steps."),
      Json.Str("Tasks may share reads. A writer needs exclusive access to its key across the whole group."),
      Json.Str("Import CheckedTasks.* for parallel.map(names, limit = 2) { key => ... } and parallel.checked."),
      Json.Str("Use onComplete = finish to handle the joined result. The default prints returned strings in argument order."),
      Json.Str("Use move(x) once for an own argument, borrow(x) for a temporary view. Release or discard each owner.")))
}
