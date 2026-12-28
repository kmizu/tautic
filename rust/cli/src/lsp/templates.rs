//! Short programs that an editor can insert.

pub struct Template {
    pub label: &'static str,
    pub detail: &'static str,
    pub text: &'static str,
}

const fn t(label: &'static str, detail: &'static str, text: &'static str) -> Template {
    Template { label, detail, text }
}

pub const TEMPLATES: &[Template] = &[
    t("def", "Function with a required braced body", "def identity[A](x: A): A = { x }"),
    t("strToBigInt", "Parse decimal text, returning zero on failure", "strToBigInt(text)"),
    t("strIsBigInt", "Check for a valid decimal integer", "strIsBigInt(text)"),
    t("bigIntToString", "Format a signed integer", "bigIntToString(n)"),
    t("bigIntMod", "Nonnegative remainder, or zero for a zero divisor", "bigIntMod(n, divisor)"),
    t("operator", "Make + work for a type (also minus, times, div and mod)", "@method(plus) def addPoints(a: Point, b: Point): Point = { Point(a.x + b.x, a.y + b.y) }"),
    t("And", "Build a proof of A and B", "And(a, b)"),
    t("Or.Left", "Build a proof of A or B from A", "Or.Left(a)"),
    t("Or.Right", "Build a proof of A or B from B", "Or.Right(b)"),
    t("object", "Group declarations in an object", r#"object Main {
  import Prelude.*
}"#),
    t("map", "Transform a list (import List.*)", r#"["a", "b"].map { s => s.length }"#),
    t("do", "Sequential console operations (import Effect.*)", r#"do {
  name <- readLine()
  if (name == "") yield "empty"
  printLine(name)
  yield name
}"#),
    t("foreign", "A function of a C library (import Foreign.*)", r#"foreign "m" def cosine(x: Float64): Float64 = "cos""#),
    t("parallel", "One concurrent job per argument (import Resources.*)", r#"parallel(limit = 2)(
  do { a <- load("a.txt") yield a },
  do { b <- load("b.txt") yield b }
)"#),
    t("parallel.map", "One concurrent job per input (import CheckedTasks.*)", r#"parallel.map(names, limit = 2) { key =>
  do { text <- load(key) yield text }
}"#),
    t("parallel.checked", "Check fixed and mapped jobs together (import CheckedTasks.*)", r#"parallel.checked(limit = 2)(
  do { yield "start" },
  names.map { key => do { text <- load(key) yield text } }
)"#),
    t("withArguments", "Build a parallel program from CLI arguments (import CheckedTasks.*)", "withArguments((names: List[String]) => parallel.map(names, limit = 2) { name => do { yield name } })"),
    t("job", "Reusable resource-indexed job (import Resources.*)", r#"job {
  text <- load("input.txt")
  save("output.txt", text)
  yield "output.txt"
}"#),
    t("parallel.group", "Group delayed effects (import Resources.*)", "parallel.group(limit = 2, onComplete = finish)(first, second)"),
    t("parallel.dynamic", "Refill a worker on completion (import Pooled.* and Resources.*)", "parallel.dynamic(groups, limit = 4)"),
    t("parallel.pooled", "Join each round before starting the next (import Pooled.* and Resources.*)", "parallel.pooled(limit = 4)(first, second)"),
    t("Region", "Build a private memory program (import Region.*)", r#"Region { cells =>
  val old = cells(0)
  cells(0) = "updated"
  old
}"#),
    t("localMemory", "Evaluate with fresh cells (import Effect.*)", r#"localMemory(["first", "second"]) { cells =>
  cells.swap(0, 1)
  cells(0)
}"#),
    t("nested", "Join a group on the current worker (import Nested.*)", "nested[Row](group)"),
    t("own parameter", "The function keeps the value", "own item: String"),
    t("borrow parameter", "The function only reads the value", "borrow view: String"),
    t("once parameter", "The function calls the argument at most once", "once f: A => B"),
];
