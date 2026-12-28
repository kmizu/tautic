package tautic.own

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.collection.mutable
import scala.util.Random
import tautic.backend.BackendExportAccess
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.*
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedType.*
import tautic.syntax.TopDecl
import tautic.tooling.ProofStore
import tautic.util.{Diagnostic, Positions, Span}

/**
 * Writes erased programs and what the Scala compiler makes of them, for the comparison in `rust/backend/src/trace.rs`:
 * the errors and signatures of the ownership check, LLVM IR and WebAssembly.
 *
 * Usage: `BackendExport OUT MUTANTS FILE...`. Of a `.scala` file, the programs in quotes are read.
 * MUTANTS copies of each program with small mistakes are written too.
 * With the environment variable TAUTIC_TEXTS, a directory gets the texts of which the trace has only hashes.
 */
object BackendExport {
  private def escape(s: String): String = s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")
  private def hash(bytes: Array[Byte]): String = {
    var h = 0xcbf29ce484222325L
    for (b <- bytes) h = (h ^ (b & 0xff)) * 0x100000001b3L
    java.lang.Long.toHexString(h)
  }

  /** What the code generator gets besides the code. */
  private final case class Context(path: Path, env: ElabEnv, positions: Positions, sites: mutable.Map[String, Span],
                                   sources: List[TopDecl], fast: Set[String]) {
    /** With a table of positions of its own. */
    def fresh: Context = {
      val own = positions.snapshot
      copy(env = env.copy(positions = Some(own)), positions = own)
    }
  }

  private final class Writer(out: java.io.PrintWriter) {
    private val strings = mutable.Map.empty[String, Int]
    private val files = mutable.Map.empty[String, Int]
    private var types = mutable.Map.empty[ExtractedType, Int]
    private var nodes = java.util.IdentityHashMap[ExtractedExpr, Int]()

    def line(parts: Any*): Unit = out.println(parts.mkString(" "))
    private def list[T](xs: List[T])(f: T => String): String = (xs.size.toString :: xs.map(f)).mkString(" ")

    def text(s: String): Int = strings.getOrElseUpdate(s, { line("s", escape(s)); strings.size })
    def file(path: String): Int = files.getOrElseUpdate(path, { line("f", escape(path)); files.size })
    private def at(s: Span): String = s"${file(s.file)} ${s.start.offset} ${s.end.offset}"

    def ty(t: ExtractedType): Int = t match {
      case TUnit => 0
      case TZ => 1
      case TString => 2
      case TAny => 3
      case _ => types.getOrElse(t, {
        val content = t match {
          case TVar(n) => s"v ${text(n)}"
          case TFun(a, b) => s"f ${ty(a)} ${ty(b)}"
          case TInd(n, args) => s"i ${text(n)} ${list(args)(ty(_).toString)}"
          case _ => ""
        }
        line("t", content)
        types(t) = types.size + 4
        types(t)
      })
    }

    def expr(e: ExtractedExpr, positions: Positions): Int = {
      def go(e: ExtractedExpr): Int = if (nodes.containsKey(e)) nodes.get(e) else {
        def all(xs: List[ExtractedExpr]) = list(xs)(go(_).toString)
        val content = e match {
          case EUnit => "u"
          case EZLit(n) => s"i $n"
          case EStrLit(s) => s"x ${text(s)}"
          case EZOp(op, args) => s"o ${op.ordinal} ${all(args)}"
          case EStrOp(op, args) => s"y ${op.ordinal} ${all(args)}"
          case EUnreachable(r) => s"r ${text(r)}"
          case EVar(n) => s"v ${text(n)}"
          case EConst(n, args) => s"c ${text(n)} ${list(args)(ty(_).toString)}"
          case ECtor(ind, c, targs, args) => s"k ${text(ind)} ${text(c)} ${list(targs)(ty(_).toString)} ${all(args)}"
          case ELam(n, t, b) => s"l ${text(n)} ${ty(t)} ${go(b)}"
          case EApp(f, a) => s"a ${go(f)} ${go(a)}"
          case ELet(n, v, b) => s"L ${text(n)} ${go(v)} ${go(b)}"
          case EMatch(ind, s, bs) =>
            s"m ${text(ind)} ${go(s)} ${list(bs) { case (c, ns, b) => s"${text(c)} ${list(ns)(text(_).toString)} ${go(b)}" }}"
        }
        val place = positions(e).fold("")(s => s" @ ${at(s)}")
        line("e", content + place)
        nodes.put(e, nodes.size)
        nodes.get(e)
      }
      go(e)
    }

    def definition(d: ExtractedDefDecl, positions: Positions): String =
      s"${text(d.name)} ${list(d.typeParams)(text(_).toString)} ${list(d.valueParams)((n, t) => s"${text(n)} ${ty(t)}")} ${ty(d.returnType)} ${expr(d.body, positions)}"

    def program(m: ExtractedModule, c: Context): Unit = {
      types = mutable.Map.empty
      nodes = java.util.IdentityHashMap()
      val main = file(c.path.toString)
      line("program", text(m.moduleName), main, if (c.env.fromLibrary("BigUInt")) 1 else 0, if (c.env.fromLibrary("WellFounded")) 1 else 0)
      for (d <- m.dataDecls)
        line("d", text(d.name), if (d.isRecord) 1 else 0, list(d.typeParams)(text(_).toString),
          list(d.constructors)(k => s"${text(k.name)} ${list(k.fields)((n, t) => s"${text(n)} ${ty(t)}")}"))
      for (d <- m.defDecls) line("D", definition(d, c.positions))
      for (t <- c.env.traits.toList.sorted) line("T", text(t))
      for ((n, s) <- c.sites.toList.sortBy(_._1)) line("S", text(n), at(s))
      for (n <- c.fast.toList.sorted) line("F", text(n))
      val definitions = c.sources.flatMap(OwnershipReport.definitions)
      for (n <- (definitions.map(_.name) ++ m.defDecls.map(_.name)).distinct if !OwnershipReport.exported(c.env)(n)) line("U", text(n))
      for (f <- definitions; p <- f.valueParams)
        line("A", text(f.name), text(p.name), p.passing.fold("-")(_.replace(' ', '_')), at(p.span))
    }
  }

  private def problem(d: Diagnostic): String =
    s"${d.code} ${d.span.file}:${d.span.start.offset}-${d.span.end.offset} ${d.message} | ${d.hint.getOrElse("")}"

  /** The answers of the Scala compiler. */
  private def answers(m: ExtractedModule, c: Context, contracts: Map[(String, String), Passing], all: Boolean): List[(String, String)] = {
    val lowered = IntegerNumbers.lower(c.env, TraitValues.share(m, c.env.traits, c.positions))
    val check = new OwnershipCheck(lowered, OwnershipReport.fileOf(_, c.sites), Some(c.positions), contracts, OwnershipReport.exported(c.env))
    val errors = check.run.map(e => "error" -> problem(OwnershipReport.diagnostic(e, c.sites)))
    val signatures = "signatures" -> check.signatures.map(s => s"${s.name} ${s.params.map((n, p) => s"$n:${p.word}").mkString(" ")}").mkString("\n")
    val report = if (!all) Nil else {
      val r = OwnershipReport.report(c.path, OwnershipReport.Analysis(lowered, check, c.positions, c.sites, c.sources, c.fast))
      List("report" -> (r.errors.map(problem) ++ r.signatures.map(s => s"${s.name} ${s.params.map((n, p) => s"$n:${p.word}").mkString(" ")}") ++ r.imported).mkString("\n"))
    }
    val module = IntegerNumbers.lower(c.env, m)
    val wasm = "wasm" -> BackendExportAccess.wasm(module)
    val requests = "requests" -> BackendExportAccess.requests(module)
    val llvm = check.code.toOption.toList.flatMap { defs =>
      def emit(debug: Boolean, narrow: Boolean) = BackendExportAccess.llvm(lowered, defs, c.sites.get, c.positions, c.path, debug, narrow, c.fast)
      ("llvm" -> emit(false, false)) :: (if (all) List("narrow" -> emit(false, true), "debug" -> emit(true, false)) else Nil)
    }
    errors ++ (signatures :: report) ++ (wasm :: requests :: llvm)
  }

  /** Changes one part of a definition. */
  private def mistake(random: Random, d: ExtractedDefDecl, positions: Positions): ExtractedDefDecl = {
    def size(e: ExtractedExpr): Int = e match {
      case EZOp(_, xs) => 1 + xs.map(size).sum
      case EStrOp(_, xs) => 1 + xs.map(size).sum
      case ECtor(_, _, _, xs) => 1 + xs.map(size).sum
      case ELam(_, _, b) => 1 + size(b)
      case EApp(f, a) => 1 + size(f) + size(a)
      case ELet(_, v, b) => 1 + size(v) + size(b)
      case EMatch(_, s, bs) => 1 + size(s) + bs.map(b => size(b._3)).sum
      case _ => 1
    }
    var left = random.nextInt(size(d.body))
    /** A node that was written without a place cannot get one later. */
    def fresh(e: ExtractedExpr): ExtractedExpr = if (positions(e).nonEmpty) e else e match {
      case EUnit => EUnit
      case EZLit(n) => EZLit(n)
      case EStrLit(s) => EStrLit(s)
      case EZOp(op, xs) => EZOp(op, xs)
      case EStrOp(op, xs) => EStrOp(op, xs)
      case EUnreachable(r) => EUnreachable(r)
      case EVar(n) => EVar(n)
      case EConst(n, ts) => EConst(n, ts)
      case ECtor(i, c, ts, xs) => ECtor(i, c, ts, xs)
      case ELam(n, t, b) => ELam(n, t, b)
      case EApp(f, a) => EApp(f, a)
      case ELet(n, v, b) => ELet(n, v, b)
      case EMatch(i, s, bs) => EMatch(i, s, bs)
    }
    def change(e: ExtractedExpr, scope: List[String]): ExtractedExpr = {
      def variable = if (scope.isEmpty) EUnit else EVar(scope(random.nextInt(scope.size)))
      e match {
        case EVar(_) => if (random.nextInt(4) == 0) EApp(EConst("clone", List(TAny)), e) else variable
        case EApp(EConst("clone", _), x) => x
        case EApp(f, a) => random.nextInt(4) match {
          case 0 => EApp(f, variable)
          case 1 => f
          case 2 => ELet("again", a, EApp(f, EVar("again")))
          case _ => EApp(f, ELam("late", TAny, a))
        }
        case ECtor(i, c, ts, xs) if xs.nonEmpty => ECtor(i, c, ts, xs.updated(random.nextInt(xs.size), if (random.nextBoolean()) variable else xs(random.nextInt(xs.size))))
        case ELet(n, v, b) => if (random.nextBoolean()) b else ELet(n, v, ELet("other", EVar(n), b))
        case EMatch(i, s, bs) if bs.nonEmpty => random.nextInt(3) match {
          // A constructor may lose its branch, except those of numbers, which are compiled together.
          case 0 =>
            val at = random.nextInt(bs.size)
            val from = if (bs.exists(b => b._1 == "Zero" || b._1 == "Succ")) at else random.nextInt(bs.size)
            EMatch(i, s, bs.updated(at, bs(from).copy(_3 = EUnreachable("changed"))))
          case 1 => ELet("whole", s, EMatch(i, EVar("whole"), bs))
          case _ => bs(random.nextInt(bs.size))._3
        }
        case ELam(n, t, b) => ELam(n, t, ELet("copy", variable, b))
        case EZOp(op, xs) => EZOp(op, xs.reverse)
        case _ => variable
      }
    }
    def go(e: ExtractedExpr, scope: List[String]): ExtractedExpr =
      if (left == 0) { left -= 1; val r = fresh(change(e, scope)); if (r ne EUnit) positions.copy(e, r); r }
      else if (left < 0) e
      else {
        left -= 1
        def all(xs: List[ExtractedExpr]) = xs.map(go(_, scope))
        val r = e match {
          case EZOp(op, xs) => EZOp(op, all(xs))
          case EStrOp(op, xs) => EStrOp(op, all(xs))
          case ECtor(i, c, ts, xs) => ECtor(i, c, ts, all(xs))
          case ELam(n, t, b) => ELam(n, t, go(b, n :: scope))
          case EApp(f, a) => EApp(go(f, scope), go(a, scope))
          case ELet(n, v, b) => ELet(n, go(v, scope), go(b, n :: scope))
          case EMatch(i, s, bs) => EMatch(i, go(s, scope), bs.map((c, ns, b) => (c, ns, go(b, ns.filter(_ != "_") ++ scope))))
          case _ => e
        }
        positions.copy(e, r)
        r
      }
    d.copy(body = go(d.body, d.valueParams.map(_._1)))
  }

  /** Only what `main` reaches is compiled. A library gets a `main` that names every definition. */
  private def withMain(m: ExtractedModule): ExtractedModule =
    if (m.defDecls.exists(d => d.name == "main" && d.valueParams.isEmpty)) m
    else {
      val body = m.defDecls.filter(_.valueParams.size <= 8).foldRight(EUnit: ExtractedExpr)((d, rest) => ELet("each", EConst(d.name, d.typeParams.map(_ => TAny)), rest))
      m.copy(defDecls = m.defDecls.filter(_.name != "main") :+ ExtractedDefDecl("main", Nil, Nil, TUnit, body))
    }

  private def load(path: Path): Option[(ExtractedModule, Context)] =
    ProofStore.reuse(ElabEnv(searchPaths = List(Path.of("stdlib").toAbsolutePath)), false) { start =>
      val sites = mutable.Map.empty[String, Span]
      val positions = new Positions
      val sources = List.newBuilder[TopDecl]
      val env = start.copy(positions = Some(positions), onSource = Some { (_, decls) =>
        decls.foreach(OwnershipReport.collect(_, sites))
        sources ++= decls
      })
      Elaborator.checkFileAll(path, env).toOption.flatMap { checked =>
        Erasure.extract(checked, Erasure.ExtractionOptions()).toOption.map(m =>
          (withMain(m), Context(path, checked, positions, sites, sources.result(), tautic.runtime.FastDefinitions.names(checked))))
      }
    }

  private val quoted = "(?s)\"\"\"(.*?)\"\"\"|\"((?:[^\"\\\\\n]|\\\\.)*)\"".r

  private def unescaped(s: String): String = scala.util.Try(s.translateEscapes).getOrElse(s)

  /** The programs in a test, each in a file of its own. */
  private def sources(file: String, folder: Path): List[Path] =
    if (!file.endsWith(".scala")) List(Path.of(file).toAbsolutePath.normalize())
    else {
      val text = Files.readString(Path.of(file))
      val all = quoted.findAllMatchIn(text).map(m => Option(m.group(1)).getOrElse(unescaped(m.group(2))).stripMargin).toList.distinct
      val header = if (text.contains("val header =")) all.find(_.startsWith("import ")).getOrElse("") else ""
      Files.createDirectories(folder)
      val name = Path.of(file).getFileName.toString.stripSuffix(".scala")
      all.filter(s => "(?m)^\\s*(def|partial def|import|enum|case class) .*".r.findFirstIn(s).nonEmpty).zipWithIndex.map { (s, i) =>
        val path = folder.resolve(s"$name$i.taut").toAbsolutePath.normalize()
        Files.writeString(path, if (s.startsWith("import ")) s else header + s)
        path
      }
    }

  def main(args: Array[String]): Unit = {
    val target = Path.of(args(0)).toAbsolutePath
    Files.createDirectories(target.getParent)
    val out = new java.io.PrintWriter(Files.newBufferedWriter(target))
    val texts = Option(System.getenv("TAUTIC_TEXTS")).map(Path.of(_))
    texts.foreach(Files.createDirectories(_))
    val w = new Writer(out)
    val random = new Random(1)
    val stack = 1L << 30
    var number = -1
    val files = args.toList.drop(2).flatMap(sources(_, Path.of(target.toString.stripSuffix(".trace"))))
    val worker = new Thread(null, () => for (path <- files; (m, c) <- load(path)) {
      number += 1
      w.program(m, c)
      val contracts = OwnershipReport.contracts(c.sources)
      def answer(m: ExtractedModule, contracts: Map[(String, String), Passing], mutant: Int): Unit =
        // The passes give positions to some old nodes. The next copy of the program must not see them.
        for ((name, value) <- answers(m, c.fresh, contracts, mutant == 0)) {
          val bytes = value.getBytes(UTF_8)
          if (name != "error") texts.foreach(d => Files.write(d.resolve(s"$number.$mutant.$name"), bytes))
          w.line("=", name, if (name == "error" || value.startsWith("!")) escape(value) else hash(bytes))
        }
      answer(m, contracts, 0)
      // Changes near the end concern the file itself more often than its imports.
      for (k <- 1 to args(1).toInt) {
        val defs = m.defDecls.toVector
        def pick() = defs.size - 1 - math.min(random.nextInt(defs.size), random.nextInt(defs.size))
        val changed = if (defs.isEmpty) Map.empty else List.fill(1 + random.nextInt(3))(pick()).distinct.map(i => i -> mistake(random, defs(i), c.positions)).toMap
        val passing = contracts.toVector.sortBy(_._1)
        val (at, way) = if (passing.isEmpty || random.nextInt(3) > 0) (("", ""), Passing.Copy)
          else (passing(random.nextInt(passing.size))._1, List(Passing.Borrow, Passing.Own, Passing.Once, Passing.OwnOnce)(random.nextInt(4)))
        val overrides = changed.toList.sortBy(_._1).map((i, d) => s"$i ${w.definition(d, c.positions)}")
        val names = if (way == Passing.Copy) "" else s"${w.text(at._1)} ${w.text(at._2)}"
        w.line("mutant")
        overrides.foreach(w.line("D", _))
        if (way != Passing.Copy) w.line("A", names, way.word.replace(' ', '_'))
        answer(m.copy(defDecls = defs.indices.toList.map(i => changed.getOrElse(i, defs(i)))), if (way == Passing.Copy) contracts else contracts.updated(at, way), k)
      }
    }, "export", stack)
    var failed = false
    worker.setUncaughtExceptionHandler { (_, e) => e.printStackTrace(); failed = true }
    worker.start()
    worker.join()
    out.close()
    if (failed) sys.exit(1)
  }
}
