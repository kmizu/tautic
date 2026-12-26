package tautic.kernel

import java.io.BufferedWriter
import java.nio.file.{Files, Path}
import tautic.elab.{AxiomPolicy, ElabEnv, Elaborator}
import tautic.tooling.ProjectTooling

/** Independent traversal: do not ask the code under test for the dependency edges. */
object LeanExport {
  private def globals(x: Any, onMatch: Term.Match => Unit = _ => ()): Set[String] = {
    val names = Set.newBuilder[String]
    def go(v: Any): Unit = v match {
      case Term.Const(n) => names += n
      case Term.Ind(n) => names += n
      case Term.Ctor(n, _) => names += n
      case m: Term.Match =>
        names += m.indName
        onMatch(m)
        m.productIterator.foreach(go)
      case xs: Iterable[?] => xs.foreach(go)
      case p: Product => p.productIterator.foreach(go)
      case _ => ()
    }
    go(x)
    names.result()
  }

  private def sort(s: Sort): String = s match {
    case Sort.Prop => "P"
    case Sort.Type(i) => i.toString
  }

  // Preserve all Pi domains and the ultimate application head separately.
  // An instance of a container lists the fields of its constructors; `seen` holds the instances around it.
  private def shape(env: KernelEnv, names: Set[String], ctx: LocalCtx, t: Term, seen: Set[(String, List[Term])]): String = {
    def in(x: Any) = globals(x).exists(names)
    t match {
      case Term.Pi(n, dom, cod) => (if (in(dom)) "N" else "P") + shape(env, names, ctx.push(n, dom), cod, seen)
      case other =>
        Term.splitApps(other) match {
          case (Term.Ind(n), args) if names(n) => if (in(args)) "A" else "R"
          case _ if !in(other) => "F"
          case (Term.Ind(n), args) =>
            val d = env.inductives(n)
            val (params, indices) = args.splitAt(d.numParams)
            val key = n -> params.map(NbE.normalize(env, ctx, _)).map(p => Term.shift(p, -ctx.depth))
            if (seen(key)) "R"
            else {
              val fields = d.constructors.flatMap { c =>
                d.instantiateFields(c, params).foldLeft((ctx, List.empty[String])) { case ((inner, out), f) =>
                  (inner.push(f.name, f.ty), shape(env, names, inner, NbE.normalize(env, inner, f.ty), seen + key) :: out)
                }._2
              }
              val bad = in(indices) || d.instantiateIndices(params).exists(b => in(b.ty)) ||
                d.constructors.exists(c => in(d.instantiateResultIndices(c, params)))
              (if (bad) "J" else "I") + fields.foldRight("F")((f, rest) => "B" + f + rest)
            }
          case _ => "X"
        }
    }
  }

  private def exportInd(env: KernelEnv, d: IndEntry): String = {
    val ctors = d.constructors.map { c =>
      require(c.fieldIsProp.length == c.arity)
      var ctx = LocalCtx.empty.pushBinders(d.params)
      val fields = c.fields.zipWithIndex.map { case (f,i) =>
        val s = TypeChecker.inferSort(env, ctx, f.ty).fold(e => sys.error(e.toString), identity)
        val view = shape(env, d.family, ctx, NbE.normalize(env, ctx, f.ty), Set.empty)
        val forced = c.resultIndices.contains(Term.Var(c.arity-1-i))
        ctx = ctx.push(f.name, f.ty)
        s"${sort(s)}:${c.fieldIsProp(i)}:$forced:$view"
      }
      val indices = c.resultIndices.map(t => globals(NbE.normalize(env, ctx, t)).exists(d.family))
      fields.mkString(",") + "/" + indices.mkString(",")
    }
    s"ind|${d.name}|${sort(d.sort)}|${d.isSubsingleton}|${d.family.size == 1 && d.containers.isEmpty}|${ctors.mkString(";")}"
  }

  // Aggregate equal (context depth, de Bruijn index) observations per module.
  // No variable is skipped, even inside types, mutual bodies or certificates.
  private final class Scopes {
    import Term.*
    private val counts = scala.collection.mutable.Map.empty[(Int, Int), Long]
    def visit(t: Term, depth: Int = 0): Unit = t match {
      case Var(i) =>
        val key = (depth, i)
        counts(key) = counts.getOrElse(key, 0L) + 1
      case Pi(_, d, b) => visit(d, depth); visit(b, depth+1)
      case Lam(_, d, b) => visit(d, depth); visit(b, depth+1)
      case App(f, a) => visit(f, depth); visit(a, depth)
      case Let(_, ty, v, b) => visit(ty, depth); visit(v, depth); visit(b, depth+1)
      case Match(_, ps, m, scrut, bs) =>
        ps.foreach(visit(_, depth))
        visit(m, depth)
        visit(scrut, depth)
        bs.foreach(b => visit(b.body, depth + b.arity))
      case Fix(_, _, ty, b) => visit(ty, depth); visit(b, depth+1)
      case MutualFix(ds, _) =>
        val inner = depth + ds.length
        ds.foreach { d => visit(d.ty, depth); visit(d.body, inner) }
      case ZFarkas(target, a, b) =>
        visit(target, depth)
        a.foreach(w => visit(w.hypProof, depth))
        b.foreach(w => visit(w.hypProof, depth))
      case ZOp(_, args) => args.foreach(visit(_, depth))
      case StrOp(_, args) => args.foreach(visit(_, depth))
      case USort(_) | Const(_) | Ind(_) | Ctor(_,_) | ZType | ZLit(_) | StrType | StrLit(_) => ()
    }

    def records: List[String] = counts.toList.sortBy(_._1).map { case ((d,i),n) => s"scope|$d|$i|$n" }
  }

  private def write(out: BufferedWriter, label: String, env: KernelEnv): Unit = {
    // Declaration order witnesses a decreasing rank for every total definition.
    val expectedNames = env.defs.keySet ++ env.inductives.keySet ++ env.axioms.keySet
    val names = env.declOrder
    val ids = names.zipWithIndex.toMap
    require(names.nonEmpty && ids.size == names.length && ids.keySet == expectedNames,
      s"$label: ${names.size} names, ${env.declOrder.size} ordered, extra ${ids.keySet -- expectedNames}, missing ${expectedNames -- ids.keySet}")
    def encode(ns: Set[String]) = ns.toList.sorted.map(ids).mkString(",")
    out.write(s"module $label ${names.size}\n")
    val views = Vector.newBuilder[String]
    val scopes = new Scopes
    def visit(m: Term.Match): Unit = {
      val cs = env.inductives(m.indName).constructors
      val expected = cs.zipWithIndex.map { case (c,i) => s"$i:${c.arity}" }
      val actual = m.branches.map(b => s"${cs.indexWhere(_.name == b.ctorName)}:${b.arity}")
      views += s"match|${m.indName}|${expected.mkString(",")}|${actual.mkString(",")}"
    }
    for (name <- names) {
      val d = env.defs.get(name)
      val ax = env.axioms.get(name)
      val ind = env.inductives.get(name)
      d.foreach { e => scopes.visit(e.ty); scopes.visit(e.body) }
      ax.foreach(e => scopes.visit(e.ty))
      ind.foreach { e =>
        scopes.visit(e.fullType)
        e.constructors.foreach(c => scopes.visit(e.ctorType(c)))
        views += exportInd(env, e)
      }
      val deps = d.map(e => globals((e.ty, e.body), visit)).orElse(ax.map(e => globals(e.ty, visit)))
        .orElse(ind.map { e =>
          // Types declared together share the dependencies of the block, and depend on it only up to themselves.
          val block = e.family.map(env.inductives)
          block.flatMap(m => globals((m.params, m.indices, m.constructors), if (m eq e) visit else _ => ()))
            .filterNot(n => e.family(n) && ids(n) > ids(name))
        }).get
      val used = d.map(_.axiomsUsed).getOrElse(
        env.collectAxioms(if (ind.isDefined) Term.Ind(name) else Term.Const(name)))
      val flags = List(d.exists(_.isPartial), d.exists(_.transparent), d.exists(_.isProperty), ax.isDefined, ind.isDefined)
      out.write(s"${ids(name)}|${flags.mkString("|")}|${encode(deps)}|${encode(used)}|$name\n")
    }
    views ++= scopes.records
    val records = views.result()
    out.write(s"views ${records.size}\n")
    records.foreach(r => out.write(r + "\n"))
  }

  def main(args: Array[String]): Unit = {
    val files = ProjectTooling.discoverTautFiles(Path.of("."))
    require(files.nonEmpty)
    val out = Files.newBufferedWriter(Path.of(args.head))
    try {
      val init = ElabEnv(searchPaths = List(Path.of("."), Path.of("stdlib")))
      for (file <- files) {
        val env = Elaborator.checkFile(file, init).fold(d => sys.error(d.formatHuman()), _.kernelEnv)
        require(AxiomPolicy.rejected(env, strict = true, classical = true).isEmpty, s"Unexpected axiom in $file")
        write(out, (if (env.axioms.isEmpty) "" else "classical:") + file, env)
      }
      // Also exercise nonempty axiom sets and a cycle, absent from strict examples.
      import Term.*
      val a = TypeChecker.checkAxiom(KernelEnv.empty, "seed", ZType).toOption.get
      val b = TypeChecker.checkDef(a, "usesSeed", ZType, Const("seed")).toOption.get
      val c = TypeChecker.checkMutualPartialDefs(b, List(("f", ZType, Const("g")),
        ("g", ZType, Let("_", ZType, Const("usesSeed"), Const("f"))))).toOption.get
      write(out, "audit-control", c)
      out.write(s"end ${files.size + 1}\n")
    } finally out.close()
  }
}
