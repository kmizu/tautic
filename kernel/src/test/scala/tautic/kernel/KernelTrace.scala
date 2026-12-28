package tautic.kernel

import java.io.{BufferedOutputStream, OutputStream}
import java.nio.file.{Files, Path}
import scala.collection.mutable

/**
 * Writes questions to the kernel together with its answers, for `rust/kernel` to answer again.
 * `rust/kernel/src/trace.rs` reads the format: records of variable-length integers, in which
 * strings, terms, declarations and environments are numbered in order of appearance.
 * Equal terms are written once. Names of bound variables are left out unless `names` is set, because no answer of the
 * kernel may depend on them.
 */
final class KernelTrace(out: OutputStream, names: Boolean = false) {
  private val strings = mutable.HashMap.empty[String, Int]
  private val terms = mutable.HashMap.empty[Vector[Long], Int]
  private val entries = new java.util.IdentityHashMap[AnyRef, Int]
  private val envs = new java.util.IdentityHashMap[KernelEnv, Int]
  /** The declarations of the last environment written, to write the next one as an extension of it. */
  private var last: (Int, Map[String, AnyRef]) = (0, Map.empty)
  var questions = 0
  /** The time that the Scala kernel took for the answers. */
  var nanos = 0L

  private def number(n: Long): Unit = {
    var rest = n
    while ((rest & ~0x7fL) != 0) { out.write((rest & 0x7f | 0x80).toInt); rest >>>= 7 }
    out.write(rest.toInt)
  }
  private def signed(n: Int): Long = (n.toLong << 1) ^ (n >> 31)
  private def record(tag: Int, fields: Seq[Long]): Unit = { number(tag); fields.foreach(number) }
  private def bit(b: Boolean): Long = if (b) 1 else 0

  private def string(s: String): Long = strings.getOrElseUpdate(s, {
    val bytes = s.getBytes("UTF-8")
    // The Rust kernel has no strings with half a surrogate pair.
    require(new String(bytes, "UTF-8") == s, "string without a UTF-8 form")
    number(1); number(bytes.length); out.write(bytes)
    strings.size
  })

  private def sort(s: Sort): Long = s match {
    case Sort.Prop    => 0
    case Sort.Type(i) => signed(i) + 1
  }

  private def list[A](xs: Iterable[A])(f: A => Seq[Long]): Seq[Long] = xs.size.toLong +: xs.toSeq.flatMap(f)
  private def termList(ts: Iterable[Term]): Seq[Long] = list(ts)(t => Seq(term(t)))
  private def nameSet(ns: Iterable[String]): Seq[Long] = list(ns.toSeq.sorted)(n => Seq(string(n)))

  def term(t: Term): Long = {
    def witnesses(ws: List[ZFarkasTerm]) = list(ws)(w => Seq(term(w.hypProof), string(w.weight.toString)))
    val key: Seq[Long] = t match {
      case Term.USort(s)            => Seq(0, sort(s))
      case Term.Var(i)              => Seq(1, signed(i))
      case Term.Const(n)            => Seq(2, string(n))
      case Term.Ind(n)              => Seq(3, string(n))
      case Term.Ctor(i, c)          => Seq(4, string(i), string(c))
      case Term.Pi(_, d, c)         => Seq(5, term(d), term(c))
      case Term.Lam(_, d, b)        => Seq(6, term(d), term(b))
      case Term.App(f, a)           => Seq(7, term(f), term(a))
      case Term.Let(_, ty, v, b)    => Seq(8, term(ty), term(v), term(b))
      case Term.Match(i, ps, m, s, bs) =>
        (9L +: string(i) +: termList(ps)) ++ Seq(term(m), term(s)) ++
          list(bs)(b => Seq(string(b.ctorName), b.arity, term(b.body)))
      case Term.Fix(_, r, ty, b)    => Seq(10, signed(r), term(ty), term(b))
      case Term.MutualFix(ds, sel)  => 11L +: signed(sel) +: list(ds)(d => Seq(signed(d.recArgIdx), term(d.ty), term(d.body)))
      case Term.ZType               => Seq(12)
      case Term.ZLit(n)             => Seq(13, string(n.toString))
      case Term.ZOp(op, args)       => 14L +: op.ordinal.toLong +: termList(args)
      case Term.ZFarkas(g, a, b)    => (15L +: term(g) +: witnesses(a)) ++ witnesses(b)
      case Term.StrType             => Seq(16)
      case Term.StrLit(s)           => Seq(17, string(s))
      case Term.StrOp(op, args)     => 18L +: op.ordinal.toLong +: termList(args)
    }
    val plain = written(key)
    val bound = if (!names) Nil else t match {
      case Term.Pi(n, _, _)       => List(n)
      case Term.Lam(n, _, _)      => List(n)
      case Term.Let(n, _, _, _)   => List(n)
      case Term.Fix(n, _, _, _)   => List(n)
      case Term.Match(_, _, _, _, bs) => bs.flatMap(_.fieldNames)
      case Term.MutualFix(ds, _)  => ds.map(_.name)
      case _                      => Nil
    }
    if (bound.isEmpty) plain else written(Seq(19L, plain) ++ list(bound)(n => Seq(string(n))))
  }

  private def written(key: Seq[Long]): Long = terms.getOrElseUpdate(key.toVector, { record(2, key); terms.size })

  private def inductive(d: IndEntry, axioms: Set[String]): Seq[Long] =
    (string(d.name) +: termList(d.params.map(_.ty))) ++ termList(d.indices.map(_.ty)) ++ (sort(d.sort) +:
      list(d.constructors)(c => (string(c.name) +: termList(c.fields.map(_.ty))) ++ termList(c.resultIndices) ++
        list(c.fieldIsProp)(p => Seq(bit(p))))) ++
      (bit(d.isSubsingleton) +: nameSet(d.block)) ++ nameSet(d.containers) ++ nameSet(axioms)

  private def definition(d: DefEntry): Seq[Long] =
    Seq(string(d.name), term(d.ty), term(d.body), bit(d.transparent), bit(d.isProperty), bit(d.isPartial), bit(d.groundOnly),
      d.paramArity.toLong) ++ nameSet(d.axiomsUsed)

  private def entry(env: KernelEnv, e: AnyRef): Long = {
    if (!entries.containsKey(e)) {
      record(3, e match {
        case d: DefEntry   => 0L +: definition(d)
        case d: IndEntry   => 1L +: inductive(d, env.collectAxioms(Term.Ind(d.name)))
        case a: AxiomEntry => Seq(2, string(a.name), term(a.ty)) ++ nameSet(env.collectAxioms(Term.Const(a.name)))
        case other         => sys.error(other.toString)
      })
      entries.put(e, entries.size)
    }
    entries.get(e)
  }

  private def lookup(env: KernelEnv, name: String): AnyRef =
    env.defs.get(name).orElse(env.inductives.get(name)).getOrElse(env.axioms(name))

  def environment(env: KernelEnv): Long = {
    if (!envs.containsKey(env)) {
      val all = (env.declOrder ++ env.defs.keys ++ env.inductives.keys ++ env.axioms.keys).distinct
      val now = all.map(n => n -> lookup(env, n)).toMap
      val (parent, before) = if (last._2.keys.forall(now.contains)) last else (0, Map.empty[String, AnyRef])
      val added = all.filterNot(n => before.get(n).exists(_ eq now(n))).map(n => entry(env, now(n)))
      record(4, parent.toLong +: list(added)(Seq(_)))
      envs.put(env, envs.size + 1)
      last = (envs.size, now)
    }
    envs.get(env)
  }

  private def ask[A](kind: Int, env: KernelEnv, question: Seq[Long], run: => Either[KernelError, A])(answer: A => Seq[Long]): Either[KernelError, A] = {
    val head = Seq(kind.toLong, environment(env)) ++ question
    val start = System.nanoTime
    val result = try Right(run) catch {
      case e: (RuntimeException | StackOverflowError) => Left(e)
    }
    nanos += System.nanoTime - start
    record(5, head ++ (result match {
      case Right(Right(a)) => 0L +: answer(a)
      case Right(Left(e))  => Seq(1L, string(e.code))
      case Left(e)         => Seq(1L, string(e.getClass.getSimpleName))
    }))
    questions += 1
    result.fold(throw _, identity)
  }

  private def scope(ctx: LocalCtx): Seq[Long] =
    list(ctx.entries.reverse)(e => term(e.ty) +: list(e.value)(v => Seq(term(v))))

  private def added(before: KernelEnv)(after: KernelEnv): Seq[Long] =
    list(after.declOrder.drop(before.declOrder.length))(n => Seq(entry(after, lookup(after, n))))

  def checkInductives(env: KernelEnv, block: List[IndEntry]): Either[KernelError, KernelEnv] =
    ask(0, env, list(block)(inductive(_, Set.empty)), TypeChecker.checkInductives(env, block))(added(env))

  def checkDef(env: KernelEnv, name: String, ty: Term, body: Term, transparent: Boolean, isProperty: Boolean, isPartial: Boolean,
      groundOnly: Boolean): Either[KernelError, KernelEnv] =
    ask(1, env, Seq(string(name), term(ty), term(body), bit(transparent), bit(isProperty), bit(isPartial), bit(groundOnly)),
      TypeChecker.checkDef(env, name, ty, body, transparent, isProperty, isPartial, groundOnly))(added(env))

  def checkAxiom(env: KernelEnv, name: String, ty: Term): Either[KernelError, KernelEnv] =
    ask(2, env, Seq(string(name), term(ty)), TypeChecker.checkAxiom(env, name, ty))(added(env))

  def checkMutualPartialDefs(env: KernelEnv, group: List[(String, Term, Term)]): Either[KernelError, KernelEnv] =
    ask(3, env, list(group)((n, ty, body) => Seq(string(n), term(ty), term(body))), TypeChecker.checkMutualPartialDefs(env, group))(added(env))

  def infer(env: KernelEnv, ctx: LocalCtx, t: Term): Either[KernelError, Term] = {
    var normal = 0L
    ask(4, env, scope(ctx) :+ term(t), TypeChecker.infer(env, ctx, t).map { ty =>
      normal = term(NbE.normalize(env, ctx, ty))
      ty
    })(_ => Seq(normal))
  }

  def check(env: KernelEnv, ctx: LocalCtx, t: Term, ty: Term): Either[KernelError, Unit] =
    ask(5, env, scope(ctx) ++ Seq(term(t), term(ty)), TypeChecker.check(env, ctx, t, ty))(_ => Nil)

  def normalize(env: KernelEnv, ctx: LocalCtx, t: Term): Term =
    ask(6, env, scope(ctx) :+ term(t), Right(NbE.normalize(env, ctx, t)))(n => Seq(term(n))).toOption.get

  /** Whether the decision procedure with this number proves `goal`. The environment is that of the file. */
  def goal(procedure: Int, ctx: LocalCtx, goal: Term, run: => Boolean): Boolean =
    try ask(7, KernelEnv.empty, (procedure.toLong +: scope(ctx)) :+ term(goal), Either.cond(run, (), KernelError("none", "")))(_ => Nil).isRight
    catch { case _: (RuntimeException | StackOverflowError) => false }

  def close(): Unit = out.close()
}

/**
 * The entry points of the kernel, for the tests to import in its place. When `TAUTIC_KERNEL_TRACE` names a directory,
 * what the tests ask is also written there.
 */
object Recorded {
  private lazy val trace: Option[KernelTrace] = Option(System.getenv("TAUTIC_KERNEL_TRACE")).map { dir =>
    Files.createDirectories(Path.of(dir))
    val file = Files.createTempFile(Path.of(dir), "tests-", ".trace")
    val t = new KernelTrace(new BufferedOutputStream(Files.newOutputStream(file)))
    Runtime.getRuntime.addShutdownHook(new Thread(() => synchronized(t.close())))
    t
  }

  // An environment in which a block is being declared exists only inside the kernel.
  private def using[A](env: KernelEnv, plain: => A)(record: KernelTrace => A): A = synchronized {
    trace.filter(_ => env.productElement(5) == Map.empty).fold(plain)(record)
  }

  object TypeChecker {
    import tautic.kernel.TypeChecker as Kernel
    export Kernel.{checkInductive as _, checkInductives as _, checkDef as _, checkAxiom as _, checkMutualPartialDefs as _, infer as _, check as _, *}
    def checkInductive(env: KernelEnv, d: IndEntry): Either[KernelError, KernelEnv] = checkInductives(env, List(d))
    def checkInductives(env: KernelEnv, block: List[IndEntry]): Either[KernelError, KernelEnv] =
      using(env, Kernel.checkInductives(env, block))(_.checkInductives(env, block))
    def checkDef(env: KernelEnv, name: String, ty: Term, body: Term, transparent: Boolean = true, isProperty: Boolean = false,
        isPartial: Boolean = false, groundOnly: Boolean = false): Either[KernelError, KernelEnv] =
      using(env, Kernel.checkDef(env, name, ty, body, transparent, isProperty, isPartial, groundOnly))(
        _.checkDef(env, name, ty, body, transparent, isProperty, isPartial, groundOnly))
    def checkAxiom(env: KernelEnv, name: String, ty: Term): Either[KernelError, KernelEnv] =
      using(env, Kernel.checkAxiom(env, name, ty))(_.checkAxiom(env, name, ty))
    def checkMutualPartialDefs(env: KernelEnv, group: List[(String, Term, Term)]): Either[KernelError, KernelEnv] =
      using(env, Kernel.checkMutualPartialDefs(env, group))(_.checkMutualPartialDefs(env, group))
    def infer(env: KernelEnv, ctx: LocalCtx, t: Term): Either[KernelError, Term] =
      using(env, Kernel.infer(env, ctx, t))(_.infer(env, ctx, t))
    def check(env: KernelEnv, ctx: LocalCtx, t: Term, ty: Term): Either[KernelError, Unit] =
      using(env, Kernel.check(env, ctx, t, ty))(_.check(env, ctx, t, ty))
  }

  object NbE {
    import tautic.kernel.NbE as Kernel
    export Kernel.{normalize as _, *}
    def normalize(env: KernelEnv, ctx: LocalCtx, t: Term): Term = using(env, Kernel.normalize(env, ctx, t))(_.normalize(env, ctx, t))
  }
}
