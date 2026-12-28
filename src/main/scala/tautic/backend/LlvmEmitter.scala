package tautic.backend

import scala.collection.mutable
import tautic.extract.*
import tautic.extract.ExtractedType.*
import tautic.kernel.{StrPrimOp, ZPrimOp}
import tautic.own.{Code, How, OwnedDef, Var}
import tautic.util.Span

/** Emits textual LLVM IR from code with explicit moves. `llvm/value.c` describes the values.
  *
  * A value that a function owns is in a stack slot until it is moved out, which leaves
  * `TAUT_NONE` behind. Slots are freed at the end of their scope, or before a call in tail
  * position if the call does not refer to them. LLVM turns the slots into registers.
  *
  * A definition that computes with `BigInt` has a second version, in which these are plain
  * 64-bit numbers. When a result does not fit, that version starts over in the general one, or
  * continues in general code if it already changed something. [[PureCode]] finds the
  * expressions that can be abandoned like that.
  *
  * `narrow` treats all but tiny numbers as too large, so that tests reach these paths. */
final class LlvmEmitter(module: ExtractedModule, defs: List[OwnedDef], site: String => Option[Span] = _ => None,
                        debug: Option[LlvmDebug] = None, narrow: Boolean = false, fast: Set[String] = Set.empty) {
  import LlvmEmitter.*

  /** What a place holds after its value was moved out. */
  private val moved = if (debug.isEmpty) "1" else LlvmDebug.Moved

  private val data = module.dataDecls.map(d => d.name -> d).toMap
  private val byName = defs.map(d => d.name -> d).toMap
  private val globals = new StringBuilder
  private val functions = new StringBuilder
  private val literals = mutable.Map.empty[String, String]
  private val applies = mutable.TreeSet.empty[Int]
  private val variants = mutable.LinkedHashSet.empty[Variant]
  private val pure = new PureCode(byName, isWord, isLookup, d => runtimeVersion(d).isDefined)
  private val values = mutable.LinkedHashSet.empty[String]
  private var counter = 0

  /** Types whose values are always a single word. They need no owner. */
  private def isWord(t: ExtractedType): Boolean = t match {
    case TUnit | TInd("Nat", _) => true
    case TInd(name, _) => data.get(name).exists(_.constructors.forall(_.fields.isEmpty))
    case _ => false
  }
  private def tag(ind: String, ctor: String): Int = data.get(ind).fold(-1)(_.constructors.indexWhere(_.name == ctor))
  private def quoted(prefix: String, name: String): String =
    "@\"" + prefix + name.flatMap(c => if (c < 128 && (c.isLetterOrDigit || c == '_' || c == '.')) c.toString else f"$$${c.toInt}%x$$") + "\""

  private def global(kind: String, content: String): String =
    "ptrtoint (ptr " + literals.getOrElseUpdate(content, {
      counter += 1
      globals ++= s"@$kind$counter = internal constant $content, align 8\n"
      s"@$kind$counter"
    }) + " to i64)"

  private def text(s: String): String = {
    val bytes = utf8(s)
    val body = bytes.map(b => if (b >= 32 && b < 127 && b != '"' && b != '\\') b.toChar.toString else f"\\${b & 0xff}%02X").mkString
    global("s", s"{ i64, i64, [${bytes.length} x i8] } { i64 ${head(KText, Static, if (bytes.forall(_ >= 0)) 1 else 0, 0)}, i64 ${bytes.length}, [${bytes.length} x i8] c\"$body\" }")
  }
  private def integer(v: BigInt): String =
    if (v >= -(BigInt(1) << 62) && v < (BigInt(1) << 62)) word(v.toLong)
    else {
      val limbs = Iterator.iterate(v.abs)(_ >> 32).takeWhile(_ != 0).map(l => s"i32 ${(l & 0xffffffffL).toInt}").toList
      global("z", s"{ i64, [${limbs.size} x i32] } { i64 ${head(KBig, Static, if (v < 0) 1 else 0, limbs.size)}, [${limbs.size} x i32] [${limbs.mkString(", ")}] }")
    }
  private def staticFunction(code: String, arity: Int, lent: Int): String = {
    checkArity(arity)
    global("f", s"{ i64, ptr, i32, i16, i16 } { i64 ${head(KClo, Static, 0, 0)}, ptr $code, i32 $lent, i16 $arity, i16 0 }")
  }
  private def checkArity(n: Int): Unit =
    if (n > 8) throw Unsupported("Functions passed as values can have at most 8 arguments")

  /** The C functions of the program, complete after `emit`. */
  val foreign = new LlvmForeign

  private def foreignCall(ind: String, ctor: String, args: List[(Code, Int)]): Unit =
    if (ind == "CCall" || ind == "HostOp" && ctor == "CallC") args.foreach {
      case (Code.Literal(ExtractedExpr.EStrLit(signature)), _) => foreign.add(signature)
      case _ => ()
    }

  def emit(): String = {
    val main = byName.get("main").filter(_.params.isEmpty)
    main.map(_.result).foreach {
      case TInd("IO", _) => throw Unsupported("Standalone compilation cannot drive IO. Use tautic run.")
      case _ =>
    }
    main.foreach(_ => called("main", 0))
    var done = 0
    var made = 0
    while (done < variants.size || made < values.size) {
      if (done < variants.size) { val v = variants.iterator.drop(done).next(); done += 1; definition(byName(v.name), v) }
      else { val n = values.iterator.drop(made).next(); made += 1; asValue(byName(n)) }
    }
    val kind = main.fold(-1)(_.result match {
      case TZ => 1
      case TString => 2
      case TInd("Bool", _) => 3
      case TInd("Nat", _) => 4
      case t if isWord(t) && t == TInd("Unit", Nil) || t == TUnit => 5
      case _ if NativeCompiler.parallelMain(module) => if (NativeCompiler.argumentLaunch(module)) 8 else 7
      case _ if NativeCompiler.ioEntryPoint(module).isDefined => 6
      case _ => 0
    })
    val io = NativeCompiler.ioEntryPoint(module).getOrElse("AppIO")
    val tags = RuntimeTags.map((n, ind, ctor) => s"@taut_tag_$n = constant i32 ${tag(if (ind == "IO") io else ind, ctor)}\n").mkString
    val entry = if (main.isDefined) s"  %r = call i64 ${called("main", 0)}()\n" + boxed(main.get) else "  ret i64 1\n"
    val program = s"""; Generated by Tautic (module: ${module.moduleName})
       |$Prelude
       |${rawPrelude(narrow)}
       |$tags@taut_main_kind = constant i32 $kind
       |${applies.toList.map(applyHelper).mkString}
       |$globals
       |$functions
       |define i64 @taut_program() {
       |$entry}
       |declare i32 @taut_main_entry(i32, ptr)
       |define i32 @main(i32 %argc, ptr %argv) {
       |  %r = call i32 @taut_main_entry(i32 %argc, ptr %argv)
       |  ret i32 %r
       |}
       |""".stripMargin + debug.fold("") { d =>
      val table = utf8(d.types) :+ 0.toByte
      s"""@taut_debug_types = constant [${table.length} x i8] c"${table.map(b => f"\\${b & 0xff}%02X").mkString}", !dbg !${d.table}
         |@taut_moved = internal constant i64 $moved
         |declare void @llvm.dbg.declare(metadata, metadata, metadata)
         |${d.footer}""".stripMargin
    }
    program + foreign.emit(program)
  }

  private def from(name: String, file: String): Boolean =
    site(name).exists(s => s.file.split("[/\\\\]").lastOption.contains(file))
  /** Types whose values the runtime represents in its own way. */
  private val builtIn: Set[String] = List("Array" -> "Array", "Dict" -> "Dict", "IntDict" -> "IntDict", "Float64" -> "Float", "Bytes" -> "Host")
    .collect { case (n, file) if from(n, s"$file.taut") => n }.toSet
  private def isFloat(t: ExtractedType): Boolean = t match { case TInd("Float64", _) => builtIn("Float64"); case _ => false }
  /** Whether a definition takes and returns `Float64` as the bits of a `double`, which have no
    * owner. The runtime, closures and data use ordinary values. */
  private def plainFloats(name: String): Boolean = builtIn("Float64") && runtimeVersion(byName(name)).isEmpty
  /** The operation of a definition that is computed with floating point instructions. */
  private def floatOp(name: String): Option[FloatOp] = FloatOps.get(name).filter(_ => builtIn("Float64") && from(name, "Float.taut"))
  private def isLookup(name: String): Boolean =
    Set("arrayGet", "dictGet", "intDictGet")(name) && RuntimeVersions.get(name).exists(r => builtIn(r._1) && from(name, s"${r._1}.taut"))

  /** The functions that a fold of the runtime calls. It lends them the elements, and they copy what they keep. */
  private lazy val steps: java.util.IdentityHashMap[Code, Unit] = {
    val found = new java.util.IdentityHashMap[Code, Unit]
    if (debug.isEmpty) defs.foreach(d => findSteps(d.body, found))
    found
  }
  private def findSteps(c: Code, found: java.util.IdentityHashMap[Code, Unit]): Unit = {
    c match {
      case Code.Call(name @ ("arrayFold" | "dictFold" | "intDictFold"), args) if runtimeVersion(byName(name)).isDefined =>
        args.foreach { case (f: Code.Closure, 2, _) => found.put(f, ()) case _ => }
      case _ =>
    }
    c match {
      case f: Code.Closure => findSteps(f.body, found)
      case _ => LastUse.children(c).foreach(findSteps(_, found))
    }
  }

  /** Definitions of the standard library that have a faster version in the C runtime. The
    * letters say how it takes each argument: `o`wned or `r`ead. */
  private def runtimeVersion(d: OwnedDef): Option[String] =
    for {
      (ind, function, passing) <- RuntimeVersions.get(d.name)
      if (if (ind == "Hash") fast(d.name) else (Set("Nat", "Bits")(ind) || builtIn(if (ind == "Float") "Float64" else ind)) && from(d.name, s"$ind.taut"))
      _ = if (passing != d.params.map((_, own) => if (own) 'o' else 'r').mkString)
        throw IllegalStateException(s"'${d.name}' passes its arguments in an unexpected way")
    } yield s"@taut_$function"

  /** Calls the runtime and frees the arguments that it only read, if the caller gave them away. */
  private def forward(d: OwnedDef, v: Variant, function: String): Unit = {
    val ps = d.params.indices.map(i => s"i64 %a$i")
    functions ++= s"define internal ${if (v.into) "void" else "i64"} ${v.symbol}(${(ps ++ Option.when(v.into)("ptr %dest")).mkString(", ")}) {\n" +
      s"  %r = call i64 $function(${ps.mkString(", ")})\n" +
      d.params.indices.filter(i => (v.mask >> i & 1) == 1).map(i => s"  call void @drop(i64 %a$i)\n").mkString +
      (if (v.into) "  store i64 %r, ptr %dest\n  ret void\n}\n" else "  ret i64 %r\n}\n")
  }

  /** The versions of functions of the runtime that take or return plain numbers. */
  private def rawVersion(d: OwnedDef): Option[String] =
    if (debug.isEmpty && runtimeVersion(d).isDefined) RawRuntimeVersions.get(d.name).map("@taut_" + _) else None

  /** Whether there is a version that takes its integers as plain numbers. */
  private val rawCallee = mutable.Map.empty[String, Boolean]
  private def takesRaw(name: String): Boolean = rawCallee.getOrElseUpdate(name, debug.isEmpty && {
    val d = byName(name)
    if (runtimeVersion(d).isDefined) rawVersion(d).isDefined else pure.computes(d.body)
  })
  private def integerParams(d: OwnedDef): List[Int] = d.params.indices.filter(i => d.params(i)._1.ty == TZ).toList
  private def lentIntegers(d: OwnedDef): Int = integerParams(d).filter(i => !d.params(i)._2).map(1 << _).sum

  private def definition(d: OwnedDef, v: Variant): Unit = v.mode match {
    case Mode.Enter => enter(d, v)
    case Mode.Try => attempted(d, v)
    case Mode.Raw if runtimeVersion(d).isDefined => forward(d, v, rawVersion(d).get)
    case Mode.Raw => compiled(d, v)
    case Mode.General => runtimeVersion(d) match {
      case Some(function) => forward(d, v, function)
      case None => compiled(d, v)
    }
  }
  /** Chooses the version for the arguments of this call. */
  private def enter(d: OwnedDef, v: Variant): Unit = {
    val ints = integerParams(d)
    val dest = Option.when(v.into)("ptr %dest")
    val ps = d.params.indices.map(i => s"i64 %a$i") ++ dest
    def call(r: String, callee: String, args: Seq[String]) =
      if (v.into) s"  tail call void $callee(${args.mkString(", ")})\n  ret void\n"
      else s"  $r = tail call ${v.result} $callee(${args.mkString(", ")})\n  ret ${v.result} $r\n"
    val all = ints.zipWithIndex.map((i, n) => s"  %w${n + 1} = and i64 ${if (n == 0) "1" else s"%w$n"}, %a$i\n").mkString
    functions ++= s"define internal ${v.result} ${v.symbol}(${ps.mkString(", ")}) {\n" + all +
      s"  %words = trunc i64 %w${ints.size} to i1\n  br i1 %words, label %plain, label %general, !prof !1000000\nplain:\n" +
      ints.map(i => s"  %n$i = ashr i64 %a$i, 1\n").mkString +
      call("%r1", request(v.copy(mask = v.mask & ~lentIntegers(d), mode = Mode.Raw)), d.params.indices.map(i => s"i64 ${if (ints.contains(i)) s"%n$i" else s"%a$i"}") ++ dest) +
      "general:\n" + call("%r2", request(v.copy(mode = Mode.General)), ps) + "}\n"
  }
  /** A version for definitions without effects. It returns the result, and whether there is one. */
  private def attempted(d: OwnedDef, v: Variant): Unit = {
    val f = new Fn(None, d.name, false, None, Some(v), true, floats = true)
    for (((p, _), i) <- d.params.zipWithIndex) f.parameter(p, s"%a$i", false, i)
    f.result(d.body, d.result == TZ)
    functions ++= f.finish(s"define internal { i64, i1 } ${v.symbol}(${d.params.indices.map(i => s"i64 %a$i").mkString(", ")}) inlinehint")
  }
  private def compiled(d: OwnedDef, v: Variant): Unit = {
    val symbol = v.symbol
    val f = new Fn(debug.flatMap(g => g.definition(d.name).map((name, span) => Site(name, g.function(name, span), span))),
      d.name, v.into, Option.when(debug.isEmpty)(new LastUse(d.body)), Option.when(v.mode == Mode.Raw)(v), v.split, floats = true, realResult = isFloat(d.result))
    val ps = d.params.zipWithIndex.map { case ((p, own), i) =>
      f.parameter(p, s"%a$i", own || (v.mask >> i & 1) == 1, i)
      s"i64 %a$i"
    }
    f.begin()
    f.tail(d.body)
    val rare = if (v.mode == Mode.General && takesRaw(d.name)) " noinline" else ""
    functions ++= (if (v.into) f.finish(s"define internal void $symbol(${(ps :+ "ptr %dest").mkString(", ")})$rare")
      else f.finish(s"define internal ${v.result} $symbol(${ps.mkString(", ")})$rare"))
  }
  /** A compiled version of a definition. The bits of `mask` are borrowed parameters that it
    * frees all the same. With `into` it stores its result at an address instead of returning
    * it, so that `x :: f(xs)` is a loop: the list exists before the call fills in its tail.
    * With `split` it returns a `BigInt` as a plain number and true, or as a value and false. */
  private final case class Variant(name: String, mask: Int, into: Boolean, mode: Mode, split: Boolean = false) {
    def result: String = if (into) "void" else if (split) "{ i64, i1 }" else "i64"
    def symbol: String = quoted("d_", name + (if (mask == 0) "" else s".$mask") + (if (into) ".into" else "") + (if (split) ".split" else "") +
      (if (mode == Mode.General && usual(name) == Mode.General) "" else mode.suffix))
  }
  /** `Raw` takes integers as plain numbers. `Enter` looks at them and calls `Raw` or `General`.
    * `Try` is `Raw` without effects, and gives up instead of calling `General`. */
  private enum Mode(val suffix: String) {
    case General extends Mode(".general")
    case Raw extends Mode(".raw")
    case Enter extends Mode("")
    case Try extends Mode(".try")
  }
  private def request(v: Variant): String = {
    variants += v
    v.symbol
  }
  /** The version for arguments that are ordinary values. */
  private def called(name: String, mask: Int, into: Boolean = false, split: Boolean = false): String =
    request(Variant(name, mask, into, usual(name), split))
  private def splits(name: String): Boolean = debug.isEmpty && byName(name).result == TZ && runtimeVersion(byName(name)).isEmpty
  private def usual(name: String): Mode =
    if (!takesRaw(name) || runtimeVersion(byName(name)).isDefined) Mode.General
    else if (integerParams(byName(name)).isEmpty) Mode.Raw
    else Mode.Enter

  private def opaque(ind: String): Unsupported =
    Unsupported(s"Compiled code cannot use the constructor or the fields of $ind. Use the functions of stdlib/${if (ind == "Float64") "Float" else ind}.taut.")

  private def lentMask(d: OwnedDef): Int = d.params.zipWithIndex.collect { case ((v, false), i) if !isWord(v.ty) => 1 << i }.sum

  /** Returns the result `%r` of a definition as a value. */
  private def boxed(d: OwnedDef): String =
    if (plainFloats(d.name) && isFloat(d.result)) "  %f = bitcast i64 %r to double\n  %v = call i64 @float_box(double %f)\n  ret i64 %v\n"
    else "  ret i64 %r\n"

  /** A definition as a function value. */
  private def asValue(d: OwnedDef): Unit = {
    val ps = d.params.indices.map(i => s"i64 %a$i")
    val floats = d.params.indices.filter(i => plainFloats(d.name) && isFloat(d.params(i)._1.ty))
    val args = d.params.indices.map(i => if (floats.contains(i)) s"i64 %b$i" else s"i64 %a$i")
    functions ++= s"define internal i64 ${quoted("v_", d.name)}(ptr %self, ${ps.mkString(", ")}) {\n" +
      floats.map(i => s"  %d$i = call double @float_value(i64 %a$i)\n  %b$i = bitcast double %d$i to i64\n" +
        (if (d.params(i)._2) s"  call void @drop(i64 %a$i)\n" else "")).mkString +
      s"  %r = tail call i64 ${called(d.name, 0)}(${args.mkString(", ")})\n" + boxed(d) + "}\n"
  }

  private def applyHelper(n: Int): String = {
    val ps = (0 until n).map(i => s"i64 %a$i")
    val slow = (0 until n).map(i => s"  %p$i = getelementptr i64, ptr %args, i64 $i\n  store i64 %a$i, ptr %p$i\n").mkString
    s"""define internal i64 @apply$n(i64 %f, ${ps.mkString(", ")}, i32 %owned) alwaysinline {
       |  %args = alloca [$n x i64]
       |  %c = inttoptr i64 %f to ptr
       |  %ap = getelementptr i8, ptr %c, i64 20
       |  %arity = load i16, ptr %ap
       |  %lp = getelementptr i8, ptr %c, i64 16
       |  %lent = load i32, ptr %lp
       |  %same = icmp eq i16 %arity, $n
       |  %both = and i32 %lent, %owned
       |  %none = icmp eq i32 %both, 0
       |  %fast = and i1 %same, %none
       |  br i1 %fast, label %direct, label %general
       |direct:
       |  %cp = getelementptr i8, ptr %c, i64 8
       |  %code = load ptr, ptr %cp
       |  %r = tail call i64 %code(ptr %c, ${ps.mkString(", ")})
       |  ret i64 %r
       |general:
       |$slow  %s = call i64 @taut_apply(i64 %f, i32 $n, ptr %args, i32 %owned)
       |  ret i64 %s
       |}
       |""".stripMargin
  }

  /** A stack slot. It holds a value to free only while it is in `live`. */
  private type Slot = Int
  /** Among the roots of a value that is itself on the stack. No tail call may receive it. */
  private val Frame: Slot = -1
  /** Where a variable is: a word in a register, or a place in memory. */
  private enum Loc {
    case Word(value: String)
    /** A plain 64-bit number, for a variable of type `BigInt`. */
    case Raw(number: String)
    /** A plain `double`, for a variable of type `Float64`. */
    case Real(number: String)
    /** A `lent` one is an element of a collection, or a part of it. Whoever needs to own it takes a copy. */
    case Cell(address: String, roots: Set[Slot], movable: Boolean, place: Option[(Slot, List[Int])], lent: Boolean = false)
  }
  /** A value that is only read. `roots` are the slots that must stay alive while it is used.
    * It is `movable` if this function owns the whole path to it. */
  private final case class Ref(value: String, address: Option[String] = None, roots: Set[Slot] = Set.empty,
                               movable: Boolean = false, place: Option[(Slot, List[Int])] = None, lent: Boolean = false,
                               /** `value` is the address of an element, or null: an `Option` that was never built. */
                               found: Boolean = false)

  /** The function in the source that a piece of code belongs to. */
  private final case class Site(name: String, scope: Int, span: Span)

  /** The body of one LLVM function. With `floats` its parameters of type `Float64` are plain,
    * and with `realResult` its result is. */
  private final class Fn(site: Option[Site], self: String, into: Boolean, lastUse: Option[LastUse],
                         raw: Option[Variant] = None, split: Boolean = false, floats: Boolean = false, realResult: Boolean = false) {
    private val allocas = new StringBuilder
    private val out = new StringBuilder
    private var next = 0
    private var label = "entry"
    private var live = Set.empty[Slot]
    private val locals = java.util.IdentityHashMap[Var, Loc]()
    /** Slots whose blocks can only be integers. */
    private var integers = Set.empty[Slot]
    private var scopes = List(mutable.ListBuffer.empty[Slot])
    /** Places whose constructor is known here, with the block and its fields. */
    private var opened = Map.empty[(Slot, List[Int]), (String, List[ExtractedType])]
    /** Places that hold no value on every path to this point. */
    private var cleared = Set.empty[(Slot, List[Int])]

    /** Whether this path has changed nothing that the caller can see, so that it can start over. */
    private var clean = raw.isDefined
    /** Whether this path continues after a number that did not fit. */
    private var general = raw.isEmpty
    /** Where to go if a number does not fit. Set while an expression without effects is evaluated. */
    private var exit = Option.empty[String]
    private var exits = Set.empty[String]
    /** How often the rest of the body may still be repeated as general code. */
    private var repeats = 6

    private var span = site.fold(Span.synthetic)(_.span)
    private var scope = site.fold(0)(_.scope)
    /** Where the debugger finds the fields that variables stand for. They are redirected
      * when the value around them goes away. */
    private var views = List.empty[(Slot, List[Int], String)]

    /** The metadata at the end of an instruction. */
    private def mark: String = if (site.isEmpty) "" else s", !dbg !${debug.get.location(scope, span)}"
    private def at[T](c: Code)(body: => T): T =
      if (site.isEmpty) body
      else {
        val outer = span
        debug.get.positions(c).foreach(span = _)
        val r = body
        span = outer
        r
      }
    /** Variables declared in `body` are not visible after it. */
    private def block[T](body: => T): T =
      if (site.isEmpty) body
      else {
        val outer = (scope, views)
        val r = body
        scope = outer._1
        views = outer._2
        r
      }
    private def put(v: Var, loc: Loc, argument: Int = 0): Unit = {
      locals.put(v, loc)
      for (_ <- site; d = debug.get) {
        if (argument == 0) scope = d.block(scope, span)
        val variable = d.variable(v.name, v.ty, scope, span, argument)
        def declare(address: String, expression: String): Unit =
          line(s"call void @llvm.dbg.declare(metadata ptr $address, metadata !$variable, metadata !DIExpression($expression))")
        loc match {
          case Loc.Word(w) => declare(spill(w), "")
          case Loc.Raw(_) | Loc.Real(_) => throw IllegalStateException("Debug builds have no plain numbers")
          case Loc.Cell(a, _, _, _, _) if a.startsWith("%s") => declare(a, "")
          case Loc.Cell(a, _, _, place, _) =>
            next += 1
            val pointer = s"%v$next"
            allocas ++= s"  $pointer = alloca ptr\n  store ptr @taut_moved, ptr $pointer\n"
            line(s"store ptr $a, ptr $pointer")
            declare(pointer, "DW_OP_deref")
            place.foreach((slot, path) => views ::= (slot, path, pointer))
        }
      }
    }
    private def gone(slot: Slot, path: List[Int]): Unit =
      for ((s, p, pointer) <- views if s == slot && p.startsWith(path)) line(s"store ptr @taut_moved, ptr $pointer")

    def finish(signature: String): String = {
      for (v <- raw if exits(Bail)) { out ++= s"$Bail:\n"; restart(v) }
      s"$signature${site.fold("")(x => s" !dbg !${x.scope}")} {\nentry:\n$allocas  br label %start\nstart:\n$out}\n"
    }
    /** Runs the general version with the arguments of this one. */
    private def restart(v: Variant): Unit =
      if (v.mode == Mode.Try) line("ret { i64, i1 } zeroinitializer")
      else {
        val d = byName(v.name)
        val ints = integerParams(d)
        val args = d.params.indices.map(i => s"i64 ${if (ints.contains(i)) let(s"call i64 @box(i64 %a$i)") else s"%a$i"}")
        val callee = request(v.copy(mask = v.mask | lentIntegers(d), mode = Mode.General))
        if (into) { line(s"tail call void $callee(${(args :+ "ptr %dest").mkString(", ")})"); line("ret void") }
        else line(s"ret ${v.result} ${let(s"tail call ${v.result} $callee(${args.mkString(", ")})")}")
      }
    def begin(): Unit = clean = raw.isDefined
    /** The body of a definition without effects. */
    def result(c: Code, integer: Boolean): Unit = {
      begin()
      val r = within(Bail)(if (integer) number(c) else read(c).value)
      line(s"ret { i64, i1 } ${pack(Split(r, "true"))}")
    }

    private type State = (Set[Slot], Map[(Slot, List[Int]), (String, List[ExtractedType])], Set[(Slot, List[Int])], Boolean)
    private def state: State = (live, opened, cleared, clean)
    private def restore(s: State): Unit = { live = s._1; opened = s._2; cleared = s._3; clean = s._4 }
    private def within[T](target: String)(body: => T): T = {
      val outer = exit
      exit = Some(target)
      val r = body
      exit = outer
      r
    }
    private def generally[T](body: => T): T = { general = true; val r = body; general = false; r }
    /** Leaves the expression if `bad` holds. */
    private def leaveIf(bad: String): Unit = {
      val ok = newLabel()
      val target = exit.get
      exits += target
      line(s"br i1 $bad, label %$target, label %$ok, !prof !1000001")
      start(ok)
    }
    /** `fast` gets the place to go to if a number does not fit. If this path cannot start over,
      * `slow` computes the same there. */
    private def attempt(ty: String)(fast: String => String)(slow: => String): String =
      if (clean) fast(Bail)
      else {
        val other = newLabel()
        val before = state
        val a = fast(other)
        if (!exits(other)) a
        else {
          val (from, after, join) = (label, state, newLabel())
          line(s"br label %$join")
          start(other)
          restore(before)
          val b = generally(slow)
          val end = label
          line(s"br label %$join")
          start(join)
          merge(before, after)
          phi(ty, List((a, from), (b, end)))
        }
      }
    /** The same for the rest of the function. Returns false if it would be repeated too often. */
    private def speculate[T](c: Code)(numbers: => T)(rest: T => Unit): Boolean =
      if (clean) { rest(within(Bail)(numbers)); true }
      else if (repeats == 0) false
      else {
        val other = newLabel()
        val before = state
        val r = within(other)(numbers)
        val repeated = exits(other)
        if (repeated) repeats -= 1
        rest(r)
        if (repeated) {
          start(other)
          restore(before)
          generally(tail(c))
        }
        true
      }

    /** The value of a `BigInt` expression without effects as a plain number. */
    private def number(c: Code): String = c match {
      case Code.Literal(ExtractedExpr.EZLit(v)) => v.toString
      case Code.Use(v, _) => location(v) match {
        case Loc.Raw(n) => n
        case Loc.Word(w) => unbox(w)
        case Loc.Real(_) => throw IllegalStateException(s"'${v.name}' is not an integer")
        case Loc.Cell(a, _, _, _, _) => unbox(let(s"load i64, ptr $a"))
      }
      case Code.Integer(op, args) =>
        val vs = args.map((a, i) => i -> number(a)).sortBy(_._1).map(_._2)
        val (name, List(a, b)) = (op match {
          case ZPrimOp.Neg => ("sub", "0" :: vs)
          case ZPrimOp.Add => ("add", vs)
          case ZPrimOp.Sub => ("sub", vs)
          case ZPrimOp.Mul => ("mul", vs)
          case ZPrimOp.Div => ("div", vs)
          case ZPrimOp.Rem => ("rem", vs)
          case ZPrimOp.Mod => ("mod", vs)
          case _ => throw IllegalStateException(s"$op is not a number")
        }): @unchecked
        partial(s"call { i64, i1 } @raw_$name(i64 $a, i64 $b)", good = false)
      case Code.Let(v, value, alias, body) => bind(v, value, alias); number(body)
      case Code.Match(ind, s, branches) =>
        phi("i64", matching(ind, scrutinee(s), branches)(number).map((l, r, _) => (r, l)))
      case Code.Call(name, _) if runtimeVersion(byName(name)).isEmpty => tried(c)
      case Code.Call(_, List((a, _, _))) if name(c) == "natToBigInt" => let(s"lshr i64 ${read(a).value}, 1")
      case _ => unbox(own(c)) // Sizes, which the runtime returns as words.
    }
    private def name(c: Code): String = c match { case Code.Call(n, _) => n; case _ => "" }

    private def boxReal(d: String): String = { clean = false; let(s"call i64 @float_box(double $d)") }
    /** The value of a literal such as `1.5`. */
    private def constant(name: String, args: List[(Code, Int, Boolean)]): Option[Double] =
      if (!builtIn("Float64") || !from(name, "Float.taut")) None
      else (name, args.sortBy(_._2).map(_._1)) match {
        case ("floatNaN", Nil) => Some(Double.NaN)
        case ("floatInfinity", Nil) => Some(Double.PositiveInfinity)
        case ("floatDecimal", List(Code.Literal(ExtractedExpr.EZLit(n)), Code.Literal(ExtractedExpr.EZLit(p)))) if p.abs < 10000 =>
          Some(s"${n}e$p".toDouble)
        case _ => None
      }
    private def reals(args: List[(Code, Int, Boolean)]): List[String] =
      args.map((a, i, _) => i -> real(a)).sortBy(_._1).map(_._2)
    /** The value of a `Float64` expression as a plain `double`. */
    private def real(c: Code): String = at(c)(c match {
      case Code.Call(name, args) if constant(name, args).isDefined => double(constant(name, args).get)
      case Code.Call("floatOf", List((n, _, _))) if floatOp("floatOf").isDefined =>
        val s = ownSplit(n)
        if (s.plain == "true") let(s"sitofp i64 ${s.value} to double")
        else {
          val v = whole(s)
          val d = let(s"call double @float_of(i64 $v)")
          line(s"call void @drop_integer(i64 $v)")
          d
        }
      case Code.Call(name, args) if floatOp(name).isDefined => let(floatOp(name).get.code.replace("$", reals(args).map(d => s"double $d").mkString(", ")))
      case Code.Use(v, _) => location(v) match {
        case Loc.Real(d) => d
        case _ => loadReal(read(c).value)
      }
      case Code.Let(v, value, alias, body) => scoped(block { bind(v, value, alias); real(body) })
      case Code.Match(ind, s, branches) => scoped {
        phi("double", matching(ind, scrutinee(s), branches)(body => scoped(real(body))).map((l, r, _) => (r, l)))
      }
      case Code.Call(name, args) if plainFloats(name) =>
        fromBits(
          if (!general && takesRaw(name)) wordCall(name, args) else plainCall(name, args))
      case _: Code.Call | _: Code.Apply =>
        unboxReal(own(c))
      case _ => loadReal(read(c).value)
    })
    private def fromBits(v: String): String = let(s"bitcast i64 $v to double")
    private def toBits(d: String): String = let(s"bitcast double $d to i64")
    /** An argument of a call that is not an integer. */
    private def argument(name: String, a: Code, i: Int, own: Boolean): String =
      if (plainFloats(name) && isFloat(byName(name).params(i)._1.ty)) toBits(real(a))
      else if (own) this.own(a) else read(a).value
    /** The result of a call as a value. */
    private def returned(name: String, r: String): String =
      if (plainFloats(name) && isFloat(byName(name).result)) boxReal(fromBits(r)) else r
    /** The number in a value that is not needed any more. */
    private def unboxReal(v: String): String = {
      val d = loadReal(v)
      line(s"call void @drop(i64 $v)")
      d
    }
    private def loadReal(v: String): String = let(s"call double @float_value(i64 $v)")
    /** The result of an operation that says whether it failed or succeeded. */
    private def partial(operation: String, good: Boolean): String = {
      val p = let(operation)
      val flag = let(s"extractvalue { i64, i1 } $p, 1")
      leaveIf(if (good) let(s"xor i1 $flag, true") else flag)
      let(s"extractvalue { i64, i1 } $p, 0")
    }
    private def unbox(v: String): String = {
      leaveIf(let(s"call i1 @too_large(i64 $v)"))
      let(s"ashr i64 $v, 1")
    }
    private def box(n: String): String = n.toLongOption match {
      case Some(v) => integer(v)
      case None => clean = false; let(s"call i64 @box(i64 $n)")
    }
    /** A number if `plain` is true at run time, and otherwise an owned value. */
    private final case class Split(value: String, plain: String)
    private def pack(s: Split): String = {
      val p = let(s"insertvalue { i64, i1 } poison, i64 ${s.value}, 0")
      let(s"insertvalue { i64, i1 } $p, i1 ${s.plain}, 1")
    }
    private def unpack(p: String): Split = Split(let(s"extractvalue { i64, i1 } $p, 0"), let(s"extractvalue { i64, i1 } $p, 1"))
    private def joined(from: List[(Split, String)]): Split =
      Split(phi("i64", from.map((s, l) => (s.value, l))), phi("i1", from.map((s, l) => (s.plain, l))))
    private def whole(s: Split): String =
      if (s.plain == "true") box(s.value) else { clean = false; let(s"call i64 @whole(i64 ${s.value}, i1 ${s.plain})") }
    private def splitUp(v: String): Split = {
      val plain = let(s"xor i1 ${let(s"call i1 @too_large(i64 $v)")}, true")
      Split(let(s"select i1 $plain, i64 ${let(s"ashr i64 $v, 1")}, i64 $v"), plain)
    }
    /** Evaluates a `BigInt` that this function owns. */
    private def ownSplit(c: Code): Split = at(c)(c match {
      case _ if !general && exit.isEmpty && pure.number(c) =>
        if (clean) Split(within(Bail)(number(c)), "true")
        else {
          val other = newLabel()
          val before = state
          val n = within(other)(number(c))
          if (!exits(other)) Split(n, "true")
          else {
            val (from, after, join) = (label, state, newLabel())
            line(s"br label %$join")
            start(other)
            restore(before)
            val v = generally(own(c))
            val end = label
            line(s"br label %$join")
            start(join)
            merge(before, after)
            joined(List(Split(n, "true") -> from, Split(v, "false") -> end))
          }
        }
      case Code.Integer(op, args) if !general && !op.returnsBool =>
        val vs = args.map((a, i) => i -> ownSplit(a)).sortBy(_._1).map(_._2)
        val List(a, b) = (if (op == ZPrimOp.Neg) Split("0", "true") :: vs else vs): @unchecked
        val name = if (op == ZPrimOp.Neg) "sub" else op.toString.toLowerCase
        val (plain, other, join) = (newLabel(), newLabel(), newLabel())
        line(s"br i1 ${let(s"and i1 ${a.plain}, ${b.plain}")}, label %$plain, label %$other, !prof !1000000")
        start(plain)
        val s = unpack(let(s"call { i64, i1 } @raw_$name(i64 ${a.value}, i64 ${b.value})"))
        line(s"br i1 ${s.plain}, label %$other, label %$join, !prof !1000001")
        start(other)
        val (x, y) = (whole(a), whole(b))
        val r = let(s"call i64 @$name(i64 $x, i64 $y)")
        line(s"call void @drop_integer(i64 $x)")
        line(s"call void @drop_integer(i64 $y)")
        val end = label
        line(s"br label %$join")
        start(join)
        joined(List(Split(s.value, "true") -> plain, Split(r, "false") -> end))
      case Code.Call(name, args) if !general && takesRaw(name) && splits(name) =>
        val before = state
        def fast(target: String): Split = {
          val numbers = within(target)(early(name, args))
          unpack(scoped(direct(name, args, numbers, split = true)))
        }
        if (clean) fast(Bail)
        else {
          val other = newLabel()
          val s = fast(other)
          if (!exits(other)) s
          else {
            val (from, after, join) = (label, state, newLabel())
            line(s"br label %$join")
            start(other)
            restore(before)
            val v = generally(own(c))
            val end = label
            line(s"br label %$join")
            start(join)
            merge(before, after)
            joined(List(s -> from, Split(v, "false") -> end))
          }
        }
      case _ => splitUp(ownPlain(c))
    })
    /** Joins the state after two paths that began with `before`. This one ended last. */
    private def merge(before: State, other: State): Unit = {
      live = live ++ other._1
      opened = opened.filter((p, o) => other._2.contains(p) && before._2.get(p).contains(o))
      cleared = cleared & other._3
      clean = false
    }
    /** Calls the version for plain numbers and continues with the result. */
    private def direct(name: String, args: List[(Code, Int, Boolean)], numbers: Map[Int, String], split: Boolean): String = {
      val d = byName(name)
      val vs = args.map((a, i, own) => i -> numbers.get(i).map(Split(_, "true")).getOrElse(
        if (d.params(i)._1.ty == TZ) ownSplit(a) else Split(argument(name, a, i, own), "false"))).sortBy(_._1)
      val results = List.newBuilder[(String, String)]
      val join = newLabel()
      invoke(name, 0, vs, None, "call", split) { r => results += r -> label; line(s"br label %$join") }
      start(join)
      phi(if (split) "{ i64, i1 }" else "i64", results.result())
    }

    /** Calls a definition without effects. */
    private def tried(c: Code): String = {
      val Code.Call(name, args) = c: @unchecked
      val d = byName(name)
      if (pure.small(name)) {
        val places = args.map { (a, i, _) =>
          val v = d.params(i)._1
          v -> (if (v.ty == TZ) Loc.Raw(number(a)) else {
            val r = read(a)
            if (isWord(v.ty)) Loc.Word(r.value) else Loc.Cell(r.address.getOrElse(spill(r.value)), r.roots, false, None, r.lent)
          })
        }
        for ((v, l) <- places) locals.put(v, l)
        return if (d.result == TZ) number(d.body) else read(d.body).value
      }
      val vs = args.map((a, i, _) => i -> (if (d.params(i)._1.ty == TZ) number(a) else read(a).value)).sortBy(_._1).map(v => s"i64 ${v._2}")
      partial(s"call { i64, i1 } ${request(Variant(name, 0, false, Mode.Try))}(${vs.mkString(", ")})", good = true)
    }
    /** Whether `c` is computed with plain numbers here. */
    private def numeric(c: Code): Boolean = !general && exit.isEmpty && pure.computes(c) && (pure.number(c) || pure.word(c))

    /** The integer arguments of a call that can be computed before all others. */
    private def early(name: String, args: List[(Code, Int, Boolean)]): Map[Int, String] =
      args.collect { case (a, i, _) if byName(name).params(i)._1.ty == TZ && pure.number(a) => i -> number(a) }.toMap

    /** Calls the version for plain numbers. The integers belong to this call. If one is large,
      * the general version takes all of them. */
    private def invoke(name: String, mask: Int, args: List[(Int, Split)], dest: Option[String], kind: String, split: Boolean)
                      (done: String => Unit): Unit = {
      val d = byName(name)
      val ints = integerParams(d).toSet
      val unsure = args.collect { case (i, s) if ints(i) && s.plain != "true" => s.plain }
      def call(mode: Mode, mask: Int, vs: List[String]): Unit = {
        val ps = (vs.map(v => s"i64 $v") ++ dest.map(d => s"ptr $d")).mkString(", ")
        val v = Variant(name, mask, dest.isDefined, mode, split)
        val text = s"$kind ${v.result} ${request(v)}($ps)"
        done(if (dest.isDefined) { line(text); "" } else let(text))
      }
      clean = false
      if (unsure.isEmpty) call(Mode.Raw, mask, args.map(_._2.value))
      else {
        val all = unsure.reduce((a, b) => let(s"and i1 $a, $b"))
        val (plain, other) = (newLabel(), newLabel())
        line(s"br i1 $all, label %$plain, label %$other, !prof !1000000")
        val before = state
        start(plain)
        call(Mode.Raw, mask, args.map(_._2.value))
        start(other)
        restore(before)
        call(Mode.General, mask | lentIntegers(d), args.map((i, s) => if (ints(i)) whole(s) else s.value))
      }
    }

    private def tmp(): String = { next += 1; s"%t$next" }
    private def newLabel(): String = { next += 1; s"l$next" }
    private def line(s: String): Unit = out ++= s"  $s$mark\n"
    private def let(s: String): String = { val t = tmp(); line(s"$t = $s"); t }
    private def start(l: String): Unit = { out ++= s"$l:\n"; label = l }
    label = "start"

    private def cell(): (Slot, String) = {
      next += 1
      allocas ++= s"  %s$next = alloca i64\n  store i64 $moved, ptr %s$next\n"
      (next, s"%s$next")
    }
    /** Stores an owned value until the end of the current scope. */
    private def keep(value: String, ty: ExtractedType): Loc.Cell = {
      clean = false
      val (slot, address) = cell()
      if (ty == TZ) integers += slot
      line(s"store i64 $value, ptr $address")
      live += slot
      scopes.head += slot
      Loc.Cell(address, Set(slot), true, Some(slot -> Nil))
    }
    private def spill(value: String): String = {
      val (_, address) = cell()
      line(s"store i64 $value, ptr $address")
      address
    }
    private def drop(slot: Slot): Unit = if (live(slot)) {
      clean = false
      gone(slot, Nil)
      dropPlace(slot, Nil, s"%s$slot", integers(slot))
      live -= slot
      forget(slot, Nil)
    }
    /** Frees the value at `address`. If its constructor is known, only the fields that are
      * still there need work. */
    private def dropPlace(slot: Slot, path: List[Int], address: String, integer: Boolean): Unit = opened.get((slot, path)) match {
      case Some((p, fields)) =>
        for ((t, i) <- fields.zipWithIndex if !isWord(t) && !cleared((slot, path :+ i)))
          dropPlace(slot, path :+ i, field(p, 8 + 8 * i), t == TZ)
        line(s"call void @taut_give(ptr $p, i32 ${sizeClass(8 + 8 * fields.size)})")
      case None => line(s"call void @${if (integer) "drop_integer" else "drop"}(i64 ${let(s"load i64, ptr $address")})")
    }
    private def forget(slot: Slot, path: List[Int]): Unit =
      opened = opened.filterNot { case ((s, p), _) => s == slot && p.startsWith(path) }
    private def scoped(body: => String): String = {
      scopes ::= mutable.ListBuffer.empty
      val r = body
      scopes.head.reverseIterator.foreach(drop)
      scopes = scopes.tail
      r
    }

    def parameter(v: Var, value: String, owned: Boolean, index: Int, element: Boolean = false): Unit = put(v,
      if (isWord(v.ty)) Loc.Word(value)
      else if (floats && isFloat(v.ty)) { val d = fromBits(value); if (debug.isEmpty) Loc.Real(d) else keep(boxReal(d), v.ty) }
      else if (raw.isDefined && v.ty == TZ) Loc.Raw(value)
      else if (owned) keep(value, v.ty)
      else Loc.Cell(spill(value), Set.empty, false, None, element), index + 1)

    private def refOf(l: Loc): Ref = l match {
      case Loc.Real(d) => refOf(keep(boxReal(d), TAny))
      case Loc.Word(v) => Ref(v)
      case Loc.Raw(n) => n.toLongOption match {
        case Some(v) => Ref(integer(v))
        case None => refOf(keep(box(n), TZ))
      }
      case Loc.Cell(a, roots, movable, place, lent) => Ref(let(s"load i64, ptr $a"), Some(a), roots, movable, place, lent)
    }
    private def location(v: Var): Loc = Option(locals.get(v)).getOrElse(throw IllegalStateException(s"Unbound variable '${v.name}'"))
    private def dup(v: String, ty: ExtractedType): String = {
      clean = false
      let(s"call i64 @${if (ty == TZ) "dup_integer" else "dup"}(i64 $v)")
    }
    private def copy(v: Var): String = location(v) match {
      case Loc.Word(w) => w
      case Loc.Raw(n) => box(n)
      case Loc.Real(d) => boxReal(d)
      case l => dup(refOf(l).value, v.ty)
    }
    private def empty(address: String, place: Option[(Slot, List[Int])]): Unit = {
      clean = false
      line(s"store i64 $moved, ptr $address")
      place.foreach(gone)
      place.foreach { p => forget(p._1, p._2); cleared += p }
      place match { case Some((slot, Nil)) => live -= slot; case _ => () }
    }

    private def literal(e: ExtractedExpr): String = e match {
      case ExtractedExpr.EZLit(v) => integer(v)
      case ExtractedExpr.EStrLit(s) => text(s)
      case _ => word(0)
    }
    private def fail(reason: String): String = {
      line(s"call void @taut_panic(ptr ${cString(reason)})")
      line("unreachable")
      start(newLabel())
      "1"
    }

    /** Evaluates `c` without taking ownership. New values live until the end of the scope. */
    private def read(c: Code): Ref = at(c)(readNode(c))
    private def readNode(c: Code): Ref = c match {
      case Code.Literal(_) | Code.Use(_, How.Borrow | How.Copy) => readPlain(c)
      case _ if numeric(c) =>
        if (pure.number(c)) refOf(keep(own(c), TZ)) else Ref(own(c))
      case _ => readPlain(c)
    }
    private def readPlain(c: Code): Ref = c match {
      case Code.Literal(e) => Ref(literal(e))
      case Code.Fail(reason) => Ref(fail(reason))
      case Code.Use(v, How.Borrow | How.Copy) => refOf(location(v))
      case Code.Let(v, value, alias, body) => block { bind(v, value, alias); read(body) }
      case Code.Match(ind, s, branches) =>
        val results = matching(ind, scrutinee(s), branches, borrows = true) { body =>
          val r = read(body)
          // The address is needed if the value is moved later.
          (r, r.address.getOrElse(spill(r.value)))
        }
        results match {
          case List((_, (r, a), _)) => r.copy(address = Some(a))
          case _ =>
            Ref(phi("i64", results.map((l, r, _) => (r._1.value, l))), Some(phi("ptr", results.map((l, r, _) => (r._2, l)))),
              results.flatMap(_._2._1.roots).toSet, results.forall(_._2._1.movable), lent = results.exists(_._2._1.lent))
        }
      case f: Code.Closure if f.captures.isEmpty => Ref(own(f))
      case f: Code.Closure if !f.escapes => stackClosure(f)
      case _ =>
        val v = own(c)
        if (producesWord(c)) Ref(v) else keep(v, produced(c)) match { case Loc.Cell(a, roots, m, p, _) => Ref(v, Some(a), roots, m, p) }
    }

    private def produced(c: Code): ExtractedType = c match {
      case Code.Integer(_, _) => TZ
      case Code.Call(n, _) => byName(n).result
      case _ => TAny
    }
    private def producesWord(c: Code): Boolean = c match {
      case Code.Integer(op, _) => op.returnsBool
      case Code.Text(op, _) => op match {
        case StrPrimOp.Eq | StrPrimOp.Contains | StrPrimOp.IsZ | StrPrimOp.StartsWith | StrPrimOp.Len | StrPrimOp.IndexOf | StrPrimOp.CodeAt => true
        case _ => false
      }
      case Code.Construct(ind, _, args) => args.isEmpty || ind == "Nat"
      case Code.Call(n, _) => isWord(byName(n).result)
      case _ => false
    }

    private def bind(v: Var, value: Code, alias: Boolean): Unit = put(v,
      if (debug.isEmpty && isFloat(v.ty)) Loc.Real(real(value))
      else if (!general && v.ty == TZ && pure.number(value) && (exit.isDefined || clean)) Loc.Raw(within(exit.getOrElse(Bail))(number(value)))
      else if (alias) {
        val r = read(value)
        if (isWord(v.ty)) Loc.Word(r.value) else Loc.Cell(r.address.getOrElse(spill(r.value)), r.roots, r.movable, r.place, r.lent)
      } else {
        val r = own(value)
        if (isWord(v.ty)) Loc.Word(r) else keep(r, v.ty)
      })

    /** Moves a variable that is only borrowed here but never used again. */
    private def reuse(c: Code): Option[String] = c match {
      case Code.Use(v, How.Borrow | How.Copy) if lastUse.exists(_(c)) => location(v) match {
        case Loc.Cell(a, _, true, place @ Some(_), _) =>
          val r = let(s"load i64, ptr $a")
          empty(a, place)
          Some(r)
        case _ => None
      }
      case _ => None
    }
    /** The left operand of `++`, if its text can be extended in place. */
    private def extensible(c: Code): Option[String] = c match {
      case _: (Code.Text | Code.Call | Code.Apply | Code.Clone) => Some(own(c))
      case _ => reuse(c)
    }

    /** Evaluates `c` to a value that the caller has to free or move. */
    private def own(c: Code): String = at(c)(ownNode(c))
    private def ownNode(c: Code): String = c match {
      case Code.Literal(_) | Code.Use(_, _) => ownPlain(c)
      case _ if numeric(c) =>
        if (pure.number(c)) attempt("i64")(t => box(within(t)(number(c))))(own(c))
        else attempt("i64")(t => within(t)(read(c).value))(own(c))
      case _ => ownPlain(c)
    }
    private def ownPlain(c: Code): String = c match {
      case Code.Literal(e) => literal(e)
      case Code.Fail(reason) => fail(reason)
      case Code.Use(v, How.Copy) => reuse(c).getOrElse(copy(v))
      case Code.Use(v, How.Move) => location(v) match {
        case Loc.Word(w) => w
        case Loc.Raw(n) => box(n)
        case Loc.Real(d) => boxReal(d)
        case l: Loc.Cell if l.lent => dup(refOf(l).value, v.ty)
        case Loc.Cell(a, _, _, place, _) =>
          val r = let(s"load i64, ptr $a")
          empty(a, place)
          r
      }
      case Code.Use(v, How.Borrow) => throw IllegalStateException(s"'${v.name}' is borrowed where an owner is needed")
      case Code.Construct("Nat", ctor, args) => args match {
        case List((n, _)) =>
          var count = 1
          var rest = n
          var more = true
          while (more) rest match {
            case Code.Construct("Nat", "Succ", List((m, _))) => count += 1; rest = m
            case _ => more = false
          }
          rest match {
            case Code.Construct("Nat", _, Nil) => word(count)
            case _ => let(s"add nuw nsw i64 ${own(rest)}, ${2L * count}")
          }
        case _ => word(0)
      }
      case Code.Construct(ind, ctor, args) =>
        if (args.isEmpty) word(tag(ind, ctor))
        else {
          foreignCall(ind, ctor, args)
          val vs = args.map((a, i) => i -> own(a))
          let(s"ptrtoint ptr ${construct(ind, ctor, vs)} to i64")
        }
      case Code.Integer(op, args) if exit.isDefined =>
        val vs = args.map((a, i) => i -> number(a)).sortBy(_._1).map(_._2)
        val test = op match {
          case ZPrimOp.Eq => "eq"
          case ZPrimOp.Lt => "slt"
          case ZPrimOp.Le => "sle"
          case _ => throw IllegalStateException(s"$op is not a condition")
        }
        bool(let(s"icmp $test i64 ${vs.mkString(", ")}"))
      case Code.Integer(op, _) if !general && !op.returnsBool => whole(ownSplit(c))
      case Code.Integer(op, args) => scoped {
        val vs = args.map((a, i) => i -> read(a).value).sortBy(_._1).map(v => s"i64 ${v._2}")
        if (!op.returnsBool) clean = false
        def call(f: String) = let(s"call i64 @$f(${vs.mkString(", ")})")
        def test(cond: String) = bool(let(s"call i1 @$cond(${vs.mkString(", ")})"))
        op match {
          case ZPrimOp.Neg => let(s"call i64 @sub(i64 1, ${vs.head})")
          case ZPrimOp.Add => call("add")
          case ZPrimOp.Sub => call("sub")
          case ZPrimOp.Mul => call("mul")
          case ZPrimOp.Div => call("div")
          case ZPrimOp.Rem => call("rem")
          case ZPrimOp.Mod => call("mod")
          case ZPrimOp.Eq => test("eq")
          case ZPrimOp.Lt => test("slt")
          case ZPrimOp.Le => test("sle")
        }
      }
      case Code.Text(StrPrimOp.Concat, args) => scoped {
        var extend = false
        val vs = args.map { (a, i) =>
          val owned = if (i == 0) extensible(a) else None
          extend |= owned.isDefined
          i -> owned.getOrElse(read(a).value)
        }.sortBy(_._1).map(v => s"i64 ${v._2}").mkString(", ")
        clean = false
        let(s"call i64 @taut_str_${if (extend) "append" else "concat"}($vs)")
      }
      case Code.Text(op, args) => scoped {
        val vs = args.map((a, i) => i -> read(a).value).sortBy(_._1).map(v => s"i64 ${v._2}").mkString(", ")
        if (exit.isEmpty) clean = false
        def value(f: String) = let(s"call i64 @taut_str_$f($vs)")
        def test(f: String) = bool(let(s"icmp ne i32 ${let(s"call i32 @taut_str_$f($vs)")}, 0"))
        op match {
          case StrPrimOp.Concat => throw IllegalStateException("handled above")
          case StrPrimOp.Len => value("len")
          case StrPrimOp.Slice => value("slice")
          case StrPrimOp.FromZ => value("from_z")
          case StrPrimOp.ToZ => value("to_z")
          case StrPrimOp.IndexOf => value("index_of")
          case StrPrimOp.Replace => value("replace")
          case StrPrimOp.Trim => value("trim")
          case StrPrimOp.Eq => test("eq")
          case StrPrimOp.Contains => test("contains")
          case StrPrimOp.IsZ => test("is_z")
          case StrPrimOp.StartsWith => test("starts_with")
          case StrPrimOp.CodeAt => value("code_at")
          case StrPrimOp.FromCode => value("from_code")
        }
      }
      case Code.Let(v, value, alias, body) => scoped(block { bind(v, value, alias); own(body) })
      case Code.Match(ind, s, branches) => scoped {
        phi("i64", matching(ind, scrutinee(s), branches)(body => scoped(own(body))).map((l, r, _) => (r, l)))
      }
      case Code.Clone(value) => reuse(value).getOrElse(scoped(dup(read(value).value, TAny)))
      case c: Code.Closure => heapClosure(c)
      case Code.Partial(name, args) =>
        val d = byName(name)
        values += name
        clean = false
        val whole = staticFunction(quoted("v_", name), d.params.size, lentMask(d))
        if (args.isEmpty) whole
        else {
          // The missing arguments arrive later. The runtime keeps the ones given.
          val vs = args.map((a, i) => i -> own(a)).sortBy(_._1).map(_._2)
          let(s"call i64 @taut_apply(i64 $whole, i32 ${vs.size}, ptr ${array(vs)}, i32 ${(1 << vs.size) - 1})")
        }
      case Code.Call(name, args) if floatOp(name).isDefined =>
        if (floatOp(name).get.condition.isEmpty) scoped(boxReal(real(c)))
        else scoped {
          val vs = reals(args)
          bool(let(s"fcmp ${floatOp(name).get.condition} double ${vs.head}, ${vs.last}"))
        }
      case Code.Call(name, args) if constant(name, args).isDefined => boxReal(real(c))
      case Code.Call("arrayFill", args) if fillsBytes(args) =>
        val vs = args.map((a, i, _) => i -> read(a).value).sortBy(_._1).map(v => s"i64 ${v._2}")
        if (exit.isEmpty) clean = false
        let(s"call i64 @taut_array_fill_bytes(${vs.mkString(", ")})")
      case Code.Call(name, args) if exit.isDefined =>
        if (runtimeVersion(byName(name)).isEmpty) tried(c)
        else if (name == "bigIntToNat") let(s"call i64 @taut_nat_of_int(i64 ${number(args.head._1)})")
        else let(s"call i64 ${rawVersion(byName(name)).getOrElse(called(name, 0))}(${args.map((a, i, _) => i -> (if (byName(name).params(i)._1.ty == TZ) number(a) else read(a).value)).sortBy(_._1).map(v => s"i64 ${v._2}").mkString(", ")})")
      case Code.Call(name, args) if !general && takesRaw(name) =>
        if (splits(name)) whole(ownSplit(c))
        else returned(name, wordCall(name, args))
      case Code.Call(name, args) => returned(name, plainCall(name, args))
      case a: Code.Apply => scoped { application(a) }
    }

    /** Whether `arrayFill` makes an array of a type like `Bool`, whose elements fit into bytes. Inside a generic
      * function the type is not known, and the array has elements of eight bytes. The debugger expects that too. */
    private def fillsBytes(args: List[(Code, Int, Boolean)]): Boolean = {
      def small(ind: String) = data.get(ind).exists(d => d.constructors.size <= 256 && d.constructors.forall(_.fields.isEmpty))
      debug.isEmpty && runtimeVersion(byName("arrayFill")).isDefined && args.exists {
        case (Code.Construct(ind, _, Nil), 1, _) => small(ind)
        case (Code.Use(v, _), 1, _) => v.ty match { case TInd(ind, _) => small(ind); case _ => false }
        case (c, 1, _) => produced(c) match { case TInd(ind, _) => small(ind); case _ => false }
        case _ => false
      }
    }
    private def wordCall(name: String, args: List[(Code, Int, Boolean)]): String =
      attempt("i64")(t => scoped(direct(name, args, within(t)(early(name, args)), split = false)))(plainCall(name, args))
    private def plainCall(name: String, args: List[(Code, Int, Boolean)]): String = scoped {
      val vs = args.map((a, i, own) => i -> argument(name, a, i, own)).sortBy(_._1).map(v => s"i64 ${v._2}")
      clean = false
      if (splits(name)) whole(unpack(let(s"call { i64, i1 } ${called(name, 0, split = true)}(${vs.mkString(", ")})")))
      else let(s"call i64 ${called(name, 0)}(${vs.mkString(", ")})")
    }

    /** Allocates a constructor with the given fields and returns the block. */
    private def construct(ind: String, ctor: String, fields: List[(Int, String)]): String = {
      if (builtIn(ind)) throw opaque(ind)
      clean = false
      val bytes = 8 + 8 * fields.size
      val p = let(s"call ptr @taut_alloc(i64 $bytes)")
      val flags = sizeClass(bytes) << 2
      line(s"store i64 ${if (ind == "Rc") head(KRc, flags, 0, 0) else head(KCtor, flags, tag(ind, ctor), fields.size)}, ptr $p")
      for ((i, v) <- fields) line(s"store i64 $v, ptr ${field(p, 8 + 8 * i)}")
      p
    }

    /** `free` runs before the call with the slots that the call needs. */
    private def application(c: Code.Apply, free: Set[Slot] => Unit = _ => ()): String = {
      val f = read(c.function)
      val vs = c.args.map { (a, i, lent) =>
        val r = if (lent) read(a) else Ref(own(a))
        (i, r, lent)
      }.sortBy(_._1)
      clean = false
      free(f.roots ++ vs.flatMap(_._2.roots))
      val owned = vs.collect { case (i, _, false) => 1 << i }.sum
      checkArity(vs.size)
      applies += vs.size
      let(s"call i64 @apply${vs.size}(i64 ${f.value}, ${vs.map(v => s"i64 ${v._2.value}").mkString(", ")}, i32 $owned)")
    }

    /** Evaluates `c`, frees everything and returns. */
    def tail(c: Code): Unit = at(c)(tailNode(c))
    private def tailNode(c: Code): Unit = c match {
      case Code.Call(name, args) if floatOp(name).isDefined || constant(name, args).isDefined => leaveValue(c)
      case Code.Call("arrayFill", args) if fillsBytes(args) => leaveValue(c)
      case Code.Let(v, value, _, body) if !general && v.ty == TZ && pure.number(value) &&
        speculate(c)(number(value))(n => block { put(v, Loc.Raw(n)); tail(body) }) => ()
      case Code.Call(name, args) if !general && takesRaw(name) =>
        def go(numbers: Map[Int, String]): Unit = {
          val (mask, vs, call) = lastCall(name, args, Some(numbers))
          val same = split && splits(name)
          invoke(name, mask, vs, Option.when(into)("%dest"), call, same) { r =>
            if (into) leaveStored() else if (same) leaveSplit(r) else leaveCall(name, r)
          }
        }
        if (!speculate(c)(early(name, args))(go)) go(Map.empty)
      case Code.Let(v, value, alias, body) => block { bind(v, value, alias); tail(body) }
      case Code.Match(ind, s, branches) => matching(ind, scrutinee(s), branches, joins = false)(tail)
      case Code.Call(name, args) =>
        val (mask, args1, call) = lastCall(name, args)
        val vs = args1.map(v => s"i64 ${v._2.value}").mkString(", ")
        if (split && splits(name)) leaveSplit(let(s"$call { i64, i1 } ${called(name, mask, split = true)}($vs)"))
        else if (into) {
          line(s"$call void ${called(name, mask, into = true)}($vs, ptr %dest)")
          leaveStored()
        } else leaveCall(name, let(s"$call i64 ${called(name, mask)}($vs)"))
      case Code.Construct(ind, ctor, args) if args.nonEmpty && ind != "Nat" =>
        foreignCall(ind, ctor, args)
        hole(ind, args) match {
          case Some(at) =>
            val (before, (Code.Call(name, callArgs), index) :: after) = args.splitAt(at): @unchecked
            // A variable in `after` may occur in the call too, so it is copied, not moved.
            def go(numbers: Option[Map[Int, String]]): Unit = {
              val vs = before.map((a, i) => i -> own(a)) ++ after.map {
                case (Code.Use(v, How.Copy), i) => i -> copy(v)
                case (a, i) => i -> own(a)
              }
              val (mask, passed, last) = lastCall(name, callArgs, numbers)
              val call = if (into) last else "call"
              val p = construct(ind, ctor, (index -> "1") :: vs)
              val target = field(p, 8 + 8 * index)
              val value = let(s"ptrtoint ptr $p to i64")
              if (into) line(s"store i64 $value, ptr %dest")
              def done(): Unit = if (into) leaveStored() else leave(value)
              numbers match {
                case Some(_) => invoke(name, mask, passed, Some(target), call, split = false)(_ => done())
                case None =>
                  line(s"$call void ${called(name, mask, into = true)}(${passed.map(v => s"i64 ${v._2.value}").mkString(", ")}, ptr $target)")
                  done()
              }
            }
            if (general || !takesRaw(name)) go(None)
            else if (!speculate(c)(early(name, callArgs))(ns => go(Some(ns)))) go(Some(Map.empty))
          case None =>
            val vs = args.map((a, i) => i -> own(a))
            // The blocks freed here are the first that the allocation reuses.
            live.toList.sorted.foreach(drop)
            leave(let(s"ptrtoint ptr ${construct(ind, ctor, vs)} to i64"))
        }
      case a: Code.Apply =>
        val r = application(a, needed => live.toList.sorted.filterNot(needed).foreach(drop))
        if (realResult) leaveReal(unboxReal(r)) else leave(r)
      case _ if split && !general && (pure.number(c) || c.isInstanceOf[Code.Integer]) => leaveSplit(pack(ownSplit(c)))
      case _ => leaveValue(c)
    }
    private def leaveValue(c: Code): Unit = if (realResult) leaveReal(real(c)) else leave(own(c))
    private def leaveReal(d: String): Unit = {
      live.toList.sorted.foreach(drop)
      if (into) leave(boxReal(d)) else line(s"ret i64 ${toBits(d)}")
    }
    /** Returns the result of a call, which may be plain when this function returns a value, or the other way round. */
    private def leaveCall(name: String, r: String): Unit = {
      val plain = plainFloats(name) && isFloat(byName(name).result)
      if (plain && !realResult) leave(boxReal(fromBits(r)))
      else if (realResult && !plain) leaveReal(unboxReal(r))
      else leave(r)
    }
    private def leaveSplit(p: String): Unit = {
      live.toList.sorted.foreach(drop)
      line(s"ret { i64, i1 } $p")
    }
    private def leave(value: String): Unit = {
      live.toList.sorted.foreach(drop)
      if (split) line(s"ret { i64, i1 } ${pack(splitUp(value))}")
      else if (into) {
        line(s"store i64 $value, ptr %dest")
        line("ret void")
      } else line(s"ret i64 $value")
    }
    private def leaveStored(): Unit = {
      live.toList.sorted.foreach(drop)
      line("ret void")
    }

    /** Evaluates the arguments of the last call of this function, frees what the call does not
      * need, and returns the parameters that the callee frees, the arguments and how to call. With `numbers`, which are the
      * integers known already, the other integers are owned. */
    private def lastCall(name: String, args: List[(Code, Int, Boolean)], numbers: Option[Map[Int, String]] = None): (Int, List[(Int, Split)], String) = {
      val d = byName(name)
      var copied = 0
      val unsure = mutable.Map.empty[Int, String]
      val vs = args.map { (a, i, own) => if (numbers.isDefined && d.params(i)._1.ty == TZ) {
        val s = numbers.get.get(i).fold(ownSplit(a))(Split(_, "true"))
        unsure(i) = s.plain
        (i, Ref(s.value), true)
      } else {
        val plain = plainFloats(name) && isFloat(d.params(i)._1.ty)
        val r = if (plain) Ref(argument(name, a, i, own)) else if (own) Ref(this.own(a)) else read(a)
        // In `f(if (c) n else n + 1)` only one branch makes a new value. A cheap copy of the
        // other lets the callee free both, so that a loop needs no stack.
        val mixed = !own && !r.movable && r.roots.nonEmpty && i < 31 && (r.lent || Set(TZ, TString)(d.params(i)._1.ty))
        if (mixed) copied |= 1 << i
        (i, if (mixed) Ref(dup(r.value, d.params(i)._1.ty)) else r, own)
      } }.sortBy(_._1)
      val borrowed = vs.filter((i, r, own) => !own && !isWord(d.params(i)._1.ty) && r.roots.nonEmpty)
      // Nothing here needs a lent argument after the call, so the callee can own it.
      def apart(a: Ref, b: Ref) = (a.roots & b.roots).isEmpty || ((a.place, b.place) match {
        case (Some(p), Some(q)) => separate(p, q)
        case _ => false
      })
      val handed = borrowed.filter((i, r, _) => r.movable && r.address.isDefined && i < 31 &&
        borrowed.forall((j, o, _) => i == j || apart(r, o)))
      handed.foreach((_, r, _) => empty(r.address.get, r.place))
      val needed = borrowed.filterNot(handed.contains).flatMap(_._2.roots).toSet
      live.toList.sorted.filterNot(needed).foreach(drop)
      (handed.map(g => 1 << g._1).sum | copied, vs.map(v => v._1 -> Split(v._2.value, unsure.getOrElse(v._1, "false"))),
        if (vs.exists(_._2.roots(Frame))) "call" else "tail call")
    }
    private def separate(a: (Slot, List[Int]), b: (Slot, List[Int])): Boolean =
      a._1 != b._1 || !a._2.startsWith(b._2) && !b._2.startsWith(a._2)

    /** The argument of a constructor that a call can fill in later: a recursive call, or any
      * call if this function stores its own result that way. The arguments after it only name
      * variables, which are then read before the call instead of after it. */
    private def hole(ind: String, args: List[(Code, Int)]): Option[Int] =
      args.lastIndexWhere(_._1.isInstanceOf[Code.Call]) match {
        case at if at >= 0 && debug.isEmpty && ind != "Rc" =>
          val Code.Call(name, callArgs) = args(at)._1: @unchecked
          lazy val used = callArgs.flatMap((a, _, _) => LastUse.variables(a)).flatMap(v => Option(locals.get(v)))
          val free = args.drop(at + 1).forall {
            case (Code.Literal(_), _) => true
            case (Code.Use(v, How.Copy), _) => true
            case (Code.Use(v, How.Move), _) => location(v) match {
              case Loc.Word(_) | Loc.Raw(_) | Loc.Real(_) => true
              case Loc.Cell(_, _, _, Some(place), _) => used.forall {
                case Loc.Word(_) | Loc.Raw(_) | Loc.Real(_) => true
                case Loc.Cell(_, _, _, Some(other), _) => separate(place, other)
                case Loc.Cell(_, roots, _, None, _) => !roots(place._1)
              }
              case _ => false
            }
            case (Code.Construct(_, _, Nil), _) => true
            case _ => false
          }
          Option.when((into || name == self) && free)(at)
        case _ => None
      }

    private def bool(cond: String): String =
      let(s"select i1 $cond, i64 ${word(tag("Bool", "True"))}, i64 ${word(tag("Bool", "False"))}")
    private def field(p: String, offset: Int): String = let(s"getelementptr i8, ptr $p, i64 $offset")
    private def phi(ty: String, in: List[(String, String)]): String = in match {
      case List((v, _)) => v
      case _ => let(s"phi $ty ${in.map((v, l) => s"[ $v, %$l ]").mkString(", ")}")
    }
    private def array(vs: List[String]): String = {
      next += 1
      val a = s"%r$next"
      allocas ++= s"  $a = alloca [${vs.size} x i64]\n"
      for ((v, i) <- vs.zipWithIndex) line(s"store i64 $v, ptr ${field(a, 8 * i)}")
      a
    }
    private def cString(s: String): String = {
      val bytes = utf8(s) :+ 0.toByte
      global("m", s"[${bytes.length} x i8] c\"${bytes.map(b => f"\\${b & 0xff}%02X").mkString}\"")
        .stripPrefix("ptrtoint (ptr ").stripSuffix(" to i64)")
    }

    /** Looks an element up without building the `Option` around a copy of it. */
    private def scrutinee(c: Code): Ref = c match {
      case Code.Call(name @ ("arrayGet" | "intDictGet"), args) if !general && isLookup(name) && args.exists(a => a._2 == 1 && pure.number(a._1)) =>
        var roots = Set.empty[Slot]
        def find(target: String): String = {
          val index = within(target)(number(args.find(_._2 == 1).get._1))
          val collection = read(args.find(_._2 == 0).get._1)
          roots ++= collection.roots
          let(s"call ptr @taut_${if (name == "arrayGet") "array_at" else "int_dict_find_at"}(i64 ${collection.value}, i64 $index)")
        }
        val element = exit match {
          case Some(target) => find(target)
          case None => attempt("ptr")(find) {
            val general = scrutinee(c)
            roots ++= general.roots
            general.value
          }
        }
        Ref(element, roots = roots, found = true)
      case Code.Call(name, args) if debug.isEmpty && isLookup(name) =>
        val refs = args.map((a, i, _) => i -> read(a)).sortBy(_._1).map(_._2)
        Ref(let(s"call ptr @taut_${RuntimeVersions(name)._2.stripSuffix("get")}find(${refs.map(r => s"i64 ${r.value}").mkString(", ")})"),
          roots = refs.head.roots, found = true)
      case _ => read(c)
    }

    /** Whether the element that a lookup found can stay in its collection while a branch uses it. Nothing in the
      * branch may give away the collection, which has the slots `roots`, or a value around it. */
    private def staysPut(roots: Set[Slot], branches: List[(String, List[Option[Var]], Code)]): Boolean =
      branches.forall((_, _, code) => LastUse.givenAway(code, lastUse).flatMap(v => Option(locals.get(v))).forall {
        // Without slots, both can be parts of what a function value captured.
        case Loc.Cell(_, held, _, _, _) => if (roots.isEmpty) held.nonEmpty else (held & roots).isEmpty
        case _ => true
      })

    /** Runs `body` for each branch. Returns the results with the blocks that they come from. */
    private def matching[T](ind: String, s: Ref, branches: List[(String, List[Option[Var]], Code)], joins: Boolean = true, borrows: Boolean = false)
                           (body: Code => T): List[(String, T, Set[Slot])] = {
      if (builtIn(ind)) throw opaque(ind)
      val before = state
      val labels = branches.map(b => b._1 -> newLabel()).toMap
      val missing = newLabel()
      var partial = false
      val stays = s.found && debug.isEmpty && !(borrows && branches.exists(b => LastUse.lends(b._3, isWord))) && staysPut(s.roots, branches)
      val pointer = tmp()
      if (s.found) {
        partial = !Set("None", "Some").subsetOf(labels.keySet)
        val none = let(s"icmp eq ptr ${s.value}, null")
        line(s"br i1 $none, label %${labels.getOrElse("None", missing)}, label %${labels.getOrElse("Some", missing)}")
      } else if (ind == "Nat") {
        partial = !Set("Zero", "Succ").subsetOf(labels.keySet)
        val zero = let(s"icmp eq i64 ${s.value}, 1")
        line(s"br i1 $zero, label %${labels.getOrElse("Zero", missing)}, label %${labels.getOrElse("Succ", missing)}")
      } else {
        val ctors = data.get(ind).toList.flatMap(_.constructors).zipWithIndex
        val (words, boxes) = ctors.partition(_._1.fields.isEmpty)
        partial = ctors.exists(c => !labels.contains(c._1.name))
        def select(cs: List[(ExtractedCtor, Int)], ty: String, value: => String, id: Int => Long): Unit = {
          val targets = cs.map((c, i) => id(i) -> labels.getOrElse(c.name, missing))
          if (targets.map(_._2).distinct.size <= 1) line(s"br label %${targets.headOption.fold(missing)(_._2)}")
          else line(s"switch $ty $value, label %${targets.last._2} [ ${targets.init.map((i, l) => s"$ty $i, label %$l").mkString(" ")} ]")
        }
        def header() = { val p = let(s"inttoptr i64 ${s.value} to ptr"); let(s"load i16, ptr ${field(p, 2)}") }
        if (boxes.isEmpty) select(words, "i64", s.value, i => 2L * i + 1)
        else if (words.isEmpty) select(boxes, "i16", header(), _.toLong)
        else {
          val (w, b) = (newLabel(), newLabel())
          line(s"br i1 ${let(s"trunc i64 ${s.value} to i1")}, label %$w, label %$b")
          start(w)
          select(words, "i64", s.value, i => 2L * i + 1)
          start(b)
          select(boxes, "i16", header(), _.toLong)
        }
      }
      val join = newLabel()
      val states = List.newBuilder[(Map[(Slot, List[Int]), (String, List[ExtractedType])], Set[(Slot, List[Int])], Boolean)]
      val results = branches.map { (ctor, fields, code) => block {
        start(labels(ctor))
        // `p.x` is also a match, whose variable has no name in the source.
        val projection = branches.size == 1 && (code match { case Code.Use(v, _) => fields.contains(Some(v)); case _ => false })
        def set(v: Var, loc: Loc): Unit = if (projection) locals.put(v, loc) else put(v, loc)
        restore(before)
        def plain(v: Var) = v.ty == TZ && !general && (exit.isDefined || clean)
        if (s.found) fields.flatten.foreach { v =>
          val element = let(s"load i64, ptr ${s.value}")
          set(v, if (isWord(v.ty)) Loc.Word(element) else if (debug.isEmpty && isFloat(v.ty)) Loc.Real(loadReal(element)) else if (plain(v)) Loc.Raw(within(exit.getOrElse(Bail))(unbox(element)))
            else if (stays) Loc.Cell(s.value, s.roots, false, None, lent = true) else keep(dup(element, v.ty), v.ty))
        }
        else if (ind == "Nat") fields.flatten.foreach(v => set(v, Loc.Word(let(s"sub nuw nsw i64 ${s.value}, 2"))))
        else if (fields.exists(_.isDefined)) {
          val rc = ind == "Rc"
          val p = let(s"inttoptr i64 ${s.value} to ptr")
          for (place <- s.place if s.movable && !rc; d <- data.get(ind); c <- d.constructors.find(_.name == ctor))
            opened += place -> (p, c.fields.map(_._2))
          for (case (Some(v), i) <- fields.zipWithIndex) {
            val a = field(p, 8 + 8 * i)
            set(v,
              if (isWord(v.ty)) Loc.Word(let(s"load i64, ptr $a"))
              else if (v.detached && debug.isEmpty && isFloat(v.ty)) Loc.Real(loadReal(let(s"load i64, ptr $a")))
              else if (v.detached && plain(v)) Loc.Raw(within(exit.getOrElse(Bail))(unbox(let(s"load i64, ptr $a"))))
              else if (v.detached) keep(dup(let(s"load i64, ptr $a"), v.ty), v.ty)
              else Loc.Cell(a, s.roots, s.movable && !rc, s.place.filterNot(_ => rc).map((r, path) => (r, path :+ i)), s.lent))
          }
        }
        val r = body(code)
        val from = label
        if (joins) line(s"br label %$join")
        states += ((opened, cleared, clean))
        (from, r, live)
      } }
      if (partial) {
        start(missing)
        line(s"call void @taut_panic(ptr ${cString("Non-exhaustive match")})")
        line("unreachable")
      }
      if (joins) {
        start(join)
        live = results.map(_._3).foldLeft(Set.empty[Slot])(_ | _)
        val ends = states.result()
        opened = before._2.filter((place, _) => ends.forall(_._1.contains(place)))
        cleared = ends.map(_._2).reduceOption(_ & _).getOrElse(before._3)
        clean = ends.forall(_._3)
        if (results.isEmpty) line("unreachable")
      }
      results
    }

    /** Emits the code of a closure and returns its captures, those that belong to someone else first. */
    private def closure(c: Code.Closure): (String, List[(Var, How)], Int, Int) = {
      checkArity(c.params.size)
      counter += 1
      val name = s"@c_$counter"
      val (borrowed, owned) = c.captures.partition((v, how) => how == How.Borrow || isWord(v.ty))
      val captures = borrowed ++ owned
      val f = new Fn(site = site.map { x =>
        val here = debug.get.positions(c).getOrElse(span)
        x.copy(name = s"${x.name}.fn", scope = debug.get.function(s"${x.name}.fn", here), span = here)
      }, self = "", into = false, lastUse = lastUse)
      for (((v, _), i) <- captures.zipWithIndex) f.capture(v, i)
      // The step of a fold gets elements that stay in the collection.
      def element(i: Int) = i > 0 && steps.containsKey(c)
      val lent = c.params.zipWithIndex.collect { case ((v, isLent), i) if !isWord(v.ty) && (isLent || element(i)) => 1 << i }.sum
      for (((v, isLent), i) <- c.params.zipWithIndex) f.parameter(v, s"%a$i", !isLent && !element(i), i, element(i))
      f.tail(c.body)
      functions ++= f.finish(s"define internal i64 $name(ptr %self, ${c.params.indices.map(i => s"i64 %a$i").mkString(", ")})")
      (name, captures, borrowed.size, lent)
    }
    def capture(v: Var, i: Int): Unit = {
      val a = field("%self", 24 + 8 * i)
      put(v, if (isWord(v.ty)) Loc.Word(let(s"load i64, ptr $a")) else Loc.Cell(a, Set.empty, false, None))
    }
    private def fill(p: String, code: String, captures: List[(Var, How)], borrowed: Int, arity: Int, lent: Int, flags: Int): Set[Slot] = {
      val refs = captures.map { (v, how) =>
        if (how == How.Borrow) refOf(location(v)) else Ref(own(Code.Use(v, how)))
      }
      line(s"store i64 ${head(KClo, flags, 0, captures.size)}, ptr $p")
      line(s"store ptr $code, ptr ${field(p, 8)}")
      line(s"store i64 ${lent.toLong | arity.toLong << 32 | borrowed.toLong << 48}, ptr ${field(p, 16)}")
      for ((r, i) <- refs.zipWithIndex) line(s"store i64 ${r.value}, ptr ${field(p, 24 + 8 * i)}")
      refs.flatMap(_.roots).toSet
    }
    private def heapClosure(c: Code.Closure): String = {
      val (code, captures, borrowed, lent) = closure(c)
      if (captures.isEmpty) staticFunction(code, c.params.size, lent)
      else {
        clean = false
        if (captures.exists((v, how) => how == How.Borrow && !isWord(v.ty))) throw IllegalStateException("A function that escapes borrows a value")
        val bytes = 24 + 8 * captures.size
        val p = let(s"call ptr @taut_alloc(i64 $bytes)")
        fill(p, code, captures, 0, c.params.size, lent, sizeClass(bytes) << 2)
        let(s"ptrtoint ptr $p to i64")
      }
    }
    private def stackClosure(c: Code.Closure): Ref = {
      val (code, captures, borrowed, lent) = closure(c)
      next += 1
      val p = s"%k$next"
      allocas ++= s"  $p = alloca [${3 + captures.size} x i64], align 8\n"
      val roots = fill(p, code, captures, borrowed, c.params.size, lent, Stack)
      val v = let(s"ptrtoint ptr $p to i64")
      if (borrowed == captures.size) Ref(v, None, roots + Frame)
      else { val s = keep(v, TAny); Ref(v, Some(s.address), roots ++ s.roots + Frame) }
    }
  }
}

object LlvmEmitter {
  final class Unsupported(message: String) extends RuntimeException(message)

  /** The block that starts over in the general version. */
  private val Bail = "bail"

  private val KCtor = 1
  private val KText = 2
  private val KBig = 3
  private val KClo = 4
  private val KRc = 5
  private val Static = 1
  private val Stack = 2

  private def head(kind: Int, flags: Int, tag: Int, n: Int): Long = kind.toLong | flags.toLong << 8 | tag.toLong << 16 | n.toLong << 32
  /** Blocks with the same class are interchangeable. Large blocks have class 0. */
  private def sizeClass(bytes: Int): Int = if (bytes <= 504) (bytes + 7) / 8 else 0
  private def word(n: Long): String = (n * 2 + 1).toString

  private def utf8(s: String): Array[Byte] = {
    val out = Array.newBuilder[Byte]
    var i = 0
    while (i < s.length) {
      val c = s.codePointAt(i)
      i += Character.charCount(c)
      if (c < 0x80) out += c.toByte
      else if (c < 0x800) out ++= Array(0xc0 | c >> 6, 0x80 | c & 63).map(_.toByte)
      else if (c < 0x10000) out ++= Array(0xe0 | c >> 12, 0x80 | c >> 6 & 63, 0x80 | c & 63).map(_.toByte)
      else out ++= Array(0xf0 | c >> 18, 0x80 | c >> 12 & 63, 0x80 | c >> 6 & 63, 0x80 | c & 63).map(_.toByte)
    }
    out.result()
  }

  private val RuntimeVersions: Map[String, (String, String, String)] = (List(
    ("arrayOf", "of", "o"), ("arrayToList", "to_list", "o"), ("arrayEmpty", "empty", ""), ("arrayFill", "fill", "rr"),
    ("arraySize", "size", "r"), ("arrayGet", "get", "rr"), ("arraySet", "set", "oro"), ("arrayUpdate", "update", "orr"),
    ("arrayPush", "push", "oo"), ("arrayPop", "pop", "o"), ("arrayFold", "fold", "ror"), ("arraySort", "sort", "or"),
    ("arraySortIntegers", "sort_integers", "o")).map((n, f, passing) => n -> ("Array", s"array_$f", passing)) ++ List(
    ("dictEmpty", "empty", ""), ("dictGet", "get", "rr"), ("dictHas", "has", "rr"), ("dictPut", "put", "ooo"),
    ("dictUpdate", "update", "ooor"), ("dictAlter", "alter", "oor"), ("dictRemove", "remove", "or"), ("dictSize", "size", "r"),
    ("dictToList", "to_list", "o"), ("dictFold", "fold", "ror")).flatMap((n, f, passing) => List(n -> ("Dict", s"dict_$f", passing),
      s"intD${n.tail}" -> ("IntDict", s"int_dict_$f", if (passing.startsWith("oo")) "or" + passing.drop(2) else passing))) ++ List(
    ("bytesOf", "bytes_of", "o"), ("bytesToList", "bytes_to_list", "o"), ("bytesEmpty", "bytes_empty", ""), ("bytesSize", "bytes_size", "r"),
    ("bytesGet", "bytes_get", "rr"), ("bytesSlice", "bytes_slice", "rrr"), ("bytesConcat", "bytes_concat", "or"),
    ("bytesIndexOf", "bytes_index_of", "rrr"), ("textBytes", "text_bytes_of", "r"), ("bytesText", "bytes_text", "r"))
    .map((n, f, passing) => n -> ("Bytes", f, passing)) ++ List(
    ("add", "add", "rr"), ("mul", "mul", "rr"), ("sub", "sub", "rr"), ("beq", "eq", "rr"), ("ble", "le", "rr"),
    ("blt", "lt", "rr"), ("natToBigInt", "to_z", "r"), ("bigIntToNat", "of_z", "r"))
    .map((n, f, passing) => n -> ("Nat", s"nat_$f", passing)) ++
    List(("sha256", "sha256", "o"), ("hmacSha256", "hmac", "oo"), ("pbkdf2Sha256", "pbkdf2", "oor"), ("pbkdf2More", "pbkdf2_more", "oor"))
      .map((n, f, passing) => n -> ("Hash", s"hash_$f", passing)) ++
    List("bitAnd" -> "and", "bitOr" -> "or", "bitXor" -> "xor", "shiftLeft" -> "shl", "shiftRight" -> "shr")
      .map((n, f) => n -> ("Bits", s"bits_$f", "rr")) ++
    List("floatAdd" -> "add", "floatSub" -> "sub", "floatMul" -> "mul", "floatDiv" -> "div", "floatEquals" -> "equals",
      "floatLess" -> "less", "floatAtMost" -> "at_most", "floatDecimal" -> "decimal", "floatFixed" -> "fixed").map((n, f) => n -> ("Float", s"float_$f", "rr")) ++
    List("floatSqrt" -> "sqrt", "floatNegate" -> "negate", "floatAbs" -> "abs", "floatIsNaN" -> "is_nan", "floatOf" -> "of", "floatBits" -> "bits", "floatFromBits" -> "from_bits", "floatTruncate" -> "truncate",
      "floatFloor" -> "floor", "floatText" -> "text").map((n, f) => n -> ("Float", s"float_$f", "r"))).toMap

  /** `code` computes the result from `$`. An operation with a `condition` compares instead. */
  private final case class FloatOp(code: String, condition: String = "")
  private val FloatOps: Map[String, FloatOp] = Map(
    "floatAdd" -> FloatOp("call double @float_add($)"), "floatSub" -> FloatOp("call double @float_sub($)"),
    "floatMul" -> FloatOp("call double @float_mul($)"), "floatDiv" -> FloatOp("call double @float_div($)"),
    "floatSqrt" -> FloatOp("call double @llvm.sqrt.f64($)"), "floatNegate" -> FloatOp("call double @float_negate($)"),
    "floatAbs" -> FloatOp("call double @llvm.fabs.f64($)"), "floatOf" -> FloatOp(""), "floatEquals" -> FloatOp("", "oeq"), "floatLess" -> FloatOp("", "olt"), "floatAtMost" -> FloatOp("", "ole"),
    "floatIsNaN" -> FloatOp("", "uno"))
  private def double(d: Double): String = f"0x${java.lang.Double.doubleToLongBits(d)}%016X"

  /** Runtime functions that take their integers as plain numbers. */
  private val RawRuntimeVersions: Map[String, String] = Map("arrayGet" -> "array_get_at", "arraySet" -> "array_set_at", "arrayUpdate" -> "array_update_at", "bytesGet" -> "bytes_get_at") ++
    List("Get", "Has", "Put", "Update", "Alter", "Remove").map(f => s"intDict$f" -> s"int_dict_${f.toLowerCase}_at")

  /** Constructors that the C runtime builds or inspects. */
  private val RuntimeTags = List(
    ("true", "Bool", "True"), ("false", "Bool", "False"), ("unit", "Unit", "Mk"),
    ("nil", "List", "Nil"), ("cons", "List", "Cons"), ("none", "Option", "None"), ("some", "Option", "Some"),
    ("left", "Either", "Left"), ("right", "Either", "Right"), ("pair", "Pair", "Mk"),
    ("done", "Region", "Done"), ("cell_read", "Region", "Read"), ("cell_write", "Region", "Write")) ++
    List("Pure", "Raise", "Print", "PrintLine", "ReadLine", "ReadFile", "WriteFile", "GetArgs", "ReplaceFile",
      "CompareReplace", "FoldLines", "ReadBoth", "StreamGroup", "Local", "Host").map(c => (s"io_$c", "IO", c)) ++
    List("ReadInput", "PrintError", "SetExitCode", "GetEnv", "Now", "AppendFile", "DeleteFile", "ListFiles", "ReadBytes", "ReadLines", "WriteBytes",
      "AppendBytes", "MoveFile", "SyncFile",
      "RandomBytes", "Connect", "Listen", "Accept", "Receive", "Send", "SendSome", "Ready", "Close", "StartTls", "ServeTls", "Dial", "Dialed", "Run", "CallC").map(c => (s"host_$c", "HostOp", c)) ++
    List("Failed", "Texts", "Data", "Values").map(c => (s"reply_$c", "HostReply", c)) ++
    List("Number", "Text", "Data", "Null").map(c => (s"value_$c", "CValue", c))

  /** The calling convention of `SLOW` functions in `value.c`. */
  private val Slow = {
    def property(n: String) = System.getProperty(n, "").toLowerCase
    if (Set("amd64", "x86_64", "aarch64")(property("os.arch")) && !property("os.name").contains("win")) "preserve_mostcc" else "ccc"
  }

  private def arithmetic(name: String, op: String): String =
    s"""define internal i64 @$name(i64 %a, i64 %b) alwaysinline {
       |  %both = and i64 %a, %b
       |  %small = trunc i64 %both to i1
       |  br i1 %small, label %words, label %general, !prof !1000000
       |words:
       |$op
       |  br i1 %over, label %general, label %done, !prof !1000001
       |done:
       |  ret i64 %r
       |general:
       |  %g = call $Slow i64 @taut_z_$name(i64 %a, i64 %b)
       |  ret i64 %g
       |}
       |""".stripMargin
  /** Operations on plain numbers, which also say whether the result is unusable. */
  private def rawPrelude(narrow: Boolean): String = {
    val limit = if (narrow) "  %n0 = add i64 %r, 20\n  %n1 = icmp ugt i64 %n0, 40\n  %over = or i1 %bad, %n1\n" else "  %over = or i1 %bad, false\n"
    def operation(name: String, code: String) =
      s"""define internal { i64, i1 } @raw_$name(i64 %a, i64 %b) alwaysinline {
         |$code
         |$limit  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
         |  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
         |  ret { i64, i1 } %p1
         |}
         |""".stripMargin
    def checked(name: String) = operation(name,
      s"""  %p = call { i64, i1 } @llvm.s$name.with.overflow.i64(i64 %a, i64 %b)
         |  %r = extractvalue { i64, i1 } %p, 0
         |  %bad = extractvalue { i64, i1 } %p, 1""".stripMargin)
    // The divisors 0 and -1 are left to the general version.
    def divided(name: String, code: String) = operation(name,
      s"""  %b1 = add i64 %b, 1
         |  %bad = icmp ult i64 %b1, 2
         |  %safe = select i1 %bad, i64 1, i64 %b
         |$code""".stripMargin)
    List("add", "sub", "mul").map(checked).mkString +
      divided("div", "  %r = sdiv i64 %a, %safe") + divided("rem", "  %r = srem i64 %a, %safe") +
      divided("mod",
        """  %s = srem i64 %a, %safe
          |  %neg = icmp slt i64 %s, 0
          |  %abs = call i64 @llvm.abs.i64(i64 %safe, i1 false)
          |  %add = select i1 %neg, i64 %abs, i64 0
          |  %r = add i64 %s, %add""".stripMargin) +
      s"""declare i64 @taut_z_of(i64)
         |declare ptr @taut_array_at(i64, i64)
         |declare ptr @taut_int_dict_find_at(i64, i64)
         |declare ptr @taut_int_dict_find(i64, i64)
         |${RawRuntimeVersions.toList.sorted.map((n, f) => s"declare i64 @taut_$f(${RuntimeVersions(n)._3.map(_ => "i64").mkString(", ")})").mkString("\n")}
         |declare i64 @taut_nat_of_int(i64)
         |define internal i64 @box(i64 %n) alwaysinline {
         |  %d = shl i64 %n, 1
         |  %h = ashr i64 %d, 1
         |  %fits = icmp eq i64 %h, %n
         |  br i1 %fits, label %word, label %big, !prof !1000000
         |word:
         |  %w = or i64 %d, 1
         |  ret i64 %w
         |big:
         |  %b = call i64 @taut_z_of(i64 %n)
         |  ret i64 %b
         |}
         |define internal i64 @whole(i64 %v, i1 %plain) alwaysinline {
         |  br i1 %plain, label %number, label %done, !prof !1000000
         |number:
         |  %b = call i64 @box(i64 %v)
         |  ret i64 %b
         |done:
         |  ret i64 %v
         |}
         |define internal i1 @too_large(i64 %v) alwaysinline {
         |  %word = trunc i64 %v to i1
         |  %large = xor i1 %word, true
         |${if (narrow) "  %n0 = add i64 %v, 41\n  %n1 = icmp ugt i64 %n0, 82\n  %r = or i1 %large, %n1\n  ret i1 %r" else "  ret i1 %large"}
         |}
         |""".stripMargin
  }
  private def comparison(op: String): String =
    s"""define internal i1 @$op(i64 %a, i64 %b) alwaysinline {
       |  %both = and i64 %a, %b
       |  %small = trunc i64 %both to i1
       |  br i1 %small, label %words, label %general, !prof !1000000
       |words:
       |  %r = icmp $op i64 %a, %b
       |  ret i1 %r
       |general:
       |  %g = call $Slow i32 @taut_z_cmp(i64 %a, i64 %b)
       |  %s = icmp $op i32 %g, 0
       |  ret i1 %s
       |}
       |""".stripMargin
  private def division(name: String, op: String): String = arithmetic(name,
    s"""  %x = ashr i64 %a, 1
       |  %y = ashr i64 %b, 1
       |  %y1 = add i64 %y, 1
       |  %over = icmp ult i64 %y1, 2
       |  %safe = select i1 %over, i64 1, i64 %y
       |$op
       |  %q2 = shl i64 %q, 1
       |  %r = or i64 %q2, 1""".stripMargin)

  private val Prelude =
    s"""declare ptr @taut_alloc(i64) allocsize(0)
       |declare void @taut_give(ptr, i32)
       |declare void @taut_free(i64)
       |declare i64 @taut_clone(i64)
       |declare i64 @taut_apply(i64, i32, ptr, i32)
       |declare void @taut_panic(ptr) noreturn
       |declare $Slow i32 @taut_z_cmp(i64, i64)
       |${List("add", "sub", "mul", "div", "rem", "mod").map(o => s"declare $Slow i64 @taut_z_$o(i64, i64)").mkString("\n")}
       |${List("len", "trim", "from_z", "to_z", "from_code").map(o => s"declare i64 @taut_str_$o(i64)").mkString("\n")}
       |${List("concat", "append", "index_of", "code_at").map(o => s"declare i64 @taut_str_$o(i64, i64)").mkString("\n")}
       |${List("slice", "replace").map(o => s"declare i64 @taut_str_$o(i64, i64, i64)").mkString("\n")}
       |${List("eq", "contains", "starts_with").map(o => s"declare i32 @taut_str_$o(i64, i64)").mkString("\n")}
       |declare i32 @taut_str_is_z(i64)
       |${RuntimeVersions.values.toList.filter(_._2 != "float_sqrt").map((_, f, passing) => s"declare i64 @taut_$f(${passing.map(_ => "i64").mkString(", ")})").sorted.mkString("\n")}
       |declare $Slow void @taut_z_free(i64)
       |declare $Slow i64 @taut_z_clone(i64)
       |declare ptr @taut_array_find(i64, i64)
       |declare i64 @taut_array_fill_bytes(i64, i64)
       |declare ptr @taut_dict_find(i64, i64)
       |declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)
       |declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)
       |declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)
       |declare i64 @taut_float_block(double)
       |declare double @taut_float_of_large(i64)
       |declare double @llvm.sqrt.f64(double)
       |declare double @llvm.fabs.f64(double)
       |declare i64 @llvm.fshl.i64(i64, i64, i64)
       |${List("add", "sub", "mul", "div").map(o =>
          s"define internal double @float_$o(double %a, double %b) alwaysinline {\n  %r = f$o double %a, %b\n  ret double %r\n}").mkString("\n")}
       |define internal double @float_negate(double %a) alwaysinline {
       |  %r = fneg double %a
       |  ret double %r
       |}
       |define internal double @float_value(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %number, label %block, !prof !1000000
       |number:
       |  %s = lshr i64 %v, 1
       |  %m = and i64 %s, 1
       |  %w = xor i64 %v, %m
       |  %i = call i64 @llvm.fshl.i64(i64 %w, i64 %w, i64 61)
       |  %d = bitcast i64 %i to double
       |  ret double %d
       |block:
       |  %p = inttoptr i64 %v to ptr
       |  %a = getelementptr i8, ptr %p, i64 8
       |  %e = load double, ptr %a
       |  ret double %e
       |}
       |define internal i64 @float_box(double %d) alwaysinline {
       |  %i = bitcast double %d to i64
       |  %w = call i64 @llvm.fshl.i64(i64 %i, i64 %i, i64 3)
       |  %n = add i64 %w, 1
       |  %m = and i64 %n, 2
       |  %usual = icmp ne i64 %m, 0
       |  br i1 %usual, label %word, label %block, !prof !1000000
       |word:
       |  %r = or i64 %w, 1
       |  ret i64 %r
       |block:
       |  %b = call i64 @taut_float_block(double %d)
       |  ret i64 %b
       |}
       |define internal i64 @taut_float_sqrt(i64 %v) {
       |  %d = call double @float_value(i64 %v)
       |  %r = call double @llvm.sqrt.f64(double %d)
       |  %b = call i64 @float_box(double %r)
       |  ret i64 %b
       |}
       |define internal double @float_of(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %small, label %large, !prof !1000000
       |small:
       |  %n = ashr i64 %v, 1
       |  %d = sitofp i64 %n to double
       |  ret double %d
       |large:
       |  %e = call double @taut_float_of_large(i64 %v)
       |  ret double %e
       |}
       |define internal void @drop(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %done, label %block
       |block:
       |  call void @taut_free(i64 %v)
       |  br label %done
       |done:
       |  ret void
       |}
       |define internal void @drop_integer(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %done, label %block, !prof !1000000
       |block:
       |  call $Slow void @taut_z_free(i64 %v)
       |  br label %done
       |done:
       |  ret void
       |}
       |define internal i64 @dup_integer(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %done, label %block, !prof !1000000
       |block:
       |  %c = call $Slow i64 @taut_z_clone(i64 %v)
       |  ret i64 %c
       |done:
       |  ret i64 %v
       |}
       |define internal i64 @dup(i64 %v) alwaysinline {
       |  %word = trunc i64 %v to i1
       |  br i1 %word, label %done, label %block
       |block:
       |  %c = call i64 @taut_clone(i64 %v)
       |  ret i64 %c
       |done:
       |  ret i64 %v
       |}
       |${List("eq", "slt", "sle").map(comparison).mkString}
       |""".stripMargin +
      arithmetic("add",
        """  %a0 = sub i64 %a, 1
          |  %p = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %a0, i64 %b)
          |  %r = extractvalue { i64, i1 } %p, 0
          |  %over = extractvalue { i64, i1 } %p, 1""".stripMargin) +
      arithmetic("sub",
        """  %b0 = sub i64 %b, 1
          |  %p = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %a, i64 %b0)
          |  %r = extractvalue { i64, i1 } %p, 0
          |  %over = extractvalue { i64, i1 } %p, 1""".stripMargin) +
      arithmetic("mul",
        """  %x = ashr i64 %a, 1
          |  %b0 = sub i64 %b, 1
          |  %p = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %x, i64 %b0)
          |  %r0 = extractvalue { i64, i1 } %p, 0
          |  %over = extractvalue { i64, i1 } %p, 1
          |  %r = or i64 %r0, 1""".stripMargin) +
      division("div", "  %q = sdiv i64 %x, %safe") +
      division("rem", "  %q = srem i64 %x, %safe") +
      division("mod",
        """  %s = srem i64 %x, %safe
          |  %neg = icmp slt i64 %s, 0
          |  %abs = call i64 @llvm.abs.i64(i64 %safe, i1 false)
          |  %add = select i1 %neg, i64 %abs, i64 0
          |  %q = add i64 %s, %add""".stripMargin) +
      """declare i64 @llvm.abs.i64(i64, i1)
        |!1000000 = !{!"branch_weights", i32 2000, i32 1}
        |!1000001 = !{!"branch_weights", i32 1, i32 2000}
        |""".stripMargin
}
