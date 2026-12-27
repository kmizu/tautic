package tautic.runtime

import java.io.{BufferedReader, InputStreamReader}
import java.nio.file.{Files, Path, Paths}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{KernelEnv, NbE, Pretty, Term, Value}
import tautic.tooling.ProofStore

/**
 * Host I/O interface for executing verified Tautic programs (`tautic run`).
 * Injectable for deterministic unit testing and real CLI execution.
 */
final case class RuntimeHost(
  args: List[String],
  readLine: () => String,
  print: String => Unit,
  printLine: String => Unit,
  readFile: String => Option[String],
  writeFile: (String, String) => Boolean,
  // Custom hosts must opt in. Ordinary writes cannot emulate atomic replacement.
  replaceFile: (String, String) => Boolean = (_, _) => false,
  foldLines: (String, String, (String, String) => Option[String]) => Option[String] = (_, _, _) => None,
  readBoth: (String, String) => Option[(String, String)] = (_, _) => None,
  compareReplace: (String, String, String) => Option[Boolean] = (_, _, _) => None,
  streamGroup: (List[String], Int, String, (String, String) => Option[String]) => Either[String,String] =
    (_, _, _, _) => Left("unsupported"),
  /** The next line of standard input, or None at its end. */
  readInput: () => Option[String] = () => None,
  /** The other requests of `Host.taut`: the name, then the arguments as `HostOps.request` takes them. */
  request: (String, List[Any]) => HostOps.Reply = (_, _) => HostOps.Reply.failed("unavailable")
)

object RuntimeHost {
  private[runtime] val liveReplace: (String, String) => Boolean = AtomicFiles.replace
  def live(args: List[String]): RuntimeHost = {
    val stdinReader = new BufferedReader(new InputStreamReader(System.in, java.nio.charset.StandardCharsets.UTF_8))
    val stdout = new java.io.PrintStream(System.out, true, java.nio.charset.StandardCharsets.UTF_8)
    RuntimeHost(
      args = args,
      readLine = () => Option(stdinReader.readLine()).getOrElse(""),
      readInput = () => Option(stdinReader.readLine()),
      request = (op, args) => HostOps.request(op, args.map(_.asInstanceOf[AnyRef])*),
      print = s => { stdout.print(s); stdout.flush() },
      printLine = s => stdout.println(s),
      readFile = path =>
        try {
          val p = Paths.get(path)
          if (Files.isRegularFile(p)) Some(Files.readString(p)) else None
        } catch {
          case _: Throwable => None
        },
      replaceFile = liveReplace,
      streamGroup = (paths, width, seed, step) => {
        import scala.jdk.CollectionConverters.*
        val r = AtomicFiles.streamGroup(paths.toVector.asJava, width, seed, (a,l) => step(a,l).orNull)
        if (r(1) == null) Right(r(0)) else Left(r(1))
      },
      readBoth = (a, b) => Option(AtomicFiles.readBoth(a, b)).map(xs => (xs(0), xs(1))),
      foldLines = (p, seed, step) => Option(AtomicFiles.foldLines(p, seed, (a, line) => step(a, line).orNull)),
      compareReplace = (p, old, text) => AtomicFiles.compareReplace(p, old, text) match {
        case 1 => Some(true)
        case 0 => Some(false)
        case _ => None
      },
      writeFile = (path, content) =>
        try {
          val p = Paths.get(path)
          Option(p.toAbsolutePath.getParent).foreach(Files.createDirectories(_))
          Files.writeString(p, content)
          true
        } catch {
          case _: Throwable => false
        }
    )
  }
}

object Runner {
  private[tautic] val unhandledFail = "Unhandled Fail effect: "

  /**
   * Verify and execute a `.taut` program's `main` entrypoint directly.
   * Supports `Eff[E, A]`, `AppIO[A]`, `IO[A]`, or pure values (`String`, `BigInt`, `Nat`, etc.).
   */
  def runFile(
    filePath: Path,
    searchPaths: List[Path],
    host: RuntimeHost,
    strict: Boolean = false,
    total: Boolean = false,
    classical: Boolean = false
  ): Either[String, String] = {
    val sourceOpt = if (Files.exists(filePath)) Some(Files.readString(filePath)) else None
    ProofStore.reuse(ElabEnv(searchPaths = searchPaths), strict)(Elaborator.checkFile(filePath, _)) match {
      case Left(diag) =>
        Left(diag.formatHuman(sourceOpt))
      case Right(env) =>
        val rejected = tautic.elab.AxiomPolicy.rejected(env.kernelEnv, strict, classical)
        if (rejected.nonEmpty) {
          Left(s"Strict run rejected: '${filePath}' uses axiom(s): ${rejected.mkString(", ")}")
        } else if (total && env.kernelEnv.allPartialDefs.nonEmpty) {
          Left(s"Total run rejected: partial definitions: ${env.kernelEnv.allPartialDefs.toList.sorted.mkString(", ")}")
        } else if (env.kernelEnv.allAxiomsUsed.nonEmpty) {
          tautic.extract.Erasure.extract(env).flatMap(_ => runEnv(env.kernelEnv, host, natives = FastDefinitions.evaluator(env)))
        } else {
          runEnv(env.kernelEnv, host, natives = FastDefinitions.evaluator(env))
        }
    }
  }

  /** `maxSteps` bounds the main program, and each parallel job separately. */
  def runEnv(checked: KernelEnv, host: RuntimeHost, simulated: Boolean = false,
             maxSteps: Int = Int.MaxValue, natives: NbE.Natives = Map.empty): Either[String, String] = {
    // Checking never unfolds a `partial def`. Running a checked program has to.
    val kernelEnv = checked.copy(defs = checked.defs.map((name, d) => name -> (if (d.isPartial) d.copy(transparent = true) else d)))
    if (!kernelEnv.defs.contains("main")) {
      return Left("No `main` definition found. Define `def main: AppIO[Unit] = { ... }` (or any pure `def main = { ... }`).")
    }
    try {
      val fuel = new NbE.Fuel(maxSteps, natives)
      val mainVal = NbE.evaluate(kernelEnv, Nil, Term.Const("main"), fuel) match {
        case Value.VCtor("Launch", "WithArgs", List(_, _, build))
            if kernelEnv.inductives.contains("Parallel") &&
              kernelEnv.inductives("Launch").ctor("WithArgs").exists(_.fieldIsProp == List(true, false)) =>
          NbE.applyValue(kernelEnv, build, encodeStringList(host.args), fuel)
        case value => value
      }
      mainVal match {
        case Value.VCtor("Parallel", _, _) if simulated =>
          Left("Scenario tests do not support Parallel programs")
        case Value.VCtor("Parallel", "Jobs", fields) =>
          val List(width, children, finish, limits) = (fields.takeRight(4): @unchecked)
          val chunks = new java.util.ArrayList[Array[Int]]()
          def asInt(v: Value): Int = v match {
            case Value.VZLit(n) if n.isValidInt => n.toInt
            case _ => 0
          }
          foreachList(limits) {
            case Value.VCtor("Pair", "Mk", vs) => chunks.add(vs.takeRight(2).map(asInt).toArray)
            case _ => throw new IllegalArgumentException("invalid pool limit")
          }
          val tasks = new java.util.ArrayList[Value]()
          foreachList(children)(v => tasks.add(v))
          val limit = asInt(width)
          val input = new Object
          val output = new Object
          val shared = host.copy(
            readLine = () => input.synchronized(host.readLine()),
            readInput = () => input.synchronized(host.readInput()),
            request = (op,args) => if (HostOps.files(op) != 0) AtomicFiles.access(HostOps.files(op) == 2, () => host.request(op,args))
              else if (HostOps.waits(op)) host.request(op,args)
              else output.synchronized(host.request(op,args)),
            print = s => output.synchronized(host.print(s)),
            printLine = s => output.synchronized(host.printLine(s)),
            readFile = p => AtomicFiles.access(false, () => host.readFile(p)),
            readBoth = (a,b) => AtomicFiles.access(false, () => host.readBoth(a,b)),
            foldLines = (p,z,f) => AtomicFiles.access(false, () => host.foldLines(p,z,f)),
            streamGroup = (ps,w,z,f) => AtomicFiles.access(false, () => host.streamGroup(ps,w,z,f)),
            writeFile = (p,c) => AtomicFiles.access(true, () => host.writeFile(p,c)),
            replaceFile = if (host.replaceFile eq RuntimeHost.liveReplace) AtomicFiles.parallelReplace
              else (p,c) => AtomicFiles.access(true, () => host.replaceFile(p,c)),
            compareReplace = (p,a,b) => AtomicFiles.access(true, () => host.compareReplace(p,a,b)))
          val results = AtomicFiles.dispatch(limit, tasks, chunks, task => {
            val budget = new NbE.Fuel(maxSteps, natives)
            val action = NbE.applyValue(kernelEnv, task, Value.VCtor("Unit","Mk",Nil), budget)
            execEffect(kernelEnv, "Eff", action, shared, budget, child = true)
              .fold(msg => throw new RuntimeException(msg), extractString)
          })
          val types = List(Value.VStrType, Value.VInd("List", List(Value.VStrType)))
          val reply = if (results(0) == null)
            Value.VCtor("Either", "Right", types :+ encodeStringList(results.iterator.drop(1).toList))
          else Value.VCtor("Either", "Left", types :+ Value.VStrLit(results(0)))
          val parent = NbE.applyValue(kernelEnv, finish, reply, fuel)
          execEffect(kernelEnv, "Eff", parent, host, fuel).map(v => formatValue(kernelEnv, v, fuel))
        case Value.VCtor(io @ ("Eff" | "AppIO"), _, _) if kernelEnv.inductives(io).ctor("Pure").isDefined =>
          execEffect(kernelEnv, io, mainVal, host, fuel).map(v => formatValue(kernelEnv, v, fuel))
        case Value.VCtor("IO", _, _) =>
          val resultVal = execNatIO(kernelEnv, mainVal, host, fuel)
          Right(formatValue(kernelEnv, resultVal, fuel))
        case pureVal =>
          val formatted = formatValue(kernelEnv, pureVal, fuel)
          host.printLine(formatted)
          Right(formatted)
      }
    } catch {
      case _: StackOverflowError =>
        Left("Runtime execution error: The recursion depth limit was exceeded")
      case e: Throwable =>
        Left(s"Runtime execution error: ${e.getMessage}")
    }
  }

  private def execEffect(
    kernelEnv: KernelEnv,
    io: String,
    initial: Value,
    host: RuntimeHost,
    fuel: NbE.Fuel,
    child: Boolean = false
  ): Either[String, Value] = {
    lazy val argv = encodeStringList(host.args)
    var cur = initial
    var running = true
    var result: Either[String, Value] = Right(Value.VCtor("Unit", "Mk", Nil))

    while (running) {
      if (child && Thread.currentThread().isInterrupted) return Left("cancel")
      cur match {
        case Value.VCtor(`io`, "Pure", args) =>
          result = Right(args.lastOption.getOrElse(Value.VCtor("Unit", "Mk", Nil)))
          running = false

        case Value.VCtor(`io`, "Raise", args) if args.nonEmpty =>
          val msg = extractString(args.last)
          result = Left(if (child) msg else unhandledFail + msg)
          running = false

        case Value.VCtor(`io`, "PrintLine", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.printLine(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor(`io`, "Print", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.print(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor(`io`, "ReadLine", args) if args.nonEmpty =>
          val nextFn = args.last
          val line = host.readLine()
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VStrLit(line), fuel)

        case Value.VCtor(`io`, "ReadFile", args) if args.length >= 2 =>
          val path = extractString(args(args.length - 2))
          val nextFn = args.last
          val optVal = host.readFile(path) match {
            case Some(content) => Value.VCtor("Option", "Some", List(Value.VStrType, Value.VStrLit(content)))
            case None          => Value.VCtor("Option", "None", List(Value.VStrType))
          }
          cur = NbE.applyValue(kernelEnv, nextFn, optVal, fuel)

        case Value.VCtor(`io`, op @ ("WriteFile" | "ReplaceFile"), args) if args.length >= 3 =>
          val path = extractString(args(args.length - 3))
          val content = extractString(args(args.length - 2))
          val nextFn = args.last
          val ok = if (op == "ReplaceFile") host.replaceFile(path, content) else host.writeFile(path, content)
          val boolVal = Value.VCtor("Bool", if (ok) "True" else "False", Nil)
          cur = NbE.applyValue(kernelEnv, nextFn, boolVal, fuel)

        case Value.VCtor("Eff", "StreamGroup", args) =>
          val List(files, width, seed, step, next) = (args.takeRight(5): @unchecked)
          val paths = List.newBuilder[String]
          var xs = files
          var more = true
          while (more) xs match {
            case Value.VCtor("List", "Cons", values) =>
              paths += extractString(values(values.length-2))
              xs = values.last
            case Value.VCtor("List", "Nil", _) => more = false
            case _ => throw new IllegalArgumentException("invalid file list")
          }
          val limit = width match {
            case Value.VZLit(n) if n.isValidInt => n.toInt
            case _ => 0
          }
          val result = host.streamGroup(paths.result(), limit, extractString(seed), (acc,line) => {
            val fn = NbE.applyValue(kernelEnv, step, Value.VStrLit(acc), fuel)
            NbE.applyValue(kernelEnv, fn, Value.VStrLit(line), fuel) match {
              case Value.VCtor("Option", "Some", items) => Some(extractString(items.last))
              case Value.VCtor("Option", "None", _) => None
              case _ => throw new IllegalArgumentException("invalid stream result")
            }
          })
          val reply = Value.VCtor("Either", if (result.isLeft) "Left" else "Right",
            List(Value.VStrType, Value.VStrType, Value.VStrLit(result.merge)))
          cur = NbE.applyValue(kernelEnv, next, reply, fuel)

        case Value.VCtor("Eff", "ReadBoth", args) if args.length >= 3 =>
          val List(x, y, next) = (args.takeRight(3): @unchecked)
          val types = List(Value.VStrType, Value.VStrType)
          val pair = host.readBoth(extractString(x), extractString(y)).map { (left, right) =>
            Value.VCtor("Pair", "Mk", types ++ List(Value.VStrLit(left), Value.VStrLit(right)))
          }
          cur = NbE.applyValue(kernelEnv, next, optionValue(Value.VInd("Pair", types), pair), fuel)

        case Value.VCtor("Eff", "Local", args) =>
          val List(initial, code, next) = (args.takeRight(3): @unchecked)
          val cells = new java.util.ArrayList[String]()
          foreachList(initial)(v => cells.add(extractString(v)))
          var op = code
          var reply: Option[Value] = None
          var running = true
          while (running) {
            if (Thread.currentThread().isInterrupted) throw new java.util.concurrent.CancellationException()
            op match {
              case Value.VCtor("Region", "Done", List(s)) =>
                reply = Some(s)
                running = false
              case Value.VCtor("Region", _, Value.VZLit(i) :: _) if i < 0 || i >= cells.size =>
                running = false
              case Value.VCtor("Region", "Read", List(Value.VZLit(i), k)) =>
                op = NbE.applyValue(kernelEnv, k, Value.VStrLit(cells.get(i.toInt)), fuel)
              case Value.VCtor("Region", "Write", List(Value.VZLit(i), s, more)) =>
                cells.set(i.toInt, extractString(s))
                op = more
              case _ => throw new IllegalStateException("invalid region operation")
            }
          }
          cur = NbE.applyValue(kernelEnv, next, optionValue(Value.VStrType, reply), fuel)

        case Value.VCtor("Eff", "FoldLines", args) if args.length >= 4 =>
          val List(path, seed, step, next) = (args.takeRight(4): @unchecked)
          val folded = host.foldLines(extractString(path), extractString(seed), (acc, line) => {
            val partial = NbE.applyValue(kernelEnv, step, Value.VStrLit(acc), fuel)
            NbE.applyValue(kernelEnv, partial, Value.VStrLit(line), fuel) match {
              case Value.VCtor("Option", "Some", result) => Some(extractString(result.last))
              case Value.VCtor("Option", "None", _) => None
              case _ => throw new IllegalStateException("invalid foldLines step")
            }
          })
          val reply = optionValue(Value.VStrType, folded.map(Value.VStrLit(_)))
          cur = NbE.applyValue(kernelEnv, next, reply, fuel)

        case Value.VCtor("Eff", "CompareReplace", args) if args.length >= 4 =>
          val List(path, old, text, next) = (args.takeRight(4): @unchecked)
          val ok = host.compareReplace(extractString(path), extractString(old), extractString(text))
          val reply = optionValue(Value.VInd("Bool", Nil), ok.map(b => Value.VCtor("Bool", if (b) "True" else "False", Nil)))
          cur = NbE.applyValue(kernelEnv, next, reply, fuel)

        case Value.VCtor(`io`, "Host", args) if args.length >= 2 =>
          val answer = args.collectFirst { case Value.VCtor("HostOp", op, fields) => (op, fields) } match {
            case Some(("ReadInput", _)) => host.readInput().fold(HostOps.Reply.failed("failed"))(HostOps.Reply.of(_))
            case Some((op, fields)) => host.request(op, fields.map {
              case Value.VZLit(n) => n.toString
              case Value.VCtor("Bytes", "Mk", List(items)) =>
                bytesOf(items)
              case values @ Value.VCtor("List", _, _) if op == "CallC" =>
                val out = Array.newBuilder[AnyRef]
                foreachList(values) {
                  case Value.VCtor("CValue", "Null", _) => out += null
                  case Value.VCtor("CValue", "Number", List(Value.VZLit(n))) => out += n.bigInteger
                  case Value.VCtor("CValue", "Data", List(Value.VCtor("Bytes", "Mk", List(items)))) => out += bytesOf(items)
                  case Value.VCtor("CValue", "Text", List(text)) => out += extractString(text)
                  case _ => throw new IllegalStateException("invalid argument")
                }
                out.result()
              case texts @ Value.VCtor("List", _, _) if op == "Run" =>
                val out = Array.newBuilder[String]
                foreachList(texts)(text => out += extractString(text))
                out.result()
              case numbers @ Value.VCtor("List", _, _) =>
                val out = List.newBuilder[String]
                foreachList(numbers) {
                  case Value.VZLit(n) => out += n.toString
                  case _ => throw new IllegalStateException("invalid number")
                }
                out.result().mkString(",")
              case Value.VCtor("Bool", value, _) => (value == "True").toString
              case v => extractString(v)
            })
            case None => throw new IllegalStateException("invalid host request")
          }
          val reply =
            if (answer.failure != null) Value.VCtor("HostReply", "Failed", List(Value.VStrLit(answer.failure)))
            else if (answer.data != null) Value.VCtor("HostReply", "Data", List(encodeBytes(answer.data)))
            else if (answer.values != null) Value.VCtor("HostReply", "Values", List(encodeList(Value.VInd("CValue", Nil), answer.values.toList.map {
              case null => Value.VCtor("CValue", "Null", Nil)
              case n: java.math.BigInteger => Value.VCtor("CValue", "Number", List(Value.VZLit(BigInt(n))))
              case b: Array[Byte] => Value.VCtor("CValue", "Data", List(encodeBytes(b)))
              case s => Value.VCtor("CValue", "Text", List(Value.VStrLit(s.toString)))
            })))
            else Value.VCtor("HostReply", "Texts", List(encodeStringList(answer.texts.toList)))
          cur = NbE.applyValue(kernelEnv, args.last, reply, fuel)

        case Value.VCtor(`io`, "GetArgs", args) if args.nonEmpty =>
          val nextFn = args.last
          cur = NbE.applyValue(kernelEnv, nextFn, argv, fuel)

        case other =>
          result = Left(s"Unexpected $io runtime node: ${formatValue(kernelEnv, other, fuel)}")
          running = false
      }
    }
    result
  }

  private def bytesOf(items: Value): Array[Byte] = {
    val bytes = Array.newBuilder[Byte]
    foreachList(items) {
      case Value.VZLit(n) => bytes += n.toByte
      case _ => throw new IllegalStateException("invalid byte")
    }
    bytes.result()
  }
  private def encodeBytes(bytes: Array[Byte]): Value =
    Value.VCtor("Bytes", "Mk", List(encodeList(Value.VZType, bytes.toList.map(b => Value.VZLit(BigInt(b & 255))))))

  private def optionValue(ty: Value, value: Option[Value]): Value = value match {
    case Some(v) => Value.VCtor("Option", "Some", List(ty, v))
    case None => Value.VCtor("Option", "None", List(ty))
  }

  private def execNatIO(
    kernelEnv: KernelEnv,
    initial: Value,
    host: RuntimeHost,
    fuel: NbE.Fuel
  ): Value = {
    var cur = initial
    var running = true
    var store = 0
    var finalVal: Value = Value.VCtor("Unit", "Mk", Nil)

    while (running) {
      cur match {
        case Value.VCtor("IO", "Pure", args) =>
          finalVal = args.lastOption.getOrElse(Value.VCtor("Unit", "Mk", Nil))
          running = false

        case Value.VCtor("IO", "PrintInt", args) if args.length >= 2 =>
          val n = decodeNat(args(args.length - 2))
          val nextFn = args.last
          host.printLine(n.toString)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor("IO", "ReadInt", args) if args.nonEmpty =>
          val nextFn = args.last
          val parsed = host.readLine().trim.toIntOption.getOrElse(0)
          cur = NbE.applyValue(kernelEnv, nextFn, encodeNat(math.max(0, parsed)), fuel)

        case Value.VCtor("IO", "GetState", args) if args.nonEmpty =>
          val nextFn = args.last
          cur = NbE.applyValue(kernelEnv, nextFn, encodeNat(store), fuel)

        case Value.VCtor("IO", "PutState", args) if args.length >= 2 =>
          store = decodeNat(args(args.length - 2))
          val nextFn = args.last
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case other =>
          throw new IllegalStateException(s"Unexpected IO runtime node: ${formatValue(kernelEnv, other, fuel)}")
      }
    }
    finalVal
  }

  private def extractString(v: Value): String = v match {
    case Value.VStrLit(s) => s
    case other            => other.toString
  }

  private def foreachList(list: Value)(f: Value => Unit): Unit = {
    var xs = list
    while (true) xs match {
      case Value.VCtor("List", "Cons", vs) => f(vs(vs.size - 2)); xs = vs.last
      case Value.VCtor("List", "Nil", _) => return
      case _ => throw new IllegalArgumentException("invalid list")
    }
  }

  private def encodeList(ty: Value, items: List[Value]): Value =
    items.foldRight[Value](Value.VCtor("List", "Nil", List(ty)))((h, tail) => Value.VCtor("List", "Cons", List(ty, h, tail)))
  private def encodeStringList(items: List[String]): Value = encodeList(Value.VStrType, items.map(Value.VStrLit(_)))

  private def encodeNat(n: Int): Value = {
    var acc: Value = Value.VCtor("Nat", "Zero", Nil)
    var i = 0
    while (i < n) {
      acc = Value.VCtor("Nat", "Succ", List(acc))
      i += 1
    }
    acc
  }

  private def decodeNat(v: Value): Int = {
    var cur = v
    var count = 0
    while (true) {
      cur match {
        case Value.VCtor("Nat", "Zero", Nil)      => return count
        case Value.VCtor("Nat", "Succ", List(p))  => count += 1; cur = p
        case _                                    => return count
      }
    }
    count
  }

  private def formatValue(kernelEnv: KernelEnv, v: Value, fuel: NbE.Fuel): String = v match {
    case Value.VStrLit(s) => s
    case Value.VZLit(n)   => n.toString
    case Value.VCtor("Unit", "Mk", _) => "()"
    case other            => Pretty.show(NbE.quote(kernelEnv, 0, other, fuel))
  }
}
