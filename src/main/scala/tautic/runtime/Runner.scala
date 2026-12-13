package tautic.runtime

import java.io.{BufferedReader, InputStreamReader, PrintStream}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{KernelEnv, NbE, Pretty, Term, Value}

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
  writeFile: (String, String) => Boolean
)

object RuntimeHost {
  def live(args: List[String]): RuntimeHost = {
    val stdinReader = new BufferedReader(new InputStreamReader(System.in, UTF_8))
    val stdout = new PrintStream(System.out, true, UTF_8)
    RuntimeHost(
      args = args,
      readLine = () => Option(stdinReader.readLine()).getOrElse(""),
      print = s => { stdout.print(s); stdout.flush() },
      printLine = s => stdout.println(s),
      readFile = path =>
        try {
          val p = Paths.get(path)
          if (Files.isRegularFile(p)) Some(Files.readString(p)) else None
        } catch {
          case _: Throwable => None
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

  /**
   * Verify and execute a `.taut` program's `main` entrypoint directly.
   * Supports `AppIO[A]`, `IO[A]`, or pure values (`String`, `Z`, `Nat`, etc.).
   */
  def runFile(
    filePath: Path,
    searchPaths: List[Path],
    host: RuntimeHost,
    strict: Boolean = false
  ): Either[String, String] = {
    val sourceOpt = if (Files.exists(filePath)) Some(Files.readString(filePath)) else None
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        Left(diag.formatHuman(sourceOpt))
      case Right(env) =>
        if (strict && env.kernelEnv.allAxiomsUsed.nonEmpty) {
          Left(s"Strict run rejected: '${filePath}' uses axiom(s): ${env.kernelEnv.allAxiomsUsed.toList.sorted.mkString(", ")}")
        } else {
          runEnv(env.kernelEnv, host)
        }
    }
  }

  def runEnv(kernelEnv: KernelEnv, host: RuntimeHost): Either[String, String] = {
    if (!kernelEnv.defs.contains("main")) {
      return Left("No `main` definition found. Define `def main: AppIO[Unit] = ...` (or any pure `def main = ...`).")
    }
    try {
      val fuel = new NbE.Fuel(10_000_000)
      val mainVal = NbE.evaluate(kernelEnv, Nil, Term.Const("main"), fuel)
      mainVal match {
        case Value.VCtor("Eff", _, _) =>
          execEffect(kernelEnv, mainVal, host, fuel).map(v => formatValue(kernelEnv, v, fuel))
        case Value.VCtor("AppIO", _, _) =>
          val resultVal = execAppIO(kernelEnv, mainVal, host, fuel)
          Right(formatValue(kernelEnv, resultVal, fuel))
        case Value.VCtor("IO", _, _) =>
          val resultVal = execNatIO(kernelEnv, mainVal, host, fuel)
          Right(formatValue(kernelEnv, resultVal, fuel))
        case pureVal =>
          val formatted = formatValue(kernelEnv, pureVal, fuel)
          host.printLine(formatted)
          Right(formatted)
      }
    } catch {
      case e: Throwable =>
        Left(s"Runtime execution error: ${e.getMessage}")
    }
  }

  private def execEffect(
    kernelEnv: KernelEnv,
    initial: Value,
    host: RuntimeHost,
    fuel: NbE.Fuel
  ): Either[String, Value] = {
    var cur = initial
    var running = true
    var result: Either[String, Value] = Right(Value.VCtor("Unit", "Mk", Nil))

    while (running) {
      cur match {
        case Value.VCtor("Eff", "Pure", args) =>
          result = Right(args.lastOption.getOrElse(Value.VCtor("Unit", "Mk", Nil)))
          running = false

        case Value.VCtor("Eff", "Raise", args) if args.nonEmpty =>
          val msg = extractString(args.last)
          result = Left(s"Unhandled Fail effect: $msg")
          running = false

        case Value.VCtor("Eff", "PrintLine", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.printLine(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor("Eff", "Print", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.print(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor("Eff", "ReadLine", args) if args.nonEmpty =>
          val nextFn = args.last
          val line = host.readLine()
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VStrLit(line), fuel)

        case Value.VCtor("Eff", "ReadFile", args) if args.length >= 2 =>
          val path = extractString(args(args.length - 2))
          val nextFn = args.last
          val optVal = host.readFile(path) match {
            case Some(content) => Value.VCtor("Option", "Some", List(Value.VStrType, Value.VStrLit(content)))
            case None          => Value.VCtor("Option", "None", List(Value.VStrType))
          }
          cur = NbE.applyValue(kernelEnv, nextFn, optVal, fuel)

        case Value.VCtor("Eff", "WriteFile", args) if args.length >= 3 =>
          val path = extractString(args(args.length - 3))
          val content = extractString(args(args.length - 2))
          val nextFn = args.last
          val ok = host.writeFile(path, content)
          val boolVal = Value.VCtor("Bool", if (ok) "True" else "False", Nil)
          cur = NbE.applyValue(kernelEnv, nextFn, boolVal, fuel)

        case Value.VCtor("Eff", "GetArgs", args) if args.nonEmpty =>
          val nextFn = args.last
          val listVal = encodeStringList(host.args)
          cur = NbE.applyValue(kernelEnv, nextFn, listVal, fuel)

        case other =>
          result = Left(s"Unexpected Eff runtime node: ${formatValue(kernelEnv, other, fuel)}")
          running = false
      }
    }
    result
  }

  private def execAppIO(
    kernelEnv: KernelEnv,
    initial: Value,
    host: RuntimeHost,
    fuel: NbE.Fuel
  ): Value = {
    var cur = initial
    var running = true
    var finalVal: Value = Value.VCtor("Unit", "Mk", Nil)

    while (running) {
      cur match {
        case Value.VCtor("AppIO", "Pure", args) =>
          finalVal = args.lastOption.getOrElse(Value.VCtor("Unit", "Mk", Nil))
          running = false

        case Value.VCtor("AppIO", "PrintLine", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.printLine(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor("AppIO", "Print", args) if args.length >= 2 =>
          val text = extractString(args(args.length - 2))
          val nextFn = args.last
          host.print(text)
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VCtor("Unit", "Mk", Nil), fuel)

        case Value.VCtor("AppIO", "ReadLine", args) if args.nonEmpty =>
          val nextFn = args.last
          val line = host.readLine()
          cur = NbE.applyValue(kernelEnv, nextFn, Value.VStrLit(line), fuel)

        case Value.VCtor("AppIO", "ReadFile", args) if args.length >= 2 =>
          val path = extractString(args(args.length - 2))
          val nextFn = args.last
          val optVal = host.readFile(path) match {
            case Some(content) => Value.VCtor("Option", "Some", List(Value.VStrType, Value.VStrLit(content)))
            case None          => Value.VCtor("Option", "None", List(Value.VStrType))
          }
          cur = NbE.applyValue(kernelEnv, nextFn, optVal, fuel)

        case Value.VCtor("AppIO", "WriteFile", args) if args.length >= 3 =>
          val path = extractString(args(args.length - 3))
          val content = extractString(args(args.length - 2))
          val nextFn = args.last
          val ok = host.writeFile(path, content)
          val boolVal = Value.VCtor("Bool", if (ok) "True" else "False", Nil)
          cur = NbE.applyValue(kernelEnv, nextFn, boolVal, fuel)

        case Value.VCtor("AppIO", "GetArgs", args) if args.nonEmpty =>
          val nextFn = args.last
          val listVal = encodeStringList(host.args)
          cur = NbE.applyValue(kernelEnv, nextFn, listVal, fuel)

        case other =>
          throw new IllegalStateException(s"Unexpected AppIO runtime node: ${formatValue(kernelEnv, other, fuel)}")
      }
    }
    finalVal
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

  private def encodeStringList(items: List[String]): Value =
    items.foldRight[Value](Value.VCtor("List", "Nil", List(Value.VStrType))) { (h, tail) =>
      Value.VCtor("List", "Cons", List(Value.VStrType, Value.VStrLit(h), tail))
    }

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
