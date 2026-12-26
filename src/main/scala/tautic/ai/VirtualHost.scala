package tautic.ai

import java.nio.file.{Files, Path}
import scala.util.Try
import tautic.runtime.HostOps.Reply
import tautic.runtime.RuntimeHost

/** Runs a program without side effects. It can read real files, but its writes stay in memory. */
private[ai] final class VirtualHost(args: List[String], stdin: String, outputLimit: Int) {
  private val input = stdin.linesIterator
  private val output = new StringBuilder
  private var files = Map.empty[Path, String]

  def stdout: String = synchronized(output.result())
  def written: List[(Path, String)] = synchronized(files.toList.sortBy(_._1.toString))

  private def print(text: String): Unit = synchronized {
    output.append(text)
    if (output.length > outputLimit) {
      output.setLength(outputLimit)
      throw new IllegalStateException(s"Stopped after $outputLimit characters of output")
    }
  }

  private def key(name: String): Option[Path] = Try(Path.of(name).toAbsolutePath.normalize()).toOption

  private def read(name: String): Option[String] = synchronized {
    key(name).flatMap(p => files.get(p).orElse(
      if (Files.isRegularFile(p)) Try(Files.readString(p)).toOption else None))
  }

  private def write(name: String, text: String): Boolean = synchronized {
    key(name).filterNot(Files.isDirectory(_)).fold(false) { p =>
      files = files.updated(p, text)
      true
    }
  }

  private def fold(name: String, seed: String, step: (String, String) => Option[String]): Option[String] =
    read(name).flatMap(_.linesIterator.foldLeft(Option(seed))((acc, line) => acc.flatMap(step(_, line))))

  private def request(op: String, args: List[Any]): Reply = synchronized {
    (op, args) match {
      case ("PrintError", List(text)) => print(s"$text\n"); Reply.of()
      case ("SetExitCode", List(code: String)) => Reply.when(code.toIntOption.exists(n => n >= 0 && n <= 255))
      case ("Now", _) => Reply.of(System.currentTimeMillis.toString)
      case ("AppendFile", List(name: String, text: String)) => Reply.when(write(name, read(name).getOrElse("") + text))
      case _ => Reply.failed("unavailable")
    }
  }

  val host: RuntimeHost = RuntimeHost(
    args = args,
    readLine = () => synchronized(input.nextOption().getOrElse("")),
    readInput = () => synchronized(input.nextOption()),
    request = request,
    print = print,
    printLine = text => print(text + "\n"),
    readFile = read,
    writeFile = write,
    replaceFile = write,
    foldLines = fold,
    readBoth = (a, b) => read(a).zip(read(b)),
    compareReplace = (name, expected, text) => synchronized {
      read(name).map(old => old == expected && write(name, text))
    },
    streamGroup = (names, width, seed, step) =>
      if (width < 1 || width > 64) Left("width")
      else names.foldLeft[Either[String, String]](Right(seed)) { (state, name) =>
        state.flatMap { acc =>
          if (read(name).isEmpty) Left(s"read:$name") else fold(name, acc, step).toRight(s"stop:$name")
        }
      })
}
