package tautic.backend

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths, StandardCopyOption}
import java.util.jar.{Attributes, JarEntry, JarFile, JarOutputStream, Manifest}
import scala.jdk.CollectionConverters.*
import scala.util.Using
import scala.util.control.NonFatal
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedType, Scala3Emitter}

enum CompileBackend {
  case Auto, Native, C, Jvm
}

final case class CompileResult(
  backendUsed: String,
  outputPath: Path,
  cSourcePath: Option[Path],
  verifiedProperties: Int,
  erasedPropositions: Int,
  isAxiomFree: Boolean
)

/**
 * Direct standalone compiler for Tautic (`tautic compile <file.taut> [-o out] [--backend auto|native|c|jvm]`).
 *
 * Eliminates manual `extract` steps: verifies the `.taut` source through the Trusted Kernel,
 * erases 100% of `Prop` proofs, and compiles directly to:
 *  - `native`: standalone machine-code executable via C11 (`clang` / `gcc` / `cc` / `zig cc`),
 *  - `c`:      standalone zero-dependency C11 source file, or
 *  - `jvm`:    standalone executable `.jar` (with embedded `AppIO` runtime driver).
 */
object NativeCompiler {

  def detectCCompiler(): Option[List[String]] = {
    val pathCandidates = List(
      List("clang"),
      List("gcc"),
      List("cc"),
      List("zig", "cc")
    )
    val osIsWin = System.getProperty("os.name", "").toLowerCase.contains("win")
    val absoluteCandidates: List[List[String]] =
      if (osIsWin)
        List(
          List("C:\\Program Files\\LLVM\\bin\\clang.exe"),
          List("C:\\msys64\\ucrt64\\bin\\gcc.exe"),
          List("C:\\msys64\\mingw64\\bin\\gcc.exe"),
          List("C:\\MinGW\\bin\\gcc.exe")
        ).filter(c => Files.exists(Paths.get(c.head)))
      else Nil

    (absoluteCandidates ++ pathCandidates).find { cmd =>
      try {
        val pb = new ProcessBuilder((cmd :+ "--version")*)
        pb.redirectErrorStream(true)
        val p = pb.start()
        p.waitFor() == 0
      } catch {
        case _: Throwable => false
      }
    }
  }

  def compile(
    filePath: Path,
    searchPaths: List[Path],
    outputPath: Path,
    backend: CompileBackend = CompileBackend.Auto,
    strict: Boolean = true
  ): Either[String, CompileResult] = {
    val sourceOpt = if (Files.exists(filePath)) Some(Files.readString(filePath, StandardCharsets.UTF_8)) else None
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) => Left(diag.formatHuman(sourceOpt))
      case Right(env) =>
        val modName = filePath.getFileName.toString.stripSuffix(".taut").replaceAll("[^A-Za-z0-9_]", "_")
        Erasure.extract(env, Erasure.ExtractionOptions(moduleName = modName, requireAxiomFree = strict)) match {
          case Left(err) => Left(err)
          case Right(extracted) if extracted.defDecls.exists { d =>
            d.name == "main" && (d.valueParams.nonEmpty || d.typeParams.nonEmpty || !supportedMain(d.returnType))
          } =>
            Left("Standalone compilation requires a parameterless main returning AppIO[A], Z, String, Nat, Bool or Unit. Use `tautic run` for Eff and IO.")
          case Right(extracted) =>
            Option(outputPath.getParent).foreach(Files.createDirectories(_))
            lazy val cCode = CNativeEmitter.emit(extracted)
            val chosen = backend match {
              case CompileBackend.C      => "c"
              case CompileBackend.Jvm    => "jvm"
              case CompileBackend.Native => "native"
              case CompileBackend.Auto   => if (detectCCompiler().isDefined) "native" else "jvm"
            }

            chosen match {
              case "c" =>
                val cOut =
                  if (outputPath.toString.endsWith(".c")) outputPath
                  else Paths.get(outputPath.toString + ".c")
                Files.writeString(cOut, cCode, StandardCharsets.UTF_8)
                Right(
                  CompileResult(
                    "c",
                    cOut,
                    Some(cOut),
                    extracted.manifest.verifiedProperties.length,
                    extracted.manifest.erasedPropositions.length,
                    extracted.manifest.isAxiomFree
                  )
                )

              case "native" =>
                detectCCompiler() match {
                  case None =>
                    Left("No native C11 compiler (clang, gcc, cc, zig cc) found in PATH. Use `--backend c` to emit C11 source or `--backend jvm` for a standalone JVM executable JAR.")
                  case Some(ccCmd) =>
                    val osIsWin = System.getProperty("os.name", "").toLowerCase.contains("win")
                    val exePath =
                      if (osIsWin && !outputPath.toString.toLowerCase.endsWith(".exe")) Paths.get(outputPath.toString + ".exe")
                      else outputPath
                    val cPath = Paths.get(outputPath.toString + ".c")
                    Files.writeString(cPath, cCode, StandardCharsets.UTF_8)
                    val fullCmd = ccCmd ++ List("-O2", "-std=c11", cPath.toAbsolutePath.toString, "-o", exePath.toAbsolutePath.toString)
                    val pb = new ProcessBuilder(fullCmd*)
                    pb.redirectErrorStream(true)
                    val proc = pb.start()
                    val log = new String(proc.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
                    val exit = proc.waitFor()
                    if (exit != 0) Left(s"Native C11 compilation failed (exit $exit):\n$log")
                    else
                      Right(
                        CompileResult(
                          "native",
                          exePath,
                          Some(cPath),
                          extracted.manifest.verifiedProperties.length,
                          extracted.manifest.erasedPropositions.length,
                          extracted.manifest.isAxiomFree
                        )
                      )
                }

              case "jvm" =>
                compileJvmStandalone(extracted, modName, outputPath)
            }
        }
    }
  }

  private def supportedMain(tpe: ExtractedType): Boolean = tpe match {
    case ExtractedType.TUnit | ExtractedType.TZ | ExtractedType.TString => true
    case ExtractedType.TInd("AppIO" | "Unit" | "Nat" | "Bool", _) => true
    case _ => false
  }

  private def compileJvmStandalone(
    extracted: tautic.extract.ExtractedModule,
    modName: String,
    outputPath: Path
  ): Either[String, CompileResult] = {
    val scalaCode = Scala3Emitter.emit(extracted)
    val mainDeclOpt = extracted.defDecls.find(_.name == "main")
    val mainIsAppIO = mainDeclOpt.exists { d =>
      d.returnType match {
        case ExtractedType.TInd("AppIO", _) => true
        case _                              => false
      }
    }

    val driverBody =
      if (mainIsAppIO) {
        s"""  private def toList(args: Array[String]): List[String] =
           |    args.foldRight[List[String]](List.Nil[String]())((h, t) => List.Cons[String](h, t))
           |
           |  private def runAppIO[A](prog: AppIO[A], args: Array[String]): A = prog match {
           |    case AppIO.Pure(v) => v
           |    case AppIO.PrintLine(msg, next) =>
           |      stdout.println(msg)
           |      runAppIO(next(Unit.Mk), args)
           |    case AppIO.Print(msg, next) =>
           |      stdout.print(msg)
           |      stdout.flush()
           |      runAppIO(next(Unit.Mk), args)
           |    case AppIO.ReadLine(next) =>
           |      val line = stdin.readLine()
           |      runAppIO(next(if (line == null) "" else line), args)
           |    case AppIO.ReadFile(p, next) =>
           |      val res =
           |        try {
           |          val path = java.nio.file.Paths.get(p)
           |          if (java.nio.file.Files.isRegularFile(path)) Option.Some[String](java.nio.file.Files.readString(path))
           |          else Option.None[String]()
           |        } catch { case scala.util.control.NonFatal(_) => Option.None[String]() }
           |      runAppIO(next(res), args)
           |    case AppIO.WriteFile(p, c, next) =>
           |      val ok =
           |        try {
           |          val path = java.nio.file.Paths.get(p)
           |          scala.Option(path.toAbsolutePath.getParent).foreach(parent => java.nio.file.Files.createDirectories(parent))
           |          java.nio.file.Files.writeString(path, c)
           |          Bool.True
           |        } catch { case scala.util.control.NonFatal(_) => Bool.False }
           |      runAppIO(next(ok), args)
           |    case AppIO.GetArgs(next) =>
           |      runAppIO(next(toList(args)), args)
           |  }
           |
           |  def main(args: Array[String]): scala.Unit = {
           |    runAppIO($modName.main, args)
           |  }""".stripMargin
      } else if (mainDeclOpt.isDefined) {
        val render = mainDeclOpt.get.returnType match {
          case ExtractedType.TInd("Bool", _) => s"$modName.main == Bool.True"
          case ExtractedType.TInd("Unit", _) => s"""{ $modName.main; "()" }"""
          case ExtractedType.TInd("Nat", _) =>
            s"""{
               |      @scala.annotation.tailrec
               |      def count(n: Nat, acc: scala.Int): scala.Int = n match {
               |        case Nat.Zero => acc
               |        case Nat.Succ(rest) => count(rest, acc + 1)
               |      }
               |      count($modName.main, 0)
               |    }""".stripMargin
          case _ => s"$modName.main"
        }
        s"""  def main(args: Array[String]): scala.Unit = {
           |    stdout.println($render)
           |  }""".stripMargin
      } else {
        s"""  def main(args: Array[String]): scala.Unit = {
           |    println("Compiled verified Tautic module '$modName' (0 axioms).")
           |  }""".stripMargin
      }

    val fullScala =
      s"""$scalaCode
         |
         |object TauticStandaloneMain {
         |  import $modName.*
         |  private val stdout = new java.io.PrintStream(System.out, true, java.nio.charset.StandardCharsets.UTF_8)
         |  private val stdin = new java.io.BufferedReader(new java.io.InputStreamReader(System.in, java.nio.charset.StandardCharsets.UTF_8))
         |$driverBody
         |}
         |""".stripMargin

    val jarPath =
      if (outputPath.toString.endsWith(".jar")) outputPath
      else Paths.get(outputPath.toString + ".jar")
    try {
      val tmpDir = Files.createTempDirectory(jarPath.toAbsolutePath.getParent, ".tautic-jvm-")
      try {
        val srcFile = tmpDir.resolve(s"$modName.scala")
        val classesDir = Files.createDirectory(tmpDir.resolve("classes"))
        Files.writeString(srcFile, fullScala, StandardCharsets.UTF_8)

        val cp = System.getProperty("java.class.path")
        val proc = new ProcessBuilder(
          "java", "-cp", cp, "dotty.tools.dotc.Main",
          "-classpath", cp,
          "-d", classesDir.toString,
          srcFile.toString
        ).redirectErrorStream(true).start()
        val compilerOut = new String(proc.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
        val exit = proc.waitFor()
        if (exit != 0) {
          Left(s"Standalone JVM compilation failed (exit $exit):\n$compilerOut")
        } else {
          val stagedJar = tmpDir.resolve("application.jar")
          writeStandaloneJar(classesDir, stagedJar)
          Files.move(stagedJar, jarPath, StandardCopyOption.REPLACE_EXISTING)
          Right(
            CompileResult(
              "jvm",
              jarPath,
              None,
              extracted.manifest.verifiedProperties.length,
              extracted.manifest.erasedPropositions.length,
              extracted.manifest.isAxiomFree
            )
          )
        }
      } finally {
        val paths = Using.resource(Files.walk(tmpDir))(_.iterator.asScala.toList)
        paths.reverse.foreach(Files.deleteIfExists(_))
      }
    } catch {
      case NonFatal(e) => Left(s"Cannot build standalone JVM executable: ${e.getMessage}")
    }
  }

  private def writeStandaloneJar(classesDir: Path, output: Path): Unit = {
    val manifest = new Manifest()
    manifest.getMainAttributes.put(Attributes.Name.MANIFEST_VERSION, "1.0")
    manifest.getMainAttributes.put(Attributes.Name.MAIN_CLASS, "TauticStandaloneMain")
    Using.resource(new JarOutputStream(Files.newOutputStream(output), manifest)) { jar =>
      Using.resource(Files.walk(classesDir)) { files =>
        for (file <- files.iterator.asScala if Files.isRegularFile(file)) {
          jar.putNextEntry(new JarEntry(classesDir.relativize(file).toString.replace('\\', '/')))
          Files.copy(file, jar)
          jar.closeEntry()
        }
      }

      // Scala 3.8 ships its runtime in scala-library. Use the exact version loaded by Tautic.
      val library = Paths.get(classOf[scala.Option[?]].getProtectionDomain.getCodeSource.getLocation.toURI)
      Using.resource(new JarFile(library.toFile)) { runtime =>
        for (entry <- runtime.entries().asScala if entry.getName.endsWith(".class") && entry.getName.startsWith("scala/")) {
          jar.putNextEntry(new JarEntry(entry.getName))
          Using.resource(runtime.getInputStream(entry))(_.transferTo(jar))
          jar.closeEntry()
        }
      }
    }
  }
}
