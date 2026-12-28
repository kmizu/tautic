ThisBuild / scalaVersion := "3.8.4"
ThisBuild / organization := "io.tautic"
ThisBuild / version := "0.1.12"

lazy val commonSettings = Seq(
  scalacOptions ++= Seq("-deprecation", "-feature", "-unchecked", "-Wunused:imports"),
  libraryDependencies += "org.scalameta" %% "munit" % "1.1.1" % Test,
  fork := true,
  // The command line checks programs on a thread with a large stack too.
  Test / javaOptions += "-Xss16m"
)

lazy val kernel = (project in file("kernel"))
  .settings(commonSettings)
  .settings(name := "tautic-kernel")

lazy val root = (project in file("."))
  .dependsOn(kernel % "compile->compile;test->test")
  .aggregate(kernel)
  .settings(commonSettings)
  .settings(
    name := "tautic",
    Compile / mainClass := Some("tautic.Main"),
    // `tautic guide` and the MCP server print the same pages as the agent skill.
    Compile / resourceGenerators += Def.task {
      val pages = baseDirectory.value / "plugins" / "tautic" / "skills" / "tautic" / "references"
      val out = (Compile / resourceManaged).value / "guide"
      (pages * "*.md").get.map { page =>
        val copy = out / page.getName
        IO.copyFile(page, copy)
        copy
      }
    }.taskValue,
    Compile / run / aggregate := false,
    Compile / runMain / aggregate := false,
    Compile / fullClasspath / aggregate := false
  )

// Keep launcher data separate from sbt logs and aggregated project output.
lazy val launcherClasspath = taskKey[Unit]("Write the root CLI runtime classpath")
root / launcherClasspath / aggregate := false
root / launcherClasspath := {
  val cp = (root / Runtime / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
  IO.write((root / target).value / ".tautic.classpath", cp + "\n")
}

lazy val stageCli = taskKey[Unit]("Stage CLI JARs for release packaging")
root / stageCli / aggregate := false
root / stageCli := {
  val jars = (root / Runtime / externalDependencyClasspath).value.files ++ Seq(
    (root / Compile / packageBin).value, (kernel / Compile / packageBin).value)
  val lib = (root / target).value / "cli-lib"
  IO.delete(lib)
  IO.createDirectory(lib)
  jars.foreach(jar => IO.copyFile(jar, lib / jar.getName))
}

// Optional audit. Neither module acquires a Lean dependency at compile or run time.
lazy val verifyLean = taskKey[Unit]("Prove kernel rules, replay Lean decisions and audit checked environments")
root / verifyLean / aggregate := false
root / verifyLean := {
  (kernel / Test / test).value
  val log = streams.value.log
  val repo = (root / baseDirectory).value
  val lean = repo / "verification" / "lean"
  val kernelCP = (kernel / Test / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
  val rootCP = (root / Test / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
  val jvm = (file(sys.props("java.home")) / "bin" / "java").getAbsolutePath
  def run(dir: File, args: String*): Unit = {
    val exit = scala.sys.process.Process(args, dir).!(scala.sys.process.ProcessLogger(
      (s: String) => log.info(s), (s: String) => log.warn(s)))
    if (exit != 0) sys.error(s"Verification failed ($exit): ${args.head}")
  }
  run(lean, "lake", "build")
  run(lean, "lake", "env", "lean", "--run", "Generate.lean", "--check")
  run(lean, "lake", "env", "lean", "-DwarningAsError=true", "Assumptions.lean")
  run(lean, "lake", "env", "lean", "-DwarningAsError=true", (lean / "ControlCheck.lean").getAbsolutePath)
  run(lean, "lake", "env", "lean", "-s", "131072", "-DwarningAsError=true", (lean / "CallerCheck.lean").getAbsolutePath)
  val observed = (lean / ".lake" / "Observed.lean").getAbsolutePath
  run(repo, jvm, "-cp", kernelCP, "tautic.kernel.LeanObservations", observed)
  run(lean, "lake", "env", "lean", "-DwarningAsError=true", ".lake/Observed.lean")
  val vectors = (lean / ".lake" / "reference.txt").getAbsolutePath
  val graph = (lean / ".lake" / "graph.txt").getAbsolutePath
  run(lean, "lake", "env", "lean", "--run", "Replay.lean", vectors)
  run(repo, jvm, "-cp", kernelCP, "tautic.kernel.LeanReplay", vectors)
  run(repo, jvm, "-Xss64m", "-cp", rootCP, "tautic.kernel.LeanExport", graph)
  run(lean, "lake", "env", "lean", "--run", "Audit.lean", graph)
  val owned = (lean / ".lake" / "owned.txt").getAbsolutePath
  run(repo, jvm, "-Xss64m", "-cp", rootCP, "tautic.own.LeanOwned", owned)
  run(lean, "lake", "env", "lean", "--run", "OwnedReplay.lean", owned)
}
