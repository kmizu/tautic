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
