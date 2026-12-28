enablePlugins(ScalaJSPlugin)
scalaVersion := "3.8.4"
name := "tautic-browser"
scalaJSLinkerConfig ~= (_.withModuleKind(ModuleKind.ESModule).withSourceMap(false))

Compile / unmanagedSources ++= {
  val repo = baseDirectory.value.getParentFile
  val root = repo / "src/main/scala/tautic"
  val shared = Seq("elab","syntax","tactic","util").flatMap(dir => (root / dir ** "*.scala").get)
    .filterNot(_.getName == "InterfaceCache.scala")
  (repo / "kernel/src/main/scala" ** "*.scala").get ++ shared ++
    Seq("ai/AiDiagnostics","ai/SpecRetriever","ai/CounterexampleFinder","verify/GraphChecker","verify/ModelCheckReport",
        "verify/ModelChecker","runtime/MachineDiscovery","runtime/CompactNumbers","extract/Erasure","extract/IntegerNumbers","extract/SourceNames","backend/RuntimeExpr",
        "backend/WasmEmitter","lsp/InfoView",
        "explain/ProofWords","explain/Reading","explain/Japanese").map(n => root / (n + ".scala"))
}
Compile / scalacOptions += "-Xmax-inlines:128"
