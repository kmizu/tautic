package tautic.backend

object StandaloneBackends {
  /** Every backend that builds a program for this machine. */
  lazy val all: List[CompileBackend] =
    List(CompileBackend.Jvm) ++ Option.when(NativeCompiler.detectCCompiler().isDefined)(CompileBackend.Native) ++
      Option.when(LlvmCompiler.clang.isRight)(CompileBackend.Llvm)
  def native: List[CompileBackend] = all.filterNot(_ == CompileBackend.Jvm)
  if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) assert(native.size == 2, "A C11 compiler and clang 15 are required")
}
