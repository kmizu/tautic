package tautic.extract

object Erased {
  /** The declarations that every backend starts from. The manifest is not part of a program. */
  def text(module: ExtractedModule): String = (module.dataDecls ++ module.defDecls).mkString("\n")

  def names(module: ExtractedModule): Set[String] = (module.dataDecls.map(_.name) ++ module.defDecls.map(_.name)).toSet
}
