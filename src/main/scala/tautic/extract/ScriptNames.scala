package tautic.extract

/** What the JavaScript and TypeScript emitters look up while they print one module. */
private[extract] final class ScriptNames(module: ExtractedModule) {
  val arities: Map[String, Int] = module.defDecls.map(d => d.name -> d.valueParams.length).toMap

  private val fields: Map[(String, String), List[String]] =
    module.dataDecls.flatMap(d => d.constructors.map(c => (d.name, c.name) -> c.fields.map(_._1))).toMap

  /** Each variable that a branch binds, with the field it reads. A pattern may give a field another name. */
  def bindings(dataName: String, ctorName: String, variables: List[String]): List[(String, String)] =
    variables.zip(fields.getOrElse((dataName, ctorName), variables)).filter(_._1 != "_")
}

private[extract] object ScriptNames {
  private val reserved = Set(
    "arguments", "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
    "else", "enum", "eval", "export", "extends", "false", "finally", "for", "function", "if", "implements", "import",
    "in", "instanceof", "interface", "let", "new", "null", "package", "private", "protected", "public", "return",
    "static", "super", "switch", "this", "throw", "true", "try", "typeof", "undefined", "var", "void", "while", "with",
    "yield")

  def identifier(name: String): String = {
    val plain = name.replace('\'', '_')
    if (reserved(plain)) plain + "_" else plain
  }

  /** `tag` already holds the name of the constructor. */
  def field(name: String): String = if (name == "tag") "tag_" else identifier(name)
}
