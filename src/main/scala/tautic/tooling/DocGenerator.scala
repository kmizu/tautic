package tautic.tooling

import java.nio.file.Path
import tautic.elab.ElabEnv
import tautic.kernel.Pretty

/**
 * Automatic Markdown specification & API documentation generator (`tautic doc`).
 * Renders verified data types, function signatures/contracts, verified properties,
 * and kernel trust metadata (axiom-free / totality status).
 */
object DocGenerator {

  def generateMarkdown(filePath: Path, env: ElabEnv): String = tautic.syntax.LocalNames.written(markdown(filePath, env))

  private def markdown(filePath: Path, env: ElabEnv): String = {
    val kEnv = env.declared
    val fileName = Option(filePath.getFileName).map(_.toString).getOrElse(filePath.toString)
    val modName = fileName.stripSuffix(".taut")

    val axioms = tautic.syntax.LocalNames.shown(kEnv.allAxiomsUsed)
    val partials = kEnv.allPartialDefs.toList.sorted
    val trustBadge =
      if (axioms.isEmpty && partials.isEmpty) "100% axiom-free, total"
      else if (axioms.isEmpty) s"100% axiom-free (partial: ${partials.mkString(", ")})"
      else s"uses axiom(s): ${axioms.mkString(", ")}"

    val inds = kEnv.inductives.values.toList.sortBy(_.name)
    val allDefs = kEnv.defs.values.toList.filterNot(d => d.name.startsWith("$") || tautic.syntax.LocalNames.isLocal(d.name)).sortBy(_.name)
    val functions = allDefs.filterNot(_.isProperty)
    val properties = allDefs.filter(_.isProperty)

    val sb = new StringBuilder
    sb.append(s"# Module `$modName`\n\n")
    sb.append(s"- **Source**: `${filePath.toString.replace('\\', '/')}`\n")
    sb.append(s"- **Verification Status**: $trustBadge\n")
    sb.append(s"- **Summary**: ${inds.length} types, ${functions.length} functions, ${properties.length} verified properties\n\n")

    if (inds.nonEmpty) {
      sb.append("## Data Types\n\n")
      for (ind <- inds) {
        val paramsStr =
          if (ind.params.isEmpty) ""
          else s"[${ind.params.map(p => s"${p.name}: ${Pretty.show(p.ty)}").mkString(", ")}]"
        sb.append(s"### `${ind.name}$paramsStr : ${ind.sort}`\n\n")
        if (ind.constructors.nonEmpty) {
          sb.append("```scala\n")
          for (ctor <- ind.constructors) {
            val fieldsStr =
              if (ctor.fields.isEmpty) ""
              else "(" + ctor.fields.map(f => s"${f.name}: ${Pretty.show(f.ty)}").mkString(", ") + ")"
            sb.append(s"case ${ctor.name}$fieldsStr\n")
          }
          sb.append("```\n\n")
        }
      }
    }

    if (functions.nonEmpty) {
      sb.append("## Functions\n\n")
      sb.append("| Function | Signature | Totality |\n")
      sb.append("| --- | --- | --- |\n")
      for (fn <- functions) {
        val tyStr = Pretty.show(fn.ty).replace("|", "\\|")
        val tot = if (fn.isPartial) "partial" else "total"
        sb.append(s"| `${fn.name}` | `$tyStr` | $tot |\n")
      }
      sb.append("\n")
    }

    if (properties.nonEmpty) {
      sb.append("## Verified Properties\n\n")
      sb.append("| Property | Specification | Axioms |\n")
      sb.append("| --- | --- | --- |\n")
      for (prop <- properties) {
        val tyStr = Pretty.show(prop.ty).replace("|", "\\|")
        val ax = if (prop.axiomsUsed.isEmpty) "0 (axiom-free)" else tautic.syntax.LocalNames.shown(prop.axiomsUsed).mkString(", ")
        sb.append(s"| `${prop.name}` | `$tyStr` | $ax |\n")
      }
      sb.append("\n")
    }

    sb.toString
  }
}
