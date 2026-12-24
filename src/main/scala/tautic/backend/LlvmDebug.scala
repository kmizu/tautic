package tautic.backend

import scala.collection.mutable
import tautic.extract.{ExtractedModule, ExtractedType}
import tautic.extract.ExtractedType.*
import tautic.platform.Path
import tautic.syntax.LocalNames
import tautic.util.{Json, Positions, Span}

/** Debug information for the output of `LlvmEmitter`, as DWARF metadata nodes.
  *
  * Every variable is a 64-bit word whose type is a typedef named as in the source. The
  * string `taut_debug_types` in the executable describes the data types, so that a debugger
  * can show the values. */
final class LlvmDebug(module: ExtractedModule, val positions: Positions, site: String => Option[Span], source: Path) {
  import LlvmDebug.*

  private val nodes = new StringBuilder
  private val known = mutable.Map.empty[String, Int]
  private var count = 0

  private def add(content: String): Int = {
    val id = count
    count += 1
    nodes ++= s"!$id = $content\n"
    id
  }
  private def node(content: String): Int = known.getOrElseUpdate(content, add(content))

  private def string(s: String): String =
    "\"" + s.getBytes("UTF-8").map(b => if (b >= 32 && b < 127 && b != '"' && b != '\\') b.toChar.toString else f"\\${b & 0xff}%02X").mkString + "\""

  private def file(path: Path): Int = {
    val p = path.toAbsolutePath.normalize()
    node(s"!DIFile(filename: ${string(p.getFileName.toString)}, directory: ${string(Option(p.getParent).fold("")(_.toString))})")
  }
  private def file(span: Span): Int = file(Path.of(span.file))

  private val shown = mutable.LinkedHashSet.empty[ExtractedType]
  // Written by `footer`.
  private val retained = count
  private val globals = count + 1
  count += 2
  private val unit = add(s"distinct !DICompileUnit(language: DW_LANG_C11, file: !${file(source)}, producer: \"tautic\", " +
    s"isOptimized: false, runtimeVersion: 0, retainedTypes: !$retained, globals: !$globals, emissionKind: FullDebug)")
  private val signature = node(s"!DISubroutineType(types: !${node("!{null}")})")
  // A structure and not an integer, because debuggers print an integer beside its summary.
  private val word = {
    val bits = node("!DIBasicType(name: \"word\", size: 64, encoding: DW_ATE_unsigned)")
    val member = node(s"!DIDerivedType(tag: DW_TAG_member, name: \"word\", baseType: !$bits, size: 64)")
    node(s"!DICompositeType(tag: DW_TAG_structure_type, name: \"value\", size: 64, elements: !${node(s"!{!$member}")})")
  }
  private val flags = List(node("!{i32 7, !\"Dwarf Version\", i32 4}"), node("!{i32 2, !\"Debug Info Version\", i32 3}"))

  /** The name in the source and where the definition is. */
  def definition(name: String): Option[(String, Span)] =
    site(name).map(LocalNames.readable(name) -> _)
      .orElse(Option.when(name.endsWith("_wf"))(name.stripSuffix("_wf")).flatMap(definition))

  def function(name: String, span: Span): Int =
    add(s"distinct !DISubprogram(name: ${string(name)}, scope: !${file(span)}, file: !${file(span)}, " +
      s"line: ${span.start.line}, type: !$signature, scopeLine: ${span.start.line}, " +
      s"spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !$unit)")

  def block(scope: Int, span: Span): Int =
    add(s"distinct !DILexicalBlock(scope: !$scope, file: !${file(span)}, line: ${span.start.line}, column: ${span.start.col})")

  def location(scope: Int, span: Span): Int =
    node(s"!DILocation(line: ${span.start.line}, column: ${span.start.col}, scope: !$scope)")

  private def typedef(t: ExtractedType): Int =
    node(s"!DIDerivedType(tag: DW_TAG_typedef, name: ${string(LlvmDebug.show(t))}, baseType: !$word)")

  /** The types of variables and of everything inside them, so that a debugger can name the
    * type of a field. A type that grows with every step ends the search. */
  private def reachable: Vector[ExtractedType] = {
    val decls = module.dataDecls.map(d => d.name -> d).toMap
    val found = mutable.LinkedHashSet.from(TAny :: shown.toList)
    val queue = mutable.Queue.from(shown)
    while (queue.nonEmpty && found.size < 5000) queue.dequeue() match {
      case TInd(n, args) =>
        val fields = decls.get(n).toList.flatMap(d => d.constructors.flatMap(_.fields.map((_, t) => fill(t, d.typeParams.zip(args).toMap))))
        for (t <- args ++ fields if size(t) <= 40 && found.add(t)) queue.enqueue(t)
      case _ => ()
    }
    found.toVector
  }

  /** `argument` counts from 1 and is 0 for other variables. */
  def variable(name: String, t: ExtractedType, scope: Int, span: Span, argument: Int): Int = {
    shown += t
    val ty = typedef(t)
    val arg = if (argument > 0) s"arg: $argument, " else ""
    // The elaborator names its own variables with a leading underscore.
    val hidden = if (name.startsWith("_")) ", flags: DIFlagArtificial" else ""
    add(s"!DILocalVariable(name: ${string(LocalNames.readable(name))}, ${arg}scope: !$scope, file: !${file(span)}, " +
      s"line: ${span.start.line}, type: !$ty$hidden)")
  }

  /** What a debugger needs to read the values. */
  def types: String = Json.obj(
    "version" -> Json.Num(1),
    "types" -> Json.Obj(module.dataDecls.map(d => LocalNames.readable(d.name) -> Json.obj(
      "params" -> Json.Arr(d.typeParams.map(Json.Str(_))),
      "constructors" -> Json.Arr(d.constructors.map(c => Json.obj(
        "name" -> Json.Str(if (c.name == "Mk") LocalNames.readable(d.name) else c.name),
        "fields" -> Json.Arr(c.fields.map((n, t) => Json.obj("name" -> Json.Str(n), "type" -> Json.Str(show(t))))))))))
    )).compact

  /** The variable `taut_debug_types`. On macOS, dsymutil drops types that no variable mentions,
    * so its type mentions all of them. */
  val table: Int = count
  count += 1

  def footer: String = {
    val types = reachable.map(t => s"!${typedef(t)}").mkString(", ")
    val all = node(s"!DIDerivedType(tag: DW_TAG_pointer_type, baseType: !${node(s"!DISubroutineType(types: !${node(s"!{null, $types}")})")}, size: 64)")
    val variable = add(s"distinct !DIGlobalVariable(name: \"taut_debug_types\", scope: !$unit, file: !${file(source)}, type: !$all, " +
      "isLocal: false, isDefinition: true)")
    nodes ++= s"!$table = !DIGlobalVariableExpression(var: !$variable, expr: !DIExpression())\n"
    nodes ++= s"!$globals = !{!$table}\n"
    nodes ++= s"!$retained = !{$types}\n"
    s"!llvm.dbg.cu = !{!$unit}\n!llvm.module.flags = !{${flags.map(f => s"!$f").mkString(", ")}}\n$nodes"
  }
}

object LlvmDebug {
  /** Marks a place whose value was moved out. No constructor or integer has this pattern
    * in a variable of a data type, and the runtime frees it like any other word. */
  val Moved = "-9223372036854775807"

  private def fill(t: ExtractedType, names: Map[String, ExtractedType]): ExtractedType = t match {
    case TVar(n) => names.getOrElse(n, t)
    case TInd(n, args) => TInd(n, args.map(fill(_, names)))
    case TFun(a, b) => TFun(fill(a, names), fill(b, names))
    case _ => t
  }

  private def size(t: ExtractedType): Int = t match {
    case TInd(_, args) => 1 + args.map(size).sum
    case TFun(a, b) => 1 + size(a) + size(b)
    case _ => 1
  }

  def show(t: ExtractedType): String = t match {
    case TUnit => "Unit"
    case TZ => "BigInt"
    case TString => "String"
    case TVar(n) => n
    case TAny => "?"
    case TInd(n, Nil) => LocalNames.readable(n)
    case TInd(n, args) => LocalNames.readable(n) + args.map(show).mkString("[", ", ", "]")
    case TFun(a: TFun, b) => s"(${show(a)}) => ${show(b)}"
    case TFun(a, b) => s"${show(a)} => ${show(b)}"
  }
}
