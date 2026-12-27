package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import scala.collection.mutable
import tautic.extract.{ExtractedExpr, ExtractedModule, SourceNames}
import tautic.extract.ExtractedExpr.*

/** WebAssembly reference-types ABI. All source values are externref. Only
  * constructor tests return i32 for Wasm's structured conditional branches.
  */
private[tautic] object WasmEmitter {
  private val Ref = 0x6f
  private val I32 = 0x7f
  private type Bytes = Vector[Int]
  private def uint(n: Int): Bytes =
    if (n < 128) Vector(n) else ((n & 127) | 128) +: uint(n >>> 7)
  private def sized(bytes: Bytes): Bytes = uint(bytes.size) ++ bytes
  private def name(s: String): Bytes = sized(s.getBytes(UTF_8).toVector.map(_ & 255))
  private def section(id: Int, entries: Vector[Bytes]): Bytes =
    id +: sized(uint(entries.size) ++ entries.flatten)

  private case class Function(label: String, params: List[String], body: ExtractedExpr)
  private case class Signature(arity: Int, result: Int = Ref) {
    def bytes: Bytes = Vector(0x60) ++ uint(arity) ++ Vector.fill(arity)(Ref) ++ Vector(1, result)
  }

  def emit(extracted: ExtractedModule): Array[Byte] = {
    val module = SourceNames.plain(extracted)
    val functions = mutable.ArrayBuffer.from(module.defDecls.map(d =>
      Function(d.name, d.valueParams.map(_._1), d.body)))
    val indices = functions.zipWithIndex.map((f, i) => f.label -> i).toMap
    val imports = mutable.LinkedHashMap.empty[(String, Signature), Int]
    val bodies = mutable.ArrayBuffer.empty[() => Bytes]

    def compile(fn: Function): () => Bytes = {
      // Direct calls need the final import count. Assemble their indices after
      // discovering all lifted lambdas and imports.
      val code = mutable.ArrayBuffer.empty[() => Bytes]
      def put(bytes: Bytes): Unit = code += (() => bytes)
      def direct(index: Int): Unit = code += (() => 0x10 +: uint(imports.size + index))
      def host(key: String, arity: Int, result: Int = Ref): Unit = {
        val index = imports.getOrElseUpdate((key, Signature(arity, result)), imports.size)
        put(0x10 +: uint(index))
      }
      var locals = 0
      def save(): Int = {
        val i = fn.params.size + locals
        locals += 1
        put(0x21 +: uint(i))
        i
      }
      def get(i: Int): Unit = put(0x20 +: uint(i))
      def expr(e: ExtractedExpr, env: Map[String, Int]): Unit = {
        def args(key: String, xs: List[ExtractedExpr]): Unit = {
          xs.foreach(expr(_, env))
          host(key, xs.length)
        }
        e match {
          case EUnit => put(Vector(0xd0, Ref))
          case EZLit(n) => host(s"int:$n", 0)
          case EStrLit(s) => host(s"text:$s", 0)
          case EZOp(op, xs) => args(s"z:$op", xs)
          case EStrOp(op, xs) => args(s"s:$op", xs)
          case EUnreachable(_) => put(Vector(0x00))
          case EVar(n) => get(env(n))
          case ECtor(ind, tag, _, xs) => args(s"ctor:$ind:$tag", xs)
          case ELet(n, value, body) =>
            expr(value, env)
            expr(body, env.updated(n, save()))
          case ELam(param, _, body) =>
            val captured = RuntimeExpr.freeVars(body, Set(param)).map(n => (n, env(n)))
            val label = s"#lambda${functions.size}"
            functions += Function(label, captured.map(_._1) :+ param, body)
            captured.foreach((_, i) => get(i))
            host(s"closure:$label", captured.size)
          case EConst(_, _) | EApp(_, _) =>
            val (head, xs) = RuntimeExpr.splitApps(e)
            val rest = head match {
              case EConst(n, _) =>
                val i = indices.getOrElse(n, throw new IllegalArgumentException(s"Unresolved Wasm function: $n"))
                val count = functions(i).params.size
                val (supplied, extra) = xs.splitAt(count)
                supplied.foreach(expr(_, env))
                if (supplied.size == count) direct(i)
                else host(s"closure:$n", supplied.size)
                extra
              case other =>
                expr(other, env)
                xs
            }
            rest.foreach { x =>
              expr(x, env)
              host("apply", 2)
            }
          case EMatch(_, scrutinee, branches) =>
            expr(scrutinee, env)
            val value = save()
            branches.foreach { case (tag, fields, body) =>
              get(value)
              host(s"is:$tag", 1, I32)
              put(Vector(0x04, Ref)) // if (result externref)
              val bindings = fields.zipWithIndex.collect { case (n, i) if n != "_" =>
                get(value)
                host(s"field:$i", 1)
                n -> save()
              }
              expr(body, env ++ bindings)
              put(Vector(0x05)) // else
            }
            put(Vector(0x00) ++ Vector.fill(branches.size)(0x0b))
        }
      }
      expr(fn.body, fn.params.zipWithIndex.toMap)
      val decls = if (locals == 0) Vector(0) else Vector(1) ++ uint(locals) :+ Ref
      () => sized(decls ++ code.iterator.flatMap(_()).toVector :+ 0x0b)
    }

    while (bodies.size < functions.size) bodies += compile(functions(bodies.size))
    val imported = imports.keys.toVector
    val defined = functions.toVector.map(f => Signature(f.params.size))
    val types = (imported.map(_._2) ++ defined).distinct
    val ids = types.zipWithIndex.toMap
    val bytes = Vector(0, 97, 115, 109, 1, 0, 0, 0) ++
      section(1, types.map(_.bytes)) ++
      section(2, imported.map((key, sig) => name("tautic") ++ name(key) ++ Vector(0) ++ uint(ids(sig)))) ++
      section(3, defined.map(sig => uint(ids(sig)))) ++
      section(7, functions.toVector.zipWithIndex.map((f, i) => name(f.label) ++ Vector(0) ++ uint(imports.size + i))) ++
      section(10, bodies.toVector.map(_()))
    bytes.map(_.toByte).toArray
  }
}
