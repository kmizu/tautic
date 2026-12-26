package tautic.elab

import scala.scalajs.js
import scala.deriving.Mirror
import scala.compiletime.{erasedValue, summonInline}
import tautic.kernel.*

// Build-private wire format. Only the static image shipped with this exact
// compiler is trusted. No codecs for editor state, callbacks or proof traces.
private[tautic] object LibraryImage {
  private type Row = js.Array[js.Any]
  private trait Codec[A] {
    def put(a: A): js.Any
    def get(x: js.Any): A
  }
  private def codec[A](write: A => js.Any, read: js.Any => A): Codec[A] = new Codec[A] {
    def put(a: A) = write(a)
    def get(x: js.Any) = read(x)
  }
  private given Codec[String] = codec(x => x, _.asInstanceOf[String])
  private given Codec[Int] = codec(x => x, _.asInstanceOf[Int])
  private given Codec[Boolean] = codec(x => x, _.asInstanceOf[Boolean])
  private given Codec[BigInt] = codec(_.toString, x => BigInt(x.asInstanceOf[String]))
  private given [A](using c: => Codec[A]): Codec[List[A]] = codec(
    xs => { val row = js.Array[js.Any](); xs.foreach(x => row.push(c.put(x))); row },
    x => x.asInstanceOf[Row].iterator.map(c.get).toList)
  private given [A](using c: Codec[List[A]]): Codec[Set[A]] =
    codec(xs => c.put(xs.toList), x => c.get(x).toSet)
  private given [A](using c: Codec[List[A]]): Codec[Option[A]] =
    codec(xs => c.put(xs.toList), x => c.get(x).headOption)
  private given [A](using c: Codec[List[(String, A)]]): Codec[Map[String, A]] =
    codec(xs => c.put(xs.toList), x => c.get(x).toMap)

  private inline def fields[T <: Tuple]: List[Codec[Any]] = inline erasedValue[T] match {
    case _: EmptyTuple => Nil
    case _: (a *: rest) => summonInline[Codec[a]].asInstanceOf[Codec[Any]] :: fields[rest]
  }
  private inline given derived[A](using m: Mirror.Of[A]): Codec[A] = {
    lazy val parts = fields[m.MirroredElemTypes].toArray
    inline m match {
      case p: Mirror.ProductOf[A] => codec(
        a => {
          val row = js.Array[js.Any]()
          val obj = a.asInstanceOf[Product]
          parts.indices.foreach(i => row.push(parts(i).put(obj.productElement(i))))
          row
        },
        x => {
          val row = x.asInstanceOf[Row]
          p.fromProduct(Tuple.fromArray(parts.indices.map(i => parts(i).get(row(i))).toArray))
        })
      case s: Mirror.SumOf[A] => codec(
        a => { val i = s.ordinal(a); js.Array[js.Any](i, parts(i).put(a)) },
        x => { val row = x.asInstanceOf[Row]; parts(row(0).asInstanceOf[Int]).get(row(1)).asInstanceOf[A] })
    }
  }
  // Terms share most of their parts. Written out as trees, some proofs would not fit in memory.
  private given term: Codec[Term] = shared(derived[Term])
  // Both maps compare by reference and live for one image only.
  private val written = js.Map[Any, js.Any]()
  private val known = js.Map[js.Any, Any]()
  private def shared[A](whole: Codec[A]): Codec[A] = {
    codec(a => written.getOrElseUpdate(a, whole.put(a)), x => known.getOrElseUpdate(x, whole.get(x)).asInstanceOf[A])
  }
  private given mode: Codec[Ownership.Mode] = derived[Ownership.Mode]

  private case class Image(kernel: KernelEnv, implicits: Map[String,Int],
    ctors: Map[String,List[(String,String)]], records: Map[String,List[String]],
    simp: List[String], hints: List[String], traits: Set[String], givens: List[String], wf: List[String], excluded: Set[String],
    loaded: Set[String], pre: Map[String,Int], post: Map[String,List[String]],
    ownership: Map[String,Ownership.Contract], consuming: Map[String,List[Boolean]])
  private val format = derived[Image]

  def write(e: ElabEnv): js.Any = {
    require(e.holes.isEmpty && AxiomPolicy.rejected(e.kernelEnv, strict = true, classical = true).isEmpty)
    require(e.wfContext.isEmpty && e.localRecursiveNames.isEmpty && e.directives.isEmpty)
    written.clear()
    val data = format.put(Image(e.kernelEnv, e.implicitParamCounts, e.shortConstructors, e.recordFields,
      e.simpRules, e.hintRules, e.traits, e.givens, e.wfHints, e.noExtractNames, e.loadedModules,
      e.contractPreconditions, e.contractPostconditions, e.ownership, e.consuming))
    written.clear()
    data
  }
  def read(data: js.Any, base: ElabEnv): ElabEnv = {
    known.clear()
    val i = format.get(data)
    known.clear()
    base.copy(kernelEnv = i.kernel, implicitParamCounts = i.implicits, shortConstructors = i.ctors,
      recordFields = i.records, simpRules = i.simp, hintRules = i.hints, traits = i.traits, givens = i.givens, wfHints = i.wf,
      noExtractNames = i.excluded, loadedModules = base.loadedModules ++ i.loaded,
      contractPreconditions = i.pre, contractPostconditions = i.post,
      ownership = i.ownership, consuming = i.consuming)
  }
}
