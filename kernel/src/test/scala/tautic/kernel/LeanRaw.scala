package tautic.kernel

/** Exact nameless encodings of kernel fixtures. */
private[kernel] object LeanRaw {
  import Term.*

  def family(d: IndEntry): String = {
    def terms(xs: List[Term]) = xs.map(encode).mkString("[",",","]")
    val cs = d.constructors.map { c =>
      val bits = c.fieldIsProp.mkString("[",",","]")
      s"""⟨"${c.name}",${terms(c.fields.map(_.ty))},${terms(c.resultIndices)},$bits⟩"""
    }.mkString("[",",","]")
    val level = d.sort match {
      case Sort.Prop => ".prop"
      case Sort.Type(i) => s"(.type $i)"
    }
    s"""(⟨"${d.name}",${terms(d.params.map(_.ty))},${terms(d.indices.map(_.ty))},$level,$cs,${d.isSubsingleton}⟩ : Kernel.Family)"""
  }

  // Reject any unhandled tag. These fixtures only use literal names.
  def encode(term: Term): String = term match {
    case USort(Sort.Prop) => "(Kernel.sort .prop)"
    case USort(Sort.Type(n)) => s"(Kernel.sort (.type $n))"
    case StrType => "Kernel.strTy"
    case StrOp(op,args) =>
      val tag = op.toString.head.toLower.toString + op.toString.tail
      s"(Kernel.strOp .$tag ${args.map(encode).mkString("[",",","]")})"
    case ZType => "Kernel.intTy"
    case ZLit(n) => s"(Kernel.intLit ($n))"
    case Var(i) => s"(Kernel.Term.var $i)"
    case Const(f) => s"""(Kernel.const "$f")"""
    case Ind(f) => s"""(Kernel.ind "$f")"""
    case Ctor(f,c) => s"""(Kernel.ctor "$f" "$c")"""
    case Lam(_,a,b) => s"(Kernel.lam ${encode(a)} ${encode(b)})"
    case Pi(_,a,b) => s"(Kernel.pi ${encode(a)} ${encode(b)})"
    case App(fn,x) => s"(Kernel.app ${encode(fn)} ${encode(x)})"
    case Let(_,a,x,b) => s"(Kernel.letE ${encode(a)} ${encode(x)} ${encode(b)})"
    case Match(f,ps,m,s,bs) =>
      val params = ps.map(encode).mkString("[",",","]")
      val branches = bs.map { b =>
        s"""("${b.ctorName}",${b.arity},${encode(b.body)})"""
      }.mkString("[",",","]")
      s"""(Kernel.casesOn "$f" $params ${encode(m)} ${encode(s)} $branches)"""
    case Fix(_,k,a,b) => s"(Kernel.fix $k ${encode(a)} ${encode(b)})"
    case MutualFix(ds,i) =>
      val members = ds.map(d =>
        s"(${d.recArgIdx},${encode(d.ty)},${encode(d.body)})").mkString("[",",","]")
      s"(Kernel.group $members $i)"
    case ZOp(op,args) =>
      val tag = op.toString.head.toLower.toString + op.toString.tail
      s"(Kernel.intOp .$tag ${args.map(encode).mkString("[",",","]")})"
    case ZFarkas(t,ws,as) =>
      def terms(xs: List[ZFarkasTerm]) =
        xs.map(w => s"(${encode(w.hypProof)},(${w.weight}))").mkString("[",",","]")
      s"(Kernel.farkas ${encode(t)} ${terms(ws)} ${terms(as)})"
    case other => sys.error(s"Unhandled regression term $other")
  }
}
