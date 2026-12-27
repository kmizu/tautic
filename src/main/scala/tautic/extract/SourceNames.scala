package tautic.extract

import tautic.syntax.LocalNames

/** Gives generated source code and the exports of WebAssembly the names that the program wrote.
  *
  * The compiler tells a project's `length` from the one of the standard library. Where the code
  * contains only one of them, it is called `length`. Otherwise the project's is `length_own`.
  */
private[tautic] object SourceNames {
  import ExtractedExpr.*
  import ExtractedType.*

  def plain(module: ExtractedModule): ExtractedModule = {
    val names = module.dataDecls.map(_.name) ++ module.defDecls.map(_.name)
    if (!names.exists(LocalNames.isOwned)) module
    else {
      val taken = scala.collection.mutable.Set.from(names)
      val renamed = names.filter(LocalNames.isOwned).map { n =>
        val written = LocalNames.written(n)
        val free = Iterator(written, written + "_own").concat(Iterator.from(2).map(i => s"${written}_own$i")).find(taken.add).get
        n -> free
      }.toMap
      rename(module, n => renamed.getOrElse(n, n))
    }
  }

  private def rename(module: ExtractedModule, to: String => String): ExtractedModule = {
    def ty(t: ExtractedType): ExtractedType = t match {
      case TInd(n, args) => TInd(to(n), args.map(ty))
      case TFun(a, b) => TFun(ty(a), ty(b))
      case TUnit | TZ | TString | TVar(_) | TAny => t
    }
    def expr(e: ExtractedExpr): ExtractedExpr = e match {
      case EConst(n, args) => EConst(to(n), args.map(ty))
      case ECtor(ind, c, types, args) => ECtor(to(ind), c, types.map(ty), args.map(expr))
      case EMatch(ind, value, branches) => EMatch(to(ind), expr(value), branches.map((c, vs, b) => (c, vs, expr(b))))
      case ELam(p, t, body) => ELam(p, ty(t), expr(body))
      case EApp(f, a) => EApp(expr(f), expr(a))
      case ELet(n, value, body) => ELet(n, expr(value), expr(body))
      case EZOp(op, args) => EZOp(op, args.map(expr))
      case EStrOp(op, args) => EStrOp(op, args.map(expr))
      case EUnit | EZLit(_) | EStrLit(_) | EVar(_) | EUnreachable(_) => e
    }
    module.copy(
      dataDecls = module.dataDecls.map(d => d.copy(name = to(d.name),
        constructors = d.constructors.map(c => c.copy(fields = c.fields.map((n, t) => (n, ty(t))))))),
      defDecls = module.defDecls.map(d => d.copy(name = to(d.name), valueParams = d.valueParams.map((n, t) => (n, ty(t))),
        returnType = ty(d.returnType), body = expr(d.body))))
  }
}
