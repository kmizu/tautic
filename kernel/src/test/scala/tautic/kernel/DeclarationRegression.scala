package tautic.kernel

/** Inputs shared by the kernel regression and the Lean reduction theorems. */
private[kernel] object DeclarationRegression {
  import Term.*
  private val zero = Sort.Type(0)
  val bit = Ind("Bit")
  val t = Ctor("Bit", "T")
  val f = Ctor("Bit", "F")
  val i = Ind("I")
  def transport(ctor: String, sort: Term, yes: Term, no: Term, witness: Term): Term = {
    val x = App(Ctor("I", ctor), t)
    val y = App(Ctor("I", ctor), f)
    def family(z: Term): Term = Match("I", Nil, Lam("_", i, sort), z,
      List("C","D").map { name =>
        val branch = if (name == ctor) Match("Bit", Nil, Lam("_",bit,sort), Var(0),
          List(MatchBranch("T",Nil,yes), MatchBranch("F",Nil,no))) else no
        MatchBranch(name,List("b"),branch)
      })
    def equality(u: Term) = apps(Ind("Eq"), List(i,x,u))
    val motive = Lam("y",i,Lam("h",equality(Var(0)), family(Var(1))))
    Let("h", equality(y), apps(Ctor("Eq","Refl"),List(i,x)),
      Match("Eq",List(i,x),motive,Var(0),List(MatchBranch("Refl",Nil,Term.shift(witness,1)))))
  }
  val bogus = transport("C",USort(Sort.Type(1)),USort(zero),USort(Sort.Prop),bit)
  val declaration = IndEntry("I",Nil,Nil,zero,List(
    CtorEntry("C",List(Binder("b",bit)),Nil,List(true)),
    CtorEntry("D",List(Binder("b",bogus)),Nil)))
  val empty = Ind("False")
  val proof = transport("D",USort(Sort.Prop),Pi("p",empty,empty),empty,Lam("p",empty,Var(0)))
  val arr = Pi("x",bit,bit)
  val delta = Lam("x",bit,App(transport("D",USort(zero),bit,arr,Var(0)),Var(0)))
  val loop = App(delta,transport("D",USort(zero),arr,bit,delta))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name,term) <- List("bogus" -> bogus, "absurd" -> proof, "loop" -> loop)) {
      out.append(s"def $name : Kernel.Term := ${LeanRaw.encode(term)}\n")
      out.append(s"theorem ${name}_exact : $name = Old.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}
