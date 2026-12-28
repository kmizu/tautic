package tautic.elab

import tautic.kernel.*

/**
 * Which axioms a strict check accepts.
 * `classical` accepts the three axioms of `stdlib/Classical.taut`, by their statement and not only by their name.
 */
object AxiomPolicy {
  /** The axioms of `env` that a strict check rejects, and the properties that were not proved in this run. */
  def rejected(env: KernelEnv, strict: Boolean, classical: Boolean): List[String] =
    if (!strict) Nil else tautic.syntax.LocalNames.shown(env.allAxiomsUsed.filterNot(classical && isClassical(env, _))) ++ env.recalled.map(tautic.syntax.LocalNames.readable(_))

  private val statements = Map(
    "funext" -> 
      "(A: Type) => (B: Type) => (f: A => B) => (g: A => B) => ((x: A) => f(x) === g(x)) => f === g",
    "propext" -> 
      "(P: Prop) => (Q: Prop) => (P => Q) => (Q => P) => P === Q",
    "choice" -> 
      "(A: Type) => (P: A => Prop) => Exists(A, (x: A) => P(x)) => Subset(A, (x: A) => P(x))")

  /** The constructors of the types that the statements mention. */
  private val constructors = Map(
    "Eq" -> 
      "(A: Type) => A => A => Prop; Refl: (A: Type) => (left: A) => left === left",
    "Exists" -> 
      "(Domain: Type) => (Domain => Prop) => Prop; Intro: (Domain: Type) => (Predicate: Domain => Prop) => (witness: Domain) => Predicate(witness) => Exists(Domain, Predicate)",
    "Subset" -> 
      "(Domain: Type) => (Domain => Prop) => Type; Mk: (Domain: Type) => (Predicate: Domain => Prop) => (value: Domain) => Predicate(value) => Subset(Domain, Predicate)")

  def isClassical(env: KernelEnv, name: String): Boolean =
    statements.get(name).exists(expected => env.axioms.get(name).exists(a => Pretty.show(a.ty) == expected)) &&
      constructors.forall { case (family, expected) => env.inductives.get(family).exists(shape(_) == expected) }

  private def shape(family: IndEntry): String =
    (Pretty.show(family.fullType) :: family.constructors.map(c => s"${c.name}: ${Pretty.show(family.ctorType(c))}")).mkString("; ")
}
