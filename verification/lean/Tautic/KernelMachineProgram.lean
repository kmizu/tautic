import Tautic.KernelMachineCorrect
import Tautic.KernelBranchProgram

namespace Tautic.Dependent.Link.Inductive.Branches
open Kernel Kernel.Term Source
variable {r : Rules} {M : Interpretation r} {ds : List Description} {C L : Context}
  {t a m x : Term} {xs ps : Terms} {n k : Nat} {us : List Family}

variable {zs : Terms} {str : StrOp → List Input → Option Output}
  {defs : List Decl} {b y : Term}

def computation (us : List Family) (str) (defs : List Decl) :=
  Source.rules (Graded.registry us) str defs

theorem compatible (p : program n us zs defs t a) (h : Join.Reflexive str) :
    Join.Coherent (computation us str defs) := by
  have lib : prepare defs := by
    simp only [program] at p
    cases e : prepareAll n us zs (t :: a :: defs.flatMap (fun d => [d.ty,d.value.body])) with
    | none => simp [e] at p
    | some L =>
      rw [e,Option.any_some] at p
      rcases Bool.or_eq_true_iff.mp p with w | w
      · exact (Bool.and_eq_true_iff.mp w).1
      · simp only [unfolded,Bool.and_eq_true] at w; exact w.1.1
  exact Join.coherent ((Graded.registry us).stable (eager (library defs))
    (fun x => (safe_library lib).closed_body x) str) h

def normalized (str) (p : program n us zs defs t a) :=
  Machine.nf (total (str := str) p).2.2.2.1

theorem normal (p : program n us zs defs t a) :
    Steps (computation us str defs) t (normalized str p) ∧
    Join.Normal (computation us str defs) (normalized str p) :=
  Machine.correct _

theorem canonical (p : program n us zs defs t a) (h : Join.Reflexive str)
    (s : Steps (computation us str defs) t y) (nf : Join.Normal (computation us str defs) y) :
    normalized str p = y :=
  Machine.canonical (compatible p h) _ s nf

def equal (str) (p : program n us zs defs t a) (q : program k us zs defs x b) :=
  normalized str p == normalized str q

theorem decides (h : Join.Reflexive str) (p : program n us zs defs t a)
    (q : program k us zs defs x b) :
    equal str p q ↔ Join.Convertible (computation us str defs) t x :=
  Machine.decides (compatible p h) _ _

end Tautic.Dependent.Link.Inductive.Branches
