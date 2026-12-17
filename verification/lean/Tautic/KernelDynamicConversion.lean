import Tautic.KernelIndexExpansion
import Tautic.KernelDynamicCheck

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

open Kernel.Reduce
variable {D : Kernel.Family} {ds : List Decl}
  {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}


def computation (D : Kernel.Family) (str) (ds : List Decl) :=
  (database D).rules (Kernel.visible (library ds)) str

def expandIndices (r : Rules) (n : Nat) (src dst : Term) :=
  widen (discover r n n src) dst

theorem expansion (p : prepare ds) (src dst : Term) :
    Kernel.Steps (rules (database D) str ds)
      (expandIndices (computation D str ds) n src dst) dst := by
  have h := widen_steps (discover_valid (computation D str ds) n n src) dst
  suffices ∀ {u v}, Kernel.Steps (computation D str ds) u v →
      Kernel.Steps (rules (database D) str ds) u v from this h
  intro u v q
  induction q with
  | refl => exact .refl
  | tail _ m ih =>
    exact .tail ih (Kernel.delta_refinement (r := rules (database D) str ds)
      (δ := Kernel.visible (library ds)) (ε := Kernel.eager (library ds))
      (fun e => (safe_library p).simulate e) m)

theorem preserve_bot (r : Rules) (n : Nat) (src : Term) :
    expandIndices r n src bot = bot := fixed (discover_valid _ _ _ _) _

-- Both directions are useful. Neither side is replaced by a computed
-- normal form before checking: the original terms are reducts of the
-- fully checked inputs, even in dead branches and binder annotations.
def convert (str) (n : Nat) (D : Kernel.Family) (ds : List Decl) (t a : Term) :=
  let r := computation D str ds
  prepare ds && (check n D ds t a ||
    check n D ds t (expandIndices r n t a) ||
    check n D ds (expandIndices r n a t) a)

theorem convert_sound (p : convert str n D ds t a) :
    let r := rules (database D) str ds
    SafeFamily r D ∧ (∀ d ∈ ds, Total r d) ∧ SN r t ∧ SN r a ∧ a ≠ bot := by
  simp only [convert,Bool.and_eq_true,Bool.or_eq_true] at p
  obtain ⟨lib,h⟩ := p
  rcases h with (h | h) | h
  · obtain ⟨d,defs,x,y,no,_⟩ := sound (str := str) h
    exact ⟨d,defs,x,y,no⟩
  · obtain ⟨d,defs,x,y,no,_⟩ := sound (str := str) h
    refine ⟨d,defs,x,Kernel.sn_steps y (expansion lib t a),?_⟩
    rintro rfl
    exact no (preserve_bot _ _ _)
  · obtain ⟨d,defs,x,y,no,_⟩ := sound (str := str) h
    exact ⟨d,defs,Kernel.sn_steps x (expansion lib a t),y,no⟩

theorem convert_consistent (str n D ds t) : convert str n D ds t bot = false := by
  cases h : convert str n D ds t bot with
  | false => rfl
  | true => exact False.elim ((convert_sound h).2.2.2.2 rfl)

def nf (p : convert str n D ds t a) : Term :=
  normalize (rules (database D) str ds) t (convert_sound p).2.2.1

theorem nf_correct (p : convert str n D ds t a) :
    let r := rules (database D) str ds
    Kernel.Steps r t (nf p) ∧ (∀ u, ¬ Kernel.Step r (nf p) u) ∧
      ∃ k, ∀ m ≥ k, (run r m t).val = nf p :=
  normal_form (convert_sound p).2.2.1

end Dynamic


end Tautic.Dependent.Link.Source
