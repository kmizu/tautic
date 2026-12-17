import Tautic.KernelDynamicProgram
import Tautic.KernelSizedFamily

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

variable {D : Kernel.Family} {ds : List Decl}
  {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

def check (n : Nat) (D : Kernel.Family) (ds : List Decl) (t a : Term) :=
  (schema n D).any fun S => accept S n ds t a

theorem sound (p : check n D ds t a) :
    let r := rules (database D) str ds
    SafeFamily r D ∧ (∀ d ∈ ds, Total r d) ∧ SN r t ∧ SN r a ∧ a ≠ bot ∧
    (∀ x ∈ collect n ds t a, SN r x ∧ inScope 0 x) := by
  unfold check at p
  cases h : schema n D with
  | none => simp [h] at p
  | some S =>
    rw [h,Option.any_some] at p
    exact ⟨family_safe _ h,total (registered h) p⟩

theorem consistent (n D ds t) : check n D ds t bot = false := by
  cases p : check n D ds t bot with
  | false => rfl
  | true => exact False.elim ((sound (str := fun _ _ => none) p).2.2.2.2.1 rfl)

theorem policy (p : check n D ds t a) (ground : Term → Prop) :
    Acc (fun u v => Kernel.PolicyStep (rules (database D) str ds) (library ds) ground v u) t := by
  have lib : prepare ds := by
    unfold check accept at p
    cases e : schema n D with
    | none => simp [e] at p
    | some S =>
      rw [e,Option.any_some] at p
      cases h : imports S n (collect n ds t a) with
      | none => simp [h] at p
      | some K =>
        rw [h,Option.any_some] at p
        rcases Bool.or_eq_true_iff.mp p with q | q
        · exact (Bool.and_eq_true_iff.mp q).1
        · simp only [unfolded,Bool.and_eq_true] at q; exact q.1.1
  exact Kernel.policy_normalization (safe_library lib) ground (sound (str := str) p).2.2.1

end Dynamic


end Tautic.Dependent.Link.Source
