import Tautic.KernelGradeImport

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {fs : List Fn} {f : Fn} {i n : Nat}
open Source
variable {C L : Context} {k : Nat}

variable {M : Interpretation r} {reg : Registry} {δ : String → Option Term}
  {str : StrOp → List Input → Option Output} {zs : Terms} {us : List Family}

variable {defs : List Decl}

def program (n : Nat) (us : List Family) (zs : Terms) (defs : List Decl) (t x : Term) :=
  (prepareAll n us zs).any fun C =>
    Source.verify C.toHeader n defs t x || unfolded C.toHeader n defs t x

-- Neither external type interpretations nor realizability witnesses are inputs.
theorem total (p : program n us zs defs t x) :
    let r := Source.rules (registry us) str defs
    (∀ F ∈ us, Safe r F) ∧ (∀ z ∈ zs, SN r z) ∧ (∀ d ∈ defs, Total r d) ∧
      SN r t ∧ SN r x ∧ x ≠ bot := by
  unfold program at p
  cases e : prepareAll n us zs with
  | none => simp [e] at p
  | some L =>
    rw [e,Option.any_some] at p
    have lib : prepare defs := by
      rcases Bool.or_eq_true_iff.mp p with h | h
      · exact (Bool.and_eq_true_iff.mp h).1
      · simp only [unfolded,Bool.and_eq_true] at h; exact h.1.1
    have ok := (registry us).stable (eager (library defs))
      (fun x => (safe_library lib).closed_body x) str
    obtain ⟨h,a,b⟩ := prepared ok e
    refine ⟨a,b,?_⟩
    rcases Bool.or_eq_true_iff.mp p with v | v
    · exact Source.verified (fun _ => h) v
    · exact expanded (fun stable => (prepared stable e).1) v

theorem consistent (n us zs defs t) : program n us zs defs t bot = false := by
  cases h : program n us zs defs t bot with
  | false => rfl
  | true => exact False.elim ((total (str := fun _ _ => none) h).2.2.2.2.2 rfl)

end Tautic.Dependent.Link.Inductive.Graded
