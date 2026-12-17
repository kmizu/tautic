import Tautic.KernelFields
import Tautic.KernelTranslate

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty}

def Env (U : Bound r d) (Γ : List Ty) (σ : Sub) :=
  ∀ i a, Γ[i]? = some a → (interp U a).mem (σ i)

def Real (U : Bound r d) (Γ : List Ty) (t : Term) (a : Ty) :=
  ∀ σ, Env U Γ σ → (interp U a).mem (subst σ t)

theorem Env.shift (h : Env U Γ σ) (q : (interp U a).mem x) :
    Env U (a::Γ) (Model.push σ x) := by
  intro i b e
  cases i with
  | zero => cases e; exact q
  | succ i => exact h i b e

theorem reversed {i : Nat} (q : Args r (as.map (interp U)) xs) (e : as.reverse[i]? = some a) :
    ∃ x, xs.reverse[i]? = some x ∧ (interp U a).mem x := by
  have l : xs.length = as.length := by simpa using q.length
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp e
  simp only [List.length_reverse] at lt
  rw [List.getElem_reverse] at e
  have k : i < xs.reverse.length := by simpa [l] using lt
  have g := List.getElem?_eq_getElem k
  generalize eq : xs.reverse[i] = y at g
  rw [List.getElem_reverse] at eq
  obtain ⟨c,p,h⟩ := q.select (x := y) ((List.getElem?_eq_getElem _).trans (congrArg some eq))
  rw [List.getElem?_map,l,List.getElem?_eq_getElem (by omega),e] at p
  cases p
  exact ⟨_,g,h⟩

def fill (σ : Sub) (xs : Terms) := subst (replace xs) ∘ lift xs.length σ

theorem fill_at (σ xs) (i : Nat) :
    fill σ xs i = xs.reverse[i]?.getD (σ (i-xs.length)) := by
  by_cases h : i < xs.length
  · have k := List.getElem?_eq_getElem (show i < xs.reverse.length by simpa)
    change subst _ (lift _ _ _) = _
    rw [lift,if_pos h]
    change replace xs i = _
    simp [replace,k]
  · simp only [fill,Function.comp_apply,lift,if_neg h,replace_shift]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem Env.extend (h : Env U Γ σ) (q : Args r (as.map (interp U)) xs) :
    Env U (as.reverse ++ Γ) (fill σ xs) := by
  intro i a e
  have l : xs.length = as.length := by simpa using q.length
  rw [fill_at]
  by_cases k : i < as.reverse.length
  · rw [List.getElem?_append_left k] at e
    obtain ⟨x,g,v⟩ := reversed q e
    rw [g]
    exact v
  · rw [List.getElem?_append_right (Nat.le_of_not_gt k),List.length_reverse] at e
    rw [List.getElem?_eq_none (by simp [l]; simpa using k),l]
    exact h _ _ e

theorem Real.instantiate (p : Real U (as.reverse ++ Γ) t a) (h : Env U Γ σ)
    (q : Args r (as.map (interp U)) xs) :
    (interp U a).mem (subst (replace xs) (subst (lift as.length σ) t)) := by
  have l : xs.length = as.length := by simpa using q.length
  rw [← l,ss]
  exact p _ (h.extend q)

theorem args_probe (U : Bound r d) (as : List Ty) :
    Args r (as.map (interp U)) (List.replicate as.length (var 0)) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons (Candidate.variable_mem (interp U a) 0) ih

theorem Real.under (ok : Stable r) (p : Real U (as.reverse ++ Γ) t a) (h : Env U Γ σ) :
    SN r (subst (lift as.length σ) t) :=
  sn_of_sub ok _ ((interp U a).sn (p.instantiate h (args_probe U as)))

end Tautic.Kernel.Sized
