import Tautic.KernelGrade

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}

def Env (P : Run r ds D) (U : Bound r (D.spec P.base)) (Γ : List Ty) (σ : Kernel.Sub) :=
  ∀ i a, Γ[i]? = some a → (interp P U a).mem (σ i)

def Real (P : Run r ds D) (U : Bound r (D.spec P.base)) (Γ : List Ty) (t : Term) (a : Ty) :=
  ∀ σ, Env P U Γ σ → (interp P U a).mem (subst σ t)

theorem Env.shift (h : Env P U Γ σ) (q : (interp P U a).mem x) :
    Env P U (a::Γ) (Model.push σ x) := by
  intro i b e
  cases i with
  | zero => cases e; exact q
  | succ i => exact h i b e

theorem reversed {i : Nat} (q : Args r (as.map (interp P U)) xs) (e : as.reverse[i]? = some a) :
    ∃ x, xs.reverse[i]? = some x ∧ (interp P U a).mem x := by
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

theorem Env.extend (h : Env P U Γ σ) (q : Args r (as.map (interp P U)) xs) :
    Env P U (as.reverse ++ Γ) (Sized.fill σ xs) := by
  intro i a e
  have l : xs.length = as.length := by simpa using q.length
  rw [Sized.fill_at]
  by_cases k : i < as.reverse.length
  · rw [List.getElem?_append_left k] at e
    obtain ⟨x,g,v⟩ := reversed q e
    rw [g]
    exact v
  · rw [List.getElem?_append_right (Nat.le_of_not_gt k),List.length_reverse] at e
    rw [List.getElem?_eq_none (by simp [l]; simpa using k),l]
    exact h _ _ e

theorem Real.instantiate (p : Real P U (as.reverse ++ Γ) t a) (h : Env P U Γ σ)
    (q : Args r (as.map (interp P U)) xs) :
    (interp P U a).mem (subst (replace xs) (subst (lift as.length σ) t)) := by
  have l : xs.length = as.length := by simpa using q.length
  rw [← l,Kernel.ss]
  exact p _ (h.extend q)

theorem args_probe (P : Run r ds D) (U : Bound r (D.spec P.base)) (as : List Ty) :
    Args r (as.map (interp P U)) (List.replicate as.length (var 0)) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons (Candidate.variable_mem (interp P U a) 0) ih

theorem Real.under (ok : Stable r) (p : Real P U (as.reverse ++ Γ) t a) (h : Env P U Γ σ) :
    SN r (subst (lift as.length σ) t) :=
  sn_of_sub ok _ ((interp P U a).sn (p.instantiate h (args_probe P U as)))


def annot (Γ : List Ty) (t : Term) := scopedAt Γ.length t && simple t

theorem Env.normal (h : Env P U Γ σ) (a : annot Γ t) : SN r (subst σ t) := by
  obtain ⟨c,p⟩ := Bool.and_eq_true_iff.mp a
  let τ := fun i => if i < Γ.length then σ i else var i
  rw [sub_agrees _ (τ := τ) ((scopedAt_iff _ _).mp c) (by intro i q; simp [τ,q])]
  apply P.annotations _ p
  intro i
  unfold τ
  split
  · rename_i m
    exact Candidate.sn _ (h _ _ (List.getElem?_eq_getElem m))
  · exact var_sn _

theorem Real.subtype (p : Real P U Γ t a) (k : a.le b) : Real P U Γ t b :=
  fun σ e => Graded.subtype (P := P) (U := U) (rev := false) k _ (p σ e)

theorem Real.lam (h : annot Γ m) (p : Real P U (a::Γ) t b) :
    Real P U Γ (Kernel.lam m t) (.arr a b) := by
  intro σ e
  rw [sub_lam]
  intro y k
  apply Candidate.beta _ P.stable (e.normal h) ((interp P U a).sn k)
  rw [Model.inst_lift]
  exact p _ (e.shift k)

theorem Real.app (p : Real P U Γ t (.arr a b)) (q : Real P U Γ x a) :
    Real P U Γ (Kernel.app t x) b := by
  intro σ h
  rw [sub_app]
  exact p _ h _ (q _ h)

theorem Real.letE (d : annot Γ m) (q : Real P U Γ x a) (p : Real P U (a::Γ) t b) :
    Real P U Γ (Kernel.letE m x t) b := by
  intro σ h
  rw [sub_let]
  apply Candidate.zeta _ P.stable (h.normal d) ((interp P U a).sn (q _ h))
  rw [Model.inst_lift]
  exact p _ (h.shift (q _ h))

end Tautic.Dependent.Link.Inductive.Graded
