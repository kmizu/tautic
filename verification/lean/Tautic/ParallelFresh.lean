import Tautic.ParallelConversion

namespace Tautic.Dependent.Parallel
open Tm

variable {a b c d f g t u x y : Tm}

theorem wk_inj (h : wk a = wk b) : a = b := by
  rw [← cancel a label, ← cancel b label, h]

theorem ren_identity (t : Tm) : ren id t = t := by
  have h : liftR id = id := by funext i; cases i <;> rfl
  induction t <;> simp [ren, *]

-- Agreement on the free variables of the source persists under reduction.
theorem Par.agree (p : Par t u) (ρ τ : Ren) (e : ren ρ t = ren τ t) :
    ren ρ u = ren τ u := by
  induction p generalizing ρ τ with
  | var | sort => exact e
  | lam _ i =>
    simp only [ren, Tm.lam.injEq] at e
    exact congrArg (Tm.lam label) (i _ _ e.2)
  | pi _ _ i j =>
    simp only [ren, Tm.pi.injEq] at e ⊢
    exact ⟨i _ _ e.1, j _ _ e.2⟩
  | app _ _ i j =>
    simp only [ren, Tm.app.injEq] at e ⊢
    exact ⟨i _ _ e.1, j _ _ e.2⟩
  | beta _ _ i j =>
    simp only [ren, Tm.lam.injEq, Tm.app.injEq] at e
    rw [ren_inst, ren_inst, i _ _ e.1.2, j _ _ e.2]
  | eta _ i =>
    simp only [ren, ren_wk, Tm.lam.injEq, Tm.app.injEq] at e
    exact i _ _ (wk_inj e.2.1)

theorem Par.unshift (p : Par (wk a) b) : ∃ c, b = wk c ∧ Par a c := by
  refine ⟨ren Nat.pred b, ?_, ?_⟩
  · rw [wk, rr]
    conv => lhs; rw [← ren_identity b]
    apply p.agree
    rw [wk, rr, rr]
    rfl
  · have h := p.rename Nat.pred
    rw [wk, rr, show Nat.pred ∘ Nat.succ = id from rfl, ren_identity] at h
    exact h

theorem undo_push (b) : inst (ren (liftR Nat.succ) b) (var 0) = b := by
  rw [inst, sr]
  have h : single (var 0) ∘ liftR Nat.succ = var := by funext i; cases i <;> rfl
  rw [h,sub_id]

theorem eta_beta (e : wk f = lam label b) (p : Par b c) :
    Par f (lam label (inst c (var 0))) := by
  have r : Par (wk f) (lam label c) := e.symm ▸ (Par.lam p)
  obtain ⟨g, eq, q⟩ := r.unshift
  cases g <;> simp [wk,ren] at eq
  case lam a t =>
    obtain ⟨h₁,h₂⟩ := eq
    rw [h₂,undo_push]
    cases a <;> simp [label,ren] at h₁
    subst_vars
    exact q

end Tautic.Dependent.Parallel
