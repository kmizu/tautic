import Tautic.SemanticReal

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

variable {r : Rules} {W V : World} {t a b f x : Code} {v u : Obj} {ρ : Ren}

def Neutral (r : Rules) (W : World) (t a : Code) (v : Obj) :=
  Good r a (denote W t) v ∧ ∀ V ρ, Preserves W V ρ → Spine r V (move ρ t) a v

theorem Neutral.weaken (p : Neutral r W t a v) (h : Preserves W V ρ) :
    Neutral r V (move ρ t) a v := by
  refine ⟨by rw [h.denote_eq]; exact p.1,?_⟩
  intro Z τ k
  rw [move_comp]
  exact p.2 Z _ (h.comp k)

theorem Neutral.var (h : Good r (W 0).a (W 0).x (W 0).v) :
    Neutral r W (Quasi.var 0) (W 0).a (W 0).v := by
  refine ⟨by rw [denote_var]; exact h,?_⟩
  intro V ρ k
  rw [← k 0]
  exact .var V (ρ 0)

theorem Neutral.fresh (W) (h : Good r a x u) :
    Neutral r (shift W a x u) (Quasi.var 0) a u :=
  Neutral.var (W := shift W a x u) h

theorem Neutral.apply (l : Large (pi a b)) (p : Neutral r W f (pi a b) v) (q : Real r W x a u) :
    Neutral r W (app f x) (plug b (denote W x)) (call r a b (denote W f) v (denote W x) u) := by
  constructor
  · rw [denote_app]
    have g : Is (app (denote W f) (denote W x)) (plug b (denote W x)) := by
      obtain ⟨_,_,k⟩ := l
      obtain ⟨_,_,d,c,rfl⟩ := k.pi_inv
      have y := d.interp.test q.good.ok
      exact ⟨_,.data (c _ y),(Interp.data k).test p.1.ok _ y⟩
    refine ⟨g,?_⟩
    rw [call,dif_pos ⟨l,q.good.ok⟩]
    exact ⟨_,rfl⟩
  · intro V ρ h
    have k := Spine.app (p.2 V ρ h) (q.weaken h).look
    rw [h.denote_eq,h.denote_eq] at k
    rw [move_app]
    exact k

theorem reflect (p : Neutral r W t a v) : Real r W t a v := by
  induction a using wellFounded.induction generalizing W t v with
  | h a ih =>
    cases k : view a with
    | leaf y s l => exact leaf_real p.1 s l
    | prop | level => exact make_sorted p.1 (fun V ρ h => .stuck (p.2 V ρ h))
    | prod a b l =>
      apply real_iff.mpr
      refine ⟨p.1,?_⟩
      intro V ρ h
      have q := p.weaken h
      constructor
      · rw [target_pi]
        apply Look.test l q.1
        intro x u hx
        have r₀ := ih _ (.dom l) (Neutral.fresh V hx)
        have m := Preserves.succ V a x u
        have z := (q.weaken m).apply l r₀
        rw [m.denote_eq,denote_var] at z
        exact (ih _ (.range l hx.ok) z).look
      · intro c d l' e x u hx r₀
        obtain ⟨rfl,rfl⟩ := pi_inj e
        exact ih _ (.range l hx) (q.apply l r₀)

end
end Tautic.Dependent.Sem
