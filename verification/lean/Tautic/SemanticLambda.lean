import Tautic.SemanticReflect

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

variable {r : Rules} {W V : World} {t a b f x : Code} {v u : Obj} {ρ : Ren} {i j : SortK}
    {g : Code → Obj → Obj}

theorem close_real (d : Is a (sort i)) (c : ∀ y, Is y a → Is (plug b y) (sort j))
    (p : Is (denote W f) (pi a b))
    (body : ∀ V ρ, Preserves W V ρ → ∀ y u, Real r V y a u →
      Real r V (app (move ρ f) y) (plug b (denote V y)) (g (denote V y) u)) :
    Real r W f (pi a b) (close r a b (denote W f) g) := by
  have h := isPi d c
  have test (V ρ) (k : Preserves W V ρ) (y u) (q : Real r V y a u) :
      Real r V (app (move ρ f) y) (plug b (denote V y))
        (call r a b (denote W f) (close r a b (denote W f) g) (denote V y) u) := by
    have l := body V ρ k y u q
    have z := l.good
    rw [denote_app,k.denote_eq] at z
    rw [beta_val q.good z h (c _ q.good.ok)]
    exact l
  have ok := close_good (r := r) (g := g) p
  cases j with
  | prop =>
    have e : Formula (pi a b) := by cases i <;> exact sorted h
    exact proof_real ok e
  | type j =>
    have l : Large (pi a b) := by cases i <;> exact ⟨_,sorted h⟩
    apply real_iff.mpr
    refine ⟨ok,?_⟩
    intro V ρ k
    constructor
    · rw [target_pi]
      apply Look.test l (by rw [k.denote_eq]; exact ok)
      intro x u hx
      have m := k.comp (Preserves.succ V a x u)
      have z := (test _ _ m _ u (reflect (Neutral.fresh V hx))).look
      rw [← move_comp,denote_var] at z
      rw [k.denote_eq]
      exact z
    · intro y z l' e t w _ q
      obtain ⟨rfl,rfl⟩ := pi_inj e
      rw [k.denote_eq]
      exact test _ _ k t w q

theorem sort_real (r W i) : Real r W (sort i) (sort (next i)) (sortVal r i) :=
  make_sorted (sort_good _ _) (fun _ _ _ => .sort _ _)

theorem pi_real (d : Real r W a (sort i) v)
    (c : ∀ V ρ, Preserves W V ρ → ∀ x u, Good r (denote W a) x u →
      Real r (shift V (denote W a) x u) (move (liftR ρ) b) (sort j) (g x u)) :
    Real r W (pi a b) (sort (piSort i j)) (piVal r (denote W a) (under W b) v g) := by
  apply make_sorted
  · rw [denote_pi]
    apply pi_good
    apply isPi d.good.ok
    intro x p
    obtain ⟨u,h⟩ := Good.exists r p
    have z := (c W id (.refl _) x u h).good.ok
    rw [shift_denote,(Preserves.refl W).under_eq] at z
    exact z
  · intro V ρ k
    have m : move ρ (pi a b) = pi (move ρ a) (move (liftR ρ) b) := by
      clear c d
      induction a using Quotient.ind
      induction b using Quotient.ind
      rfl
    rw [m,← k.denote_eq a,← k.under_eq b]
    apply Look.pi
    · simpa only [target_sort] using (d.weaken k).look
    · rw [k.denote_eq]
      intro x u hx
      simpa only [target_sort] using (c V ρ k x u hx).look

end
end Tautic.Dependent.Sem
