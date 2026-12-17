import Tautic.SemanticObservation

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

abbrev Family := World → Code → Obj → Prop

-- At higher type require closure under application in all future
-- environments. The recursion decreases in the quasi type structure.
def Acts (r : Rules) (t : Code) (rec : ∀ a, Child a t → Family)
    (W : World) (f : Code) (v : Obj) :=
  ∀ a b (l : Large (pi a b)) (e : pi a b = t) (x u) (p : Is (denote W x) a),
    rec a (e ▸ Child.dom l) W x u →
    rec (plug b (denote W x)) (e ▸ Child.range l p) W (app f x)
      (call r a b (denote W f) v (denote W x) u)

def requirement (r : Rules) (a : Code) (rec : ∀ b, Child b a → Family)
    (W : World) (t : Code) (v : Obj) :=
  Good r a (denote W t) v ∧
    ∀ V ρ, Preserves W V ρ →
      Look r V (target a) (move ρ t) v ∧ Acts r a rec V (move ρ t) v

def Rel (r : Rules) : Code → Family := wellFounded.fix (C := fun _ => Family) (requirement r)
abbrev Real (r : Rules) (W : World) (t a : Code) (v : Obj) := Rel r a W t v

variable {r : Rules} {W V : World} {t a b f x : Code} {v u : Obj} {ρ : Ren} {i j : SortK}

theorem real_iff : Real r W t a v ↔ requirement r a (fun b _ => Rel r b) W t v := by
  unfold Real Rel
  rw [WellFounded.fix_eq]

theorem Real.good (p : Real r W t a v) : Good r a (denote W t) v := (real_iff.mp p).1

theorem Real.look (p : Real r W t a v) : Look r W (target a) t v := by
  simpa only [move_id] using ((real_iff.mp p).2 W id (.refl _)).1

theorem Real.weaken (p : Real r W t a v) (h : Preserves W V ρ) : Real r V (move ρ t) a v := by
  apply real_iff.mpr
  refine ⟨by rw [h.denote_eq]; exact p.good,?_⟩
  intro Z τ k
  rw [move_comp]
  exact (real_iff.mp p).2 Z _ (h.comp k)

theorem Real.apply_large (p : Real r W f (pi a b) v) (l : Large (pi a b)) (q : Real r W x a u) :
    Real r W (app f x) (plug b (denote W x)) (call r a b (denote W f) v (denote W x) u) := by
  have h := ((real_iff.mp p).2 W id (.refl _)).2 a b l rfl x u q.good.ok q
  rwa [move_id] at h

theorem make_base (p : Good r a (denote W t) v)
    (k : ∀ x y, Large (pi x y) → a ≠ pi x y)
    (l : ∀ V ρ, Preserves W V ρ → Look r V (target a) (move ρ t) v) :
    Real r W t a v := by
  apply real_iff.mpr
  exact ⟨p,fun V ρ h => ⟨l V ρ h,fun x y j e => False.elim (k x y j e.symm)⟩⟩

theorem make_sorted (p : Good r (sort i) (denote W t) v)
    (l : ∀ V ρ, Preserves W V ρ → Look r V none (move ρ t) v) :
    Real r W t (sort i) v :=
  make_base p (fun _ _ _ e => pi_ne_sort e.symm) (by rw [target_sort]; exact l)

theorem Real.raise (p : Real r W t (sort i) v) (l : leq i j) : Real r W t (sort j) v := by
  apply make_sorted (p.good.raise l)
  intro V ρ h
  simpa only [target_sort] using (p.weaken h).look

theorem leaf_real (p : Good r a (denote W t) v)
    (s : ∀ i, a ≠ sort i) (k : ∀ x y, Large (pi x y) → a ≠ pi x y) :
    Real r W t a v := by
  have d := p.has
  rw [space_eq] at d
  delta step at d
  rw [view_unique (view _) (.leaf _ s k)] at d
  obtain ⟨z,rfl⟩ := d
  apply make_base p k
  intro V ρ h
  rw [target,if_neg (by rintro ⟨i,e⟩; exact s i e)]
  exact .skip k

theorem proof_real (p : Good r a (denote W t) v) (s : Formula a) : Real r W t a v := by
  apply leaf_real p (fun i e => (e ▸ s : Formula (sort i)).noSort)
  rintro x y ⟨_,_,k⟩ rfl
  exact k.disjoint s

theorem Real.apply (p : Real r W f (pi a b) v) (q : Real r W x a u)
    (d : Is a (sort i)) (c : ∀ y, Is y a → Is (plug b y) (sort j)) :
    Real r W (app f x) (plug b (denote W x)) (call r a b (denote W f) v (denote W x) u) := by
  have h := isPi d c
  cases j with
  | prop =>
    apply proof_real _ (sorted (c _ q.good.ok))
    rw [denote_app]
    exact call_good (p.good.ok.apply q.good.ok d c) q.good.ok h (fun y z => c y z)
  | type j =>
    have l : Large (pi a b) := by cases i <;> exact ⟨_,sorted h⟩
    exact p.apply_large l q

end
end Tautic.Dependent.Sem
