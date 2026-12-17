import Tautic.ParallelClosure

namespace Tautic.Dependent.Parallel
open Tm

variable {a b c d t u : Tm} {i j : SortK}

theorem Star.sort_inv (p : Star (sort i) u) : u = sort i := by
  generalize e : sort i = t at p
  revert e
  induction p with
  | refl => intro _; rfl
  | tail _ h ih => intro e; rw [ih e, ← e] at h; cases h; exact e

theorem Star.pi_inv (p : Star (pi a b) u) :
    ∃ x y, u = pi x y ∧ Star a x ∧ Star b y := by
  generalize e : pi a b = t at p
  revert e
  induction p with
  | refl h =>
    intro e
    subst t
    cases h with
    | pi h k => exact ⟨_,_,rfl,.refl h,.refl k⟩
  | tail _ h ih =>
    intro e
    obtain ⟨_,_,rfl,r,s⟩ := ih e
    cases h with
    | pi k l => exact ⟨_,_,rfl,r.tail k,s.tail l⟩

theorem sorts (p : Conv (sort i) (sort j)) : i = j := by
  obtain ⟨_,h,k⟩ := church_rosser p
  exact Tm.sort.inj (h.sort_inv.symm.trans k.sort_inv)

theorem pi_not_sort (p : Conv (pi a b) (sort i)) : False := by
  obtain ⟨_,h,k⟩ := church_rosser p
  obtain ⟨_,_,e,_⟩ := h.pi_inv
  rw [k.sort_inv] at e
  contradiction

theorem products (p : Conv (pi a b) (pi c d)) : Conv a c ∧ Conv b d := by
  obtain ⟨_,h,k⟩ := church_rosser p
  obtain ⟨_,_,rfl,r,s⟩ := h.pi_inv
  obtain ⟨_,_,e,x,y⟩ := k.pi_inv
  cases e
  exact ⟨exact_join.mpr ⟨_,r,x⟩,exact_join.mpr ⟨_,s,y⟩⟩

-- A variable with any number of arguments never becomes a product or a universe.
inductive Head (k : Nat) : Tm → Prop where
  | root : Head k (.var k)
  | push {f x} : Head k f → Head k (.app f x)

variable {k m : Nat}

theorem Head.erased (h : Head k t) : Head k (erase t) := by
  induction h with
  | root => exact .root
  | push _ i => exact .push i

theorem Head.par (h : Head k t) (p : Par t u) : Head k u := by
  induction h generalizing u with
  | root => cases p; exact .root
  | push h i =>
    cases p with
    | app r _ => exact .push (i r)
    | beta => cases h

theorem Head.star (h : Head k t) (p : Star t u) : Head k u := by
  induction p with
  | refl => exact h
  | tail _ q ih => exact ih.par q

theorem Head.unique (h : Head k t) (g : Head m t) : k = m := by
  induction h with
  | root => cases g; rfl
  | push _ i => cases g with | push g => exact i g

theorem Head.conv (h : Head k t) (g : Head m u) (p : Conv t u) : k = m := by
  obtain ⟨_,r,s⟩ := church_rosser p
  exact (h.erased.star r).unique (g.erased.star s)

theorem Head.not_pi (h : Head k t) (p : Conv t (pi a b)) : False := by
  obtain ⟨_,r,s⟩ := church_rosser p
  obtain ⟨_,_,rfl,_⟩ := s.pi_inv
  cases h.erased.star r

theorem Head.not_sort (h : Head k t) (p : Conv t (sort i)) : False := by
  obtain ⟨_,r,s⟩ := church_rosser p
  rw [s.sort_inv] at r
  cases h.erased.star r

theorem Star.app_inv (h : Head k a) (p : Star (app a b) u) :
    ∃ x y, u = app x y ∧ Star a x ∧ Star b y := by
  generalize e : app a b = t at p
  revert e
  induction p with
  | refl r =>
    intro e
    subst t
    have inv {v} (q : Par (app a b) v) : Par a a ∧ Par b b := by
      cases q with
      | app j l => exact ⟨j.source,l.source⟩
      | beta => cases h
    exact ⟨_,_,rfl,.refl (inv r).1,.refl (inv r).2⟩
  | tail _ r ih =>
    intro e
    obtain ⟨_,_,rfl,j,l⟩ := ih e
    cases r with
    | app s t => exact ⟨_,_,rfl,j.tail s,l.tail t⟩
    | beta => cases h.star j

theorem Star.var_inv (p : Star (var k) u) : u = var k := by
  generalize e : var k = t at p
  revert e
  induction p with
  | refl => intro _; rfl
  | tail _ h ih => intro e; rw [ih e, ← e] at h; cases h; exact e

theorem Head.not_var (h : Head k a) (p : Conv (app a b) (var m)) : False := by
  obtain ⟨_,r,s⟩ := church_rosser p
  obtain ⟨_,_,e,_⟩ := r.app_inv h.erased
  rw [s.var_inv] at e
  contradiction

theorem Head.apps (h : Head k a) (l : Head m c) (p : Conv (app a b) (app c d)) :
    Conv a c ∧ Conv b d := by
  obtain ⟨_,r,s⟩ := church_rosser p
  obtain ⟨_,_,rfl,h₁,h₂⟩ := r.app_inv h.erased
  obtain ⟨_,_,e,l₁,l₂⟩ := s.app_inv l.erased
  cases e
  exact ⟨exact_join.mpr ⟨_,h₁,l₁⟩,exact_join.mpr ⟨_,h₂,l₂⟩⟩

end Tautic.Dependent.Parallel
