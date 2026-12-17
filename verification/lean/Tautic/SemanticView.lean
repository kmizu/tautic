import Tautic.QuasiRank
import Tautic.KernelEmbedding

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section

-- The selector uses a unique head. In particular a product used as a
-- proposition has no computational function space.
inductive View : Code → Type where
  | prop : View (sort .prop)
  | level (n) : View (sort (.type n))
  | prod (a b) : Large (pi a b) → View (pi a b)
  | leaf (t) : (∀ i, t ≠ sort i) → (∀ a b, Large (pi a b) → t ≠ pi a b) → View t

variable {t x a b : Code} {n : Nat}

def view (t : Code) : View t := by
  classical
  by_cases h : ∃ i, t = sort i
  · have e := Classical.choose_spec h
    refine e.symm ▸ ?_
    cases Classical.choose h with
    | prop => exact .prop
    | type n => exact .level n
  by_cases g : ∃ a b, Large (pi a b) ∧ t = pi a b
  · have k := Classical.choose_spec (Classical.choose_spec g)
    exact k.2.symm ▸ View.prod _ _ k.1
  exact .leaf t (fun i e => h ⟨i,e⟩) (fun a b l e => g ⟨a,b,l,e⟩)

theorem view_unique (v w : View t) : v = w := by
  have he {x y} (v : View x) (w : View y) (e : x = y) : HEq v w := by
    cases v <;> cases w
    all_goals first
      | rfl
      | exact False.elim (pi_ne_sort e)
      | exact False.elim (pi_ne_sort e.symm)
      | (cases sort_inj e <;> rfl)
      | (obtain ⟨rfl,rfl⟩ := pi_inj e; rfl)
      | (cases e; rfl)
      | (exfalso; solve_by_elim [Eq.symm])

  exact eq_of_heq (he v w rfl)

structure Space where
  carrier : Type
  seed : carrier

def unit : Space := ⟨Unit,()⟩
def props (r : Rules) : Space := ⟨Candidate r,.top r⟩
def pred (r : Rules) (a : Code) (M : Code → Space) : Space :=
  ⟨∀ x, Is x a → (M x).carrier → Candidate r, fun _ _ _ => .top r⟩

def arrow (a : Code) (A : Code → Space) (B : ∀ x, Is x a → Space) : Space :=
  ⟨∀ x, ∀ h : Is x a, (A x).carrier → (B x h).carrier, fun x p _ => (B x p).seed⟩

def step (r : Rules) (a : Code) (rec : ∀ t, Child t a → Code → Space) (x : Code) : Space :=
  match view a with
  | .prop => props r
  | .level n =>
    open Classical in
    if h : Types n x then pred r x (rec x (.lower h)) else unit
  | .prod a b p => arrow a (rec a (.dom p))
      (fun y h => rec (plug b y) (.range p h) (app x y))
  | .leaf .. => unit

def space (r : Rules) : Code → Code → Space :=
  wellFounded.fix (C := fun _ => Code → Space) (step r)


variable {r : Rules}

theorem space_eq (r : Rules) (a x) :
    space r a x = step r a (fun t _ => space r t) x := by
  unfold space
  rw [WellFounded.fix_eq]

theorem space_prop (r x) : space r (sort .prop) x = props r := by
  rw [space_eq]
  delta step
  rw [view_unique (view _) .prop]

theorem space_type (r) (h : Types n x) : space r (sort (.type n)) x = pred r x (space r x) := by
  rw [space_eq]
  delta step
  rw [view_unique (view _) (.level n)]
  exact dif_pos h

theorem space_prod (r x) (l : Large (pi a b)) :
    space r (pi a b) x = arrow a (space r a) (fun y _ => space r (plug b y) (app x y)) := by
  rw [space_eq]
  delta step
  rw [view_unique (view _) (.prod a b l)]

theorem space_proof (r x) (p : Formula t) : space r t x = unit := by
  have k : ∀ a b, Large (pi a b) → t ≠ pi a b := by
    rintro a b ⟨_,_,h⟩ rfl
    exact h.disjoint p
  rw [space_eq]
  delta step
  rw [view_unique (view _) (.leaf _ (fun i e => (e ▸ p : Formula (sort i)).noSort) k)]

end
end Tautic.Dependent.Sem
