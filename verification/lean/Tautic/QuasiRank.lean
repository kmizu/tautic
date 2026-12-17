import Tautic.QuasiFundamental

namespace Tautic.Dependent.Quasi

def Large (a : Code) := ∃ n X, U n a X

inductive Child : Code → Code → Prop where
  | lower {a n} : Types n a → Child a (sort (.type n))
  | dom {a b} : Large (pi a b) → Child a (pi a b)
  | range {a b x} : Large (pi a b) → Is x a → Child (plug b x) (pi a b)

variable {a b t x : Code} {n : Nat} {X : Dom}

theorem small_cases (h : Child t a) : Large a := by
  cases h with
  | @lower _ n => exact ⟨_,_,higher (Nat.lt_succ_self n)⟩
  | dom p | range p => exact p

theorem Formula.base (h : Formula a) : Acc Child a := by
  apply Acc.intro
  intro y k
  obtain ⟨_,_,q⟩ := small_cases k
  exact False.elim (q.disjoint h)

theorem pi_acc (l : Acc Child a) (r : ∀ x, Is x a → Acc Child (plug b x)) :
    Acc Child (pi a b) := by
  refine .intro _ ?_
  intro t h
  generalize e : pi a b = y at h
  cases h with
  | lower => exact False.elim (pi_ne_sort e)
  | dom => rw [← (pi_inj e).1]; exact l
  | range _ h =>
    obtain ⟨rfl,rfl⟩ := pi_inj e
    exact r _ h

theorem Layer.acc (h : U n a X) : Acc Child a := by
  induction n using Nat.strongRecOn generalizing a X with
  | ind n ih =>
    induction h with
    | stuck p =>
      apply Acc.intro
      intro t k
      have u := p.stuck
      cases k with
      | lower => exact False.elim u.not_sort
      | dom | range => exact False.elim u.not_pi
    | prop =>
      apply Acc.intro
      intro t k
      generalize e : sort .prop = y at k
      cases k with
      | lower => cases sort_inj e
      | dom | range => exact False.elim (pi_ne_sort e.symm)
    | level m lt =>
      apply Acc.intro
      intro t k
      generalize e : sort (.type m) = y at k
      cases k with
      | lower h =>
        cases sort_inj e
        obtain ⟨_,p⟩ := h
        exact ih _ lt p
      | dom | range => exact False.elim (pi_ne_sort e.symm)
    | data p _ i j => exact pi_acc i (fun x hx => j x ((Interp.data p).test hx))
    | proof p _ j => exact pi_acc p.base (fun x _ => j x trivial)

theorem wellFounded : WellFounded Child := by
  constructor
  intro a
  by_cases h : Large a
  · obtain ⟨_,_,k⟩ := h
    exact k.acc
  · exact .intro _ (fun _ p => False.elim (h (small_cases p)))

-- Accessibility holds for every code. A proposition is always a leaf,
-- even when its syntactic domain mentions a much larger universe.
theorem induction {motive : Code → Prop}
    (step : ∀ a, (∀ b, Child b a → motive b) → motive a) (a) : motive a :=
  wellFounded.induction a step

end Tautic.Dependent.Quasi
