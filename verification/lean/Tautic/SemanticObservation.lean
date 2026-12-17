import Tautic.SemanticWorld

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

def target (a : Code) : Option Code := if ∃ i, a = sort i then none else some a

theorem target_sort (i) : target (sort i) = none := if_pos ⟨_,rfl⟩

theorem target_pi (a b) : target (pi a b) = some (pi a b) :=
  if_neg (by rintro ⟨_,h⟩; exact pi_ne_sort h)

-- Observe only fresh arguments, with unrestricted semantic assignments.
-- No observation depends negatively on the observation relation.
mutual
  inductive Spine (r : Rules) : World → Code → Code → Obj → Prop where
    | var (W i) : Spine r W (var i) (W i).a (W i).v
    | app {W f a b v x u} : Spine r W f (pi a b) v → Look r W (target a) x u →
        Spine r W (app f x) (plug b (denote W x))
          (call r a b (denote W f) v (denote W x) u)

  inductive Look (r : Rules) : World → Option Code → Code → Obj → Prop where
    | stuck {W t i v} : Spine r W t (sort i) v → Look r W none t v
    | sort (W i) : Look r W none (sort i) (sortVal r i)
    | pi {W a b d g} : Look r W none a d →
        (∀ x u, Good r (denote W a) x u → Look r (shift W (denote W a) x u) none b (g x u)) →
        Look r W none (pi a b) (piVal r (denote W a) (under W b) d g)
    | test {W a b t v} : Large (pi a b) → Good r (pi a b) (denote W t) v →
        (∀ x u, Good r a x u →
          Look r (shift W a x u) (target (plug b x)) (app (move Nat.succ t) (var 0))
            (call r a b (denote W t) v x u)) →
        Look r W (some (pi a b)) t v
    | skip {W a t} : (∀ x y, Large (pi x y) → a ≠ pi x y) → Look r W (some a) t (box ())
end

variable {r : Rules} {W : World} {t x a b : Code} {v w : Obj} {s : Option Code}

theorem Spine.neutral (h : Spine r W t a v) : Stuck t := by
  induction h using Spine.rec (motive_2 := fun _ _ _ _ _ => True) with
  | var => exact ⟨_,_,.root,rfl⟩
  | app _ _ i _ => exact i.push _
  | _ => trivial


theorem Look.unique (h : Look r W s t v) : ∀ {w}, Look r W s t w → v = w := by
  induction h using Look.rec (motive_1 := fun W t a v _ =>
    ∀ {b w}, Spine r W t b w → a = b ∧ v = w) with
  | var W i =>
    rename_i b w k
    generalize e : var i = u at k
    cases k with
    | var => cases var_inj e; exact ⟨rfl,rfl⟩
    | app p => exact False.elim (p.neutral.not_var e.symm)
  | @app W f a b v x u p q i j =>
    rename_i c w k
    generalize e : app f x = z at k
    cases k with
    | var => exact False.elim (p.neutral.not_var e)
    | app l m =>
      obtain ⟨rfl,rfl⟩ := p.neutral.apps l.neutral e
      obtain ⟨eq,rfl⟩ := i l
      obtain ⟨rfl,rfl⟩ := pi_inj eq
      rw [j m]
      exact ⟨rfl,rfl⟩
  | stuck h ih =>
    intro w k
    cases k with
    | stuck g => exact (ih g).2
    | sort => exact False.elim h.neutral.not_sort
    | pi => exact False.elim h.neutral.not_pi
  | sort W i =>
    intro w k
    generalize e : Quasi.sort i = y at k
    cases k with
    | stuck h => exact False.elim (e.symm ▸ h.neutral : Stuck (Quasi.sort i)).not_sort
    | sort => rw [sort_inj e]
    | pi => exact False.elim (pi_ne_sort e.symm)
  | @pi W a b d g _ _ i j =>
    intro w k
    generalize e : Quasi.pi a b = y at k
    cases k with
    | stuck h => exact False.elim (e.symm ▸ h.neutral : Stuck (Quasi.pi a b)).not_pi
    | sort => exact False.elim (pi_ne_sort e)
    | pi p q =>
      obtain ⟨rfl,rfl⟩ := pi_inj e
      rw [i p]
      exact pi_ext (fun x u h => j x u h (q x u h))
  | @test W a b t v l h _ i =>
    intro w k
    generalize e : Quasi.pi a b = y at k
    cases k with
    | test _ q j =>
      obtain ⟨rfl,rfl⟩ := pi_inj e
      exact call_ext l h q (fun x u p => i x u p (j x u p))
    | skip k => exact False.elim (k a b l e.symm)
  | skip h =>
    intro w k
    cases k with
    | test l => exact False.elim (h _ _ l rfl)
    | skip => rfl

end
end Tautic.Dependent.Sem
