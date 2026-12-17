import Tautic.QuasiCodes

namespace Tautic.Dependent.Quasi

-- A spine records only the formal type of its head and the successive
-- substitutions in product codomains. Its arguments need no derivations.
inductive At : Code → Code → Prop where
  | root (a) : At (generic a) a
  | push {f a b} (x) : At f (pi a b) → At (app f x) (plug b x)

variable {x y z w a b f g t u : Code}

theorem At.stuck (h : At t a) : Stuck t := by
  induction h with
  | root => exact ⟨_,_,.root,rfl⟩
  | push x _ ih => exact ih.push x

theorem At.unique (h : At t a) (l : At t b) : a = b := by
  induction h generalizing b with
  | root a =>
    generalize e : generic a = u at l
    cases l with
    | root c => exact generic_inj e
    | push _ p => exact False.elim (p.stuck.not_var e.symm)
  | @push f a c x p ih =>
    generalize e : app f x = u at l
    cases l with
    | root => exact False.elim (p.stuck.not_var e)
    | @push g d r y q =>
      obtain ⟨rfl,rfl⟩ := p.stuck.apps q.stuck e
      rw [(pi_inj (ih q)).2]

-- Looking only at a distinguished neutral argument makes this definition
-- independent of every universe, including those quantified over by a proposition.
inductive Formula : Code → Prop where
  | atom {t} : At t (sort .prop) → Formula t
  | all {a b} : Formula (plug b (generic a)) → Formula (pi a b)

theorem Formula.noSort {i} (p : Formula (sort i)) : False := by
  generalize e : sort i = u at p
  cases p with
  | atom h => exact (e.symm ▸ h.stuck : Stuck (sort i)).not_sort
  | all => exact pi_ne_sort e.symm

theorem Formula.spine (p : Formula t) (h : At t a) : a = sort .prop := by
  cases p with
  | atom p => exact h.unique p
  | all => exact False.elim h.stuck.not_pi

theorem Formula.prod (p : Formula (pi a b)) : Formula (plug b (generic a)) := by
  generalize e : pi a b = u at p
  cases p with
  | atom h => exact False.elim (e.symm ▸ h.stuck : Stuck (pi a b)).not_pi
  | all h =>
    obtain ⟨rfl,rfl⟩ := pi_inj e
    exact h

end Tautic.Dependent.Quasi
