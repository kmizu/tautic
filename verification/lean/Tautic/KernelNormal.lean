import Tautic.KernelRedex
import Tautic.KernelRun

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


theorem at_child (l : Edges) (k : Nat) (rs : Edges) (h : (next r t).isSome) :
    (child r (l ++ (k,t)::rs)).isSome := by
  induction l with
  | nil =>
    obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp h
    simp [child,e]
  | cons e l ih =>
    cases e
    rw [List.cons_append,child]
    split
    · rfl
    · simpa using ih

theorem node_ok {h} (k : (contract r (node h es)).isSome ∨ (child r es).isSome) :
    (next r (node h es)).isSome := by
  rw [next]
  simpa using k

theorem complete (p : Step r t u) : (next r t).isSome := by
  induction p with
  | @root t u a =>
    have m := root_ok a
    cases t with
    | var => exact False.elim (no_var_step _ (.root a))
    | node => exact node_ok (.inl m)
  | under h l k rs _ ih => exact node_ok (.inr (at_child l k rs ih))

theorem normal_iff : next r t = none ↔ ∀ u, ¬ Step r t u := by
  constructor
  · intro e u h
    have p := complete h
    rw [e] at p; contradiction
  · intro h
    cases next r t with
    | none => rfl
    | some q => exact False.elim (h _ q.property)

def normalize (r : Rules) (t : Term) (h : SN r t) :=
  (finish r ⟨t,h⟩).val

theorem normal_form (h : SN r t) : Steps r t (normalize r t h) ∧
    (∀ y, ¬ Step r (normalize r t h) y) ∧
    ∃ k, ∀ n ≥ k, (run r n t).val = normalize r t h := by
  have q := (finish r ⟨t,h⟩).property
  exact ⟨q.1,normal_iff.mp q.2,converges r ⟨t,h⟩⟩

end Tautic.Kernel.Reduce
