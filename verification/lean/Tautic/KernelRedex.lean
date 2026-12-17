import Tautic.KernelIotaMove

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


theorem int_ok {op} (h : r.computeZ op xs = some v) :
    (contract r (intOp op xs)).isSome := by
  rw [intOp,contract]
  split
  · unfold transport
    split
    · rfl
    · rename_i e; exact False.elim (e (by rw [beq_iff_eq,proj]; rfl))
  · rename_i e; rw [proj,h] at e; contradiction

theorem str_ok {op} (h : r.computeStr op xs = some v) :
    (contract r (strOp op xs)).isSome := by
  rw [strOp,contract]
  split
  · unfold transport
    split
    · rfl
    · rename_i e; exact False.elim (e (by rw [beq_iff_eq,proj]; rfl))
  · rename_i e; rw [proj,h] at e; contradiction

theorem refl_ok : (contract r (strOp .eq [t,t])).isSome := by
  cases h : r.computeStr .eq [t,t] with
  | some => exact str_ok h
  | none =>
    rw [strOp,contract]
    split
    · rename_i e; rw [proj,h] at e; contradiction
    · simp

theorem root_ok (p : Root r t u) : (contract r t).isSome := by
  cases p with
  | beta | zeta => rfl
  | delta e =>
    rw [const,contract]
    split
    · rename_i q; rw [e] at q; contradiction
    · rfl
  | iota h hit => exact iota_ok h hit
  | fixR h e => exact fix_ok h e
  | groupR g h e => exact group_ok g h e
  | intR h => exact int_ok h
  | strRefl => exact refl_ok
  | strR h => exact str_ok h

end Tautic.Kernel.Reduce
