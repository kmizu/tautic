import Tautic.KernelTerms

namespace Tautic.Kernel
open Term

deriving instance DecidableEq for Head

-- The key for an arithmetic atom is the entire nameless term, including
-- binder counts, declared types and the weights inside proof terms.
mutual
  def equal : Term → Term → Bool
    | var i, var j => i == j
    | node h cs, node g ds => h == g && equalEdges cs ds
    | _, _ => false
  def equalEdges : Edges → Edges → Bool
    | [], [] => true
    | (k,t)::cs, (l,u)::ds => k == l && equal t u && equalEdges cs ds
    | _, _ => false
end

mutual
  theorem equal_iff (t u : Term) : equal t u ↔ t = u := by
    cases t <;> cases u <;> simp [equal,equalEdges_iff]
  theorem equalEdges_iff (cs ds : Edges) : equalEdges cs ds ↔ cs = ds := by
    cases cs with
    | nil => cases ds <;> simp [equalEdges]
    | cons e cs =>
      cases e
      cases ds with
      | nil => simp [equalEdges]
      | cons d ds =>
        cases d
        simp [equalEdges,equal_iff,equalEdges_iff]
end

instance : BEq Term := ⟨equal⟩
instance : LawfulBEq Term where
  eq_of_beq := (equal_iff _ _).mp
  rfl := (equal_iff _ _).mpr rfl

end Tautic.Kernel
