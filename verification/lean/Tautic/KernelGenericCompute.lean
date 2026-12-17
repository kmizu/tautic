import Tautic.KernelGenericList
import Tautic.KernelNormal

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec Model.arrow)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}

variable {D : Description} {name : String} {args prefix_ : List Signature}

open Source
variable {C L : Context} {F : Kernel.Family} {q : Kernel.CtorEntry}

namespace Tests
open Kernel.NatExample Kernel.Vectors Kernel.Term
open Kernel (app pi lam ind ctor sort intTy)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def listRules := rules (Graded.registry [numbers,lists]) (fun _ _ => none) []

theorem count_normal : SN listRules countN :=
  (Branches.total (str := fun _ _ => none) generic_checked).2.2.2.1

theorem count_value : (Kernel.Reduce.run listRules 64 countN).val = succ (succ zero) := by
  apply eq_of_beq; decide +kernel

theorem count_reduces : Kernel.Steps listRules countN (succ (succ zero)) :=
  count_value ▸ (Kernel.Reduce.run _ _ _).property

theorem count_irreducible : ∀ u, ¬ Kernel.Step listRules (succ (succ zero)) u := by
  apply Kernel.Reduce.normal_iff.mp
  rfl

theorem wrong_element :
    Inductive.check 48 [numbers,lists] [] (push nat singleN (emptyAt nat))
      (listOf nat) = false := by decide +kernel

end Tests

end Tautic.Dependent.Link.Inductive
