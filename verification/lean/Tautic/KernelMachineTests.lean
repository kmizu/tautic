import Tautic.KernelMachineProgram
import Tautic.KernelGenericCompute
import Tautic.KernelBranchTests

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

def noStrings : Kernel.StrOp → List Kernel.Input → Option Kernel.Output := fun _ _ => none
theorem coherent_strings : Kernel.Join.Reflexive noStrings := by intro _ _ h; contradiction

theorem count_canonical : Branches.normalized noStrings generic_checked = succ (succ zero) :=
  Branches.canonical generic_checked coherent_strings count_reduces count_irreducible

theorem arbitrary_order {z : Term} (s : Kernel.Steps listRules countN z)
    (nf : Kernel.Join.Normal listRules z) : z = succ (succ zero) :=
  (Branches.canonical generic_checked coherent_strings s nf).symm.trans count_canonical

def atTwo := roundTrip (succ (succ zero))
theorem roundtrip_typed : verified atTwo nat := by decide +kernel
theorem two_typed : verified (succ (succ zero)) nat := by decide +kernel
theorem zero_typed : verified zero nat := by decide +kernel

#guard Branches.normalized noStrings generic_checked == succ (succ zero)
#guard Branches.equal noStrings roundtrip_typed two_typed
#guard !(Branches.equal noStrings roundtrip_typed zero_typed)

end Tests

end Tautic.Dependent.Link.Inductive
