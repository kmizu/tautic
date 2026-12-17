import Tautic.KernelBranchProgram
import Tautic.KernelGradeTests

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

open Kernel (fix casesOn group)

def verified := Branches.program 48 [numbers,vectors] [build,size] []
def badBuild := fix 0 Vector.buildTy
  (lam nat (casesOn "N" [] buildMotive (var 0) [("Z",0,nil),("S",1,nil)]))

theorem unchecked_indices :
    Graded.program 48 [numbers,vectors] [badBuild] [] badBuild Vector.buildTy := by decide +kernel

theorem checked_indices :
    Branches.program 48 [numbers,vectors] [badBuild] [] badBuild Vector.buildTy = false := by
  decide +kernel

theorem checked_function : verified build (pi nat (vec (var 0))) := by decide +kernel
theorem checked_proof : verified Vector.proof Vector.goal := by decide +kernel
theorem checked_group :
    Branches.program 48 [numbers,vectors] [twins back] [] (twins back) sizeTy := by decide +kernel

end Tests

end Tautic.Dependent.Link.Inductive
