import Tautic.KernelGradeProgram
import Tautic.KernelFamilyTests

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

def loaded := Graded.program 48 [numbers,vectors] [build,size] []

theorem builds : loaded build (pi nat (vec (var 0))) := by decide +kernel
theorem counts : loaded size sizeTy := by decide +kernel
theorem composed : loaded Vector.mapLength ty := by decide +kernel
theorem predicate : loaded Vector.proof Vector.goal := by decide +kernel
theorem mismatch : loaded build Vector.wrong = false := by decide +kernel

def loopBody := lam nat (lam (vec (var 0)) (app (app (var 2) (var 1)) (var 0)))
def loop := fix 1 sizeTy loopBody
def twins (body : Term) := group [(1,sizeTy,sizeBody),(1,sizeTy,body)] 0
def back := lam nat (lam (vec (var 0)) (casesOn "V" [] sizeMotive (var 0)
  (branchesFor (succ (app (app (var 6) (var 2)) (var 0))))))

theorem unchanged_guard : Graded.program 48 [numbers,vectors] [loop] [] loop sizeTy = false := by
  decide +kernel
theorem mutual_size : Graded.program 48 [numbers,vectors] [twins back] [] (twins back) sizeTy := by
  decide +kernel
theorem unchecked_sibling :
    (Graded.prepareAll 48 [numbers,vectors] [twins loopBody]).isSome = false := by decide +kernel

theorem client_normal : let r := rules (Graded.registry [numbers,vectors]) (fun _ _ => none) []
    SN r build ∧ SN r size ∧ SN r Vector.proof ∧ SN r Vector.goal := by
  have q := Graded.total (str := fun _ _ => none) predicate
  exact ⟨q.2.1 _ (by simp),q.2.1 _ (by simp),q.2.2.2.1,q.2.2.2.2.1⟩

end Tests

end Tautic.Dependent.Link.Inductive
