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

def universe0 := Kernel.sort (.type 0)
def listOf (a : Term) := app (ind "L") a
def lists : Kernel.Family :=
  ⟨"L",[universe0],[],.type 0,[⟨"Empty",[],[],[]⟩,
    ⟨"Push",[var 0,listOf (var 1)],[],[false,false]⟩],false⟩
def emptyAt (a : Term) := app (ctor "L" "Empty") a
def push (a x xs : Term) := Kernel.apps (ctor "L" "Push") [a,x,xs]
def lengthTy := pi universe0 (pi (listOf (var 0)) nat)
def lengthMot := lam (listOf (var 1)) nat
def lengthStep := succ (app (app (var 4) (var 3)) (var 0))
def lengthBody := lam universe0 (lam (listOf (var 0))
  (casesOn "L" [var 1] lengthMot (var 0) [("Empty",0,zero),("Push",2,lengthStep)]))
def length := fix 1 lengthTy lengthBody

def concatTy := pi universe0 (pi (listOf (var 0)) (pi (listOf (var 1)) (listOf (var 2))))
def concatMot := lam (listOf (var 2)) (listOf (var 3))
def concatStep := push (var 4) (var 1) (Kernel.apps (var 5) [var 4,var 3,var 0])
def concat := fix 2 concatTy (lam universe0 (lam (listOf (var 0)) (lam (listOf (var 1))
  (casesOn "L" [var 2] concatMot (var 0) [("Empty",0,var 1),("Push",2,concatStep)]))))
def singleN := push nat zero (emptyAt nat)
def pairN := Kernel.apps concat [nat,singleN,singleN]
def countN := Kernel.apps length [nat,pairN]

theorem generic_family : Inductive.check 48 [numbers,lists] [] singleN (listOf nat) := by
  decide +kernel
theorem generic_guard : Graded.program 48 [numbers,lists] [length,concat] [] countN nat := by
  decide +kernel
theorem generic_checked : Branches.program 48 [numbers,lists] [length,concat] [] countN nat := by
  decide +kernel

end Tests

end Tautic.Dependent.Link.Inductive
