import Tautic.KernelDynamicTests
import Tautic.KernelDynamicConversion

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

open Kernel.Reduce
variable {D : Kernel.Family} {ds : List Decl}
  {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

namespace ScalarTests
open Kernel (lam pi app strTy intTy intLit intOp strOp ind)
open Kernel.Term
open Tests (number)

def bool := ind "Bool"
def toInt (x : Term) := strOp .toZ [x]
def inc (x : Term) := intOp .add [x,intLit 1]
def test (x : Term) := intOp .le [inc (toInt x),intLit 5]
def predicate := pi bool (Kernel.sort .prop)
def premise := app (var 1) (test (var 0))
def goal := pi predicate (pi strTy (pi premise (app (var 2) (test (var 1)))))
def proof := lam predicate (lam strTy (lam premise (var 0)))
def f : Decl := ⟨"inc",pi intTy intTy,⟨lam intTy (inc (var 0)),true,false,false,1⟩⟩
def five := app (Kernel.const "inc") (intLit 4)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem accepted : check 48 number [] proof goal := by decide +kernel
theorem defined : check 32 number [f] five intTy := by decide +kernel
theorem correct : (run (computation number (fun _ _ => none) [f]) 6 five).val = intLit 5 :=
  by apply eq_of_beq; decide +kernel
theorem wrong_type : check 32 number [] (lam strTy (inc (var 0))) (pi strTy intTy) = false :=
  by decide +kernel
theorem wrong_arity : check 32 number [] (intOp .add [intLit 2]) intTy = false := by decide +kernel
theorem normal :
    SN (rules (database number) str []) proof ∧ SN (rules (database number) str []) goal :=
  ⟨(sound accepted).2.2.1,(sound accepted).2.2.2.1⟩

end ScalarTests
end Dynamic


end Tautic.Dependent.Link.Source
