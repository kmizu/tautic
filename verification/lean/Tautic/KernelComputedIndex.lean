import Tautic.KernelDynamicConversion
import Tautic.KernelDynamicTests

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

namespace Tests
open Kernel.NatExample
open Kernel (app pi lam)
open Kernel.Term

def noStr : Kernel.StrOp → List Kernel.Input → Option Kernel.Output := fun _ _ => none
def predicateTy := pi nat (Kernel.sort .prop)
def atIndex (x : Term) := pi predicateTy (pi (app (var 0) x) (app (var 1) x))
def identityAt (x : Term) := lam predicateTy (lam (app (var 0) x) (var 0))

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem computes : (run (computation number noStr []) 48 (raw Naturals.client)).val = zero :=
  by apply eq_of_beq; decide +kernel

theorem needs_computation :
    check 48 number [] (raw Naturals.theoremTerm) (atIndex zero) = false := by decide +kernel

theorem converted :
    convert noStr 48 number [] (raw Naturals.theoremTerm) (atIndex zero) := by decide +kernel

theorem reverse :
    convert noStr 48 number [] (identityAt zero) (atIndex (raw Naturals.client)) :=
  by decide +kernel

theorem wrong_value :
    convert noStr 48 number [] (raw Naturals.theoremTerm) (atIndex (succ zero)) = false :=
  by decide +kernel

theorem reaches_zero : Kernel.Steps (computation number noStr []) (raw Naturals.client) zero :=
  computes ▸ (run _ _ _).property

end Tests
end Dynamic


end Tautic.Dependent.Link.Source
