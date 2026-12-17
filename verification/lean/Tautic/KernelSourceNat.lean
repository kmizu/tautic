import Tautic.KernelImport
import Tautic.KernelLinkedNat

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

open Naturals Kernel.NatExample

def naturals : Header := ⟨context,values⟩

theorem certified (ok : Stable r) (arity : r.parameters "N" = some 0) :
    Certified r naturals :=
  ⟨env ok arity,⟨6,by rfl,rfl⟩,rfl⟩

variable {reg : Kernel.Registry} {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}
  {ds : List Decl}

theorem program (arity : reg.params "N" = some 0) (p : verify naturals n ds t a) :
    (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
    SN (rules reg str ds) a ∧ a ≠ bot :=
  verified (reg := reg) (str := str) (fun ok => certified ok arity) p

theorem program_consistent (reg : Kernel.Registry) (arity : reg.params "N" = some 0)
    (n ds t) : verify naturals n ds t bot = false := by
  cases h : verify naturals n ds t bot with
  | false => rfl
  | true => exact False.elim ((program (str := fun _ _ => none) arity h).2.2.2 rfl)

namespace Example
open Kernel (lam pi app letE const sort)
open Kernel.Term

-- The local type alias is needed to typecheck the lambda body and the
-- call of the imported recursive function.
def first : Decl :=
  ⟨"run",pi nat nat,
    ⟨letE (sort (.type 0)) nat (lam (var 0) (app (alternate true) (succ (var 0)))),
      true,false,true,1⟩⟩

def second : Decl :=
  ⟨"result",nat,⟨app (const "run") (app countdown zero),false,false,false,0⟩⟩

def predTy := pi nat (sort .prop)
def goal := pi predTy (pi (app (var 0) (const "result")) (app (var 1) (const "result")))
def proof := lam predTy (lam (app (var 0) (const "result")) (var 0))

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem accepted : verify naturals 48 [first,second] proof goal := by decide +kernel
theorem forward_rejected : verify naturals 48 [second,first] proof goal = false := by decide +kernel
theorem mismatch : verify naturals 48 [first,second] proof nat = false := by decide +kernel
theorem total (arity : reg.params "N" = some 0) :
    SN (rules reg str [first,second]) first.value.body ∧
    SN (rules reg str [first,second]) second.value.body ∧
    SN (rules reg str [first,second]) proof ∧ SN (rules reg str [first,second]) goal := by
  obtain ⟨h,u,v,_⟩ := program (str := str) arity accepted
  exact ⟨(h first (by simp)).2.1,(h second (by simp)).2.1,u,v⟩

end Example

end Tautic.Dependent.Link.Source
