import Tautic.KernelSourceNat
import Tautic.KernelInlineCheck

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

variable {reg : Kernel.Registry} {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}
  {ds : List Decl}

def accepts (n : Nat) (ds : List Decl) (t a : Term) :=
  verify naturals n ds t a || unfolded naturals n ds t a

theorem safe (ar : reg.params "N" = some 0) (p : accepts n ds t a) :
    (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
    SN (rules reg str ds) a ∧ a ≠ bot := by
  rcases Bool.or_eq_true_iff.mp p with q | q
  · exact program ar q
  · exact expanded (reg := reg) (str := str) (fun ok => certified ok ar) q

theorem consistent_program (reg : Kernel.Registry) (ar : reg.params "N" = some 0)
    (n ds t) : accepts n ds t bot = false := by
  cases h : accepts n ds t bot with
  | false => rfl
  | true => exact False.elim ((safe (str := fun _ _ => none) ar h).2.2.2 rfl)

theorem policy (ar : reg.params "N" = some 0) (p : accepts n ds t a) (ground : Term → Prop) :
    Acc (fun u v => Kernel.PolicyStep (rules reg str ds) (library ds) ground v u) t := by
  have lib : prepare ds := by
    rcases Bool.or_eq_true_iff.mp p with q | q
    · exact (Bool.and_eq_true_iff.mp q).1
    · simp only [unfolded,Bool.and_eq_true] at q
      exact q.1.1
  exact Kernel.policy_normalization (safe_library lib) ground (safe (str := str) ar p).2.1

namespace Conversion
open Kernel (lam pi app const sort)
open Kernel.NatExample
open Kernel.Term

def aliasTy : Decl := ⟨"Number",sort (.type 0),⟨nat,true,false,false,0⟩⟩
def ident : Decl := ⟨"id",pi (const "Number") (const "Number"),
  ⟨lam nat (var 0),true,false,false,1⟩⟩
def lib := [aliasTy,ident]

-- The goal replaces P (id x) by P x only in the result.
def goal := pi (pi nat (sort .prop)) (pi nat (pi (app (var 1)
  (app (const "id") (var 0))) (app (var 2) (var 1))))
def proof := lam (pi nat (sort .prop)) (lam (const "Number")
  (lam (app (var 1) (app (const "id") (var 0))) (var 0)))

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem needs_delta : verify naturals 64 lib proof goal = false := by decide +kernel
theorem accepted : accepts 64 lib proof goal := by decide +kernel
theorem opaque_rejected :
    accepts 64 [aliasTy,{ ident with value := {ident.value with transparent := false} }]
      proof goal = false := by decide +kernel

theorem normal (ar : reg.params "N" = some 0) :
    SN (rules reg str lib) proof ∧ SN (rules reg str lib) goal :=
  ⟨(safe ar accepted).2.1,(safe ar accepted).2.2.1⟩

end Conversion

end Tautic.Dependent.Link.Source
