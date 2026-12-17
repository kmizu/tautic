import Tautic.KernelDynamicCheck
import Tautic.KernelSizedTests
import Tautic.KernelSourceConversion

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

namespace Tests
open Kernel.NatExample
open Kernel.Sized.Tests (descend signature badGroup loop ord)

def number : Kernel.Family := ⟨"N",[],[],.type 0,
  [⟨"Z",[],[],[]⟩,⟨"S",[nat],[],[]⟩],false⟩
def ordinal : Kernel.Family := ⟨"Ord",[],[],.type 0,
  [⟨"Leaf",[],[],[]⟩,⟨"Lim",[Kernel.pi Kernel.intTy ord],[],[]⟩],false⟩
def bad : Kernel.Family := ⟨"Ord",[],[],.type 0,
  [⟨"Bad",[Kernel.pi ord Kernel.intTy],[],[true]⟩],true⟩

def raw (t : Tm) := Kernel.subst Naturals.values (Kernel.Embed.raw t)
def program := [Example.first,Example.second]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem main : check 48 number program Example.proof Example.goal := by decide +kernel
theorem higher : check 32 ordinal [] descend signature := by decide +kernel
theorem negative : check 32 bad [] ord (Kernel.sort (.type 0)) = false := by decide +kernel
theorem self : check 16 number [] loop ty = false := by decide +kernel
theorem sibling : check 16 number [] badGroup ty = false := by decide +kernel
theorem predicate : check 48 number [] (raw Naturals.theoremTerm) (raw Naturals.theoremType) :=
  by decide +kernel
theorem with_delta : check 64 number Conversion.lib Conversion.proof Conversion.goal :=
  by decide +kernel

theorem whole {str} :
    let r := rules (database number) str program
    SN r Example.first.value.body ∧ SN r Example.second.value.body ∧
    SN r Example.proof ∧ SN r Example.goal := by
  obtain ⟨_,all,x,y,_⟩ := sound (str := str) main
  exact ⟨(all _ (by simp [program])).2.1,(all _ (by simp [program])).2.1,x,y⟩

end Tests
end Dynamic


end Tautic.Dependent.Link.Source
