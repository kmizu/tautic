import Tautic.KernelSystemF
import Tautic.Checker

namespace Tautic.Kernel.SystemF
open Tautic.Dependent Embed

def idTy := Tm.pi prop (.pi (.var 0) (.var 1))
def poly := Tm.lam prop (.lam (.var 0) (.var 0))
def self := Tm.app (.app poly idTy) poly

theorem id_formula : Formula [] idTy := by
  refine ⟨.all (.arrow (.atom 0) (.atom 1)),?_⟩
  exact .piK (i := .type 0) (j := .prop) (.universeK (a := .prop) rfl)
    (.piK (i := .prop) (j := .prop) (.variableK .here) (.variableK (.there .here)))

theorem poly_derives : Derives [] poly idTy := by
  apply Derives.gen
  apply Derives.intro (b := .var 0)
  · exact ⟨.atom 0, .variableK .here⟩
  · exact .hyp .here ⟨.atom 1,.variableK (.there .here)⟩

theorem self_derives : Derives [] self idTy := by
  apply Derives.elim id_formula _ poly_derives
  exact Derives.spec (.arrow (.atom 0) (.atom 1)) poly_derives id_formula

theorem self_normalizes {r} (ok : Stable r) : SN r (raw self) :=
  strong_normalization ok self_derives

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem checked :
    Checker.check 24 [] poly idTy ∧ Checker.check 24 [] self idTy := by decide +kernel

end Tautic.Kernel.SystemF
