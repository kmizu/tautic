import Tautic.KernelRecheck
import Tautic.KernelPolyCheck
import Tautic.KernelDependentCheck

namespace Tautic.Kernel.CC
open Tautic.Dependent Embed

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem poly_rechecked : accepted SystemF.poly SystemF.idTy := by decide +kernel
theorem self_rechecked : accepted SystemF.self SystemF.idTy := by decide +kernel
theorem dependent_rechecked : accepted Example.dependentId Example.dependentIdTy := by decide +kernel

-- A genuine type-level function and its application to an open proposition.
def predId := Tm.lam prop (.var 0)
def predUse := Tm.lam prop (.app predId (.var 0))
theorem higher_rechecked : accepted predUse (.pi prop prop) := by decide +kernel

-- Terms outside this checker's fragment are not negative results about
-- Tautic. An input may also be checked by the independent NbE checker.
def certified (n : Nat) (t a : Tm) := Checker.check n [] t a && accepted t a n

theorem certified_sound {n t a} {r : Rules} (ok : Stable r) (h : certified n t a) :
    Typed [] t a ∧ inScope 0 (raw t) ∧ SN r (raw t) := by
  simp only [certified,Bool.and_eq_true] at h
  obtain ⟨c,p⟩ := h
  have ht := Checker.check_sound c
  exact ⟨ht,scope ht,(accepted_sound ok p).2⟩

theorem certified_consistent (t : Tm) (n : Nat) :
    certified n t (.pi prop (.var 0)) = false := by
  simp [certified,rejects_absurd]

-- Conversion cannot be recovered just by comparing the raw de Bruijn trees.
def betaTarget := Tm.pi prop (.pi (.var 0) (.app predId (.var 1)))
def endo := Tm.pi prop prop
def functional := Tm.pi endo prop
def applyPred := Tm.app (.var 1) (.var 0)
def etaId := Tm.lam functional (.lam endo (.lam applyPred (.var 0)))
def etaTarget := Tm.pi functional (.pi endo (.pi applyPred
  (.app (.var 2) (.lam prop (.app (.var 2) (.var 0))))))

theorem beta_rechecked : certified 32 SystemF.poly betaTarget := by decide +kernel

theorem eta_rechecked : certified 32 etaId etaTarget := by decide +kernel

def hiddenPi := Tm.app predId (.pi (.var 0) (.var 1))
def applyHidden := Tm.lam prop (.lam hiddenPi (.lam (.var 1) (.app (.var 1) (.var 0))))
def hiddenTy := Tm.pi prop (.pi hiddenPi (.pi (.var 1) (.var 2)))

theorem hidden_rechecked : certified 32 applyHidden hiddenTy := by decide +kernel

theorem bad_conversion :
    accepted SystemF.poly (.pi prop (.pi (.var 0) (.pi prop (.var 0)))) = false := by
  decide +kernel

end Tautic.Kernel.CC
