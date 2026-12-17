import Tautic.KernelFundamental
import Tautic.Checker

namespace Tautic.Kernel.CC.Example
open Tautic.Dependent Embed

-- λ A : Prop. λ P : A → Prop. λ x : A. λ h : P x. h
def predTy := Tm.pi (.var 0) prop
def px := Tm.app (.var 1) (.var 0)
def dependentId := Tm.lam prop (.lam predTy (.lam (.var 1) (.lam px (.var 0))))
def dependentIdTy := Tm.pi prop (.pi predTy (.pi (.var 1) (.pi px (wk px))))

def A (i : Nat) := Form.el (.var .prop i)
def predForm := Form.prod (A 0) .prop
def pxCode := Expr.app (.var (.arr .one .prop) 1) (.var .one 0)
def resultForm := Form.el (.all .prop (.all predForm
  (.all (A 1) (.all (.el pxCode) (ren Nat.succ pxCode)))))

theorem derivation : Derives [] dependentId dependentIdTy resultForm (.default .one) := by
  let g := bind prop .prop []
  let gp := bind predTy predForm g
  let gx := bind (.var 1) (A 1) gp
  have pa : Formed g (.var 0) (A 0) := .el (.var .here)
  have p : Formed g predTy predForm := .prod (by decide) pa .prop
  have a : Formed gp (.var 1) (A 1) := .el (.var (.there .here))
  have f : Derives gx (.var 1) (.pi (.var 2) prop) (.prod (A 2) .prop)
      (.var (.arr .one .prop) 1) := .var (.there .here)
  have x : Derives gx (.var 0) (.var 2) (A 2) (.var .one 0) := .var .here
  have h : Formed gx px (.el pxCode) := .el (.app f x)
  exact .intro .prop (.intro p (.intro a (.intro h (.var .here))))

theorem typed : Typed [] dependentId dependentIdTy := derivation.typed

theorem strong {r} (ok : Stable r) : SN r (raw dependentId) := strong_normalization ok derivation

-- The excluded target is itself well-formed.
theorem absurd_formed : Formed [] (.pi prop (.var 0)) absurdForm :=
  .el (.all .prop (.var .here))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked : Checker.check 24 [] dependentId dependentIdTy := by decide +kernel

end Tautic.Kernel.CC.Example
