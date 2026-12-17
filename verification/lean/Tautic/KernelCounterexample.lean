import Tautic.KernelReduction

/- Exact nameless terms from PrimitiveBoundarySuite. This is a regression
   theorem about the pre-fix redexes. The current checker rejects the family
   before admitting the first cast. -/
namespace Tautic.Kernel.Old
open Term

def bit := ind "Bit"
def yes := ctor "Bit" "T"
def no := ctor "Bit" "F"
def family := ind "I"
def arr := pi bit bit
def zero := sort (.type 0)
def prop := sort .prop
def empty := ind "False"

def token (c : String) (b : Term) := app (ctor "I" c) b

def classify (c : String) (s onT onF z : Term) :=
  let arm := fun name => if name == c then
    casesOn "Bit" [] (lam bit s) (var 0) [("T",0,onT),("F",0,onF)] else onF
  casesOn "I" [] (lam family s) z [("C",1,arm "C"), ("D",1,arm "D")]

def equality (c : String) (y : Term) :=
  apps (ind "Eq") [family,token c yes,y]

def transport (c : String) (s onT onF u : Term) :=
  let x := token c yes
  let motive := lam family (lam (equality c (var 0)) (classify c s onT onF (var 1)))
  letE (equality c (token c no)) (apps (ctor "Eq" "Refl") [family,x])
    (casesOn "Eq" [family,x] motive (var 0) [("Refl",0,rename Nat.succ u)])

def bogus := transport "C" (sort (.type 1)) zero prop bit
def absurd := transport "D" prop (pi empty empty) empty (lam empty (var 0))
def delta := lam bit (app (transport "D" zero bit arr (var 0)) (var 0))
def loop := app delta (transport "D" zero arr bit delta)
def omega := lam bit (app (var 0) (var 0))

theorem transport_steps (r : Rules) (eq : r.parameters "Eq" = some 2)
    (c : String) (s onT onF u : Term) :
    Steps r (transport c s onT onF u) u := by
  let x := token c yes
  let m := lam family (lam (equality c (var 0)) (classify c s onT onF (var 1)))
  let proof := apps (ctor "Eq" "Refl") [family,x]
  let body := casesOn "Eq" [family,x] m (var 0) [("Refl",0,rename Nat.succ u)]
  have a := Step.root (r := r) (Root.zeta (equality c (token c no)) proof body)
  let payload := subst (lift 0 (replace [proof])) (rename Nat.succ u)
  let bs : List Branch := [("Refl",0,payload)]
  have b := Step.root (Root.iota (r := r) (ps := [family,x]) (params := [family,x])
    (m := subst (lift 0 (replace [proof])) m) (name := "Refl") (fields := [])
    (bs := bs) (t := payload) eq (by rfl))
  have cancel : payload = u := by
    unfold payload
    exact drop_shift _ _
  have finish : subst (replace []) payload = u := by
    rw [cancel, show replace [] = var by funext i; simp [replace], subst_id]
  exact .tail (.tail .refl a) (finish ▸ b)

theorem bogus_reduces (r : Rules) (eq : r.parameters "Eq" = some 2) :
    Steps r bogus bit :=
  transport_steps r eq "C" (sort (.type 1)) zero prop bit

theorem absurd_reduces (r : Rules) (eq : r.parameters "Eq" = some 2) :
    Steps r absurd (lam empty (var 0)) :=
  transport_steps r eq "D" prop (pi empty empty) empty (lam empty (var 0))

theorem loop_not_sn (r : Rules) (eq : r.parameters "Eq" = some 2) :
    ¬ SN r loop := by
  have step : Step r (app omega omega) (app omega omega) :=
    .root (.beta bit (app (var 0) (var 0)) omega)
  have h : Steps r delta omega :=
    stepsUnder (stepsLeft (transport_steps r eq "D" zero bit arr (var 0)) (var 0))
      .lam [plain bit] 1 []
  have p : Steps r loop (app delta delta) :=
    stepsRight delta (transport_steps r eq "D" zero arr bit delta)
  intro sn
  exact no_cycle (sn_steps sn (p.trans ((stepsLeft h delta).trans (stepsRight omega h))))
    ⟨_,step,.refl⟩

end Tautic.Kernel.Old
