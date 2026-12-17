import Tautic.KernelSizedRaw
import Tautic.KernelNat

namespace Tautic.Kernel.Sized.Tests
open Term NatExample

def numbers : Schema := ⟨"N",[("Z",[]),("S",[.data .any])]⟩
def loop := fix 0 ty (lam nat (app (var 1) (var 0)))
def badGroup := group [(0,ty,body 0),(0,ty,lam nat (app (var 2) (var 0)))] 0

-- A higher-order field is applied to an earlier argument. The
-- decreasing argument is second. The let keeps its size information.
def ord := ind "Ord"
def limit : Schema := ⟨"Ord",[("Leaf",[]),("Lim",[.arr .int (.data .any)])]⟩
def domain := pi intTy ord
def signature := pi intTy (pi ord ord)
def descend := fix 1 signature (lam intTy (lam ord
  (casesOn "Ord" [] (lam ord ord) (var 0)
    [("Leaf",0,ctor "Ord" "Leaf"),("Lim",1,letE domain (var 0)
      (app (app (var 4) (var 3)) (app (var 0) (var 3))))])))

def nonPositive : Schema := ⟨"Ord",[("Bad",[.arr (.data .any) .int])]⟩
def alias := lam nat (letE nat (var 0) (split (var 0) (app (var 3) (var 0))))
def ret := fix 0 (pi nat (pi intTy intTy))
  (lam nat (lam intTy (casesOn "N" [] (lam nat intTy) (var 1)
    [("Z",0,var 0),("S",1,app (app (var 3) (var 0)) (var 1))])))

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem countdown_ok : verify numbers 16 countdown ty := by decide +kernel
theorem mutual_ok (b : Bool) : verify numbers 16 (alternate b) ty := by
  cases b <;> decide +kernel
theorem higher_ok : verify limit 24 descend signature := by decide +kernel
theorem alias_ok : verify numbers 16 (fix 0 ty alias) ty := by decide +kernel
theorem trailing_ok : verify numbers 16 ret (pi nat (pi intTy intTy)) := by decide +kernel
theorem loop_rejected : verify numbers 16 loop ty = false := by decide +kernel
theorem other_rejected : verify numbers 16 badGroup ty = false := by decide +kernel
theorem invalid_index : verify numbers 16 (group defs 2) ty = false := by decide +kernel
theorem bad_guard : verify numbers 16 (fix 1 ty (body 0)) ty = false := by decide +kernel
theorem negative : verify nonPositive 16 (ctor "Ord" "Bad") (pi (pi ord intTy) ord) = false :=
  by decide +kernel
theorem wrong_binder : verify numbers 16
    (node (.group [0] 0) [(0,ty),(2,body 0)]) ty = false := by decide +kernel

theorem higher_normal {r : Rules} (ok : Stable r) (ar : r.parameters "Ord" = some 0) :
    SN r descend := (verified ok ar higher_ok).2.1

end Tautic.Kernel.Sized.Tests
