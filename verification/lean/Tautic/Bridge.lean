import Tautic.Policy
import Tautic.Rules
import Tautic.Guards
import Tautic.Arithmetic

namespace Tautic
open SortK

-- The JVM input is a signed Int, before conversion to mathematical levels.
theorem level_bridge (i : Int) (bound : i ≤ 2147483647) :
    Policy.levelOK (decide (i < 0)) (decide (i = 2147483647)) = true ↔
    0 ≤ i ∧ (succK (type i.toNat)).isSome = true := by
  simp [Policy.levelOK, Policy.Ops.neg, Policy.Ops.either, succK, limit]
  omega

-- The Rust kernel stores a universe as one unsigned number.
def levelCode : SortK → Nat
  | prop => 0
  | type i => i+1

theorem level_code (s : SortK) :
    Policy.levelOK false (decide (2147483648 ≤ levelCode s)) = (succK s).isSome := by
  cases s with
  | prop => rfl
  | type i =>
    simp only [Policy.levelOK, Policy.Ops.neg, Policy.Ops.either, levelCode, succK, limit]
    by_cases h : i < 2147483647 <;> simp [h] <;> omega

theorem elimination_bridge (src dst cs) :
    Policy.elimination (decide (src = prop)) (decide (dst = prop)) (singletonOK cs) =
    elimOK src dst cs := by
  cases src <;> cases dst <;> rfl

theorem singleton_bridge (fs) :
    List.all fs (fun f : Field => Policy.singletonField f.proof f.forced) =
    singletonOK [fs] := rfl

theorem bool_bridge (d : InductiveK) :
    Policy.primitiveBool (decide (d.sort = type 0)) (decide (d.params = [] ∧ d.indices = []))
      (decide (d.ctors = [trueC, falseC])) (decide (d.ctors = [falseC, trueC])) = boolOK d := by
  simp [Policy.primitiveBool, Policy.Ops.both, Policy.Ops.either, boolOK, Bool.and_assoc]

theorem eq_bridge (d : InductiveK) :
    Policy.primitiveEq (decide (d.sort = prop)) (decide (d.params = [.type0, .var 0]))
      (decide (d.indices = [.var 1])) (decide (d.ctors = [reflC])) = eqOK d := by
  simp [Policy.primitiveEq, Policy.Ops.both, eqOK, Bool.and_assoc]

open Guards
theorem child_bridge (p : Path) (same recursive : Bool) :
    Policy.recursiveChild same (mark p != .plain) recursive = true ↔
    mark (.child p (same && recursive)) = .smaller := by
  cases same <;> cases recursive <;> cases e : mark p <;> simp [mark, e] <;> decide

namespace Arithmetic
def constVal {n : Nat} : Lin n → Int
  | .const c => c
  | .term _ s => constVal s

def zeroCoeffs {n : Nat} : Lin n → Bool
  | .const _ => true
  | .term a s => a == 0 && zeroCoeffs s

def sameCoeffs {n : Nat} : Lin n → Lin n → Bool
  | .const _, .const _ => true
  | .term a s, .term b t => a == b && sameCoeffs s t

theorem positive_bridge {n} (s : Lin n) :
    (zeroCoeffs s && decide (constVal s > 0)) = positiveConst s := by
  induction s <;> simp [zeroCoeffs, constVal, positiveConst, Bool.and_assoc, *]

theorem slack_bridge {n} (s t : Lin n) :
    (sameCoeffs s t && decide (constVal s ≥ constVal t)) = sameAndStronger s t := by
  induction s <;> cases t <;> simp [sameCoeffs, constVal, sameAndStronger, Bool.and_assoc, *]

theorem implication_bridge {n} (s t : Lin n) :
    Policy.linearImplication (zeroCoeffs s) (decide (constVal s > 0))
      (sameCoeffs s t) (decide (constVal s ≥ constVal t)) = impliesLe s t := by
  unfold impliesLe
  rw [← positive_bridge, ← slack_bridge]
  rfl
end Arithmetic
end Tautic
