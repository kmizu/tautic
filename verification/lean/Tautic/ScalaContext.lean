import Tautic.Checker

namespace Tautic.Dependent.ScalaContext
open Tm

-- Term.shift on the core fragment, for nonnegative shifts and unbounded indices.
def shift (d k : Nat) : Tm → Tm
  | sort s => sort s
  | var i => var (if i ≥ k then i+d else i)
  | lam a b => lam (shift d k a) (shift d (k+1) b)
  | pi a b => pi (shift d k a) (shift d (k+1) b)
  | app a b => app (shift d k a) (shift d k b)

def bump (d k i : Nat) := if i ≥ k then i+d else i

theorem shift_ren (t : Tm) (d k : Nat) : shift d k t = ren (bump d k) t := by
  have step (j : Nat) : liftR (bump d j) = bump d (j+1) := by
    funext i; cases i <;> simp [liftR, bump] <;> split <;> omega
  induction t generalizing k with
  | var => rfl
  | _ => simp [shift, ren, *]

-- LocalCtx.lookupType selects first, then shifts once by index + 1.
def lookupType (Γ : Ctx) (i : Nat) := Γ[i]?.map (shift (i+1) 0)

theorem lookup_correspondence (Γ : Ctx) (i : Nat) :
    lookupType Γ i = (Checker.lookup Γ i).map Subtype.val := by
  have one (a : Tm) : shift 1 0 a = wk a := by
    unfold wk; rw [shift_ren]; congr 1; funext i; simp [bump]
  have more (a : Tm) (n : Nat) : shift (n+1) 0 a = wk (shift n 0 a) := by
    unfold wk; rw [shift_ren, shift_ren, rr]; congr 1; funext i; simp [bump, Nat.add_assoc]
  induction Γ generalizing i with
  | nil => simp [lookupType, Checker.lookup]
  | cons a Γ ih =>
    cases i with
    | zero => simp [lookupType, Checker.lookup, one]
    | succ i =>
      have h : lookupType (a :: Γ) (i+1) = (lookupType Γ i).map wk := by
        simp only [lookupType, List.getElem?_cons_succ]
        cases Γ[i]? <;> simp [more]
      rw [h, ih]
      simp only [Checker.lookup]
      cases Checker.lookup Γ i <;> rfl

-- buildEvalEnv without lets prepends the current depth for each new binder.
def levels : Nat → List Nat
  | 0 => []
  | d+1 => d :: levels d

theorem quote_level (d i : Nat) (h : i < d) :
    (levels d)[i]? = some (d-i-1) ∧ d-(d-i-1)-1 = i := by
  constructor
  · induction d generalizing i with
    | zero => omega
    | succ d ih =>
      cases i with
      | zero => simp [levels]
      | succ i => simp [levels, ih i (by omega)]
  · omega

theorem quote_under_binder {d l : Nat} (h : l < d) :
    var (d+1-l-1) = wk (var (d-l-1)) := by
  simp [wk, ren]; omega

end Tautic.Dependent.ScalaContext
