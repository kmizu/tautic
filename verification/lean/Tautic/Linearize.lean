import Tautic.Arithmetic

namespace Tautic.Arithmetic

-- One atom index for each distinct opaque term (including nonlinear products).
-- Atom assignment is outside the theorem; valuations need not be injective.
def basis : (n : Nat) → Fin n → Lin n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (.term 1 (lit n 0)) (fun j => .term 0 (basis n j)) i

variable {n : Nat}

theorem eval_basis (i : Fin n) (ρ) : eval (basis n i) ρ = ρ i.val := by
  induction n generalizing ρ with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [basis, eval]
    | succ j => simp [basis, eval, ih]

inductive Expr (k : Nat) where
  | literal (c : Int)
  | atom (i : Fin k)
  | neg (a : Expr k)
  | plus (a b : Expr k)
  | minus (a b : Expr k)
  | mulLeft (c : Int) (a : Expr k)
  | mulRight (a : Expr k) (c : Int)

def value (ρ : Nat → Int) : Expr n → Int
  | .literal c => c
  | .atom i => ρ i.val
  | .neg a => -value ρ a
  | .plus a b => value ρ a + value ρ b
  | .minus a b => value ρ a - value ρ b
  | .mulLeft c a => c * value ρ a
  | .mulRight a c => value ρ a * c

def linearize : Expr n → Lin n
  | .literal c => lit n c
  | .atom i => basis n i
  | .neg a => scale (-1) (linearize a)
  | .plus a b => add (linearize a) (linearize b)
  | .minus a b => sub (linearize a) (linearize b)
  | .mulLeft c a | .mulRight a c => scale c (linearize a)

theorem linearization_sound (e : Expr n) (ρ) : eval (linearize e) ρ = value ρ e := by
  induction e <;> simp [linearize, value, eval_basis, *, Int.mul_comm]

inductive Cmp where
  | le | lt | eq

def compareZ (op : Cmp) (a b : Int) : Bool :=
  match op with
  | .le => a ≤ b
  | .lt => a < b
  | .eq => a == b

def classify (a b : Expr n) (op : Cmp) (expected : Bool) : Target n :=
  let x := linearize a
  let y := linearize b
  match op, expected with
  | .le, true => .le (sub x y)
  | .le, false => .le (add (sub y x) (lit n 1))
  | .lt, true => .le (add (sub x y) (lit n 1))
  | .lt, false => .le (sub y x)
  | .eq, true => .eq x y
  | .eq, false => .ne x y

theorem classify_correct (a b : Expr n) (op : Cmp) (expected : Bool) (ρ) :
    trueAt ρ (classify a b op expected) ↔ compareZ op (value ρ a) (value ρ b) = expected := by
  cases op <;> cases expected <;>
    simp [classify, trueAt, linearization_sound, compareZ] <;> omega

theorem comparison_certified (a b : Expr n) (op : Cmp) (expected : Bool)
    (ws aux : List (Witness n)) (ok : verify ws aux (classify a b op expected))
    (ρ) (hyp : ∀ w ∈ ws ++ aux, holds ρ w) :
    compareZ op (value ρ a) (value ρ b) = expected :=
  (classify_correct a b op expected ρ).mp (certificate_sound ok ρ hyp)

end Tautic.Arithmetic
