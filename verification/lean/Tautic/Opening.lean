import Tautic.Control
import Tautic.NbE

namespace Tautic.Dependent.NbE.Opening
open Tautic.Control

-- A captured Scala value is interpreted at the depth at which it is used.
-- Raising that depth preserves old levels and weakens all free indices.
abbrev LevelValue := Nat → Val

def variableAt (l : Nat) : LevelValue := fun d => .free (d-l-1)

def decode (d : Nat) : List LevelValue → Env
  | [] => fun _ => .universe .prop
  | x :: xs => push (x d) (decode d xs)

def Scoped (d : Nat) (xs : List LevelValue) :=
  ∀ x ∈ xs, ∀ k, d ≤ k → x (k+1) = shift (x k)

theorem variable_scoped {d l : Nat} (h : l < d) (k : Nat) (hk : d ≤ k) :
    variableAt l (k+1) = shift (variableAt l k) := by
  simp [variableAt, shift]; omega

theorem decode_shift {d xs} (h : Scoped d xs) :
    decode (d+1) xs = shift ∘ decode d xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp) d (Nat.le_refl _)
    have ht := ih (fun v m => h v (by simp [m]))
    funext i; cases i <;> simp [decode, push, hx, ht]

def levels (xs : List LevelValue) (d n : Nat) :=
  (List.range n).foldl (fun e j => variableAt (d+j) :: e) xs

theorem levels_next (xs d n) :
    levels xs d (n+1) = variableAt (d+n) :: levels xs d n := by
  simp [levels, List.range_succ]

theorem levels_scoped {d xs} (h : Scoped d xs) (n : Nat) : Scoped (d+n) (levels xs d n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [levels_next]
    intro v m k hk
    rcases List.mem_cons.mp m with rfl | m
    · exact variable_scoped (d := d+n+1) (by omega) k hk
    · exact ih v m k (by omega)

def extend : Nat → Env → Env
  | 0, e => e
  | n+1, e => fresh (extend n e)

theorem decode_open {d xs} (h : Scoped d xs) (n : Nat) :
    decode (d+n) (levels xs d n) = extend n (decode d xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [levels_next, ← Nat.add_assoc, decode, decode_shift (levels_scoped h n), ih]
    simp [extend, fresh, variableAt]

def evaluateAt (d fuel : Nat) (xs : List LevelValue) (t : Tm) :=
  (eval fuel (decode d xs) t).map Subtype.val

def evalJob (d fuel : Nat) : Job LevelValue Tm Unit → Option Val
  | .eval xs t [] => evaluateAt d fuel xs t
  | _ => none

theorem opening_eval (a : Input LevelValue Tm Unit) (fuel : Nat)
    (vars : a.fresh = variableAt) (h : Scoped a.depth a.captured) :
    evalJob (a.depth+a.count) fuel (execute a openMany) =
      (eval fuel (extend a.count (decode a.depth a.captured)) a.body).map Subtype.val := by
  simp only [openMany, execute, binders, vars, evalJob, evaluateAt]
  rw [← decode_open h a.count]
  rfl

theorem closure_eval (a : Input LevelValue Tm Unit) (fuel : Nat) :
    evalJob a.depth fuel (execute a beta) =
      (eval fuel (push (a.argument a.depth) (decode a.depth a.captured)) a.body).map Subtype.val :=
  rfl

theorem closure_conversion (a : Input LevelValue Tm Unit) (fuel : Nat) (dom v : Val)
    (h : evalJob a.depth fuel (execute a beta) = some v) :
    Conv (.app (meaning (.fn dom a.body (decode a.depth a.captured)))
      (meaning (a.argument a.depth))) (meaning v) := by
  rw [closure_eval] at h
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact .trans (apply_correct _ _ _ _) r.property

end Tautic.Dependent.NbE.Opening
