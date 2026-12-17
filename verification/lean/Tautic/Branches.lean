import Tautic.Dependent

/- The branch equation of IndEntry.branchBodyType and NbE.applyMatch.
   Constructor and motive are arbitrary terms in the outer context. Constructor
   parameters have already been supplied. Result indices live under the fields. -/
namespace Tautic.Dependent
open Tm

def apps (f : Tm) (xs : List Tm) := xs.foldl app f

def close : List Tm → Sub
  | [], i => var i
  | x :: _, 0 => x
  | _ :: xs, i+1 => close xs i

def shiftN (k : Nat) := ren (fun i => i+k)

-- Input values in the environment are newest first. Constructors instead
-- take their arguments in declaration order (the reverse order).
def fieldVars : Nat → List Tm
  | 0 => []
  | k+1 => (fieldVars k).map wk ++ [var 0]

theorem close_wk (xs : List Tm) (x a) :
    sub (close (x :: xs)) (wk a) = sub (close xs) a := by
  rw [wk, sr]; rfl

theorem close_shift (xs : List Tm) (a) :
    sub (close xs) (shiftN xs.length a) = a := by
  have h (ys : List Tm) (i : Nat) : close ys (i + ys.length) = var i := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [close, Nat.add_assoc] using ih
  unfold shiftN
  rw [sr]
  have eq : close xs ∘ (fun i => i + xs.length) = var := funext (h xs)
  rw [eq, sub_id]

theorem close_fields (xs : List Tm) :
    (fieldVars xs.length).map (sub (close xs)) = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [fieldVars, List.map_map, Function.comp_def, close_wk, sub, close, ih]

theorem sub_apps (σ : Sub) (xs : List Tm) (f) :
    sub σ (apps f xs) = apps (sub σ f) (xs.map (sub σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

inductive Values (Γ : Ctx) : Ctx → List Tm → Prop where
  | empty : Values Γ Γ []
  | push {Δ xs a x} : Values Γ Δ xs → Typed Γ x (sub (close xs) a) → Values Γ (a :: Δ) (x :: xs)

theorem Values.wellTyped {Γ Δ xs} (ok : Values Γ Δ xs) : subOK Δ Γ (close xs) := by
  induction ok with
  | empty =>
    intro i a h
    change Typed _ (var i) (sub var a)
    rw [sub_id]; exact .variableK h
  | push _ hx ih =>
    intro i t h
    cases h with
    | here => rw [close_wk]; exact hx
    | there h => rw [close_wk]; exact ih h

def branchType (motive ctor : Tm) (indices : List Tm) (k : Nat) :=
  app (apps (shiftN k motive) indices) (apps (shiftN k ctor) (fieldVars k))

theorem iota_preservation {Γ Δ xs motive ctor indices body}
    (ok : Values Γ Δ xs)
    (branch : Typed Δ body (branchType motive ctor indices xs.length)) :
    Typed Γ (sub (close xs) body)
      (app (apps motive (indices.map (sub (close xs)))) (apps ctor xs.reverse)) := by
  have result := branch.substitute ok.wellTyped
  simpa only [branchType, sub, sub_apps, close_shift, close_fields] using result

end Tautic.Dependent
