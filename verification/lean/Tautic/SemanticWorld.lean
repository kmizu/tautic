import Tautic.SemanticTypes

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

structure Binding where
  a : Code
  x : Code
  v : Obj

abbrev World := Nat → Binding

def shift (W : World) (a x : Code) (v : Obj) : World
  | 0 => ⟨a,x,v⟩
  | i+1 => W i

def interp (W : World) : Sub := fun i => reprTm (W i).x

def atCode (σ : Sub) : Code → Code :=
  Quotient.lift (code σ) (fun _ _ h => quoted.mpr (Conv.substitute h σ))

def move (ρ : Ren) : Code → Code :=
  Quotient.lift (fun t => quoteTm (ren ρ t)) (fun _ _ h => quoted.mpr (Conv.rename h ρ))

abbrev denote (W : World) := atCode (interp W)
abbrev under (W : World) := atCode (liftS (interp W))

variable {W V Z : World} {a b f t x y : Code} {ρ τ : Ren} {u : Obj}

theorem denote_var (W i) : denote W (var i) = (W i).x := repr_eq _

theorem denote_app (W f x) : denote W (app f x) = app (denote W f) (denote W x) := by
  induction f using Quotient.ind
  induction x using Quotient.ind
  rfl

theorem denote_pi (W a b) : denote W (pi a b) = pi (denote W a) (under W b) := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rfl

theorem shift_interp (W a x u) : interp (shift W a x u) = push (interp W) (reprTm x) := by
  funext i; cases i <;> rfl

theorem shift_denote (W a x u t) :
    denote (shift W a x u) t = plug (under W t) x := by
  induction t using Quotient.ind with
  | _ t =>
    change code (interp (shift W a x u)) t = plug (code (liftS (interp W)) t) x
    rw [shift_interp,open_eq]

theorem move_app (ρ f x) : move ρ (app f x) = app (move ρ f) (move ρ x) := by
  induction f using Quotient.ind
  induction x using Quotient.ind
  rfl

theorem move_id (t) : move id t = t := by
  induction t using Quotient.ind with
  | _ t => exact congrArg quoteTm (Parallel.ren_identity t)

theorem move_comp (ρ τ t) : move τ (move ρ t) = move (τ ∘ ρ) t := by
  induction t using Quotient.ind with
  | _ t => exact congrArg quoteTm (rr t τ ρ)

def Preserves (W V : World) (ρ : Ren) := ∀ i, V (ρ i) = W i

theorem Preserves.refl (W) : Preserves W W id := fun _ => rfl
theorem Preserves.succ (W a x u) : Preserves W (shift W a x u) Nat.succ := fun _ => rfl
theorem Preserves.comp (h : Preserves W V ρ) (k : Preserves V Z τ) :
    Preserves W Z (τ ∘ ρ) := fun i => (k _).trans (h i)

theorem Preserves.denote_eq (h : Preserves W V ρ) (t) :
    denote V (move ρ t) = denote W t := by
  induction t using Quotient.ind with
  | _ t =>
    change quoteTm (sub (interp V) (ren ρ t)) = quoteTm (sub (interp W) t)
    rw [sr,show interp V ∘ ρ = interp W from by funext i; simp [interp,h i]]

theorem Preserves.under_eq (h : Preserves W V ρ) (t) :
    under V (move (liftR ρ) t) = under W t := by
  induction t using Quotient.ind with
  | _ t =>
    change quoteTm (sub (liftS (interp V)) (ren (liftR ρ) t)) = quoteTm (sub (liftS (interp W)) t)
    have k : liftS (interp V) ∘ liftR ρ = liftS (interp W) := by
      funext i; cases i <;> simp [liftR,liftS,interp,h _]
    rw [sr,k]

end
end Tautic.Dependent.Sem
