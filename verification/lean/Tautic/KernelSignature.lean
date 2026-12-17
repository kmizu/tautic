import Tautic.KernelFamilyModules
import Tautic.KernelNative

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}


def Signature.chain (as : List Signature) (b : Signature) := as.foldr Signature.arrow b

def Signature.parts : Signature → List Signature × Signature
  | .erased => ([],.erased)
  | .atom id => ([],.atom id)
  | .arrow a b => (a::b.parts.1,b.parts.2)

theorem Signature.assemble (a : Signature) : chain a.parts.1 a.parts.2 = a := by
  induction a with
  | erased | atom => rfl
  | arrow a b _ ih => exact congrArg (Signature.arrow a) ih

theorem Signature.curry (M : Interpretation r) (as : List Signature) (b : Signature) :
    (chain as b).denote M = arrows (as.map (denote M)) (b.denote M) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Kernel.Model.arrow _ ((chain as b).denote M) = _
    rw [ih]; rfl

def apart (id : Nat) : Signature → Bool
  | .erased => true
  | .atom j => id != j
  | .arrow a b => apart id a && apart id b

def positive (id : Nat) : Signature → Bool
  | .erased | .atom _ => true
  | .arrow a b => apart id a && positive id b

def assign (M : Interpretation r) (id : Nat) (A : Candidate r) : Interpretation r :=
  fun j => if id == j then A else M j

theorem unchanged (A : Candidate r) (h : apart id s) :
    s.denote (assign M id A) = s.denote M := by
  induction s with
  | erased => rfl
  | atom j =>
    change (id != j) = true at h
    simp [Signature.denote,assign,show id ≠ j by simpa using h]
  | arrow a b i j =>
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp h
    rw [Signature.denote,Signature.denote,i l,j m]

def component (M : Interpretation r) (id : Nat) : Signature → Kernel.Positive.Field r
  | .erased => .ordinary (.top r)
  | .atom j => if id == j then .self else .ordinary (M j)
  | .arrow a b => .pi (a.denote M) (fun _ => component M id b)

variable {d' : DataSpec} {w : Term}

theorem put (p : positive id s)
    (h : (s.denote (assign M id (Kernel.Data.candidate r d'))).mem w) :
    fieldsOf r d' (component M id s) w := by
  induction s generalizing w with
  | erased => exact h
  | atom j =>
    rw [component]
    rw [Signature.denote,assign] at h
    split at h <;> split <;> first | exact h | contradiction
  | arrow a b _ ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp p
    refine ⟨Candidate.sn _ h,?_⟩
    rw [Signature.denote,unchanged _ u] at h
    exact fun x hx => ih v (h x hx)

theorem take {A : Candidate r} (p : positive id s)
    (h : fieldsOf r d' (component M id s) w)
    (q : ∀ xs, Arguments r (component M id s) xs → A.mem (Kernel.apps w xs)) :
    (s.denote (assign M id A)).mem w := by
  induction s generalizing w with
  | erased => exact h
  | atom j =>
    rw [Signature.denote,assign]
    rw [component] at h q
    split
    · rename_i e
      rw [if_pos e] at q
      exact q [] .self
    · rename_i e
      rw [if_neg e] at h
      exact h
  | arrow a b _ ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp p
    rw [Signature.denote,unchanged _ u]
    intro x hx
    exact ih v (h.2 _ hx) (fun xs ok => q (x::xs) (.pi hx ok))

end Tautic.Dependent.Link.Inductive
