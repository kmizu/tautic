import Tautic.KernelStagedRecursion
import Tautic.KernelNative

namespace Tautic.Kernel.Sized
open Term Stage Native

-- 'root' is available at the decreasing parameter, 'child' after at
-- least one recursive projection. Sizes are absent from the raw type.
inductive Size where
  | child | root | any
  deriving DecidableEq, Repr

inductive Ty where
  | data (s : Size)
  | int | str
  | arr (a b : Ty)
  deriving DecidableEq, Repr

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

def Ty.mark (s : Size) : Ty → Ty
  | .data _ => .data s
  | .int => .int
  | .str => .str
  | .arr t u => .arr (mark s t) (mark s u)

def Ty.raw (name : String) : Ty → Term
  | .data _ => ind name
  | .int => intTy
  | .str => strTy
  | .arr t u => pi (raw name t) (raw name u)

def Ty.chain (as : List Ty) (b : Ty) := as.foldr arr b

def Size.le : Size → Size → Bool
  | .child, _ | _, .any | .root, .root => true
  | _, _ => false

def Ty.compare (rev : Bool) : Ty → Ty → Bool
  | .data s, .data t => if rev then t.le s else s.le t
  | .int, .int | .str, .str => true
  | .arr a b, .arr c d => compare (!rev) a c && compare rev b d
  | _, _ => false

def Ty.le := Ty.compare false

def Size.project : Size → Size
  | .any => .any
  | .root | .child => .child

def layer (U : Bound r d) : Size → Candidate r
  | .child => small U
  | .root => large U
  | .any => Data.candidate r d

def interp (U : Bound r d) : Ty → Candidate r
  | .data s => layer U s
  | .int | .str => .top r
  | .arr a b => Model.arrow (interp U a) (interp U b)

theorem layer_data {s} (p : (layer U s).mem t) : Data r d t := by
  cases s with
  | any => exact p
  | child | root => exact p.1

theorem layer_project {s} (p : (layer U s).mem t) (q : Smaller r d x t) :
    (layer U s.project).mem x := by
  cases s with
  | any => exact Data.smaller p q
  | root => exact p.2 q
  | child => exact (Below.next p).2 q

theorem layer_le {s z} (h : s.le z) (p : (layer U s).mem t) :
    (layer U z).mem t := by
  cases z with
  | any => exact layer_data p
  | root =>
    cases s with
    | child => exact Below.next p
    | root => exact p
    | any => contradiction
  | child => cases s <;> first | exact p | contradiction

def Subset (A B : Candidate r) := ∀ t, A.mem t → B.mem t

theorem subtype {rev} (h : Ty.compare rev a b) :
    if rev then Subset (interp U b) (interp U a) else Subset (interp U a) (interp U b) := by
  induction a generalizing b rev with
  | int | str => cases b <;> cases rev <;> first | exact fun _ p => p | contradiction
  | data s =>
    cases b with
    | data => cases rev <;> exact fun _ p => layer_le h p
    | _ => contradiction
  | arr c e i j =>
    cases b with
    | arr f g =>
      have q : Ty.compare (!rev) c f && Ty.compare rev e g := h
      obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp q
      have dom := i l
      have cod := j m
      cases rev <;> exact fun _ p x hx => cod _ (p x (dom _ hx))
    | _ => contradiction

theorem weaken (h : a.le b) (p : (interp U a).mem t) : (interp U b).mem t :=
  subtype (U := U) (rev := false) h t p

theorem raw_closed (name) (a : Ty) : inScope 0 (a.raw name) := by
  induction a with
  | arr a b i j =>
    simp [Ty.raw,pi,plain,bindOne,inScope,i,scope_mono j (show 0 ≤ 1 by omega)]
  | _ => simp [Ty.raw,ind,intTy,strTy,inScope]

theorem raw_sn (name) (a : Ty) : SN r (a.raw name) := by
  induction a with
  | arr _ _ i j => exact pi_sn i j
  | _ => exact passive_sn trivial (by simp)

theorem chain_interp (as : List Ty) (b : Ty) :
    interp U (Ty.chain as b) = arrows (as.map (interp U)) (interp U b) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Model.arrow _ (interp U (Ty.chain as b)) = _
    rw [ih]
    rfl

end Tautic.Kernel.Sized
