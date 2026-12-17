import Tautic.KernelGradeSound

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {fs : List Fn} {f : Fn} {i n : Nat}
open Source
variable {C L : Context} {k : Nat}

def separate (id : Nat) : Nat → Signature → Option (List Signature × Signature)
  | 0, .arrow (.atom j) b => if id == j then some ([],b) else none
  | k+1, .arrow a b => do
    let (as,c) ← separate id k b
    return (a::as,c)
  | _, _ => none

def function (C : Context) (D : Description) (n g : Nat) (a b : Term) : Option Fn := do
  let q ← capture C.types C.values n a
  let p ← output n C.table C.types q.term
  let (args,result) ← separate D.id g p.sig
  return ⟨args,result,a,b⟩

def block (C : Context) (D : Description) (n : Nat) : List Nat → Edges → Option (List Fn)
  | [], [] => some []
  | g::gs, (0,a)::(_,b)::es => do
    return (← function C D n g a b)::(← block C D n gs es)
  | _, _ => none

theorem function_type (P : Run r ds D) (h : ValidCtx r P.M C)
    (p : function C D n k x y = some f) : SN r f.type := by
  unfold function at p
  obtain ⟨q,_,u⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨cell,_,v⟩ := Option.bind_eq_some_iff.mp u
  obtain ⟨⟨_,_⟩,_,a⟩ := Option.bind_eq_some_iff.mp v
  cases a
  obtain ⟨E,_,_⟩ := h
  obtain ⟨_,d⟩ := cell.formed E.valid
  exact sn_steps (Sem.Version.computes P.stable d q.version E.ready E.fit).normal (q.linked r)

theorem block_types {gs es} (P : Run r ds D) (h : ValidCtx r P.M C)
    (p : block C D n gs es = some fs) : ∀ g ∈ fs, SN r g.type := by
  induction gs generalizing fs es with
  | nil => cases es with
    | nil => cases p; simp
    | cons => contradiction
  | cons g gs ih =>
    unfold block at p
    split at p
    · contradiction
    · rename_i eq
      cases eq
      obtain ⟨a,v,u⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨b,m,z⟩ := Option.bind_eq_some_iff.mp u
      cases z
      rw [List.forall_mem_cons]
      exact ⟨function_type P h v,ih m⟩
    · contradiction

structure Entry (ds : List Description) (D : Description) (C : Context) (t : Term) where
  type : Term
  sig : Signature
  valid : ∀ {r} (P : Run r ds D), ValidCtx r P.M C → (sig.denote P.M).mem t

def certify (ds : List Description) (D : Description) (C : Context) (n : Nat)
    (t : Term) : Option (Entry ds D C t) :=
  match t with
  | node (.fix g) [(0,a),(1,b)] => do
    match m : function C D n g a b with
    | none => none
    | some f =>
      if p : passes ds D n [f] then
        if e : f.fixpoint == fix g a b then
          return ⟨f.type,f.sig D,by
            intro r P h
            change Candidate.mem _ (fix g a b)
            rw [← eq_of_beq e]
            exact single_mem P (function_type P h m) p⟩
        else none
      else none
  | node (.group gs j) es => do
    match z : block C D n gs es with
    | none => none
    | some fs =>
      match m : fs[j]? with
      | some f =>
        if p : passes ds D n fs then
          if e : group (members fs) j == node (.group gs j) es then
            return ⟨f.type,f.sig D,by
              intro r P h
              rw [← eq_of_beq e]
              exact mutual_mem P (block_types P h z) p m⟩
          else none
        else none
      | none => none
  | _ => none

end Tautic.Dependent.Link.Inductive.Graded
