import Tautic.KernelFamilyRead

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec Model.arrow)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}

variable {D : Description} {name : String} {args prefix_ : List Signature}

open Source
variable {C L : Context} {F : Kernel.Family} {q : Kernel.CtorEntry}


def freshId (T : Table) (id : Nat) :=
  T.all fun c => match c with | none => true | some (j,_) => id != j

theorem ValidCtx.reassign (h : ValidCtx r M C) (A : Candidate r) (p : freshId C.table id) :
    ValidCtx r (assign M id A) C := by
  obtain ⟨E,tr,w⟩ := h
  refine ⟨E,?_,w⟩
  intro i j k e
  have a : id ≠ j := by simpa using List.all_eq_true.mp p _ (List.mem_of_getElem? e)
  simp only [assign,beq_iff_eq,if_neg a]
  exact tr i j k e

def familyShape (F : Kernel.Family) :=
  let ns := F.constructors.map Kernel.CtorEntry.name
  ns.eraseDups.length == ns.length

def loadFamily (n : Nat) (C : Context) (id : Nat) (F : Kernel.Family) :
    Option (Description × Context) := do
  if freshId C.table id && familyShape F && !(search C.types.length C.values (Kernel.ind F.name)).isSome then
    let G ← register n C id F.name F.fullType
    let D ← describe n G id F
    let L ← addCtors n D F G F.constructors
    return (D,L)
  else none

theorem describe_eq (p : describe n C id F = some D) :
    D.id = id ∧ D.name = F.name ∧ D.arity = F.params.length := by
  unfold describe at p
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp p
  cases h; exact ⟨rfl,rfl,rfl⟩

def Safe (r : Rules) (F : Kernel.Family) :=
  SN r F.fullType ∧ ∀ c ∈ F.constructors, CtorSafe r F c

theorem loadFamily_sound (ok : Stable r) (h : ValidCtx r M C)
    (p : loadFamily n C id F = some (D,L)) :
    ValidCtx r (D.extend M) L ∧ Safe r F := by
  unfold loadFamily at p
  split at p
  · rename_i checks
    obtain ⟨G,g,k⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨D',u,v⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨L',l,q⟩ := Option.bind_eq_some_iff.mp v
    cases q
    obtain ⟨rfl,eq,_⟩ := describe_eq u
    have m : ValidCtx r (D.extend M) C :=
      h.reassign _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
    obtain ⟨c,w⟩ := import_family ok m g
    obtain ⟨z,t⟩ := addCtors_sound ok c eq l
    exact ⟨z,w,t⟩
  · contradiction

def scalars := scalar (scalar start 0 Kernel.intTy) 1 Kernel.strTy

def families (n : Nat) : Nat → Context → List Kernel.Family → Option Context
  | _, C, [] => some C
  | id, C, F::fs => do
    let (_,G) ← loadFamily n C id F
    families n (id+1) G fs

variable {fs : List Kernel.Family}

theorem families_sound (ok : Stable r) (h : ValidCtx r M C)
    (p : families n id C fs = some L) :
    (∃ N, ValidCtx r N L) ∧ ∀ F ∈ fs, Safe r F := by
  induction fs generalizing C id M with
  | nil => cases p; exact ⟨⟨M,h⟩,by simp⟩
  | cons F fs ih =>
    obtain ⟨⟨D,G⟩,e,m⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨v,s⟩ := loadFamily_sound ok h e
    obtain ⟨a,b⟩ := ih v m
    exact ⟨a,List.forall_mem_cons.mpr ⟨s,b⟩⟩

theorem validated (ok : Stable r) (p : families n 2 scalars fs = some L) :
    Certified r L.toHeader ∧ ∀ F ∈ fs, Safe r F := by
  obtain ⟨⟨_,h⟩,e⟩ := families_sound ok
    (import_scalar (import_scalar (init (fun _ => Candidate.top r)) (.inl rfl)) (.inr rfl)) p
  exact ⟨h.certified,e⟩

end Tautic.Dependent.Link.Inductive
