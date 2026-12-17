import Tautic.KernelFamilyProgram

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

variable {B : Interpretation r} {ds : List Description} {fs : List Kernel.Family}

-- A family refers to the candidates that were in scope when it was
-- declared. New bindings must preserve these on all field signatures.
structure Installed (M B : Interpretation r) (D : Description) : Prop where
  data : M D.id = Data.candidate r (D.spec B)
  fields : ∀ name as_, D.find name = some as_ → ∀ s ∈ as_, ∀ A,
    s.denote (assign M D.id A) = s.denote (assign B D.id A)

def Stock (M : Interpretation r) (ds : List Description) :=
  M 0 = Candidate.top r ∧ M 1 = Candidate.top r ∧ ∀ D ∈ ds, ∃ B, Installed M B D

theorem reset (M : Interpretation r) (id) (A X : Candidate r) :
    assign (assign M id X) id A = assign M id A := by
  funext i
  by_cases h : id = i <;> simp [assign,h]

theorem Installed.here (M : Interpretation r) (D : Description) :
    Installed (D.extend M) M D :=
  ⟨self D M,fun _ _ _ _ _ _ => by rw [Description.extend,reset]⟩

def independent (id : Nat) (D : Description) :=
  id != D.id && D.ctors.all fun c => c.2.all (apart id)

theorem Installed.later (h : Installed M B D) (v : independent id D) (A : Candidate r) :
    Installed (assign M id A) B D := by
  obtain ⟨e,p⟩ := Bool.and_eq_true_iff.mp v
  have ne : id ≠ D.id := by simpa using e
  refine ⟨by simp [assign,ne,h.data],?_⟩
  intro name args c s m X
  have comm : assign (assign M id A) D.id X = assign (assign M D.id X) id A := by
    funext i
    by_cases k : D.id = i
    · subst i; simp [assign,ne]
    · simp [assign,k]
  have ap : apart id s := by
    obtain ⟨y,t,rfl⟩ := Option.map_eq_some_iff.mp c
    exact List.all_eq_true.mp (List.all_eq_true.mp p y (List.mem_of_find?_eq_some t)) _ m
  rw [comm,unchanged _ ap,h.fields _ _ c _ m]

theorem Stock.next (h : Stock M ds) (i : 2 ≤ D.id) (u : ds.all (independent D.id)) :
    Stock (D.extend M) (D::ds) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨by simp [Description.extend,assign,show D.id ≠ 0 by omega,a],
    by simp [Description.extend,assign,show D.id ≠ 1 by omega,b],?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨_,Installed.here _ _⟩,?_⟩
  intro E e
  obtain ⟨B,t⟩ := c _ e
  exact ⟨B,t.later (List.all_eq_true.mp u _ e) _⟩

def catalogue (n : Nat) : Nat → Context → List Description → List Kernel.Family →
    Option (Context × List Description)
  | _, C, ds, [] => some (C,ds)
  | id, C, ds, F::fs => do
    let (D,G) ← loadFamily n C id F
    if ds.all (independent id) then catalogue n (id+1) G (D::ds) fs else none

theorem catalogue_sound {es} (ok : Stable r) (h : ValidCtx r M C)
    (i : 2 ≤ id) (lib : Stock M ds) (p : catalogue n id C ds fs = some (L,es)) :
    (∃ N, ValidCtx r N L ∧ Stock N es) ∧ ∀ F ∈ fs, Safe r F := by
  induction fs generalizing C ds id M with
  | nil => cases p; exact ⟨⟨_,h,lib⟩,by simp⟩
  | cons F fs ih =>
    obtain ⟨⟨D,G⟩,e,m⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨v,s⟩ := loadFamily_sound ok h e
    have eq : D.id = id := by
      unfold loadFamily at e
      split at e
      · obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp g
        obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp b
        cases k
        exact (describe_eq a).1
      · contradiction
    simp only at m
    split at m
    · rename_i ap
      rw [← eq] at ap
      obtain ⟨a,b⟩ := ih v (Nat.le_succ_of_le i) (lib.next (eq ▸ i) ap) m
      exact ⟨a,List.forall_mem_cons.mpr ⟨s,b⟩⟩
    · contradiction

end Tautic.Dependent.Link.Inductive
