import Tautic.KernelFamilyLayout
import Tautic.KernelVariance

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

-- At the result of the constructor all parameters precede the bound
-- fields. The indices are supplied by the declaration in that context.
def parameters (arity fields : Nat) : Kernel.Terms :=
  (List.range arity).map (fun j => Term.var (fields + arity - 1 - j))

def result (F : Kernel.Family) (c : Kernel.CtorEntry) :=
  Kernel.apps (Kernel.ind F.name) (parameters F.params.length c.fields.length ++ c.indices)

def constructorType (F : Kernel.Family) (c : Kernel.CtorEntry) :=
  F.params.foldr Kernel.pi (c.fields.foldr Kernel.pi (result F c))

def projection (n : Nat) (C : Context) (F : Kernel.Family) (c : Kernel.CtorEntry) :
    Option Signature := do
  let q ← capture C.types C.values n (constructorType F c)
  let p ← output n C.table C.types q.term
  return p.sig

def describe (n : Nat) (C : Context) (id : Nat) (F : Kernel.Family) :
    Option Description := do
  let cs ← F.constructors.mapM fun c => do
    let s ← projection n C F c
    return (c.name,s.parts.1.drop F.params.length)
  return ⟨id,F.name,F.params.length,cs⟩

def ctorSig (D : Description) (as bs : List Signature) :=
  Signature.chain as (Signature.chain bs (.atom D.id))

def declareCtor (n : Nat) (D : Description) (F : Kernel.Family) (C : Context)
    (q : Kernel.CtorEntry) : Option Context := do
  let s ← projection n C F q
  let as := s.parts.1.take D.arity
  let bs ← D.find q.name
  if as.length == D.arity && bs.length == q.fields.length &&
      q.indices.length == F.indices.length && bs.all (positive D.id) then
    provide n C (Kernel.ctor D.name q.name) (constructorType F q) (ctorSig D as bs)
  else none

def addCtors (n : Nat) (D : Description) (F : Kernel.Family) :
    Context → List Kernel.CtorEntry → Option Context
  | C, [] => some C
  | C, c::cs => (declareCtor n D F C c).bind fun L => addCtors n D F L cs

def CtorSafe (r : Rules) (F : Kernel.Family) (c : Kernel.CtorEntry) : Prop :=
  SN r (Kernel.ctor F.name c.name) ∧ SN r (constructorType F c)

theorem declare_sound (ok : Stable r) (h : ValidCtx r (D.extend M) C)
    (eq : D.name = F.name) (p : declareCtor n D F C q = some L) :
    ValidCtx r (D.extend M) L ∧ CtorSafe r F q := by
  unfold declareCtor at p
  obtain ⟨s,_,k⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨bs,f,v⟩ := Option.bind_eq_some_iff.mp k
  split at v
  · rename_i g
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    obtain ⟨⟨⟨l,_⟩,_⟩,pos⟩ := g
    obtain ⟨L',a,b⟩ := provided ok h (constructor M f pos l) v
    rw [eq] at a
    exact ⟨L',a,b⟩
  · contradiction

theorem addCtors_sound {cs} (ok : Stable r) (h : ValidCtx r (D.extend M) C)
    (eq : D.name = F.name) (p : addCtors n D F C cs = some L) :
    ValidCtx r (D.extend M) L ∧ ∀ c ∈ cs, CtorSafe r F c := by
  induction cs generalizing C with
  | nil => cases p; exact ⟨h,by simp⟩
  | cons c cs ih =>
    obtain ⟨K,u,v⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨g,s⟩ := declare_sound ok h eq u
    obtain ⟨l,a⟩ := ih g v
    exact ⟨l,List.forall_mem_cons.mpr ⟨s,a⟩⟩

end Tautic.Dependent.Link.Inductive
