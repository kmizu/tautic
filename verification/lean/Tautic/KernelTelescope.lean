import Tautic.KernelFamilyInfer
import Tautic.KernelDynamic

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Source
variable {M : Interpretation r} {s : Signature}


structure Context extends Header where
  table : Table

def start : Context :=
  ⟨⟨[.sort .prop],Kernel.Model.push Term.var bot⟩,[none]⟩

def extend (C : Context) (a : Tm) (t : Term) (cell : Option (Nat × Nat)) : Context :=
  ⟨⟨a :: C.types,Kernel.Model.push C.values t⟩,cell :: C.table⟩

def ValidCtx (r : Rules) (M : Interpretation r) (C : Context) :=
  ∃ (E : WorldAt r C.types C.values), Tracks r M C.table E.W ∧
    ∃ i, search C.types.length C.values bot = some i ∧
    Uniform E (.var i) (Kernel.Data.candidate r Kernel.Data.empty)

variable {C L : Context} {z y : Term}

theorem init (M : Interpretation r) : ValidCtx r M start := by
  obtain ⟨E,h,_⟩ := extend_type (Link.start r) (Kernel.Data.candidate r Kernel.Data.empty)
    .prop (z := bot) (Kernel.passive_sn trivial (by simp)) (by simp [bot,Kernel.ind,Kernel.inScope])
  refine ⟨E,?_,0,rfl,h⟩
  intro i j k q
  cases i <;> simp [start] at q

theorem ValidCtx.certified (h : ValidCtx r M C) : Certified r C.toHeader := by
  obtain ⟨E,_,j,l,v⟩ := h
  let slots : Slots r := fun i => if i == j then some (Kernel.Data.candidate r Kernel.Data.empty) else none
  have cert : ∀ i A, slots i = some A → Uniform E (.var i) A := by
    intro i A e
    unfold slots at e
    split at e
    · rename_i q
      cases eq_of_beq q; cases e; exact v
    · contradiction
  let P : Package r := ⟨C.types,C.values,slots,⟨E,cert⟩⟩
  exact ⟨P,⟨j,l,by change slots j = _; simp [slots]⟩,rfl⟩

theorem shifted {E : WorldAt r C.types C.values}
    {F : WorldAt r (a::C.types) (Kernel.Model.push C.values z)}
    {c : Option (Nat × Nat)} {x : Code}
    (tr : Tracks r M (c::C.table) F.W)
    (e : F.W = shift E.W (meaning E.W a) x v) (fresh : (z == bot) = false)
    (anchor : ∃ i, search C.types.length C.values bot = some i ∧
      Uniform E (.var i) (Kernel.Data.candidate r Kernel.Data.empty)) :
    ValidCtx r M (extend C a z c) := by
  obtain ⟨i,l,h⟩ := anchor
  exact ⟨F,tr,i+1,Dynamic.shift l fresh,h.weaken e⟩

def telescope : (a : Tm) → Option {k // Kind a k}
  | .sort i => some ⟨0,.result i⟩
  | .pi a b => do
    let p ← telescope b
    return ⟨p.val+1,.argument a p.property⟩
  | _ => none

def register (n : Nat) (C : Context) (id : Nat) (name : String) (decl : Term) :
    Option Context := do
  let a ← capture C.types C.values n decl
  let _ ← Cumulative.kind (Cumulative.infer n) C.types a.term
  let k ← telescope a.term
  if name == "False" then none
  else some (extend C a.term (Kernel.ind name) (some (id,k.val)))

theorem import_family (ok : Stable r) (h : ValidCtx r M C) {name}
    (p : register n C id name y = some L) : ValidCtx r M L ∧ SN r y := by
  unfold register at p
  obtain ⟨a,_,q⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨i,_,m⟩ := Option.bind_eq_some_iff.mp q
  obtain ⟨k,_,l⟩ := Option.bind_eq_some_iff.mp m
  split at l
  · contradiction
  · rename_i neq
    cases l
    obtain ⟨E,tr,anchor⟩ := h
    have ty := i.property E.valid
    obtain ⟨F,⟨x,v,e⟩,pr⟩ := E.family name (M id) ⟨_,ty⟩ k.property
    have u : Tracks r M (some (id,k.val)::C.table) F.W := by
      rw [e] at pr ⊢
      exact tr.add pr
    exact ⟨shifted u e (by simp [Kernel.ind,bot,show name ≠ "False" by simpa using neq]) anchor,
      Kernel.sn_steps (Version.computes ok ty a.version E.ready E.fit).normal (a.linked r)⟩

def interpret (n : Nat) (T : Table) (Γ : Ctx) (t : Tm) : Option (ReadType T Γ t) := do
  if let some p := read n T Γ t then return p
  let i ← Cumulative.kind (Cumulative.infer n) Γ t
  let q ← NbE.normalize n t
  let p ← read n T Γ q.val
  return ⟨p.sig,fun g => ⟨_,i.property g⟩,by
    intro r W M g w l
    obtain ⟨v,⟨j,e⟩,u⟩ := p.uniform g w l
    refine ⟨v,⟨j,e.convert q.property.1.symm⟩,?_⟩
    have eq : meaning W t = meaning W q.val :=
      quoted.mpr (q.property.1.substitute (interp W))
    rw [eq]
    exact u⟩

def attach (n : Nat) (C : Context) (z ty : Term) (s : Signature) : Option Context := do
  let a ← capture C.types C.values n ty
  let p ← interpret n C.table C.types a.term
  if Kernel.scopedAt 0 z && !(z == bot) && p.sig == s then
    some (extend C a.term z none)
  else none

theorem import_value (ok : Stable r) (h : ValidCtx r M C)
    (m : (s.denote M).mem z) (p : attach n C z y s = some L) :
    ValidCtx r M L ∧ SN r z ∧ SN r y := by
  unfold attach at p
  obtain ⟨a,_,q⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨cell,_,k⟩ := Option.bind_eq_some_iff.mp q
  split at k
  · rename_i chk
    cases k
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at chk
    obtain ⟨⟨cl,ne⟩,rfl⟩ := chk
    obtain ⟨E,tr,anchor⟩ := h
    have form := cell.formed E.valid
    have u : Uniform E a.term _ := (cell.uniform E.valid E.ready tr).uniform form
    obtain ⟨F,x,v,e⟩ := u.attach m ((Kernel.scopedAt_iff _ _).mp cl)
    have t : Tracks r M (none::C.table) F.W := by
      rw [e]; exact tr.up _ _ _
    obtain ⟨_,d⟩ := form
    exact ⟨shifted t e ne anchor,Candidate.sn _ m,
      Kernel.sn_steps (Version.computes ok d a.version E.ready E.fit).normal (a.linked r)⟩
  · contradiction

def scalar (C : Context) (id : Nat) (z : Term) :=
  extend C (.sort (.type 0)) z (some (id,0))

theorem import_scalar (h : ValidCtx r M C)
    (e : z = Kernel.intTy ∨ z = Kernel.strTy) : ValidCtx r M (scalar C id z) := by
  obtain ⟨E,tr,anchor⟩ := h
  have sn : SN r z := by rcases e with rfl|rfl <;> exact Kernel.passive_sn trivial (by simp)
  have cl : inScope 0 z := by rcases e with rfl|rfl <;> simp [Kernel.intTy,Kernel.strTy,inScope]
  let i := SortK.type 0
  let y := generic (sort i)
  let v := domainVal (M id) i y
  have m : (decode r (sort i) (sortVal r i) y v).mem z := by rw [decode_sort]; exact sn
  let F := E.add (a := .sort i) ⟨_,.sort⟩ ⟨_,eval_sort r _ i⟩ (domain_good (M id) i) m cl
  have p : Produces r (M id) 0 (sort i) y v := fun _ _ h => domain_decode _ h
  have l : Tracks r M (some (id,0)::C.table) F.W := tr.add p
  exact shifted l (E := E) (a := .sort i) (x := y) (v := v)
    rfl (by rcases e with rfl|rfl <;> rfl) anchor

end Tautic.Dependent.Link.Inductive
