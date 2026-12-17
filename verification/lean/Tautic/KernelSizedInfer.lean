import Tautic.KernelSizedEvidence

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}


-- Only the designated lambda along the initial binder chain receives
-- the root size. A let preserves the inferred size of its value.
def domainSize (g : Option Nat) (a : Ty) :=
  if g == some 0 then Ty.mark .root a else a

def advance : Option Nat → Option Nat
  | some (k+1) => some k
  | _ => none

def call (p : Result S Γ t) (q : Result S Γ x) : Option (Result S Γ (app t x)) :=
  match e : p.val with
  | .arr a b =>
    if h : q.val.le a then
      some ⟨b,fun V ok ar => Real.app (a := a) (e ▸ p.property V ok ar)
        ((q.property V ok ar).subtype h)⟩
    else none
  | _ => none

def infer (S : Schema) : Nat → Option Nat → Check S
  | 0, _, _, _ => none
  | _+1, _, Γ, var i =>
    match e : Γ[i]? with
    | some a => some ⟨a,fun _ _ _ _ h => h i a e⟩
    | none => none
  | _+1, _, _, node (.intLit _) [] =>
    some ⟨.int,fun _ _ _ _ _ => passive_sn (h := .intLit _) trivial (by simp [children])⟩
  | _+1, _, _, node (.strLit _) [] =>
    some ⟨.str,fun _ _ _ _ _ => passive_sn (h := .strLit _) trivial (by simp [children])⟩
  | _+1, _, _, node (.ctor f n) [] =>
    if h : f = S.name then
      match e : S.find n with
      | some as =>
        if p : as.all positive then
          some ⟨_,fun V _ _ _ _ => h.symm ▸ ctor_mem V e p⟩
        else none
      | none => none
    else none
  | k+1, g, Γ, node .lam [(0,a),(1,b)] => do
    let dom ← readTy S.name k a
    let d := domainSize g dom
    let body ← infer S k (advance g) (d::Γ) b
    adjust (x := lam (d.raw S.name) b)
      ⟨.arr d body.val, fun V ok ar => Real.lam ok _ (body.property V ok ar)⟩ (lam a b)
  | k+1, _, Γ, node .app [(0,f),(0,x)] => do
    call (← infer S k none Γ f) (← infer S k none Γ x)
  | k+1, _, Γ, node .letE [(0,a),(0,x),(1,b)] => do
    let q ← infer S k none Γ x
    let p ← infer S k none (q.val::Γ) b
    adjust (x := letE (q.val.raw S.name) x b)
      ⟨p.val,fun V ok ar => Real.letE ok _ (q.property V ok ar) (p.property V ok ar)⟩ (letE a x b)
  | k+1, _, Γ, node (.cases f 0 ns) ((0,node .lam [(0,d),(1,b)])::(0,x)::es) => do
    let a ← readTy S.name k b
    let p ← audit (infer S k none) Γ a x (ns.zip es)
    adjust p (node (.cases f 0 ns) ((0,lam d b)::(0,x)::es))
  | _, _, _, _ => none

def check (S : Schema) (n : Nat) (g : Option Nat) (Γ : List Ty) (t : Term) (a : Ty) :=
  match infer S n g Γ t with
  | none => false
  | some p => p.val.le a

theorem sound {n g} (h : check S n g Γ t a) : Judged S Γ t a := by
  unfold check at h
  split at h
  · contradiction
  · rename_i p _
    exact fun V ok ar => (p.property V ok ar).subtype h


end Tautic.Kernel.Sized
