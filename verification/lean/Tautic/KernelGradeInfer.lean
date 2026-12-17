import Tautic.KernelGradeSplit

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {bs : List Branch} {ps : Terms}

def adjust (p : Result ds D Γ x) (u : Term) : Option (Result ds D Γ u) :=
  if e : x == u then some ⟨p.val,eq_of_beq e ▸ p.property⟩ else none

def lookup (ds : List Description) (f : String) := ds.find? (fun F => F.name == f)

-- This pass only supplies reducibility candidates. The complete types,
-- including indices and scopes, are retained by the dependent pass.
def read (ds : List Description) : Nat → Term → Option Signature
  | 0, _ => none
  | _+1, var _ | _+1, node (.sort _) [] => some .erased
  | _+1, node (.ind f) [] => (lookup ds f).map (fun F => .atom F.id)
  | _+1, node .intTy [] => some (.atom 0)
  | _+1, node .strTy [] => some (.atom 1)
  | k+1, node .app [(0,f),(0,_)] => read ds k f
  | k+1, node .pi [(0,a),(1,b)] => do
    return .arrow (← read ds k a) (← read ds k b)
  | _, _ => none

def codomain (ds : List Description) : Nat → Term → Option Signature
  | 0, _ => none
  | k+1, node .lam [(0,_),(1,b)] => codomain ds k b
  | k+1, b => read ds (k+1) b

def call (p : Result ds D Γ t) (q : Result ds D Γ x) : Option (Result ds D Γ (app t x)) :=
  match e : p.val with
  | .arr a b =>
    if h : q.val.le a then
      some ⟨b,fun P U => Real.app (a := a) (e ▸ p.property P U)
        ((q.property P U).subtype h)⟩
    else none
  | _ => none

def construct (ds : List Description) (D : Description) (Γ : List Ty) (f n : String) :
    Option (Result ds D Γ (ctor f n)) := do
  match e : lookup ds f with
  | none => none
  | some F =>
    match g : F.find n with
    | none => none
    | some as =>
      if v : as.all (positive F.id) then
        let params := List.replicate F.arity Signature.erased
        return ⟨grade D.id .any (ctorSig F params as),by
          intro r P U σ _
          unfold lookup at e
          have u := List.find?_some e
          have eq : F.name = f := eq_of_beq u
          rw [ungraded,← eq]
          exact native (P := P) (List.mem_of_find?_eq_some e) g v params List.length_replicate⟩
      else none

def analyze (check : Check ds D) (k : Nat) (Γ : List Ty) (f : String) (l : Nat)
    (ns : List String) (es : Edges) : Option (Result ds D Γ (node (.cases f l ns) es)) := do
  let ps := (es.take l).map Prod.snd
  match es.drop l with
  | (0,m)::(0,x)::bs =>
    let a ← codomain ds k m
    if h : ps.all (annot Γ) && annot Γ m then
      let p ← audit check Γ (grade D.id .any a) ps m x (ns.zip bs)
        (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
      adjust p _
    else none
  | _ => none

def infer (ds : List Description) (D : Description) : Nat → Option Nat → Check ds D
  | 0, _, _, _ => none
  | _+1, _, Γ, var i =>
    match e : Γ[i]? with
    | some a => some ⟨a,fun _ _ _ h => h i a e⟩
    | none => none
  | _+1, _, _, node (.intLit n) [] =>
    some ⟨.other 0,fun P _ _ _ => by
      rw [interp,P.lib.1]; exact passive_sn (h := .intLit n) trivial (by simp [children])⟩
  | _+1, _, _, node (.strLit n) [] =>
    some ⟨.other 1,fun P _ _ _ => by
      rw [interp,P.lib.2.1]; exact passive_sn (h := .strLit n) trivial (by simp [children])⟩
  | _+1, _, _, node (.ind f) [] =>
    some ⟨.erased,fun _ _ _ _ => passive_sn (h := .ind f) trivial (by simp [children])⟩
  | _+1, _, _, node .intTy [] =>
    some ⟨.erased,fun _ _ _ _ => passive_sn (h := .intTy) trivial (by simp [children])⟩
  | _+1, _, _, node .strTy [] =>
    some ⟨.erased,fun _ _ _ _ => passive_sn (h := .strTy) trivial (by simp [children])⟩
  | _+1, _, Γ, node (.ctor f n) [] => construct ds D Γ f n
  | k+1, g, Γ, node .lam [(0,a),(1,b)] => do
    if h : annot Γ a then
      let dom ← read ds k a
      let d := grade D.id (if g == some 0 then .root else .any) dom
      let body ← infer ds D k (Sized.advance g) (d::Γ) b
      return ⟨.arr d body.val,fun P U => Real.lam h (body.property P U)⟩
    else none
  | k+1, _, Γ, node .app [(0,f),(0,x)] => do
    call (← infer ds D k none Γ f) (← infer ds D k none Γ x)
  | k+1, _, Γ, node .letE [(0,a),(0,x),(1,b)] => do
    if h : annot Γ a then
      let q ← infer ds D k none Γ x
      let p ← infer ds D k none (q.val::Γ) b
      return ⟨p.val,fun P U => Real.letE h (q.property P U) (p.property P U)⟩
    else none
  | k+1, _, Γ, node (.cases f l ns) es =>
    analyze (infer ds D k none) k Γ f l ns es
  | _, _, _, _ => none

def check (ds : List Description) (D : Description) (n : Nat) (g : Option Nat)
    (Γ : List Ty) (t : Term) (a : Ty) :=
  match infer ds D n g Γ t with
  | none => false
  | some p => p.val.le a

theorem sound {n g} (h : check ds D n g Γ t a) : Judged ds D Γ t a := by
  unfold check at h
  split at h
  · contradiction
  · rename_i p _
    exact fun P U => (p.property P U).subtype h

end Tautic.Dependent.Link.Inductive.Graded
