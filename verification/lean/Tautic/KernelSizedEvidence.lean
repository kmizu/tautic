import Tautic.KernelSizedRules
import Tautic.KernelEquality

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}


def Judged (S : Schema) (Γ : List Ty) (t : Term) (a : Ty) : Prop :=
  ∀ {r} (V : Bound r (S.data r)), Stable r → r.parameters S.name = some 0 → Real V Γ t a

abbrev Result (S : Schema) (Γ : List Ty) (t : Term) := {a : Ty // Judged S Γ t a}
abbrev Check (S : Schema) := (Γ : List Ty) → (t : Term) → Option (Result S Γ t)

def readTy (name : String) : Nat → Term → Option Ty
  | 0, _ => none
  | _+1, node (.ind f) [] => if name == f then some (.data .any) else none
  | _+1, node .intTy [] => some .int
  | _+1, node .strTy [] => some .str
  | k+1, node .pi [(0,a),(1,b)] => do
    return .arr (← readTy name k a) (← readTy name k b)
  | _, _ => none

def coversB (S : Schema) (bs : List Branch) : Bool :=
  S.constructors.all fun c =>
    match bs.find? (fun b => b.1 == c.1) with
    | some (n,k,_) => n == c.1 && k == c.2.length
    | none => false

theorem coversB_sound (c : coversB S bs) : Covers S bs := by
  intro n as f
  obtain ⟨⟨n',as'⟩,e,z⟩ := Option.map_eq_some_iff.mp f
  change as' = as at z
  have g := List.find?_some e
  have same : n' = n := eq_of_beq g
  subst n' as'
  have p := List.all_eq_true.mp c _ (List.mem_of_find?_eq_some e)
  change (match bs.find? (fun b => b.1 == n) with
    | some (m,k,_) => m == n && k == as.length
    | none => false) = true at p
  split at p
  · simp at p
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨_,by assumption⟩
  · contradiction

def acceptsArm (check : Check S) (Γ : List Ty) (s : Size) (a : Ty) (b : Branch) : Bool :=
  match S.find b.1 with
  | none => false
  | some as => b.2.1 == as.length &&
    match check ((as.map (Ty.mark s.project)).reverse ++ Γ) b.2.2 with
    | some q => q.val.le a
    | none => false

theorem arms_sound {check : Check S} (ok : Stable r) (ar : r.parameters S.name = some 0)
    (e : bs.all (acceptsArm check Γ s a)) : ∀ b ∈ bs, ValidArm V Γ s a b := by
  intro b hb
  have p := List.all_eq_true.mp e b hb
  unfold acceptsArm at p
  split at p
  · contradiction
  · rename_i as h
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp p
    refine ⟨as,h,eq_of_beq l,?_⟩
    split at m
    · rename_i q _
      exact (q.property V ok ar).subtype m
    · contradiction

def audit (check : Check S) (Γ : List Ty) (a : Ty) (x : Term) (bs : List Branch) :
    Option (Result S Γ (casesOn S.name [] (motive S a) x bs)) := do
  let p ← check Γ x
  if c : coversB S bs then
    match e : p.val with
    | .data s =>
      if h : bs.all (acceptsArm check Γ s a) then
        return ⟨a,fun V ok ar =>
          Real.split ok ar (s := s) (e ▸ p.property V ok ar) (coversB_sound c) (arms_sound ok ar h)⟩
      else none
    | _ => none
  else none

def adjust (p : Result S Γ x) (u : Term) : Option (Result S Γ u) :=
  if e : x == u then some ⟨p.val,eq_of_beq e ▸ p.property⟩ else none


end Tautic.Kernel.Sized
