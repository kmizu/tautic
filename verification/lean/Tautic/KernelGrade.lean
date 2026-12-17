import Tautic.KernelCatalogue
import Tautic.KernelSizedSound
import Tautic.KernelSimple

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

-- The guard has a distinguished family. Every other family retains its
-- own candidate, even when it occurs to the left of an arrow.
inductive Ty where
  | erased
  | other (id : Nat)
  | data (s : Size)
  | arr (a b : Ty)
  deriving DecidableEq, Repr

structure Run (r : Rules) (ds : List Description) (D : Description) where
  M : Interpretation r
  base : Interpretation r
  lib : Stock M ds
  installed : Installed M base D
  stable : Stable r
  arity : r.parameters D.name = some D.arity
  annotations : ∀ {σ t}, NormalSub r σ → simple t → SN r (subst σ t)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Sub} {Γ : List Ty}

def interp (P : Run r ds D) (U : Bound r (D.spec P.base)) : Ty → Candidate r
  | .erased => .top r
  | .other i => P.M i
  | .data s => layer U s
  | .arr a b => Model.arrow (interp P U a) (interp P U b)

def Ty.compare (rev : Bool) : Ty → Ty → Bool
  | .data s, .data t => if rev then t.le s else s.le t
  | .erased, .erased => true
  | .other i, .other j => i == j
  | .arr a b, .arr c d => compare (!rev) a c && compare rev b d
  | _, _ => false

def Ty.le := Ty.compare false

theorem subtype {rev} (h : Ty.compare rev a b) :
    if rev then Subset (interp P U b) (interp P U a) else Subset (interp P U a) (interp P U b) := by
  induction a generalizing b rev with
  | erased => cases b <;> cases rev <;> first | exact fun _ p => p | contradiction
  | other i =>
    cases b with
    | other j =>
      have e : i = j := eq_of_beq h
      subst j
      cases rev <;> exact fun _ p => p
    | _ => contradiction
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

def grade (id : Nat) (s : Size) : Signature → Ty
  | .erased => .erased
  | .atom i => if id == i then .data s else .other i
  | .arrow a b => .arr (grade id s a) (grade id s b)

theorem denote (t : Signature) (s : Size) :
    interp P U (grade D.id s t) = t.denote (assign P.M D.id (layer U s)) := by
  induction t with
  | erased => rfl
  | atom i =>
    simp only [grade,Signature.denote,assign]
    split <;> rfl
  | arrow a b i j => simp only [grade,interp,i,j,Signature.denote]

theorem ungraded (t : Signature) :
    interp P U (grade D.id .any t) = t.denote P.M := by
  have e : assign P.M D.id (layer U .any) = P.M := by
    funext i
    by_cases h : D.id = i
    · subst i; simp [assign,layer,P.installed.data]
    · simp [assign,h]
  rw [denote,e]

theorem native {F : Description} {name args} (h : F ∈ ds)
    (e : F.find name = some args) (v : List.all args (positive F.id))
    (params : List Signature) (l : params.length = F.arity) :
    ((ctorSig F params args).denote P.M).mem (ctor F.name name) := by
  obtain ⟨B,Q⟩ := P.lib.2.2 _ h
  have same : assign P.M F.id (P.M F.id) = P.M := by
    funext i
    by_cases k : F.id = i <;> simp [assign,k]
  have eq : args.map (Signature.denote P.M) = args.map (Signature.denote (F.extend B)) := by
    apply List.map_congr_left
    intro a ha
    have w := Q.fields _ _ e _ ha (P.M F.id)
    rw [same,Q.data] at w
    exact w
  rw [ctorSig,Signature.curry,Signature.curry,Signature.denote,eq,Q.data]
  apply curry
  intro ps a
  have len : ps.length = F.arity := by simpa [l] using a.length
  exact constructor_mem (F.layout B) name ps len a.sn (fun _ g => good_fields e v g)

end Tautic.Dependent.Link.Inductive.Graded
