import Tautic.KernelSizedSound
import Tautic.KernelRawCheck

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}

variable {fs : List Fn} {f : Fn} {i : Nat}

variable {n : Nat}

-- Parse only advisory size information, then compare the complete
-- reconstructed term, including every edge's binder count, with the input.
def separate : Nat → Ty → Option (List Ty × Ty)
  | 0, .arr (.data _) b => some ([],b)
  | k+1, .arr a b => do
    let (as,c) ← separate k b
    return (a::as,c)
  | _, _ => none

def function (S : Schema) (n g : Nat) (a b : Term) : Option Fn := do
  let (args,result) ← separate g (← readTy S.name n a)
  return ⟨args,result,b⟩

def block (S : Schema) (n : Nat) : List Nat → Edges → Option (List Fn)
  | [], [] => some []
  | g::gs, (0,a)::(_,b)::es => do
    return (← function S n g a b)::(← block S n gs es)
  | _, _ => none

theorem twice (a : Ty) : (a.mark .any).mark .any = a.mark .any := by
  induction a <;> simp_all [Ty.mark]

theorem mark_chain (as : List Ty) (b : Ty) :
    (Ty.chain as b).mark .any = Ty.chain (as.map (Ty.mark .any)) (b.mark .any) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Ty.arr _ ((Ty.chain as b).mark .any) = _
    rw [ih]; rfl

theorem erased (f : Fn) : (f.signature .any).mark .any = f.signature .any := by
  simp [Fn.signature,mark_chain,List.map_map,Function.comp_def,Ty.mark,twice]

def Proven (S : Schema) (t : Term) (a : Ty) :=
  ∀ {r}, Stable r → r.parameters S.name = some 0 → (unbounded r (S.data r) a).mem t

abbrev Entry (S : Schema) (t : Term) := {a : Ty // Proven S t a}

def certify (S : Schema) (n : Nat) (t : Term) : Option (Entry S t) :=
  match t with
  | node (.fix g) [(0,a),(1,b)] => do
    let f ← function S n g a b
    if p : passes S n [f] then
      if e : f.fixpoint S == fix g a b then
        return ⟨f.signature .any,by
          intro r ok ar
          change Candidate.mem _ (fix g a b)
          rw [← eq_of_beq e,unbounded,erased]
          exact single_mem ok ar p⟩
      else none
    else none
  | node (.group gs j) es => do
    let fs ← block S n gs es
    match m : fs[j]? with
    | some f =>
      if p : passes S n fs then
        if e : group (members S fs) j == node (.group gs j) es then
          return ⟨f.signature .any,by
            intro r ok ar
            rw [← eq_of_beq e,unbounded,erased]
            exact mutual_mem ok ar p m⟩
        else none
      else none
    | none => none
  | u => do
    let p ← infer S n none [] u
    if q : p.val.le (p.val.mark .any) then
      return ⟨p.val,by
        intro r ok ar
        have h := (p.property (below r _ (var 0)) ok ar).subtype q var (by simp [Env])
        rwa [subst_id] at h⟩
    else none

def verify (S : Schema) (n : Nat) (t a : Term) :=
  scopedAt 0 t && (certify S n t).any fun entry => entry.val.raw S.name == a

theorem verified {y} (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : verify S n t y) : inScope 0 t ∧ SN r t ∧ inScope 0 y ∧ SN r y := by
  obtain ⟨cl,h⟩ := Bool.and_eq_true_iff.mp p
  cases e : certify S n t with
  | none => simp [e] at h
  | some q =>
    have m : q.val.raw S.name = y := by simpa [e] using h
    subst y
    exact ⟨(scopedAt_iff _ _).mp cl,Candidate.sn _ (q.property ok ar),raw_closed _ _,raw_sn _ _⟩


end Tautic.Kernel.Sized
