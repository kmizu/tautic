import Tautic.KernelDynamic

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

open Kernel.Builtin
variable {P : Package r} {reg : Kernel.Registry} {δ : String → Option Term}
  {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}


def scalar (i : Nat) : Base → Tm
  | .int => .var (i+1)
  | .str => .var (i+2)
  | .bool => .var (i+3)

def primitiveType (i : Nat) (args : List Base) (b : Base) :=
  args.foldr (fun a t => Tm.pi (scalar i a) (wk t)) (scalar i b)

theorem Slots.scalar (h : Slots S i P) (b : Base) :
    P.Represents (Dynamic.scalar i b) (Kernel.Candidate.top r) := by
  cases b with
  | int => exact .ref h.int
  | str => exact .ref h.str
  | bool => exact .ref h.bool

theorem Slots.operation (h : Slots S i P) (args : List Base) (result : Base) :
    P.Represents (primitiveType i args result)
      (Kernel.Native.arrows (objects r args) (Kernel.Candidate.top r)) := by
  induction args with
  | nil => exact h.scalar result
  | cons a args ih => exact .arrow (h.scalar a) ih

def bind (H : Header) (ty : Tm) (v : Term) : Header :=
  ⟨ty :: H.types,Kernel.Model.push H.values v⟩

theorem advance (h : Frame r S i H)
    {ty : Tm} {A : Kernel.Candidate r}
    (rep : ∀ {Q : Package r}, Slots S i Q → Q.Represents ty A)
    (m : A.mem t) (cl : inScope 0 t) (e : (t == bot) = false) :
    Frame r S (i+1) (bind H ty t) := by
  obtain ⟨P,s,rfl⟩ := h
  let Q := P.add _ _ (rep s) m cl
  exact ⟨Q,⟨s.data,s.int,s.str,s.bool,s.empty,shift s.anchor e⟩,rfl⟩

theorem wrapper_ne (op : Operation) : (op.wrapper == bot) = false := by
  have p := op.prim
  rcases p with ⟨z,e⟩ | ⟨s,e⟩ <;>
    unfold Operation.wrapper Kernel.Native.curried Kernel.Native.wrap <;>
    rw [e] <;> cases op.args <;> rfl

def registerTerm (S : Schema) (n i : Nat) (H : Header) (x : Term) : Option Header := do
  let q ← certify S n x
  if scopedAt 0 x && !(x == bot) then some (insert H i x q.val) else none

def registerOp (S : Schema) (i : Nat) (H : Header) (op : Operation) : Option Header :=
  if op.result == .bool && S.name == "Bool" then none
  else some (bind H (primitiveType i op.args op.result) op.wrapper)

def register (S : Schema) (n i : Nat) (H : Header) (x : Term) : Option Header :=
  match x with
  | .node (.intOp z) [] => registerOp S i H (integerOp z)
  | .node (.strOp z) [] => registerOp S i H (stringOp z)
  | .node (.ctor "Bool" b) [] =>
    if S.name != "Bool" && (b == "True" || b == "False") then
      some (bind H (scalar i .bool) (Kernel.ctor "Bool" b))
    else registerTerm S n i H x
  | _ => registerTerm S n i H x

def Added (r : Rules) (S : Schema) (i : Nat) (K : Header) (x : Term) :=
  Frame r S (i+1) K ∧ SN r x ∧ inScope 0 x

theorem registerTerm_sound (h : Frame r S i H) (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : registerTerm S n i H t = some K) : Added r S i K t := by
  obtain ⟨q,_,m⟩ := Option.bind_eq_some_iff.mp p
  split at m
  · rename_i c
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at c
    cases m
    exact ⟨extend h ok ar q c.1 c.2,Kernel.Candidate.sn _ (q.property ok ar),
      (scopedAt_iff _ _).mp c.1⟩
  · contradiction

theorem registerOp_sound (h : Frame (reg.rules δ str) S i H) (ok : Stable (reg.rules δ str))
    {op : Operation} (p : registerOp S i H op = some K) :
    Added (reg.rules δ str) S i K (.node op.tag []) := by
  unfold registerOp at p
  split at p
  · contradiction
  · cases p
    exact ⟨advance h (fun s => s.operation _ _) (op.real ok) op.closed (wrapper_ne _),
      Kernel.primitive_sn op.prim (by simp),by simp [inScope]⟩

theorem register_sound (h : Frame (reg.rules δ str) S i H) (ok : Stable (reg.rules δ str))
    (ar : reg.params S.name = some 0) (p : register S n i H t = some K) :
    Added (reg.rules δ str) S i K t := by
  unfold register at p
  split at p
  · rename_i z; exact registerOp_sound h ok (op := integerOp z) p
  · rename_i z; exact registerOp_sound h ok (op := stringOp z) p
  · rename_i b
    split at p
    · cases p
      have sn : SN (reg.rules δ str) (Kernel.ctor "Bool" b) :=
        Kernel.passive_sn trivial (by simp)
      have cl : inScope 0 (Kernel.ctor "Bool" b) := by simp [Kernel.ctor,inScope]
      exact ⟨advance h (A := Kernel.Candidate.top _) (fun s => s.scalar .bool) sn cl rfl,sn,cl⟩
    · exact registerTerm_sound h ok ar p
  · exact registerTerm_sound h ok ar p

end Dynamic


end Tautic.Dependent.Link.Source
