import Tautic.KernelCurried
import Tautic.KernelEquality

namespace Tautic.Kernel.Builtin
open Term Native
variable {r : Rules} {x y t : Term} {n : Nat} {es ds : Edges}


inductive Base where
  | int | str | bool
  deriving DecidableEq, Repr

def Base.raw : Base → Term
  | .int => intTy
  | .str => strTy
  | .bool => ind "Bool"

structure Operation where
  tag : Head
  args : List Base
  result : Base
  prim : (∃ op, tag = .intOp op) ∨ (∃ op, tag = .strOp op)

open Base

def integerOp (op : ZOp) : Operation :=
  ⟨.intOp op, match op with | .neg => [int] | _ => [int,int],
    match op with | .eq | .le | .lt => bool | _ => int, .inl ⟨op,rfl⟩⟩

def stringOp (op : StrOp) : Operation :=
  ⟨.strOp op,
    match op with
    | .concat | .eq | .contains | .indexOf | .startsWith => [str,str]
    | .len | .isZ | .toZ | .trim => [str]
    | .slice => [str,int,int]
    | .replace => [str,str,str]
    | .codeAt => [str,int]
    | .fromZ | .fromCode => [int],
    match op with
    | .concat | .slice | .fromZ | .replace | .trim | .fromCode => str
    | .len | .toZ | .indexOf | .codeAt => int
    | .eq | .contains | .isZ | .startsWith => bool, .inr ⟨op,rfl⟩⟩

def operation : Head → Option Operation
  | .intOp op => some (integerOp op)
  | .strOp op => some (stringOp op)
  | _ => none

theorem tag_eq {h op} (e : operation h = some op) : op.tag = h := by
  cases h <;> cases e <;> rfl

def Operation.wrapper (op : Operation) :=
  curried (op.args.map Base.raw) (applyNode op.tag)

theorem Base.closed (a : Base) : inScope 0 a.raw := by
  cases a <;> simp [Base.raw,intTy,strTy,ind,inScope]

theorem Base.normal (r : Rules) (a : Base) : SN r a.raw := by
  cases a <;> exact passive_sn trivial (by simp)

theorem Operation.closed (op : Operation) : inScope 0 op.wrapper := by
  apply node_closed
  intro a h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Base.closed _

def objects (r : Rules) (as : List Base) := as.map fun _ => Candidate.top r

theorem Operation.real {reg : Registry} {δ str} (ok : Stable (reg.rules δ str))
    (op : Operation) :
    (arrows (objects (reg.rules δ str) op.args) (Candidate.top _)).mem op.wrapper := by
  apply builtin_mem ok _ (by simp [objects]) op.prim
  intro t h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact ⟨a.closed,a.normal _⟩

theorem Operation.steps (op : Operation) {xs : Terms} (l : xs.length = op.args.length) :
    Steps r (apps op.wrapper xs) (applyNode op.tag xs) := by
  apply curried_steps _ _ (by simp [l]) (node_sub op.tag)
  intro t h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact a.closed

end Tautic.Kernel.Builtin
