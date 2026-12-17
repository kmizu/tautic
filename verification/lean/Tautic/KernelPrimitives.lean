import Tautic.KernelSubstitution
import Tautic.KernelFamily

namespace Tautic.Kernel

inductive Input where
  | z (v : Int)
  | str (s : String)

inductive Output where
  | z (v : Int)
  | str (s : String)
  | bool (b : Bool)

def Output.term : Output → Term
  | .z v => intLit v
  | .str s => strLit s
  | .bool b => ctor "Bool" (if b then "True" else "False")

def readInput : Term → Option Input
  | .node (.intLit v) [] => some (.z v)
  | .node (.strLit s) [] => some (.str s)
  | _ => none

def primitive {α} (fn : α → List Input → Option Output) (op : α) (xs : Terms) :=
  ((xs.mapM readInput).bind (fn op)).map Output.term

theorem primitive_result {α} {fn : α → List Input → Option Output} {op xs v}
    (h : primitive fn op xs = some v) :
    (∀ x ∈ xs, inScope 0 x) ∧ ∃ o : Output, v = o.term := by
  unfold primitive at h
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨vs,vsOk,_val⟩ := Option.bind_eq_some_iff.mp ho
  refine ⟨?_,o,rfl⟩
  clear h ho _val
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at vsOk
    obtain ⟨a,hin,next⟩ := Option.bind_eq_some_iff.mp vsOk
    obtain ⟨tail,rest,_⟩ := Option.bind_eq_some_iff.mp next
    rw [List.forall_mem_cons]
    refine ⟨?_,ih tail rest⟩
    unfold readInput at hin
    split at hin <;> simp_all [inScope]

theorem primitive_sub {α} {fn : α → List Input → Option Output} {op xs v}
    (h : primitive fn op xs = some v) (σ : Sub) :
    primitive fn op (xs.map (subst σ)) = some (subst σ v) := by
  obtain ⟨closed,o,rfl⟩ := primitive_result h
  have unchanged : xs.map (subst σ) = xs :=
    (List.map_congr_left (g := id) (fun x hx => sub_closed (closed x hx) σ)).trans (List.map_id _)
  rw [unchanged]
  cases o <;> exact h

def integer : ZOp → List Input → Option Output
  | .neg, [.z a] => some (.z (-a))
  | .add, [.z a,.z b] => some (.z (a+b))
  | .sub, [.z a,.z b] => some (.z (a-b))
  | .mul, [.z a,.z b] => some (.z (a*b))
  | .div, [.z a,.z b] => some (.z (if b == 0 then 0 else a.tdiv b))
  | .rem, [.z a,.z b] => some (.z (if b == 0 then 0 else a.tmod b))
  | .mod, [.z a,.z b] => some (.z (if b == 0 then 0 else a % b))
  | .eq, [.z a,.z b] => some (.bool (a == b))
  | .le, [.z a,.z b] => some (.bool (decide (a ≤ b)))
  | .lt, [.z a,.z b] => some (.bool (decide (a < b)))
  | _, _ => none

-- The proof is uniform in every string implementation returning literals.
def Registry.rules (e : Registry) (δ : String → Option Term)
    (strings : StrOp → List Input → Option Output) : Rules :=
  ⟨δ, e.params, primitive integer, primitive strings⟩

theorem Registry.stable (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output) : Stable (e.rules δ strings) :=
  ⟨closed,fun h => primitive_sub h,fun h => primitive_sub h⟩

end Tautic.Kernel
