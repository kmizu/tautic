import Tautic.KernelGradeProgram
import Tautic.KernelContract

namespace Tautic.Dependent.Link.Inductive.Branches
open Kernel Kernel.Term Source
variable {r : Rules} {M : Interpretation r} {ds : List Description} {C L : Context}
  {t a m x : Term} {xs ps : Terms} {n k : Nat} {us : List Family}

def shift (k : Nat) (t : Term) := Kernel.rename (· + k) t
def specialize (ps : Terms) (k : Nat) (t : Term) := subst (lift k (replace ps)) t

-- Telescope entries see only their predecessors. All result indices
-- instead see every field, including those absent from the result.
def instantiate (ps fields : Terms) :=
  fields.zipIdx.map fun (a,i) => specialize ps i a

def applied (f : Term) (ps : Terms) (n : Nat) :=
  apps f (ps.map (shift n) ++ parameters n 0)

def motiveType (F : Family) (ps : Terms) (i : SortK) :=
  (instantiate ps F.indices).foldr pi
    (pi (applied (ind F.name) ps F.indices.length) (sort i))

def branchBodyType (F : Family) (c : CtorEntry) (ps : Terms) (m : Term) :=
  let k := c.fields.length
  let idx := c.indices.map (specialize ps k)
  apps (shift k m) (idx ++ [applied (ctor F.name c.name) ps k])

def resultType (m : Term) (is_ : Terms) (s : Term) := apps m (is_ ++ [s])

theorem specialization (h : i < ps.length) :
    specialize ps k (var (k+i)) = shift k (ps.reverse[i]'(by simpa using h)) := by
  have t := List.getElem?_eq_getElem (show i < ps.reverse.length by simpa)
  change lift k (replace ps) (k+i) = _
  simp [lift,replace,t,shift,show ¬ k+i < k by omega]

theorem field_fixed (h : i < k) : specialize ps k (var i) = var i := by
  change lift k _ _ = _
  simp [lift,h]

theorem no_parameters (k : Nat) (t : Term) : specialize [] k t = t := by
  have e : lift k (replace []) = var := by
    funext i
    simp only [lift,replace,List.reverse_nil,List.getElem?_nil,Option.getD_none,
      List.length_nil,Nat.sub_zero]
    split
    · rfl
    · simp [Kernel.rename,transform]; omega
  rw [specialize,e,subst_id]

def literals : Nat → Term → Terms
  | 0, _ | _+1, var _ => []
  | _+1, node (.intLit z) [] => [intLit z]
  | _+1, node (.strLit s) [] => [strLit s]
  | n+1, node _ cs => cs.flatMap fun c => literals n c.2

def literal (n : Nat) (C : Context) : Term → Option Context
  | node (.intLit z) [] => attach n C (intLit z) intTy (.atom 0)
  | node (.strLit s) [] => attach n C (strLit s) strTy (.atom 1)
  | _ => none

def constants (n : Nat) : Context → Terms → Option Context
  | C, [] => some C
  | C, v::vs => do
    let L ← literal n C v
    constants n L vs

theorem literal_sound (ok : Stable r) (h : ValidCtx r M C) (lib : Stock M ds)
    (p : literal n C t = some L) : ValidCtx r M L := by
  unfold literal at p
  split at p
  · exact (import_value ok h (by rw [Signature.denote,lib.1]; exact passive_sn trivial (by simp)) p).1
  · exact (import_value ok h (by rw [Signature.denote,lib.2.1]; exact passive_sn trivial (by simp)) p).1
  · contradiction

theorem constants_sound (ok : Stable r) (h : ValidCtx r M C) (lib : Stock M ds)
    (p : constants n C xs = some L) : ValidCtx r M L := by
  induction xs generalizing C with
  | nil => cases p; exact h
  | cons v vs ih =>
    obtain ⟨_,g,u⟩ := Option.bind_eq_some_iff.mp p
    exact ih (literal_sound ok h lib g) u

end Tautic.Dependent.Link.Inductive.Branches
