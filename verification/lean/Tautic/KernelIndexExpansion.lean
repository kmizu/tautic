import Tautic.KernelNormal
import Tautic.KernelRawCheck

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


-- A row records a closed expression together with the data it computes.
-- Only the second component may be expanded. No sort or type former
-- (including the empty family) is ever a key.
abbrev Rows := List (Term × Term)
def permitted : Term → Bool
  | node (.intLit _) [] | node (.strLit _) [] => true
  | x => isCtor x

def Valid (r : Rules) (rows : Rows) : Prop :=
  ∀ p ∈ rows, permitted p.2 ∧ Steps r p.1 p.2

def entry (r : Rules) (n : Nat) (t : Term) : Rows :=
  if scopedAt 0 t then
    let u := (run r n t).val
    if permitted u && !(t == u) then [(t,u)] else []
  else []

theorem entry_valid (r n t) : Valid r (entry r n t) := by
  intro p h
  unfold entry at h
  split at h
  · dsimp only at h
    split at h
    · rename_i q
      cases List.mem_singleton.mp h
      exact ⟨(Bool.and_eq_true_iff.mp q).1,(run _ _ _).property⟩
    · contradiction
  · contradiction

def active : Head → Bool
  | .app | .letE | .const .. | .cases .. | .intOp .. | .strOp .. => true
  | _ => false

def discover (r : Rules) (n : Nat) : Nat → Term → Rows
  | 0, _ | _+1, var _ => []
  | k+1, node h es =>
    (if active h then entry r n (node h es) else []) ++
      es.flatMap (fun e => discover r n k e.2)

theorem discover_valid (r n k t) : Valid r (discover r n k t) := by
  induction k generalizing t with
  | zero => exact fun p h => by cases h
  | succ k ih =>
    cases t with
    | var => exact fun p h => by cases h
    | node h es =>
      intro p m
      rw [discover] at m
      rcases List.mem_append.mp m with q | q
      · split at q
        · exact entry_valid _ _ _ p q
        · contradiction
      · obtain ⟨e,_,a⟩ := List.mem_flatMap.mp q
        exact ih e.2 p a

def lookup (rows : Rows) (t : Term) :=
  (rows.find? (fun p => p.2 == t)).map Prod.fst

theorem found {rows} (h : Valid r rows) (e : lookup rows t = some u) :
    permitted t ∧ Steps r u t := by
  obtain ⟨p,k,rfl⟩ := Option.map_eq_some_iff.mp e
  have m := List.find?_some k
  have eq : p.2 = t := eq_of_beq m
  exact eq ▸ h p (List.mem_of_find?_eq_some k)

mutual
  def widen (rows : Rows) : Term → Term
    | var i => var i
    | node h es =>
      match lookup rows (node h es) with
      | some x => x
      | none => node h (widenEdges rows es)
  def widenEdges (rows : Rows) : Edges → Edges
    | [] => []
    | (k,x)::es => (k,widen rows x)::widenEdges rows es
end

theorem attach (h : Parallel r es ds) (a : Head) (l : Edges) :
    Steps r (node a (l ++ es)) (node a (l ++ ds)) := by
  induction h generalizing l with
  | nil => exact .refl
  | @cons x y k cs fs p _ ih =>
    exact (stepsUnder p a l k cs).trans (by simpa using ih (l ++ [(k,y)]))

variable {rows : Rows}

mutual
  theorem widen_steps (h : Valid r rows) (t : Term) : Steps r (widen rows t) t := by
    cases t with
    | var => exact .refl
    | node a es =>
      rw [widen]
      split
      · rename_i q; exact (found h q).2
      · exact attach (edges_steps h es) a []
  theorem edges_steps (h : Valid r rows) (es : Edges) :
      Parallel r (widenEdges rows es) es := by
    cases es with
    | nil => exact .nil
    | cons e es =>
      cases e
      exact .cons (widen_steps h _) (edges_steps h _)
end

theorem fixed (h : Valid r rows) (f : String) : widen rows (ind f) = ind f := by
  unfold ind
  rw [widen]
  split
  · rename_i e; have q := (found h e).1; contradiction
  · rfl

end Tautic.Kernel.Reduce
