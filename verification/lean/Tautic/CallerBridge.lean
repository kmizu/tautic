import Tautic.CallerLayout

namespace Tautic.Control.Caller
open Recursive

-- Preserve the original records through the effectful map that evaluates
-- each member type. Continue with *any* consumer, not just erasure.
def typedMembers (go : Expr → Step Value) (ds : List Definition) :=
  ds.mapM fun d => do
    let ty ← go d.ty
    pure (d,ty)

theorem constructed {α : Type} (go c ds) (use : List Member → Step α) :
    (evalGroup go c ds >>= use) =
    (do let pairs ← typedMembers go ds; use (captureMembers c pairs)) := by
  have capture :
      (do let pairs ← typedMembers go ds; pure (captureMembers c pairs) : Step (List Member)) =
        evalGroup go c ds := by
    unfold typedMembers captureMembers evalGroup
    rw [mapM_project]
    simp only [bind_assoc, pure_bind]
    rfl
  rw [← capture, bind_assoc]
  simp only [pure_bind]

theorem from_definitions (go c ds i es x) :
    (do let ms ← evalGroup go c ds; pure (mutualCall ms i es x) : Step (Option Request)) =
    (do let pairs ← typedMembers go ds; pure (blockSpec true i (pairs.map eraseDef) c es x)) := by
  rw [constructed]
  simp only [mutual_correct]

-- Opening after projection. A single binder actually goes through beta,
-- whereas a branch and a group go through openMany.
theorem opened (o : Open) (n d : Nat) :
    (o.start n d o.size).run =
      (reference n).eval (((List.range o.width).map fun j => fresh (d+j)).reverse ++
        o.body.capturedEnv) o.body.bodyTerm := by
  rw [Open.start_eq _ _ _ o o.size_eq]
  rfl

-- beta is also the public boundary used outside NbE (type checker,
-- termination and elaboration). No origin restriction on either operand.
theorem external_beta (n : Nat) (b : Closure) (x : Value) :
    Scala.target (engine n) .applyClosure (betaCall b x) =
      (reference n).eval (x :: b.capturedEnv) b.bodyTerm := by
  rw [recursive_callers, Scala.target_eq, handler_correct]
  rfl

theorem case_arguments (db f ps m bs c n) (v : Value) :
    (engine n).cases v (capturedCase db f ps m bs c) =
    (reference n).cases v (payload db f ps m bs c) := by
  rw [captured_correct, recursive_callers]

-- The same call made through a replayed match sees the original motive,
-- parameters, field ordering and captures (not the current environment).
theorem replay_case (db f ps m bs c n) (v : Value) (es : Stack) (fuel : Nat) :
    (Frame.cases (capturedCase db f ps m bs c) :: es).foldl
      (foldFrame (engine n)) (fun s => some (.ok v,s)) fuel =
    resume (reference n) es ((reference n).cases v (payload db f ps m bs c) fuel) := by
  rw [recursive_callers, captured_correct, replay_correct]; rfl

def compareCases (cmp : Compare) (n d : Nat)
    (f g : String) (ps qs : List Value) (m m' : Value) (as bs : List Branch) :=
  if f == g then both (zipped (cmp d) ps qs)
    (both (cmp d m m') (compareBranches cmp n d as bs))
  else pure false

theorem compare_cases (cmp n d f g ps qs m m' as bs) :
    compareCases cmp n d f g ps qs m m' as bs =
    if f = g then both (if ps.length = qs.length then walk (cmp d) ps qs else pure false)
      (both (cmp d m m') (if as.length = bs.length then walk (fun x y =>
        if x.constructorName = y.constructorName ∧ x.fieldNames.length = y.fieldNames.length then
          pairSpec cmp n d (.branch x) (.branch y)
        else pure false) as bs else pure false))
    else pure false := by
  simp only [compareCases, beq_iff_eq, branches_correct]
  rw [zipped_eq _ (cmp d) _ _ (fun _ _ _ => rfl)]

end Tautic.Control.Caller

namespace Tautic.Dependent.NbE.Closure
open Tautic.Control Tautic.Control.Recursive Tautic.Control.Caller

-- Only the representation of the raw closure and scope are hypotheses.
-- Neither a pre-extracted request nor success on the Scala side is needed.
theorem caller_threshold {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (o : Open) (t : Tm) (repr : o.body = ⟨encodeEnv c, code t⟩)
    (ht : inScope (c.length+o.width) t) {n y}
    (done : eval n (Opening.extend o.width e) t = some y) :
    ∃ x cost, Rel (d+o.width) x y.val ∧ ∀ fuel v left,
      (o.start (fuel+1) d o.size).run fuel = some (.ok v,left) ↔
        cost < fuel ∧ v = encode x ∧ left = fuel-cost := by
  simp only [Open.call, repr]
  exact opening_threshold env ok o.width t ht done

theorem caller_readback {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (o : Open) (t : Tm) (repr : o.body = ⟨encodeEnv c, code t⟩)
    (ht : inScope (c.length+o.width) t) (m : Nat) (out : Tm) :
    (∃ x, (∃ fuel left, (o.start (fuel+1) d o.size).run fuel =
      some (.ok (encode x),left)) ∧ Well x ∧ quoteAt m (d+o.width) x = some out) ↔
    ∃ n v, eval n (Opening.extend o.width e) t = some v ∧
      (reify m v.val).map Subtype.val = some out := by
  simp only [Open.call, repr]
  exact opening_correspondence env ok o.width t ht m out

end Tautic.Dependent.NbE.Closure
