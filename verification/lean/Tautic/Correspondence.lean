import Tautic.Steps
import Tautic.ScalaControl

namespace Tautic.Control.Recursive

abbrev runtime (n : Nat) := iterate dispatch Scala.target n
abbrev reference (n : Nat) := iterate dispatch model n

-- All three entries (eval, apply, cases) agree at every nesting depth.
-- At depth fuel+1 none of them can hit the auxiliary recursion cutoff.
theorem complete_runtime (fuel : Nat) :
    runtime (fuel+1) = reference (fuel+1) ∧ SafeCalls (fuel+1) (runtime (fuel+1)) := by
  constructor
  · exact Scala.all_calls dispatch _
  · unfold runtime
    rw [Scala.target_eq]
    exact bounded _

theorem complete_control (op : Action) (a : Input Value Expr Data) (fuel : Nat) :
    ∃ result left, left ≤ fuel ∧
      Scala.target (runtime (fuel+1)) op a fuel = some (result,left) ∧
      modelJob (reference (fuel+1)) (specification op a) fuel = some (result,left) := by
  obtain ⟨r,s,h,le⟩ := (bounded (fuel+1)).handle op a fuel (by omega)
  refine ⟨r,s,le,?_,?_⟩
  · unfold runtime
    rw [Scala.target_eq]
    exact h
  · unfold reference
    rw [← recursive_execution]
    change generated _ op a fuel = _ at h
    rw [handler_correct] at h
    exact h

theorem target_model (n : Nat) :
    Scala.target (runtime n) = model (reference n) := by
  unfold runtime reference
  rw [Scala.all_calls, Scala.target_eq, handler_correct]

-- This specification starts before the application dispatcher. It names
-- the selected definition, the original captures and all self references.
def selfValues (flag : Bool) (ds : List (Nat × Value × Expr)) (c : List Value) :=
  ((List.range ds.length).map (fun i => Value.block flag i ds c [])).reverse

theorem block_rule (flag : Bool) (i : Nat) (ds : List (Nat × Value × Expr)) (c : List Value) (es : Stack) (x j a b)
    (selected : ds[i]? = some (j, a, b)) (n fuel : Nat) (budget : 1 < fuel) :
    let pending := es ++ [Frame.app x]
    (runtime (n+1)).apply (.block flag i ds c es) x fuel =
      if ready pending j isCtor then
        resume (reference n) pending
          ((reference n).eval (selfValues flag ds c ++ c) b (fuel-1))
      else some (.ok (.block flag i ds c pending),fuel-1) := by
  intro pending
  change (applyStep (Scala.target (runtime n)) (.block flag i ds c es) x).run fuel = _
  rw [target_model, applyStep, Dependent.NbE.Closure.bind_ok _ (Dependent.NbE.Closure.tick_ok _ budget)]
  simp only [selected, model, specification, contract, input, pending]
  split <;> rfl

theorem branch_rule (f c : String) (xs : List Value) (p : Data) (fields b)
    (family : f = p.family) (selected : p.branches.find? (fun z => z.1 == c) = some (c,fields,b))
    (n fuel : Nat) (budget : 1 < fuel) :
    (runtime (n+1)).cases (.ctor f c xs) p fuel =
      (reference n).eval ((xs.drop p.numParams).reverse ++ p.captured) b (fuel-1) := by
  subst f
  change (caseStep (Scala.target (runtime n)) (.ctor p.family c xs) p).run fuel = _
  rw [target_model, caseStep, Dependent.NbE.Closure.bind_ok _ (Dependent.NbE.Closure.tick_ok _ budget)]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, selected]
  rfl

-- Instantiating the depth at fuel+1 excludes the auxiliary cutoff even
-- for a recursive body that runs out of the user-visible budget.
theorem unfolding_complete (flag : Bool) (i : Nat) (ds : List (Nat × Value × Expr))
    (c : List Value) (es : Stack) (x j a b)
    (selected : ds[i]? = some (j,a,b)) (fuel : Nat) (budget : 1 < fuel) :
    let pending := es ++ [Frame.app x]
    ∃ result left, left ≤ fuel ∧
      (runtime (fuel+1)).apply (.block flag i ds c es) x fuel = some (result,left) ∧
      (if ready pending j isCtor then
        resume (reference fuel) pending
          ((reference fuel).eval (selfValues flag ds c ++ c) b (fuel-1))
       else some (.ok (.block flag i ds c pending),fuel-1)) = some (result,left) := by
  intro pending
  obtain ⟨r,s,hs,h,_⟩ := complete_application fuel (.block flag i ds c es) x
  have hr : (runtime (fuel+1)).apply (.block flag i ds c es) x fuel = some (r,s) := by
    unfold runtime; rw [Scala.target_eq]; exact h
  exact ⟨r,s,hs,hr,(block_rule flag i ds c es x j a b selected fuel fuel budget).symm.trans hr⟩

end Tautic.Control.Recursive

namespace Tautic.Dependent.NbE.Closure
open Tautic.Control Tautic.Control.Recursive

def openedCall (d k : Nat) (c : List Runtime) (t : Tm) :=
  { input (encodeEnv c) (code t) with depth := d, count := k }

theorem opened_code (d k c) :
    encodeEnv (opened c d k) =
      ((List.range k).map (fun i => Recursive.fresh (d+i))).reverse ++ encodeEnv c := by
  simp [env_map, opened, List.map_reverse, Function.comp_def, encode, Recursive.fresh]

theorem opening_call (d k c t fuel) :
    Scala.target (runtime (fuel+1)) .openClosure (openedCall d k c t) fuel =
      (machine (fuel+1)).eval (encodeEnv (opened c d k)) (code t) fuel := by
  rw [target_model, opened_code]
  unfold reference
  rw [← recursive_execution]
  rfl

-- Reflect *any* successful machine result, without postulating that it
-- encodes a well-formed value. A derivation fixes both value and cost.
theorem opening_exact {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (k : Nat) (t : Tm) (ht : inScope (c.length+k) t) (fuel left : Nat) (v : Value) :
    Scala.target (runtime (fuel+1)) .openClosure (openedCall d k c t) fuel =
      some (.ok v, left) ↔
    ∃ x cost, Steps (opened c d k) t x cost ∧ v = encode x ∧
      fuel = left + cost ∧ 0 < left ∧ Well x ∧
      ∃ y, eval cost (Opening.extend k e) t = some y ∧ Rel (d+k) x y.val := by
  rw [opening_call]
  constructor
  · intro h
    have scope : inScope (opened c d k).length t := by
      simpa [opened, Tautic.Control.prepend, Nat.add_comm] using ht
    obtain ⟨x,cost,p,rfl,eq,pos⟩ := reflects h (opened_well ok d k) (env.openMany k) scope
    refine ⟨x,cost,p,rfl,eq,pos,p.well (opened_well ok d k),?_⟩
    have a := open_evaluation env cost k t ht
    rw [p.enough cost (by omega)] at a
    cases he : eval cost (Opening.extend k e) t <;> rw [he] at a
    · cases a
    · cases a with | ok r => exact ⟨_,rfl,r⟩
  · rintro ⟨x,cost,p,rfl,eq,pos,_⟩
    have result := p.executed (opened_well ok d k) (fuel+1) fuel (by omega) (by omega)
    rwa [show fuel-cost = left by omega] at result

theorem Steps.unique {c t x y n m} (ok : ∀ z ∈ c, Well z)
    (p : Steps c t x n) (q : Steps c t y m) : x = y ∧ n = m := by
  have h := p.executed ok (n+m+1) (n+m+1) (by omega) (by omega)
  rw [q.executed ok _ _ (by omega) (by omega)] at h
  simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  exact ⟨(p.well ok).injective _ (q.well ok) h.1.symm, by omega⟩

-- Start from a Lean evaluation alone. This gives a single exact threshold
-- and decoded result for every finite budget of the generated operation.
theorem opening_threshold {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (k : Nat) (t : Tm) (ht : inScope (c.length+k) t) {n y}
    (done : eval n (Opening.extend k e) t = some y) :
    ∃ x cost, Rel (d+k) x y.val ∧ ∀ fuel v left,
      Scala.target (runtime (fuel+1)) .openClosure (openedCall d k c t) fuel =
        some (.ok v,left) ↔ cost < fuel ∧ v = encode x ∧ left = fuel-cost := by
  have a := open_evaluation env n k t ht
  rw [done] at a
  cases he : scala n (opened c d k) t <;> rw [he] at a
  · cases a
  · cases a with
    | ok r =>
      obtain ⟨cost,p⟩ := has_steps he
      refine ⟨_,cost,r,?_⟩
      intro fuel v left
      constructor
      · intro h
        obtain ⟨z,m,q,rfl,eq,pos,_⟩ := (opening_exact env ok k t ht fuel left v).mp h
        obtain ⟨rfl,rfl⟩ := p.unique (opened_well ok d k) q
        exact ⟨by omega,rfl,by omega⟩
      · rintro ⟨h,rfl,rfl⟩
        rw [opening_call]
        exact p.executed (opened_well ok d k) (fuel+1) fuel (by omega) h

theorem opening_correspondence {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (k : Nat) (t : Tm) (ht : inScope (c.length+k) t) (m : Nat) (out : Tm) :
    (∃ x, (∃ fuel left, Scala.target (runtime (fuel+1)) .openClosure (openedCall d k c t) fuel =
      some (.ok (encode x), left)) ∧ Well x ∧ quoteAt m (d+k) x = some out) ↔
    ∃ n v, eval n (Opening.extend k e) t = some v ∧
      (reify m v.val).map Subtype.val = some out := by
  simp only [opening_call]
  exact opening_iff env ok k t ht m out

theorem open_initial (k : Nat) (t : Tm) (ht : inScope k t) (m : Nat) (out : Tm) :
    (∃ x, (∃ fuel left, Scala.target (runtime (fuel+1)) .openClosure (openedCall 0 k [] t) fuel =
      some (.ok (encode x), left)) ∧ Well x ∧ quoteAt m k x = some out) ↔
    ∃ n v, eval n (Opening.extend k Val.free) t = some v ∧
      (reify m v.val).map Subtype.val = some out := by
  simpa using opening_correspondence (d := 0) (c := []) (e := Val.free)
    (by intro i hi; simp at hi) (by simp) k t (by simpa using ht) m out

end Tautic.Dependent.NbE.Closure
