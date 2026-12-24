import Tautic.CallerOpening

namespace Tautic.Control.Caller
open Recursive

-- LocalCtx.entries is innermost first. The mutable Scala pair is
-- (evalEnv,level); let definitions execute in the preceding environment.
structure Local where
  name : String
  ty : Expr
  value : Option Expr

def extend (n : Nat) (s : List Value × Nat) (x : Local) : Step (List Value × Nat) := do
  let v ← match x.value with
    | some t => invoke ((engine n).eval s.1 t)
    | none => pure (freshVar.read s.2)
  return (v :: s.1, s.2+1)

def locals (n : Nat) (xs : List Local) : Step (List Value × Nat) :=
  xs.reverse.foldlM (extend n) ([],0)

def environment (n : Nat) : List Local → Step (List Value)
  | [] => pure []
  | x::xs => do
    let vs ← environment n xs
    let v ← match x.value with
      | some t => invoke ((reference n).eval vs t)
      | none => pure (fresh xs.length)
    return v :: vs

theorem locals_correct (n xs) :
    locals n xs = (do let vs ← environment n xs; pure (vs,xs.length)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold locals at *
    rw [List.reverse_cons, List.foldlM_append, ih]
    cases e : x.value <;> simp only [e, List.foldlM_cons, List.foldlM_nil, bind_pure, bind_assoc, pure_bind,
      environment, extend, recursive_callers] <;> rfl

-- Application inference selects the codomain (never the domain) and
-- evaluates the checked argument in the caller's, not closure's, context.
-- `used` is `Term.freeVarOccurs` on the codomain. An unused argument is not
-- evaluated; `Binding.inst_unused` shows that its instance cannot matter.
def applyType (n : Nat) (env : List Value) (cod : Closure) (arg : Expr) (used : Bool) (depth : Nat) : Step Value := do
  let x ← if used then invoke ((engine n).eval env arg) else pure (freshVar.read depth)
  invoke (Scala.target (engine n) .applyClosure (betaCall cod x))

theorem applyType_correct (n env c b arg used depth) :
    applyType n env (closeBody.read (c,b)) arg used depth = (do
      let x ← if used then invoke ((reference n).eval env arg) else pure (fresh depth)
      invoke ((reference n).eval (x :: c) b)) := by
  unfold applyType
  rw [recursive_callers, Scala.target_eq, handler_correct]
  rfl

-- Both motive verification and termination checking advance over Pi
-- binders. The user-supplied predicate includes the domain check, which
-- can fail or consume fuel before the closure is entered.
abbrev Cursor := Value × List Value × Nat
abbrev DomainCheck := Nat → List Value → Value → Step Bool

def advance (n : Nat) (check : DomainCheck) (s : Cursor) : Step (Option Cursor) := do
  let (v,vs,d) := s
  let .binder true dom b c := v | return none
  if !(← check d vs dom) then return none
  let x := freshVar.read d
  let w ← invoke (Scala.target (engine n) .applyClosure (betaCall ⟨c,b⟩ x))
  return some (w,x::vs,d+1)

def advanceSpec (n : Nat) (check : DomainCheck) (s : Cursor) : Step (Option Cursor) := do
  let (v,vs,d) := s
  let .binder true dom b c := v | return none
  if !(← check d vs dom) then return none
  let w ← invoke ((reference n).eval (fresh d :: c) b)
  return some (w,fresh d::vs,d+1)

theorem advance_correct (n : Nat) : advance n = advanceSpec n := by
  funext check s
  unfold advance advanceSpec
  rw [recursive_callers, Scala.target_eq, handler_correct]
  rfl

def traverse (step : DomainCheck → Cursor → Step (Option Cursor)) (s : Cursor)
    (checks : List DomainCheck) :=
  checks.foldlM (fun state check => match state with
    | some current => step check current
    | none => pure none) (some s)

def traverseSpec (n : Nat) (s : Cursor) : List DomainCheck → Step (Option Cursor)
  | [] => pure (some s)
  | check::checks => do
    let some next ← advanceSpec n check s | return none
    traverseSpec n next checks

theorem traverse_correct (n s checks) :
    traverse (advance n) s checks = traverseSpec n s checks := by
  rw [advance_correct]
  have stopped (cs : List DomainCheck) :
      cs.foldlM (fun state check => match state with
        | some current => advanceSpec n check current
        | none => pure none) none = pure none := by
    induction cs <;> simp [*]
  induction checks generalizing s with
  | nil => rfl
  | cons check checks ih =>
    unfold traverse at *
    rw [List.foldlM_cons, traverseSpec]
    congr 1
    funext r
    cases r
    · exact stopped _
    · exact ih _

end Tautic.Control.Caller
