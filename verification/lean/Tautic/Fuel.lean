import Tautic.Recursive

namespace Tautic.Control.Recursive

variable {α β : Type} {d : Nat}

-- Every call with less than d remaining steps returns either a value or
-- an explicit error, never the approximation cutoff. Fuel cannot increase.
def Safe (d : Nat) (f : Step α) := ∀ s, s < d →
  ∃ a t, f.run s = some (a, t) ∧ t ≤ s

theorem Safe.pure (x : α) : Safe d (pure x) :=
  fun s _ => ⟨.ok x, s, rfl, Nat.le_refl _⟩

theorem Safe.error (e : Failure) : Safe d (throw e : Step α) :=
  fun s _ => ⟨.error e, s, rfl, Nat.le_refl _⟩

theorem Safe.bind {f : Step α} {g : α → Step β} (hf : Safe d f) (hg : ∀ x, Safe d (g x)) :
    Safe d (f >>= g) := by
  intro s h
  obtain ⟨a, t, he, le⟩ := hf s h
  change ∃ a t, (f >>= g).run.run s = some (a,t) ∧ t ≤ s
  change f.run.run s = _ at he
  rw [ExceptT.run_bind, StateT.run_bind, he]
  cases a with
  | error e => exact ⟨.error e, t, rfl, le⟩
  | ok x =>
    obtain ⟨y,u,hy,hu⟩ := hg x t (by omega)
    exact ⟨y,u,hy,by omega⟩

theorem Safe.mapM (xs : List α) (g : α → Step β) (hg : ∀ x, Safe d (g x)) :
    Safe d (xs.mapM g) := by
  induction xs with
  | nil => exact Safe.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (hg x).bind fun _ => ih.bind fun _ => Safe.pure _

theorem Safe.tick {f : Unit → Step α} (hf : Safe d (f ())) :
    Safe (d+1) (Recursive.tick >>= f) := by
  intro s h
  cases s with
  | zero => exact ⟨.error .exhausted, 0, rfl, Nat.le_refl _⟩
  | succ s =>
    cases s with
    | zero => exact ⟨.error .exhausted, 0, rfl, by omega⟩
    | succ s =>
      obtain ⟨a,t,he,le⟩ := hf (s+1) (by omega)
      exact ⟨a,t,he,by omega⟩

structure SafeCalls (d : Nat) (c : Engine) : Prop where
  eval : ∀ e t, Safe d (invoke (c.eval e t))
  apply : ∀ v x, Safe d (invoke (c.apply v x))
  cases : ∀ v p, Safe d (invoke (c.cases v p))

theorem SafeCalls.replay {c : Engine} (ok : SafeCalls d c) (xs : Stack)
    {r : Run Value Failure Nat} (h : Safe d (invoke r)) :
    Safe d (invoke (xs.foldl (foldFrame c) r)) := by
  induction xs generalizing r with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    intro s hs
    obtain ⟨a,t,e,l⟩ := h s hs
    change r s = _ at e
    cases x <;> simp only [invoke, ExceptT.run, foldFrame, continueWith, e]
    · rename_i x
      cases a with
      | error err => exact ⟨_,_,rfl,l⟩
      | ok v =>
        obtain ⟨b,u,eq,le⟩ := ok.apply v x t (by omega)
        exact ⟨b,u,eq,by omega⟩
    · rename_i p
      cases a with
      | error err => exact ⟨_,_,rfl,l⟩
      | ok v =>
        obtain ⟨b,u,eq,le⟩ := ok.cases v p t (by omega)
        exact ⟨b,u,eq,by omega⟩

theorem SafeCalls.handle {c : Engine} (ok : SafeCalls d c) (op a) :
    Safe d (invoke (generated c op a)) := by
  unfold generated
  cases execute a (program op) with
  | result => exact Safe.pure _
  | eval xs b es => exact ok.replay es (ok.eval xs b)

theorem SafeCalls.more {c : Engine} (ok : SafeCalls d c) :
    SafeCalls (d+1) (dispatch c (generated c)) := by
  constructor
  · intro e t
    change Safe _ (evalStep c e t)
    unfold evalStep
    apply Safe.tick
    cases t <;> simp only
    all_goals first
      | exact Safe.pure _
      | exact (ok.eval _ _).bind fun _ => Safe.pure _
      | exact (ok.eval _ _).bind fun _ => ok.eval _ _
      | exact (ok.eval _ _).bind fun _ => (ok.eval _ _).bind fun _ => ok.apply _ _
      | skip
    case var => split <;> first | exact Safe.pure _ | exact Safe.error _
    case matchE =>
      apply Safe.bind (Safe.mapM _ _ (ok.eval e))
      intro args
      exact (ok.eval e _).bind fun _ => (ok.eval e _).bind fun _ => ok.cases _ _
    case block =>
      apply Safe.bind
      · apply Safe.mapM
        intro x
        exact (ok.eval e _).bind fun _ => Safe.pure _
      · intro; exact Safe.pure _
  · intro v x
    change Safe _ (applyStep (generated c) v x)
    unfold applyStep
    apply Safe.tick
    cases v <;> simp only
    all_goals first | exact Safe.pure _ | exact Safe.error _ | exact ok.handle _ _ | skip
    all_goals repeat first | exact Safe.error _ | exact Safe.pure _ | exact ok.handle _ _ | split
  · intro v p
    change Safe _ (caseStep (generated c) v p)
    unfold caseStep
    apply Safe.tick
    cases v <;> simp only
    all_goals first | exact Safe.pure _ | exact Safe.error _ | skip

    split
    · exact Safe.bind (Safe.error _) (fun _ => by split <;> first | exact Safe.error _ | exact ok.handle _ _)
    · exact Safe.bind (Safe.pure _) (fun _ => by split <;> first | exact Safe.error _ | exact ok.handle _ _)

theorem bounded (d : Nat) : SafeCalls d (iterate dispatch generated d) := by
  induction d with
  | zero => constructor <;> intros _ _ s h <;> omega
  | succ d ih => exact ih.more

-- For every finite Scala budget the auxiliary recursion index can be
-- eliminated. Both paths return exactly the same value/error and state.
theorem complete_eval (fuel : Nat) (env : List Value) (t : Expr) :
    ∃ result left, left ≤ fuel ∧
      (iterate dispatch generated (fuel+1)).eval env t fuel = some (result,left) ∧
      (iterate dispatch model (fuel+1)).eval env t fuel = some (result,left) := by
  obtain ⟨r,s,h,le⟩ := (bounded (fuel+1)).eval env t fuel (by omega)
  exact ⟨r,s,le,h,(evaluation _ _ _ _).symm.trans h⟩

theorem complete_application (fuel : Nat) (f x : Value) :
    ∃ result left, left ≤ fuel ∧
      (iterate dispatch generated (fuel+1)).apply f x fuel = some (result,left) ∧
      (iterate dispatch model (fuel+1)).apply f x fuel = some (result,left) := by
  obtain ⟨r,s,h,le⟩ := (bounded (fuel+1)).apply f x fuel (by omega)
  exact ⟨r,s,le,h,(application _ _ _ _).symm.trans h⟩

end Tautic.Control.Recursive