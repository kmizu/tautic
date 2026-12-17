import Tautic.Logic
namespace Tautic.Logic

-- The same traversal handles index renaming and simultaneous substitution.
-- In a conjunction branch, the right field is the most recent binder.
variable {E : Type}
def transform (atVar : E → Nat → Proof) (up : E → E) (s : E) : Proof → Proof
  | .var i => atVar s i
  | .lam a b => .lam a (transform atVar up (up s) b)
  | .app f x => .app (transform atVar up s f) (transform atVar up s x)
  | .letE a x b => .letE a (transform atVar up s x) (transform atVar up (up s) b)
  | .pair p q => .pair (transform atVar up s p) (transform atVar up s q)
  | .left p b => .left (transform atVar up s p) b
  | .right a p => .right a (transform atVar up s p)
  | .split p b => .split (transform atVar up s p) (transform atVar up (up (up s)) b)
  | .cases p l r => .cases (transform atVar up s p)
      (transform atVar up (up s) l) (transform atVar up (up s) r)
  | .absurd p a => .absurd (transform atVar up s p) a

theorem commute (v : E → Nat → Proof) (up : E → E) (rel : E → Ctx → Ctx → Prop)
    (look : ∀ s Γ Δ, rel s Γ Δ → ∀ i, infer Δ (v s i) = Γ[i]?)
    (under : ∀ s Γ Δ, rel s Γ Δ → ∀ a, rel (up s) (a :: Γ) (a :: Δ))
    (t : Proof) {s Γ Δ} (ok : rel s Γ Δ) :
    infer Δ (transform v up s t) = infer Γ t := by
  induction t generalizing s Γ Δ with
  | var i => exact look _ _ _ ok i
  | lam a p ih => simp [transform, infer, ih (under _ _ _ ok a)]
  | app _ _ f x | pair _ _ f x => simp [transform, infer, f ok, x ok]
  | left _ _ ih | right _ _ ih | absurd _ _ ih => simp [transform, infer, ih ok]
  | letE a _ _ x b => simp [transform, infer, x ok, b (under _ _ _ ok a)]
  | split _ _ p b =>
    simp only [transform, infer, p ok]
    split
    · exact b (under _ _ _ (under _ _ _ ok _) _)
    · rfl
  | cases _ _ _ p l r =>
    simp only [transform, infer, p ok]
    split
    · rename_i a b _
      simp [l (under _ _ _ ok a), r (under _ _ _ ok b)]
    · rfl

def raiseIndex (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

def weaken := transform (fun f i => .var (f i)) raiseIndex Nat.succ

theorem weakening (a Γ p) : infer (a :: Γ) (weaken p) = infer Γ p := by
  apply commute _ _ (fun f Γ Δ => ∀ i, Δ[f i]? = Γ[i]?)
  · exact fun _ _ _ h => h
  · intro f Γ Δ h b i
    cases i <;> simp [raiseIndex, h]
  · simp

def liftSub (σ : Nat → Proof) : Nat → Proof
  | 0 => .var 0
  | i+1 => weaken (σ i)

def subst (v : Proof) := transform id liftSub (fun i => match i with
  | 0 => v
  | j+1 => .var j)

theorem substitution {Γ a v} (hv : infer Γ v = some a) (body) :
    infer Γ (subst v body) = infer (a :: Γ) body := by
  apply commute _ _ (fun σ Γ Δ => ∀ i, infer Δ (σ i) = Γ[i]?)
  · exact fun _ _ _ h => h
  · intro σ Γ Δ h b i
    cases i <;> simp [liftSub, weakening, h, infer]
  · intro i
    cases i <;> simp [hv, infer]

-- Head steps of the closure evaluator after reification.
inductive Step : Proof → Proof → Prop where
  | beta (a p v) : Step (.app (.lam a p) v) (subst v p)
  | zeta (a p v) : Step (.letE a v p) (subst v p)
  | left (p b l r) : Step (.cases (.left p b) l r) (subst p l)
  | right (a q l r) : Step (.cases (.right a q) l r) (subst q r)
  | pair (p q body) : Step (.split (.pair p q) body) (subst p (subst (weaken q) body))

theorem preservation {Γ p q t} (typed : infer Γ p = some t) (step : Step p q) :
    infer Γ q = some t := by
  cases step with
  | beta a p v =>
    cases hb : infer (a :: Γ) p with
    | none => simp [infer, hb] at typed
    | some b =>
      by_cases hv : infer Γ v = some a
      · rw [substitution hv, hb]
        simpa [infer, hb, guard, hv] using typed
      · simp [infer, hb, guard, hv] at typed; contradiction
  | zeta a p v =>
    simp [infer] at typed
    exact (substitution typed.1 p).trans typed.2
  | left p b l r =>
    cases hp : infer Γ p with
    | none => simp [infer, hp] at typed
    | some a =>
      rw [substitution hp]
      simp [infer, hp] at typed
      grind
  | right a q l r =>
    cases hq : infer Γ q with
    | none => simp [infer, hq] at typed
    | some b =>
      rw [substitution hq]
      simp [infer, hq] at typed
      grind
  | pair p q body =>
    cases hp : infer Γ p with
    | none => simp [infer, hp] at typed
    | some a =>
      cases hq : infer Γ q with
      | none => simp [infer, hp, hq] at typed
      | some b =>
        rw [substitution hp, substitution ((weakening a Γ q).trans hq)]
        simpa [infer, hp, hq] using typed

end Tautic.Logic
