import Std

/- Closed consistency for the propositional proof fragment. Proposition
   parameters are interpreted by an arbitrary valuation. Local variables
   are proof binders (de Bruijn index zero is the newest). -/
namespace Tautic.Logic

inductive Formula where
  | atom (id : Nat)
  | bot
  | arr (a b : Formula)
  | conj (a b : Formula)
  | disj (a b : Formula)
  deriving DecidableEq, Repr

open Formula

def denotes (ρ : Nat → Prop) : Formula → Prop
  | atom n => ρ n
  | bot => False
  | arr a b => denotes ρ a → denotes ρ b
  | conj a b => denotes ρ a ∧ denotes ρ b
  | disj a b => denotes ρ a ∨ denotes ρ b

inductive Proof where
  | var (i : Nat)
  | lam (a : Formula) (body : Proof)
  | app (f x : Proof)
  | letE (t : Formula) (v body : Proof)
  | pair (p q : Proof)
  | left (p : Proof) (b : Formula)
  | right (a : Formula) (p : Proof)
  | split (p body : Proof)
  | cases (p l r : Proof)
  | absurd (p : Proof) (result : Formula)
  deriving Repr

abbrev Ctx := List Formula

def infer (Γ : Ctx) : Proof → Option Formula
  | .var i => Γ[i]?
  | .lam a p => (infer (a :: Γ) p).map (arr a)
  | .app f x => do
    let arr a b ← infer Γ f | none
    guard (infer Γ x = some a)
    return b
  | .letE t v body => if infer Γ v = some t then infer (t :: Γ) body else none
  | .pair p q => do return conj (← infer Γ p) (← infer Γ q)
  | .left p b => (infer Γ p).map (disj · b)
  | .right a p => (infer Γ p).map (disj a)
  | .split p body => match infer Γ p with
    | some (conj a b) => infer (b :: a :: Γ) body
    | _ => none
  | .cases p l r => match infer Γ p with
    | some (disj a b) =>
      let t := infer (a :: Γ) l
      if t = infer (b :: Γ) r then t else none
    | _ => none
  | .absurd p t => if infer Γ p = some bot then some t else none

def valid (ρ) (Γ : Ctx) := ∀ a ∈ Γ, denotes ρ a

theorem push {ρ Γ a} (h : valid ρ Γ) (ha : denotes ρ a) : valid ρ (a :: Γ) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h _ hb

theorem sound {Γ p t} (typed : infer Γ p = some t) (ρ) (ctx : valid ρ Γ) : denotes ρ t := by
  induction p generalizing Γ t with
  | var i =>
    exact ctx t (List.mem_of_getElem? typed)
  | lam a p ih =>
    obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp typed
    exact fun ha => ih h (push ctx ha)
  | app f x ihf ihx =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at typed
    obtain ⟨a, hf, h⟩ := typed
    cases a with
    | arr a b =>
      by_cases hx : infer Γ x = some a
      · simp [hx, guard] at h
        subst t
        exact ihf hf ctx (ihx hx ctx)
      · simp [hx, guard] at h; contradiction
    | _ => contradiction
  | letE a v b ihv ihb =>
    simp [infer] at typed
    exact ihb typed.2 (push ctx (ihv typed.1 ctx))
  | pair p q ihp ihq =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at typed
    obtain ⟨a,hp,b,hq,h⟩ := typed
    cases h
    exact And.intro (ihp hp ctx) (ihq hq ctx)
  | left p b ih =>
    obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp typed
    exact Or.inl (ih h ctx)
  | right a p ih =>
    obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp typed
    exact Or.inr (ih h ctx)
  | split p body ih ib =>
    simp only [infer] at typed
    split at typed
    · rename_i a b hp
      have hp' : denotes ρ a ∧ denotes ρ b := ih hp ctx
      exact ib typed (push (push ctx hp'.1) hp'.2)
    · contradiction
  | cases p l r ih il ir =>
    simp only [infer] at typed
    split at typed
    · rename_i a b hp
      split at typed
      · rename_i same
        have hp' : denotes ρ a ∨ denotes ρ b := ih hp ctx
        exact hp'.elim (fun ha => il typed (push ctx ha))
          (fun hb => ir (same.symm.trans typed) (push ctx hb))
      · contradiction
    · contradiction
  | absurd p t ih =>
    simp [infer] at typed
    exact False.elim (ih typed.1 ctx)

theorem no_closed_false (p : Proof) : infer [] p ≠ some bot := by
  intro h
  exact sound h (fun _ => False) (by simp [valid])

theorem no_arbitrary_implication (p : Proof) :
    infer [] p ≠ some (.arr (.atom 0) (.atom 1)) := by
  intro h
  have f : (0 : Nat) = 0 → (1 : Nat) = 0 := sound h (fun i => i = 0) (by simp [valid])
  exact Nat.one_ne_zero (f rfl)

end Tautic.Logic
