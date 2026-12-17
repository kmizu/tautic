import Tautic.BetaStable

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


open NbE.Direct

def Finishes (t : Tm) := ∃ x k, ∀ n ≥ k, (normalize n t).map Subtype.val = some x

def Retry (t : Tm) (m n : Nat) :=
  (normalize n t).map Subtype.val = none ∧ m = 2*n + 1

theorem search_wf (h : Finishes t) : WellFounded (Retry t) := by
  obtain ⟨x,k,p⟩ := h
  constructor
  intro n
  suffices ∀ i n, k ≤ n + i → Acc (Retry t) n from this k n (by omega)
  intro i
  induction i with
  | zero =>
    intro n l
    constructor
    rintro _ ⟨q,_⟩
    rw [p _ (by omega)] at q
    contradiction
  | succ i ih =>
    intro n l
    constructor
    rintro _ ⟨_,rfl⟩
    exact ih _ (by omega)

structure Probe (t : Tm) (_ : Finishes t) where
  depth : Nat

instance {h : Finishes t} : WellFoundedRelation (Probe t h) :=
  invImage Probe.depth ⟨Retry t,search_wf h⟩

def search {h : Finishes t} (p : Probe t h) :
    { x : Tm // ∃ n, (normalize n t).map Subtype.val = some x } :=
  match e : (normalize p.depth t).map Subtype.val with
  | some x => ⟨x,_,e⟩
  | none => search (h := h) ⟨2 * p.depth + 1⟩
termination_by p
decreasing_by exact ⟨e,rfl⟩

-- A certificate is erased by compilation. At runtime only the syntax is
-- needed. Depth doubles until readback succeeds, then comparison has a
-- structural bound computed from the two actual readbacks.
def Input := { t : Tm // ∃ Γ a, Full Γ t a ∧ Sem.Context Γ }

def ofTyped (p : Typed Γ t a) (g : Sem.Context Γ) : Input :=
  ⟨t,Γ,a,(Quasi.regular p g.valid).1,g⟩

def ofChecked {n} (p : Cumulative.check n [] t a) : Input :=
  ⟨t,[],a,(Cumulative.sound p).term,.nil⟩

def term (z : Input) := z.val

theorem full_sn (p : Full Γ t a) (g : Sem.Context Γ) : Kernel.SN rules (raw t) := by
  obtain ⟨_,w⟩ := g.ready rules
  have h := (Sem.computes stable p w (Sem.identity_subst w g.valid)).normal
  rw [Kernel.subst_id] at h
  exact h

theorem terminates (z : Input) : Finishes (term z) := by
  obtain ⟨t,Γ,a,h,g⟩ := z
  obtain ⟨x,k,_,_,_,l⟩ := normalize_large h _ (full_sn h g)
  exact ⟨x,k,l⟩

def readback (z : Input) := search (h := terminates z) ⟨7⟩
def decideEqv (z w : Input) : Bool :=
  let x := (readback z).val
  let y := (readback w).val
  (compareNF (cost x + cost y) x y).isSome

theorem readback_ok (z : Input) : Canon (readback z).val ∧ Conv (term z) (readback z).val := by
  obtain ⟨m,e⟩ := (readback z).property
  refine ⟨?_,(normalize_sound e).1⟩
  have typed : ∃ Γ a, Full Γ (term z) a ∧ Sem.Context Γ := z.property
  obtain ⟨Γ,a,h,g⟩ := typed
  obtain ⟨x,k,n,p,_,l⟩ := normalize_large h _ (full_sn h g)
  have q := normalize_more e (Nat.le_max_left m k)
  rw [l _ (Nat.le_max_right _ _)] at q
  rw [← Option.some.inj q]
  exact canonical n ⟨_,_,p⟩

theorem decide_iff (z w : Input) : decideEqv z w = true ↔ Conv (term z) (term w) := by
  obtain ⟨p,h⟩ := readback_ok z
  obtain ⟨q,k⟩ := readback_ok w
  constructor
  · intro t
    unfold decideEqv at t
    obtain ⟨u,_⟩ := Option.isSome_iff_exists.mp t
    exact h.trans (u.down.trans k.symm)
  · intro t
    exact complete_nf _ p q (h.symm.trans (t.trans k)) (Nat.le_refl _)

def decideConv (z w : Input) : Decidable (Conv (term z) (term w)) :=
  if h : decideEqv z w then .isTrue ((decide_iff z w).mp h)
  else .isFalse (fun k => h ((decide_iff z w).mpr k))

def checkedCompare (n : Nat) (t a u b : Tm) : Option Bool :=
  if h : Cumulative.check n [] t a then
    if k : Cumulative.check n [] u b then some (decideEqv (ofChecked h) (ofChecked k))
    else none
  else none

theorem checkedCompare_iff {n} {answer : Bool} :
    checkedCompare n t a u b = some answer ↔
      Cumulative.check n [] t a ∧ Cumulative.check n [] u b ∧ (answer = true ↔ Conv t u) := by
  unfold checkedCompare
  split
  · split
    · rename_i h k
      have e : decideEqv (ofChecked h) (ofChecked k) = true ↔ Conv t u := decide_iff _ _
      rw [Option.some.injEq,← e]
      simp only [h,k,true_and]
      cases answer <;> cases decideEqv (ofChecked h) (ofChecked k) <;> simp
    · rename_i k; simp [k]
  · rename_i h; simp [h]

end Tautic.Dependent.Beta
