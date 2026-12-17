import Tautic.BetaCanonical

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


open Parallel NbE.Direct

theorem eta_exp (p : Conv (lam a b) t) : Conv b (app (wk t) (var 0)) := by
  have e := Conv.beta (wk a) (ren (liftR Nat.succ) b) (var 0)
  rw [undo_push] at e
  exact e.symm.trans (.appC (p.rename _) (.refl _))

theorem lam_inv (p : Conv (lam a b) (lam c d)) : Conv b d :=
  (eta_exp p).trans (eta_exp (Conv.refl (lam c d))).symm

theorem eta_canon {k} (p : Canon t) (h : Head k t) : Canon (app (wk t) (var 0)) :=
  .app (Head.rename h _) (p.renamed _) (.var _)

def MatchAt (n : Nat) (a b : Tm) := (compareNF n a b).isSome = true

theorem complete_nf (n : Nat) (p : Canon t) (q : Canon u) (e : Conv t u)
    (bound : cost t + cost u ≤ n) : MatchAt n t u := by
  induction n generalizing t u with
  | zero =>
    have pos (t) : 0 < cost t := by cases t <;> simp [cost] <;> omega
    have := pos t
    omega
  | succ n ih =>
    cases p <;> cases q
    all_goals simp only [cost] at bound
    all_goals first
      | exact False.elim (pi_not_sort e)
      | exact False.elim (pi_not_sort e.symm)
      | exact False.elim (Head.not_sort .root e)
      | exact False.elim (Head.not_sort .root e.symm)
      | exact False.elim (Head.not_pi .root e)
      | exact False.elim (Head.not_pi .root e.symm)
      | exact False.elim (Head.not_sort (.push (by assumption)) e)
      | exact False.elim (Head.not_sort (.push (by assumption)) e.symm)
      | exact False.elim (Head.not_pi (.push (by assumption)) e)
      | exact False.elim (Head.not_pi (.push (by assumption)) e.symm)
      | exact False.elim (Head.not_var (by assumption) e)
      | exact False.elim (Head.not_var (by assumption) e.symm)
      | exact False.elim (lam_rigid (by assumption) e (.sort _))
      | exact False.elim (lam_rigid (by assumption) e.symm (.sort _))
      | exact False.elim (lam_rigid (by assumption) e (.pi _ _))
      | exact False.elim (lam_rigid (by assumption) e.symm (.pi _ _))
      | (cases sorts e; simp [MatchAt,compareNF])
      | (cases Head.conv .root .root e; simp [MatchAt,compareNF])
      | skip
    case pi.pi p q _ _ r s =>
      have h := products e
      obtain ⟨_,h₁⟩ := Option.isSome_iff_exists.mp (ih p r h.1 (by omega))
      obtain ⟨_,h₂⟩ := Option.isSome_iff_exists.mp (ih q s h.2 (by omega))
      simp [MatchAt,compareNF,h₁,h₂]
    case app.app l p q _ _ _ k r s =>
      have h := l.apps k e
      obtain ⟨_,h₁⟩ := Option.isSome_iff_exists.mp (ih p r h.1 (by omega))
      obtain ⟨_,h₂⟩ := Option.isSome_iff_exists.mp (ih q s h.2 (by omega))
      simp [MatchAt,compareNF,h₁,h₂]
    case lam.lam _ p _ _ q =>
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp (ih p q (lam_inv e) (by omega))
      simp [MatchAt,compareNF,h]
    case lam.var _ p i =>
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp
        (ih p (eta_canon (.var i) .root) (eta_exp e) (by simp [cost,wk,cost_ren]; omega))
      simp [MatchAt,compareNF,h]
    case var.lam i _ _ q =>
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp
        (ih (eta_canon (.var i) .root) q (eta_exp e.symm).symm (by simp [cost,wk,cost_ren]; omega))
      simp [MatchAt,compareNF,h]
    case lam.app _ p _ _ _ k q r =>
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp
        (ih p (eta_canon (.app k q r) (.push k)) (eta_exp e) (by simp [cost,wk,cost_ren]; omega))
      simp [MatchAt,compareNF,h]
    case app.lam k p q _ _ r =>
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp
        (ih (eta_canon (.app k p q) (.push k)) r (eta_exp e.symm).symm (by simp [cost,wk,cost_ren]; omega))
      simp [MatchAt,compareNF,h]

theorem comparison {m x y}
    (p : (normalize m t).map Subtype.val = some x)
    (q : (normalize m u).map Subtype.val = some y)
    (h : Canon x) (k : Canon y) (bound : cost x + cost y ≤ m) :
    convertible m t u = true ↔ Conv t u := by
  refine ⟨convertible_sound,?_⟩
  intro e
  have eq := (normalize_sound p).1.symm.trans (e.trans (normalize_sound q).1)
  obtain ⟨_,l⟩ := Option.isSome_iff_exists.mp (complete_nf m h k eq bound)
  obtain ⟨⟨_,_⟩,r,rfl⟩ := Option.map_eq_some_iff.mp p
  obtain ⟨⟨_,_⟩,s,rfl⟩ := Option.map_eq_some_iff.mp q
  simp [convertible,certify,r,s,l]

def Decides (n : Nat) (t u : Tm) :=
  run n n t u = some (convertible n t u) ∧ (convertible n t u = true ↔ Conv t u)

-- Neither a shared type nor syntactic compatibility of the readbacks
-- is needed. Both input terms must be independently well typed.
theorem decision {Δ : Ctx} (p : Full Γ t a) (q : Full Δ u b)
    (sn : Kernel.SN rules (raw t)) (su : Kernel.SN rules (raw u)) :
    ∃ k, ∀ n ≥ k, Decides n t u := by
  obtain ⟨x,j,hx,px,_,f⟩ := normalize_large p rules sn
  obtain ⟨y,l,hy,py,_,g⟩ := normalize_large q rules su
  refine ⟨max (max j l) (cost x + cost y),?_⟩
  intro n hn
  have e := f n (by omega)
  have d := g n (by omega)
  exact ⟨run_eq e d (by omega) (by omega),comparison e d
    (canonical hx ⟨_,_,px⟩) (canonical hy ⟨_,_,py⟩) (by omega)⟩

theorem decides_typed {Δ : Ctx} (p : Typed Γ t a) (q : Typed Δ u b)
    (g : Sem.Context Γ) (d : Sem.Context Δ) :
    ∃ k, ∀ n ≥ k, Decides n t u :=
  decision (Quasi.regular p g.valid).1 (Quasi.regular q d.valid).1
    (Sem.strong_normalization stable p g) (Sem.strong_normalization stable q d)

theorem decides_checked {n m} (p : Cumulative.check n [] t a) (q : Cumulative.check m [] u b) :
    ∃ k, ∀ l ≥ k, Decides l t u :=
  decision (Cumulative.sound p).term (Cumulative.sound q).term
    (Cumulative.checked_normal stable p).1 (Cumulative.checked_normal stable q).1

end Tautic.Dependent.Beta
