import Tautic.ParallelFresh

namespace Tautic.Dependent.Parallel
open Tm

variable {a b c d f g t u v x y : Tm} {n : Nat}

def Meet (u v : Tm) := ∃ w, Par u w ∧ Par v w

theorem Meet.swap (p : Meet u v) : Meet v u := by
  obtain ⟨w,h,k⟩ := p
  exact ⟨w,k,h⟩

def Below (n : Nat) := ∀ {t u v}, small t < n → Par t u → Par t v → Meet u v

-- When a beta redex loses its lambda by eta contraction, instantiate
-- the other body step. The resulting peak starts at a smaller application.
theorem app_beta (ih : Below n) (sz : small (app (lam label b) x) ≤ n)
    (r : Par (lam label b) f) (s : Par x u) (p : Par b d) (q : Par x y) :
    Meet (app f u) (inst d y) := by
  cases r with
  | lam h =>
    simp only [small] at sz
    obtain ⟨z,h₁,h₂⟩ := ih (by omega) h p
    obtain ⟨w,s₁,s₂⟩ := ih (by omega) s q
    exact ⟨_, .beta h₁ s₁,h₂.instantiate s₂⟩
  | @eta g _ h =>
    have k := p.instantiate q
    change Par (app (inst (wk g) x) x) _ at k
    rw [cancel] at k
    simp only [small,wk,small_ren] at sz
    exact ih (by simp only [small]; omega) (.app h s) k

theorem lam_eta (ih : Below n) (sz : small (lam label (app (wk f) (var 0))) ≤ n)
    (p : Par (app (wk f) (var 0)) d) (q : Par f g) :
    Meet (lam label d) g := by
  simp only [small,wk,small_ren] at sz
  generalize e : wk f = v at p
  cases p with
  | app h k =>
    subst v
    cases k
    obtain ⟨j,rfl,r⟩ := h.unshift
    obtain ⟨w,h₁,h₂⟩ := ih (by omega) r q
    exact ⟨w,.eta h₁,h₂⟩
  | beta h k =>
    cases k
    exact ih (by omega) (eta_beta e h) q

theorem bounded (n : Nat) : Below n := by
  induction n with
  | zero => intro t u v h; omega
  | succ n ih =>
    intro t u v sz p q
    replace sz := Nat.le_of_lt_succ sz
    cases p with
    | sort i => cases q; exact ⟨_, .sort i, .sort i⟩
    | var i => cases q; exact ⟨_, .var i, .var i⟩
    | pi r s =>
      cases q with
      | pi p q =>
        simp only [small] at sz
        obtain ⟨_,a,b⟩ := ih (by omega) r p
        obtain ⟨_,c,d⟩ := ih (by omega) s q
        exact ⟨_,.pi a c,.pi b d⟩
    | lam r =>
      cases q with
      | lam p =>
        simp only [small] at sz
        obtain ⟨_,a,b⟩ := ih (by omega) r p
        exact ⟨_,.lam a,.lam b⟩
      | eta p => exact lam_eta ih sz r p
    | app r s =>
      cases q with
      | app p q =>
        simp only [small] at sz
        obtain ⟨_,a,b⟩ := ih (by omega) r p
        obtain ⟨_,c,d⟩ := ih (by omega) s q
        exact ⟨_,.app a c,.app b d⟩
      | beta p q => exact app_beta ih sz r s p q
    | beta r s =>
      cases q with
      | app p q => exact (app_beta ih sz p q r s).swap
      | beta p q =>
        simp only [small] at sz
        obtain ⟨_,a,b⟩ := ih (by omega) r p
        obtain ⟨_,c,d⟩ := ih (by omega) s q
        exact ⟨_,a.instantiate c,b.instantiate d⟩
    | @eta a b r =>
      generalize e : app (wk a) (var 0) = t at q
      cases q with
      | lam p => subst t; exact (lam_eta ih sz p r).swap
      | @eta c d p =>
        have h := wk_inj (Tm.app.inj e).1
        subst c
        simp only [small,wk,small_ren] at sz
        exact ih (by omega) r p

theorem diamond (p : Par t u) (q : Par t v) : Meet u v :=
  bounded (small t + 1) (Nat.lt_succ_self _) p q

end Tautic.Dependent.Parallel
