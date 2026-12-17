import Tautic.ConversionShape

namespace Tautic.Dependent.Quasi
open Parallel

def eqv : Setoid Tm where
  r := Conv
  iseqv := ⟨.refl, .symm, .trans⟩

abbrev Code := Quotient eqv
abbrev quoteTm (t : Tm) : Code := Quotient.mk eqv t

variable {a b c d t u : Tm}

theorem quoted : quoteTm a = quoteTm b ↔ Conv a b :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := eqv) h⟩

def sort (i) := quoteTm (.sort i)
def var (i) := quoteTm (.var i)
def pi : Code → Code → Code := Quotient.lift₂ (fun a b => quoteTm (.pi a b))
  (fun _ _ _ _ h p => quoted.mpr (.piC h p))
def app : Code → Code → Code := Quotient.lift₂ (fun a b => quoteTm (.app a b))
  (fun _ _ _ _ h p => quoted.mpr (.appC h p))
def lam : Code → Code := Quotient.lift (fun b => quoteTm (.lam label b))
  (fun _ _ p => quoted.mpr (.lamC (.refl _) p))
def plug (b x : Code) := app (lam b) x

theorem beta (b x : Tm) : plug (quoteTm b) (quoteTm x) = quoteTm (inst b x) :=
  quoted.mpr (.beta label b x)

theorem sort_inj {i j} (h : sort i = sort j) : i = j := sorts (quoted.mp h)

theorem pi_inj {x y z w} (e : pi x y = pi z w) : x = z ∧ y = w := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  induction w using Quotient.ind
  have p := products (quoted.mp e)
  exact ⟨quoted.mpr p.1,quoted.mpr p.2⟩

theorem pi_ne_sort {x y i} (e : pi x y = sort i) : False := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact pi_not_sort (quoted.mp e)

def Stuck (x : Code) := ∃ k a, Head k a ∧ x = quoteTm a

variable {x y z w : Code} {i j : Nat}

theorem Stuck.push (p : Stuck x) (y) : Stuck (app x y) := by
  obtain ⟨k,t,h,rfl⟩ := p
  induction y using Quotient.ind
  exact ⟨_,_,h.push,rfl⟩

theorem Stuck.not_pi (p : Stuck (pi x y)) : False := by
  obtain ⟨_,_,h,e⟩ := p
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact h.not_pi (quoted.mp e.symm)

theorem Stuck.not_sort {s} (p : Stuck (sort s)) : False := by
  obtain ⟨_,_,h,e⟩ := p
  exact h.not_sort (quoted.mp e.symm)

theorem Stuck.not_var (p : Stuck x) (e : app x y = var i) : False := by
  obtain ⟨_,_,h,rfl⟩ := p
  induction y using Quotient.ind
  exact h.not_var (quoted.mp e)

theorem Stuck.apps (p : Stuck x) (q : Stuck z) (e : app x y = app z w) : x = z ∧ y = w := by
  obtain ⟨_,_,h,rfl⟩ := p
  obtain ⟨_,_,k,rfl⟩ := q
  induction y using Quotient.ind
  induction w using Quotient.ind
  have l := h.apps k (quoted.mp e)
  exact ⟨quoted.mpr l.1,quoted.mpr l.2⟩

theorem var_inj (h : var i = var j) : i = j :=
  Head.conv .root .root (quoted.mp h)

noncomputable def reprTm (x : Code) : Tm := Classical.choose (Quotient.exists_rep x)
theorem repr_eq (x) : quoteTm (reprTm x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

-- Each code has its own distinguished neutral. No typing or normalization
-- assumption on the code is made when choosing this neutral.
private def pair (i j : Nat) := (i+j) * (i+j) + i

private theorem pair_lt {i j k l} (h : i + j < k + l) : pair i j < pair k l := by
  have p := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at p
  unfold pair
  omega

private theorem unpair {i j k l} (h : pair i j = pair k l) : i = k ∧ j = l := by
  have a : ¬ i+j < k+l := fun p => (Nat.ne_of_lt (pair_lt p)) h
  have b : ¬ k+l < i+j := fun p => (Nat.ne_of_lt (pair_lt p)) h.symm
  unfold pair at h
  rw [show i+j = k+l by omega] at h
  omega

private def index : Tm → Nat
  | .sort .prop => 0
  | .sort (.type k) => 6 * k + 1
  | .var k => 6 * k + 2
  | .lam a b => 6 * pair (index a) (index b) + 3
  | .app a b => 6 * pair (index a) (index b) + 4
  | .pi a b => 6 * pair (index a) (index b) + 5

private theorem index_inj (h : index a = index b) : a = b := by
  induction a generalizing b with
  | sort s => cases s <;> cases b <;> simp [index] at h ⊢ <;>
      first | omega | (rename_i s; cases s <;> simp [index] at h ⊢ <;> omega)
  | var i =>
    cases b <;> simp [index] at h ⊢ <;> first | omega | (rename_i s; cases s <;> simp [index] at h; omega)
  | pi _ _ i j | lam _ _ i j | app _ _ i j =>
    cases b <;> simp [index] at h ⊢ <;> first
      | omega
      | (rename_i s; cases s <;> simp [index] at h <;> omega)
      | (have k := unpair (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h); exact ⟨i k.1,j k.2⟩)

noncomputable def generic (a : Code) := var (index (reprTm a))

theorem generic_inj (h : generic x = generic y) : x = y := by
  have p := index_inj (var_inj h)
  rw [← repr_eq x,← repr_eq y,p]

end Tautic.Dependent.Quasi
