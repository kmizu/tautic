import Std

namespace Tautic.Arithmetic

-- Arbitrary finite support: choose one common ordering of all atoms in a certificate.
-- The last slot is the constant. Coefficients and valuations are unbounded.
inductive Lin : Nat → Type where
  | const : Int → Lin 0
  | term {n} : Int → Lin n → Lin (n+1)
  deriving DecidableEq

variable {n : Nat}

def eval {n : Nat} : Lin n → (Nat → Int) → Int
  | .const c, _ => c
  | .term a l, ρ => a * ρ 0 + eval l (fun i => ρ (i+1))

def add {n : Nat} : Lin n → Lin n → Lin n
  | .const c, .const d => .const (c+d)
  | .term a l, .term b r => .term (a+b) (add l r)

def scale {n : Nat} (w : Int) : Lin n → Lin n
  | .const c => .const (w*c)
  | .term a l => .term (w*a) (scale w l)

def lit : (k : Nat) → Int → Lin k
  | 0, z => .const z
  | k+1, z => .term 0 (lit k z)

def sub (l r : Lin n) := add l (scale (-1) r)

@[simp] theorem eval_lit (z : Int) (ρ : Nat → Int) : eval (lit n z) ρ = z := by
  induction n generalizing ρ <;> simp [lit, eval, *]

@[simp] theorem eval_add (l r : Lin n) (ρ : Nat → Int) : eval (add l r) ρ = eval l ρ + eval r ρ := by
  induction l generalizing ρ <;> cases r <;> simp [eval, add, *, Int.add_mul] <;> omega

@[simp] theorem eval_scale (l : Lin n) (w : Int) (ρ : Nat → Int) : eval (scale w l) ρ = w * eval l ρ := by
  induction l generalizing ρ <;> simp [eval, scale, *, Int.mul_add, Int.mul_assoc]

@[simp] theorem eval_sub (l r : Lin n) (ρ : Nat → Int) : eval (sub l r) ρ = eval l ρ - eval r ρ := by
  simp [sub, Int.sub_eq_add_neg]

structure Witness (k : Nat) where
  expr : Lin k
  eq : Bool
  weight : Int

def holds (ρ : Nat → Int) (w : Witness n) : Prop :=
  if w.eq then eval w.expr ρ = 0 else eval w.expr ρ ≤ 0

def combine : List (Witness n) → Option (Lin n)
  | [] => some (lit _ 0)
  | w :: rest =>
    if w.eq || w.weight ≥ 0 then
      (combine rest).map (add (scale w.weight w.expr))
    else none

theorem combination_sound {ws : List (Witness n)} {s} (ok : combine ws = some s)
    (ρ : Nat → Int) (valid : ∀ w ∈ ws, holds ρ w) : eval s ρ ≤ 0 := by
  induction ws generalizing s with
  | nil => simp [combine] at ok; subst s; simp
  | cons w ws ih =>
    simp only [combine] at ok
    split at ok
    · rename_i sign
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      have hw := valid w (by simp)
      have hr := ih ht (fun x hx => valid x (by simp [hx]))
      have bound : w.weight * eval w.expr ρ ≤ 0 := by
        cases h : w.eq <;> simp [holds, h] at hw sign
        · exact Int.mul_nonpos_of_nonneg_of_nonpos sign hw
        · simp [hw]
      simp only [eval_add, eval_scale]; omega
    · contradiction

def positiveConst {n : Nat} : Lin n → Bool
  | .const c => c > 0
  | .term a l => a == 0 && positiveConst l

def sameAndStronger {n : Nat} : Lin n → Lin n → Bool
  | .const c, .const d => c ≥ d
  | .term a l, .term b r => a == b && sameAndStronger l r

def impliesLe (s t : Lin n) := positiveConst s || sameAndStronger s t

theorem positive_sound {s : Lin n} (h : positiveConst s) (ρ : Nat → Int) : eval s ρ > 0 := by
  induction s generalizing ρ with
  | const c => simpa [positiveConst, eval] using h
  | term a l ih =>
    simp [positiveConst] at h
    simpa [eval, h.1] using ih h.2 (fun i => ρ (i+1))

theorem stronger_sound {s t : Lin n} (h : sameAndStronger s t) (ρ : Nat → Int) : eval t ρ ≤ eval s ρ := by
  induction s generalizing ρ with
  | const c => cases t; simpa [sameAndStronger, eval] using h
  | term a l ih =>
    cases t with
    | term b r =>
      simp [sameAndStronger] at h
      simp only [eval, h.1]
      exact Int.add_le_add_left (ih h.2 _) _

theorem implies_sound {s t : Lin n} (h : impliesLe s t) (ρ : Nat → Int) (bound : eval s ρ ≤ 0) :
    eval t ρ ≤ 0 := by
  rcases Bool.or_eq_true_iff.mp h with hp | hs
  · have := positive_sound hp ρ; omega
  · exact Int.le_trans (stronger_sound hs ρ) bound

inductive Target (k : Nat) where
  | absurd
  | le (x : Lin k)
  | eq (x y : Lin k)
  | ne (x y : Lin k)

def trueAt (ρ : Nat → Int) : Target n → Prop
  | .absurd => False
  | .le x => eval x ρ ≤ 0
  | .eq x y => eval x ρ = eval y ρ
  | .ne x y => eval x ρ ≠ eval y ρ

def accept (s : Lin n) (aux : List (Witness n)) : Target n → Bool
  | .absurd => positiveConst s
  | .le t => impliesLe s t
  | .eq x y => match combine aux with
    | some u => impliesLe s (sub x y) && impliesLe u (sub y x)
    | none => false
  | .ne x y => impliesLe s (add (sub x y) (lit n 1)) || impliesLe s (add (sub y x) (lit n 1))

def auxOK (aux : List (Witness n)) : Target n → Bool
  | .eq _ _ => true
  | _ => aux.isEmpty

def verify (ws aux : List (Witness n)) (t : Target n) :=
  auxOK aux t && match combine ws with
    | some s => accept s aux t
    | none => false

theorem no_unchecked_aux {ws aux : List (Witness n)} {t} (ok : verify ws aux t)
    (ne : aux ≠ []) : (∃ x y, t = .eq x y) ∧ ∃ s, combine aux = some s := by
  obtain ⟨shape, accepted⟩ := Bool.and_eq_true_iff.mp ok
  cases t <;> simp [auxOK, ne] at shape
  rename_i x y
  refine ⟨⟨x,y,rfl⟩, ?_⟩
  cases h : combine aux with
  | some s => exact ⟨s,rfl⟩
  | none => cases hw : combine ws <;> simp [hw, accept, h] at accepted

theorem certificate_sound {ws aux : List (Witness n)} {t} (ok : verify ws aux t)
    (ρ : Nat → Int) (hyp : ∀ w ∈ ws ++ aux, holds ρ w) : trueAt ρ t := by
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  split at ok
  · rename_i s hs
    have bound := combination_sound hs ρ (fun w hw => hyp w (by simp [hw]))
    cases t <;> simp only [accept, trueAt] at *
    · have := positive_sound ok ρ; omega
    · exact implies_sound ok ρ bound
    · split at ok
      · rename_i u hu
        have b := combination_sound hu ρ (fun w hw => hyp w (by simp [hw]))
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        have p := implies_sound l ρ bound
        have q := implies_sound r ρ b
        simp only [eval_sub] at p q; omega
      · contradiction
    · rcases Bool.or_eq_true_iff.mp ok with h | h <;>
        have p := implies_sound h ρ bound <;> simp only [eval_add, eval_sub, eval_lit] at p <;> omega
  · contradiction

end Tautic.Arithmetic
