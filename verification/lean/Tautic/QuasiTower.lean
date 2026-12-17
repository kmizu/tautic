import Tautic.QuasiSpine

namespace Tautic.Dependent.Quasi

abbrev Dom := Code → Prop
def any : Dom := fun _ => True
def arrow (A : Dom) (B : ∀ x, A x → Dom) : Dom :=
  fun f => ∀ (x) (p : A x), B x p (app f x)

-- A universe may quantify over its own domains through products.
-- Only its strictly smaller universes supply sets of codes.
inductive Layer (n : Nat) (lower : Nat → Dom) : Code → Dom → Prop where
  | stuck {t k} : At t (sort (.type k)) → k ≤ n → Layer n lower t any
  | prop : Layer n lower (sort .prop) Formula
  | level (k) : k < n → Layer n lower (sort (.type k)) (lower k)
  | data {a b A B} : Layer n lower a A →
      (∀ x (p : A x), Layer n lower (plug b x) (B x p)) →
      Layer n lower (pi a b) (arrow A B)
  | proof {a b B} : Formula a →
      (∀ x (p : any x), Layer n lower (plug b x) (B x p)) →
      Layer n lower (pi a b) (arrow any B)

def below (n : Nat) : Nat → Dom :=
  fun m a => if _h : m < n then ∃ X, Layer m (below m) a X else False
termination_by n

abbrev U (n : Nat) := Layer n (below n)
def Types (n : Nat) : Dom := fun t => ∃ X, U n t X

variable {n m k : Nat} {a b t f : Code} {X : Dom}

theorem below_eq (h : m < n) : below n m = Types m := by
  funext t
  rw [below]
  exact dif_pos h

theorem higher (h : m < n) : U n (sort (.type m)) (Types m) := by
  rw [← below_eq h]
  exact .level m h

theorem Layer.reflect (u : U n a X) (h : At t a) : X t := by
  induction u generalizing t with
  | stuck => trivial
  | prop => exact .atom h
  | level k hk =>
    rw [below_eq hk]
    exact ⟨_,.stuck h (Nat.le_refl _)⟩
  | data _ _ _ i | proof _ _ i => exact fun x p => i x p (h.push x)

theorem Layer.witness (u : U n a X) : X (generic a) := u.reflect (.root a)

theorem Layer.disjoint (u : U n a X) (p : Formula a) : False := by
  induction u with
  | stuck h =>
    have e := sort_inj (p.spine h)
    contradiction
  | prop | level => exact p.noSort
  | data h _ _ ih => exact ih _ h.witness p.prod
  | proof _ _ ih => exact ih _ trivial p.prod

theorem Layer.raise (u : U m a X) (le : m ≤ n) : U n a X := by
  induction u with
  | stuck h l => exact .stuck h (Nat.le_trans l le)
  | prop => exact .prop
  | level _ h =>
    rw [below_eq h]
    exact higher (Nat.lt_of_lt_of_le h le)
  | data _ _ i j => exact .data i j
  | proof h _ i => exact .proof h i

variable {Y : Dom} {s : SortK}

theorem Layer.spine (u : U n t X) (p : Stuck t) :
    X = any ∧ ∃ k, At t (sort (.type k)) := by
  cases u with
  | stuck h => exact ⟨rfl,_,h⟩
  | prop | level => exact False.elim p.not_sort
  | data | proof => exact False.elim p.not_pi

def El : SortK → Dom
  | .prop => Formula
  | .type i => Types i

theorem Layer.sort_inv (u : U n (sort s) X) : X = El s := by
  generalize e : sort s = t at u
  cases u with
  | stuck h => exact False.elim (e.symm ▸ h.stuck : Stuck (sort s)).not_sort
  | prop => rw [sort_inj e]; rfl
  | level k h => rw [sort_inj e]; exact below_eq h
  | data | proof => exact False.elim (pi_ne_sort e.symm)

def DomAt (n : Nat) (a : Code) (A : Dom) := (Formula a ∧ A = any) ∨ U n a A

theorem Layer.pi_inv (u : U n (pi a b) X) :
    ∃ A : Dom, ∃ B : ∀ x, A x → Dom, DomAt n a A ∧
      (∀ x p, U n (plug b x) (B x p)) ∧ X = arrow A B := by
  generalize e : pi a b = t at u
  cases u with
  | stuck h => exact False.elim (e.symm ▸ h.stuck : Stuck (pi a b)).not_pi
  | prop | level => exact False.elim (pi_ne_sort e)
  | data r v =>
    obtain ⟨rfl,rfl⟩ := pi_inj e
    exact ⟨_,_,.inr r,v,rfl⟩
  | proof r v =>
    obtain ⟨rfl,rfl⟩ := pi_inj e
    exact ⟨_,_,.inl ⟨r,rfl⟩,v,rfl⟩

theorem Layer.functional (u : U n a X) (v : U m a Y) : X = Y := by
  induction u generalizing Y with
  | stuck h => exact (v.spine h.stuck).1.symm
  | prop => exact v.sort_inv.symm
  | level _ h => exact (below_eq h).trans v.sort_inv.symm
  | @data a b A B ha _ i j =>
    obtain ⟨C,D,hd,q,rfl⟩ := v.pi_inv
    have e : A = C := hd.elim (fun h => False.elim (ha.disjoint h.1)) i
    subst C
    have e : B = D := by funext x p; exact j x p (q x p)
    rw [e]
  | @proof a b B ha _ j =>
    obtain ⟨C,D,hd,q,rfl⟩ := v.pi_inv
    have e : C = any := hd.elim And.right (fun h => False.elim (h.disjoint ha))
    subst C
    have e : B = D := by funext x p; exact j x p (q x p)
    rw [e]

end Tautic.Dependent.Quasi
