import Tautic.Rules

/- A de Bruijn presentation of the dependent product rules. The conversion
   relation is declarative: no evaluator or normalization oracle is assumed. -/
namespace Tautic.Dependent

inductive Tm where
  | sort (s : SortK)
  | var (i : Nat)
  | pi (a b : Tm)
  | lam (a body : Tm)
  | app (f x : Tm)
  deriving Repr

open Tm
abbrev Ren := Nat → Nat
abbrev Sub := Nat → Tm

def liftR (r : Ren) : Ren
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Ren) : Tm → Tm
  | sort s => sort s
  | var i => var (r i)
  | pi a b => pi (ren r a) (ren (liftR r) b)
  | lam a b => lam (ren r a) (ren (liftR r) b)
  | app f x => app (ren r f) (ren r x)

abbrev wk := ren Nat.succ

def liftS (σ : Sub) : Sub
  | 0 => var 0
  | i+1 => wk (σ i)

def sub (σ : Sub) : Tm → Tm
  | sort s => sort s
  | var i => σ i
  | pi a b => pi (sub σ a) (sub (liftS σ) b)
  | lam a b => lam (sub σ a) (sub (liftS σ) b)
  | app f x => app (sub σ f) (sub σ x)

def single (x : Tm) : Sub
  | 0 => x
  | i+1 => var i

abbrev inst (body x : Tm) := sub (single x) body

theorem rr (t : Tm) (r s : Ren) : ren r (ren s t) = ren (r ∘ s) t := by
  have h (r s : Ren) : liftR r ∘ liftR s = liftR (r ∘ s) := by
    funext i; cases i <;> rfl
  induction t generalizing r s <;> simp [ren, *]

theorem ren_wk (t : Tm) (r : Ren) : ren (liftR r) (wk t) = wk (ren r t) := by
  unfold wk; rw [rr, rr]; rfl

theorem sr (t : Tm) (σ : Sub) (r : Ren) : sub σ (ren r t) = sub (σ ∘ r) t := by
  have h (σ : Sub) (r : Ren) : liftS σ ∘ liftR r = liftS (σ ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing σ r <;> simp [sub, ren, *]

theorem rs (t : Tm) (r : Ren) (σ : Sub) : ren r (sub σ t) = sub (ren r ∘ σ) t := by
  have h (r : Ren) (σ : Sub) : ren (liftR r) ∘ liftS σ = liftS (ren r ∘ σ) := by
    funext i; cases i <;> simp [liftS, ren, liftR, ren_wk]
  induction t generalizing r σ <;> simp [sub, ren, *]

theorem sub_wk (t : Tm) (σ : Sub) : sub (liftS σ) (wk t) = wk (sub σ t) := by
  unfold wk; rw [sr, rs]; rfl

theorem ss (t : Tm) (σ τ : Sub) : sub σ (sub τ t) = sub (sub σ ∘ τ) t := by
  have h (σ τ : Sub) : sub (liftS σ) ∘ liftS τ = liftS (sub σ ∘ τ) := by
    funext i; cases i <;> simp [liftS, sub, sub_wk]
  induction t generalizing σ τ <;> simp [sub, *]

theorem sub_id (t : Tm) : sub var t = t := by
  have h : liftS var = var := by funext i; cases i <;> rfl
  induction t <;> simp [sub, *]

theorem cancel (t x : Tm) : inst (wk t) x = t := by
  unfold inst wk; rw [sr]; exact sub_id t

theorem ren_inst (b x : Tm) (r : Ren) :
    ren r (inst b x) = inst (ren (liftR r) b) (ren r x) := by
  unfold inst
  rw [rs, sr]
  congr 1; funext i; cases i <;> rfl

theorem sub_inst (b x : Tm) (σ : Sub) :
    sub σ (inst b x) = inst (sub (liftS σ) b) (sub σ x) := by
  unfold inst
  rw [ss, ss]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact (cancel (σ i) (sub σ x)).symm

inductive Conv : Tm → Tm → Prop where
  | refl (a) : Conv a a
  | symm {a b} : Conv a b → Conv b a
  | trans {a b c} : Conv a b → Conv b c → Conv a c
  | beta (a b x) : Conv (app (lam a b) x) (inst b x)
  | eta (a f) : Conv (lam a (app (wk f) (var 0))) f
  | piC {a b c d} : Conv a c → Conv b d → Conv (pi a b) (pi c d)
  | lamC {a b c d} : Conv a c → Conv b d → Conv (lam a b) (lam c d)
  | appC {a b c d} : Conv a c → Conv b d → Conv (app a b) (app c d)

theorem Conv.rename {a b} (h : Conv a b) (r : Ren) : Conv (ren r a) (ren r b) := by
  induction h generalizing r with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih _)
  | trans _ _ i j => exact .trans (i r) (j r)
  | beta => rw [ren_inst]; exact .beta _ _ _
  | eta => simp only [ren, ren_wk, liftR]; exact .eta _ _
  | piC _ _ i j => exact .piC (i r) (j (liftR r))
  | lamC _ _ i j => exact .lamC (i r) (j (liftR r))
  | appC _ _ i j => exact .appC (i r) (j r)

theorem Conv.substitute {a b} (h : Conv a b) (σ : Sub) : Conv (sub σ a) (sub σ b) := by
  induction h generalizing σ with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih _)
  | trans _ _ i j => exact .trans (i σ) (j σ)
  | beta => rw [sub_inst]; exact .beta _ _ _
  | eta => simp only [sub, sub_wk, liftS]; exact .eta _ _
  | piC _ _ i j => exact .piC (i σ) (j (liftS σ))
  | lamC _ _ i j => exact .lamC (i σ) (j (liftS σ))
  | appC _ _ i j => exact .appC (i σ) (j σ)

abbrev Ctx := List Tm
inductive Has : Ctx → Nat → Tm → Prop where
  | here {Γ a} : Has (a :: Γ) 0 (wk a)
  | there {Γ i a b} : Has Γ i a → Has (b :: Γ) (i+1) (wk a)

inductive Typed : Ctx → Tm → Tm → Prop where
  | universeK {Γ a b} : succK a = some b → Typed Γ (sort a) (sort b)
  | variableK {Γ i a} : Has Γ i a → Typed Γ (var i) a
  | piK {Γ a b i j} : Typed Γ a (sort i) → Typed (a :: Γ) b (sort j) →
      Typed Γ (pi a b) (sort (piSort i j))
  | lamK {Γ a b t i} : Typed Γ a (sort i) → Typed (a :: Γ) t b → Typed Γ (lam a t) (pi a b)
  | appK {Γ a b f x} : Typed Γ f (pi a b) → Typed Γ x a → Typed Γ (app f x) (inst b x)
  | cumulative {Γ t i j} : Typed Γ t (sort i) → leq i j → Typed Γ t (sort j)
  | conversion {Γ t a b i} : Typed Γ t a → Typed Γ b (sort i) → Conv a b → Typed Γ t b

def renOK (Γ Δ : Ctx) (r : Ren) := ∀ {i a}, Has Γ i a → Has Δ (r i) (ren r a)

theorem liftRen {Γ Δ r} (h : renOK Γ Δ r) (a) :
    renOK (a :: Γ) (ren r a :: Δ) (liftR r) := by
  intro i t ht
  cases ht with
  | here => rw [ren_wk]; exact .here
  | there hm => rw [ren_wk]; exact .there (h hm)

theorem Typed.rename {Γ t a Δ r} (ht : Typed Γ t a) (h : renOK Γ Δ r) :
    Typed Δ (ren r t) (ren r a) := by
  induction ht generalizing Δ r with
  | universeK hu => exact .universeK hu
  | variableK x => exact .variableK (h x)
  | piK _ _ i j => exact .piK (i h) (j (liftRen h _))
  | lamK _ _ i j => exact .lamK (i h) (j (liftRen h _))
  | appK _ _ i j => rw [ren_inst]; exact .appK (i h) (j h)
  | cumulative _ l i => exact .cumulative (i h) l
  | conversion _ _ e i j => exact .conversion (i h) (j h) (e.rename r)

theorem weakening {Γ t a} (ht : Typed Γ t a) (b) : Typed (b :: Γ) (wk t) (wk a) :=
  ht.rename (r := Nat.succ) (fun x => .there x)

def subOK (Γ Δ : Ctx) (σ : Sub) := ∀ {i a}, Has Γ i a → Typed Δ (σ i) (sub σ a)

theorem liftSub {Γ Δ σ} (h : subOK Γ Δ σ) (a) :
    subOK (a :: Γ) (sub σ a :: Δ) (liftS σ) := by
  intro i t ht
  cases ht with
  | here => rw [sub_wk]; exact .variableK .here
  | there hm => rw [sub_wk]; exact weakening (h hm) _

theorem Typed.substitute {Γ t a Δ σ} (ht : Typed Γ t a) (h : subOK Γ Δ σ) :
    Typed Δ (sub σ t) (sub σ a) := by
  induction ht generalizing Δ σ with
  | universeK hu => exact .universeK hu
  | variableK x => exact h x
  | piK _ _ i j => exact .piK (i h) (j (liftSub h _))
  | lamK _ _ i j => exact .lamK (i h) (j (liftSub h _))
  | appK _ _ i j => rw [sub_inst]; exact .appK (i h) (j h)
  | cumulative _ l i => exact .cumulative (i h) l
  | conversion _ _ e i j => exact .conversion (i h) (j h) (e.substitute σ)

theorem beta_preservation {Γ a b t x} (body : Typed (a :: Γ) t b) (arg : Typed Γ x a) :
    Typed Γ (inst t x) (inst b x) := by
  apply body.substitute (σ := single x)
  intro i ty h
  cases h with
  | here => rw [show sub (single x) (wk a) = a from cancel a x]; exact arg
  | there hm => rw [show sub (single x) (wk _) = _ from cancel _ x]; exact .variableK hm

end Tautic.Dependent
