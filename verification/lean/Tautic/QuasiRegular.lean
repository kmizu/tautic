import Tautic.QuasiTower

namespace Tautic.Dependent.Quasi

-- For the metatheory only, weaken the implementation's overflow bound.
-- This lets us type even the sort at the largest machine level.
def next : SortK → SortK
  | .prop => .type 0
  | .type i => .type (i+1)

theorem succ_eq {i j} (h : succK i = some j) : next i = j := by
  cases i <;> simp [succK,next] at h ⊢
  · exact h
  · exact h.2

inductive Full : Ctx → Tm → Tm → Prop where
  | sort {Γ i} : Full Γ (.sort i) (.sort (next i))
  | var {Γ i a} : Has Γ i a → Full Γ (.var i) a
  | pi {Γ a b i j} : Full Γ a (.sort i) → Full (a :: Γ) b (.sort j) →
      Full Γ (.pi a b) (.sort (piSort i j))
  | lam {Γ a b t i j} : Full Γ a (.sort i) → Full (a :: Γ) b (.sort j) →
      Full (a :: Γ) t b → Full Γ (.lam a t) (.pi a b)
  | app {Γ a b f x i j} : Full Γ a (.sort i) → Full (a :: Γ) b (.sort j) →
      Full Γ f (.pi a b) → Full Γ x a → Full Γ (.app f x) (inst b x)
  -- An already typed function can be checked at a new product by checking
  -- its action on a fresh variable. This covers covariant result lifting.
  | eta {Γ a b t c i j} : Full Γ t c → Full Γ a (.sort i) → Full (a :: Γ) b (.sort j) →
      Full (a :: Γ) (.app (wk t) (.var 0)) b → Full Γ t (.pi a b)
  | lift {Γ t i j} : Full Γ t (.sort i) → leq i j → Full Γ t (.sort j)
  | conv {Γ t a b i} : Full Γ t a → Full Γ b (.sort i) → Conv a b → Full Γ t b

variable {Γ Δ : Ctx} {a b x t : Tm} {r : Ren} {σ : Sub}

theorem Full.rename (p : Full Γ t a) (h : renOK Γ Δ r) :
    Full Δ (ren r t) (ren r a) := by
  induction p generalizing Δ r with
  | sort => exact .sort
  | var x => exact .var (h x)
  | pi _ _ i j => exact .pi (i h) (j (liftRen h _))
  | lam _ _ _ i j k => exact .lam (i h) (j (liftRen h _)) (k (liftRen h _))
  | app _ _ _ _ i j k l =>
    rw [ren_inst]; exact .app (i h) (j (liftRen h _)) (k h) (l h)
  | eta _ _ _ _ i j k l =>
    refine .eta (i h) (j h) (k (liftRen h _)) ?_
    have p := l (liftRen h _)
    simp only [ren,ren_wk,liftR] at p
    exact p
  | lift _ l i => exact .lift (i h) l
  | conv _ _ e i j => exact .conv (i h) (j h) (e.rename r)

theorem Full.weaken (p : Full Γ t a) (b) : Full (b :: Γ) (wk t) (wk a) :=
  p.rename (r := Nat.succ) (fun x => .there x)

def Fits (Γ Δ : Ctx) (σ : Sub) := ∀ {i a}, Has Γ i a → Full Δ (σ i) (sub σ a)

theorem Fits.up (h : Fits Γ Δ σ) (a) : Fits (a :: Γ) (sub σ a :: Δ) (liftS σ) := by
  intro i t ht
  cases ht with
  | here => rw [sub_wk]; exact .var .here
  | there hm => rw [sub_wk]; exact (h hm).weaken _

theorem Full.substitute (p : Full Γ t a) (h : Fits Γ Δ σ) :
    Full Δ (sub σ t) (sub σ a) := by
  induction p generalizing Δ σ with
  | sort => exact .sort
  | var x => exact h x
  | pi _ _ i j => exact .pi (i h) (j (h.up _))
  | lam _ _ _ i j k => exact .lam (i h) (j (h.up _)) (k (h.up _))
  | app _ _ _ _ i j k l =>
    rw [sub_inst]; exact .app (i h) (j (h.up _)) (k h) (l h)
  | eta _ _ _ _ i j k l =>
    refine .eta (i h) (j h) (k (h.up _)) ?_
    have p := l (h.up _)
    simp only [sub,sub_wk,liftS] at p
    exact p
  | lift _ l i => exact .lift (i h) l
  | conv _ _ e i j => exact .conv (i h) (j h) (e.substitute σ)

theorem Full.applyArg (p : Full (a :: Γ) t b) (q : Full Γ x a) :
    Full Γ (inst t x) (inst b x) := by
  apply p.substitute (σ := single x)
  intro i ty h
  cases h with
  | here => rw [show sub (single x) (wk a) = a from cancel a x]; exact q
  | there hm => rw [show sub (single x) (wk _) = _ from cancel _ x]; exact .var hm

def Formed (Γ : Ctx) (a : Tm) := ∃ i, Full Γ a (.sort i)

theorem Full.prod (p : Full Γ (.pi a b) t) : Formed Γ a ∧ Formed (a :: Γ) b := by
  generalize e : Tm.pi a b = x at p
  induction p with
  | sort | var | lam | app => contradiction
  | pi h k => cases e; exact ⟨⟨_,h⟩,⟨_,k⟩⟩
  | lift _ _ ih | conv _ _ _ ih _ | eta _ _ _ _ ih _ _ _ => exact ih e

def Valid (Γ : Ctx) := ∀ {i a}, Has Γ i a → Formed Γ a

theorem Valid.extend (v : Valid Γ) (p : Formed Γ a) : Valid (a :: Γ) := by
  intro i t h
  cases h with
  | here =>
    obtain ⟨_,k⟩ := p
    exact ⟨_,k.weaken _⟩
  | there h =>
    obtain ⟨_,k⟩ := v h
    exact ⟨_,k.weaken _⟩

theorem regular (p : Typed Γ t a) (v : Valid Γ) : Full Γ t a ∧ Formed Γ a := by
  induction p with
  | universeK h =>
    rw [← succ_eq h]
    exact ⟨.sort,_,.sort⟩
  | variableK h => exact ⟨.var h,v h⟩
  | piK _ _ i j =>
    have k := (i v).1
    exact ⟨.pi k (j (v.extend ⟨_,k⟩)).1,_,.sort⟩
  | lamK _ _ i j =>
    have k := (i v).1
    obtain ⟨p,_,h⟩ := j (v.extend ⟨_,k⟩)
    exact ⟨.lam k h p,_,.pi k h⟩
  | appK _ _ i j =>
    obtain ⟨p,_,h⟩ := i v
    have q := (j v).1
    obtain ⟨⟨_,r⟩,⟨_,s⟩⟩ := h.prod
    exact ⟨.app r s p q,_,s.applyArg q⟩
  | cumulative _ h i => exact ⟨.lift (i v).1 h,_,.sort⟩
  | conversion _ _ h i j =>
    have k := (j v).1
    exact ⟨.conv (i v).1 k h,_,k⟩

theorem empty_valid : Valid [] := by intro i a h; cases h

end Tautic.Dependent.Quasi
