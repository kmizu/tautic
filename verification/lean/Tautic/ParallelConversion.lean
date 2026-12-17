import Tautic.Dependent

namespace Tautic.Dependent.Parallel
open Tm

-- Lambda annotations need not agree under untyped eta conversion. Retain
-- product domains and erase only the domain labels of lambdas.
abbrev label := sort .prop
def erase : Tm → Tm
  | .sort i => .sort i
  | .var i => .var i
  | .pi a b => .pi (erase a) (erase b)
  | .lam _ b => .lam label (erase b)
  | .app f x => .app (erase f) (erase x)

def small : Tm → Nat
  | .sort _ | .var _ => 1
  | .pi a b | .app a b => small a + small b + 1
  | .lam _ b => small b + 1

theorem small_ren (t : Tm) (ρ) : small (ren ρ t) = small t := by
  induction t generalizing ρ <;> simp [ren,small, *]

theorem erase_ren (t : Tm) (ρ) : erase (ren ρ t) = ren ρ (erase t) := by
  induction t generalizing ρ <;> simp [ren,erase,label, *]

theorem erase_sub (t : Tm) (σ) : erase (sub σ t) = sub (erase ∘ σ) (erase t) := by
  have h (s : Sub) : erase ∘ liftS s = liftS (erase ∘ s) := by
    funext i; cases i <;> simp [liftS,wk,erase_ren,erase]
  induction t generalizing σ <;> simp [sub,erase,label, *]

theorem erase_inst (t x : Tm) :
    erase (inst t x) = inst (erase t) (erase x) := by
  rw [inst,erase_sub]
  have p : erase ∘ single x = single (erase x) := by funext i; cases i <;> rfl
  rw [p]

inductive Par : Tm → Tm → Prop where
  | sort (i) : Par (Tm.sort i) (Tm.sort i)
  | var (i) : Par (Tm.var i) (Tm.var i)
  | pi {a b c d} : Par a c → Par b d → Par (.pi a b) (.pi c d)
  | lam {b d} : Par b d → Par (.lam label b) (.lam label d)
  | app {a b c d} : Par a c → Par b d → Par (.app a b) (.app c d)
  | beta {b d x y} : Par b d → Par x y → Par (.app (.lam label b) x) (inst d y)
  | eta {a b} : Par a b → Par (.lam label (.app (wk a) (.var 0))) b

variable {a b c d f g t u x y : Tm}

theorem par_erase (t) : Par (erase t) (erase t) := by
  induction t with
  | sort => exact .sort _
  | var => exact .var _
  | pi _ _ h k => exact .pi h k
  | lam _ _ _ h => exact .lam h
  | app _ _ h k => exact .app h k

theorem Par.rename (p : Par t u) (ρ : Ren) : Par (ren ρ t) (ren ρ u) := by
  induction p generalizing ρ with
  | sort => exact .sort _
  | var => exact .var _
  | pi _ _ h k => exact .pi (h _) (k _)
  | lam _ h => exact .lam (h _)
  | app _ _ h k => exact .app (h _) (k _)
  | beta _ _ h k => rw [ren_inst]; exact .beta (h _) (k _)
  | eta _ h =>
    simp only [ren,ren_wk]
    exact .eta (h ρ)

theorem Par.source (p : Par a b) : Par a a := by
  induction p with
  | sort => exact .sort _
  | var => exact .var _
  | pi _ _ h k => exact .pi h k
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | beta _ _ h k => exact .app (.lam h) k
  | eta _ h => exact .lam (.app (h.rename _) (.var _))

theorem Par.subst (p : Par a b) {σ τ : Sub} (s : ∀ i, Par (σ i) (τ i)) :
    Par (sub σ a) (sub τ b) := by
  have lift {σ τ : Sub} (h : ∀ i, Par (σ i) (τ i)) : ∀ i, Par (liftS σ i) (liftS τ i) := by
    intro i; cases i with
    | zero => exact .var _
    | succ i => exact (h i).rename _
  induction p generalizing σ τ with
  | sort => exact .sort _
  | var => exact s _
  | pi _ _ h k => exact .pi (h s) (k (lift s))
  | lam _ h => exact .lam (h (lift s))
  | app _ _ h k => exact .app (h s) (k s)
  | beta _ _ h k => rw [sub_inst]; exact .beta (h (lift s)) (k s)
  | eta _ h =>
    simp only [sub,sub_wk]
    exact .eta (h s)

theorem Par.instantiate (p : Par a b) (q : Par x y) : Par (inst a x) (inst b y) := by
  apply p.subst
  intro i
  cases i with
  | zero => exact q
  | succ => exact .var _

theorem Par.target (p : Par a b) : Par b b := by
  induction p with
  | sort => exact .sort _
  | var => exact .var _
  | pi _ _ h k => exact .pi h k
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | beta _ _ h k => exact h.instantiate k
  | eta _ h => exact h

theorem Par.conv (p : Par a b) : Conv a b := by
  induction p with
  | sort | var => exact .refl _
  | pi _ _ h k => exact .piC h k
  | lam _ h => exact .lamC (.refl _) h
  | app _ _ h k => exact .appC h k
  | beta _ _ h k => exact .trans (.appC (.lamC (.refl _) h) k) (.beta _ _ _)
  | eta _ h => exact .trans (.eta _ _) h

end Tautic.Dependent.Parallel
