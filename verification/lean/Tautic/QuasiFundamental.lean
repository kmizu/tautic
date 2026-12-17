import Tautic.QuasiInterpret
import Tautic.Checker

namespace Tautic.Dependent.Quasi

variable {Γ : Ctx} {a b f t x : Tm} {σ : Sub}

def push (σ : Sub) (x : Tm) : Sub
  | 0 => x
  | i+1 => σ i

theorem plug_lift (b) (σ) (x) : inst (sub (liftS σ) b) x = sub (push σ x) b := by
  unfold inst
  rw [ss]
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => exact cancel _ _

abbrev code (σ : Sub) (t : Tm) := quoteTm (sub σ t)

theorem code_lam (a t σ) : code σ (.lam a t) = lam (code (liftS σ) t) :=
  quoted.mpr (NbE.relabel _ _ _)

theorem code_inst (b x σ) : code σ (inst b x) = plug (code (liftS σ) b) (code σ x) := by
  unfold code
  rw [sub_inst,beta]

theorem open_eq (b σ x) : plug (code (liftS σ) b) x = code (push σ (reprTm x)) b := by
  conv => lhs; arg 2; rw [← repr_eq x]
  unfold code
  rw [beta,plug_lift]

def Env (Γ : Ctx) (σ : Sub) := ∀ {i a}, Has Γ i a → Is (quoteTm (σ i)) (code σ a)

theorem Env.push (e : Env Γ σ) {y} (h : Is y (code σ a)) : Env (a :: Γ) (push σ (reprTm y)) := by
  intro i t p
  cases p with
  | here =>
    unfold code wk
    rw [sr]
    change Is (quoteTm (reprTm y)) (code σ a)
    rw [repr_eq]
    exact h
  | there p =>
    unfold code wk
    rw [sr]
    exact e p

theorem fundamental (p : Full Γ t a) (e : Env Γ σ) : Is (code σ t) (code σ a) := by
  induction p generalizing σ with
  | sort => exact isSort _
  | var h => exact e h
  | @pi _ a b i j _ _ h k =>
    refine isPi (b := code (liftS σ) b) (i := i) (j := j) (h e) ?_
    intro x hx
    rw [open_eq]
    exact k (e.push hx)
  | @lam _ a b t i j _ _ _ h k l =>
    have q (x) (hx : Is x (code σ a)) : Is (plug (code (liftS σ) b) x) (sort j) := by
      rw [open_eq]
      exact k (e.push hx)
    apply isLam (isPi (i := i) (h e) q)
    intro x hx
    rw [code_lam]
    change Is (plug _ _) _
    rw [open_eq,open_eq]
    exact l (e.push hx)
  | @app _ a b f x i j _ _ _ _ h k l m =>
    rw [code_inst]
    apply Is.apply (a := code σ a) (f := code σ f) (b := code (liftS σ) b) (i := i) (j := j) (l e) (m e) (h e)
    intro y hy
    rw [open_eq]
    exact k (e.push hy)
  | @eta _ a b t _ i j _ _ _ _ _ h k l =>
    have q (x) (hx : Is x (code σ a)) : Is (plug (code (liftS σ) b) x) (sort j) := by
      rw [open_eq]
      exact k (e.push hx)
    apply isLam (isPi (i := i) (h e) q)
    intro x hx
    have p := l (e.push hx)
    rw [open_eq]
    change Is (app (code _ (wk t)) (quoteTm (reprTm x))) _ at p
    rw [repr_eq,code,wk,sr] at p
    exact p
  | lift _ l h => exact (h e).cumul l
  | conv _ _ c h _ =>
    have eq := quoted.mpr (c.substitute σ)
    unfold code
    rw [← eq]
    exact h e

theorem closed (p : Typed [] t a) : Is (quoteTm t) (quoteTm a) := by
  have h := fundamental (regular p empty_valid).1 (σ := Tm.var) (by intro i a h; cases h)
  simpa only [code,sub_id] using h

theorem checked {n} (p : Checker.check n [] t a) : Is (quoteTm t) (quoteTm a) :=
  closed (Checker.check_sound p)

end Tautic.Dependent.Quasi
