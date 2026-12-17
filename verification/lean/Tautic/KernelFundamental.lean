import Tautic.KernelCC

namespace Tautic.Kernel.CC
open Embed

variable {r : Rules} {Γ : Context} {ρ : Val r} {σ : Sub}
  {k l : K} {A : Form k} {v : Expr k} {a b t : Dependent.Tm}

def Fits (Γ : Context) (ρ : Val r) (σ : Sub) :=
  ∀ {i t k} {A : Form k}, Local Γ i t A → (interp ρ A (ρ k i)).mem (σ i)

theorem Fits.extend (w : Fits Γ ρ σ) (a : Dependent.Tm) {x} {u : Value r k}
    (h : (interp ρ A u).mem x) : Fits (bind a A Γ) (add ρ u) (Model.push σ x) := by
  intro i b j B m
  cases m with
  | here =>
    rw [interp_ren,show add ρ u k 0 = u from push_zero _ _ _]
    exact h
  | there m =>
    rw [interp_ren]
    exact w m

theorem under (ok : Stable r) {b x : Term}
    (p : SN r (subst (Model.push σ x) b)) : SN r (subst (lift 1 σ) b) := by
  apply sn_of_sub ok (replace [x])
  change SN r (inst _ _)
  rw [Model.inst_lift]
  exact p

theorem pi_normal (ok : Stable r) (w : Fits Γ ρ σ) (p : SN r (subst σ (raw a)))
    (q : ∀ {δ : Val r} {τ}, Fits (bind a A Γ) δ τ → SN r (subst τ (raw b))) :
    SN r (subst σ (raw (.pi a b))) := by
  have h := q (w.extend a ((interp ρ A (point r k)).variable_mem 0))
  have e : subst σ (raw (.pi a b)) = pi (subst σ (raw a)) (subst (lift 1 σ) (raw b)) := by
    simp [raw,pi,sub_node,lift_zero,plain,bindOne]
  rw [e]
  exact pi_sn p (under ok h)

def FunctionMem (r : Rules) (f : Term) (a : Form k)
    (B : Value r k → Candidate r) (ρ : Val r) : Prop :=
  (Candidate.inter (fun u => Model.arrow (interp ρ a u) (B u))).mem f

theorem lam_mem (ok : Stable r) (w : Fits Γ ρ σ) (p : SN r (subst σ (raw a)))
    (B : Value r k → Candidate r)
    (q : ∀ (u : Value r k) (x), Fits (bind a A Γ) (add ρ u) (Model.push σ x) →
      (B u).mem (subst (Model.push σ x) (raw t))) :
    FunctionMem r (subst σ (raw (.lam a t))) A B ρ := by
  have h := q (point r k) (.var 0) (w.extend a ((interp ρ A _).variable_mem 0))
  have e : subst σ (raw (.lam a t)) = lam (subst σ (raw a)) (subst (lift 1 σ) (raw t)) := by
    simp [raw,lam,sub_node,lift_zero,plain,bindOne]
  rw [e]
  refine ⟨lam_sn p (under ok ((B _).sn h)),?_⟩
  intro u x hx
  apply (B u).beta ok p ((interp ρ A u).sn hx)
  rw [Model.inst_lift]
  exact q u x (w.extend a hx)

mutual
  theorem Formed.normal {Γ a k} {A : Form k} (h : Formed Γ a A) (ok : Stable r)
      {ρ : Val r} {σ : Sub} (w : Fits Γ ρ σ) : SN r (subst σ (raw a)) := by
    match h with
    | .prop => exact passive_sn (h := .sort .prop) (cs := []) trivial (by simp)
    | .el p => exact p.fundamental ok w
    | .prod _ p q => exact pi_normal ok w (p.normal ok w) (fun w' => q.normal ok w')

  theorem Derives.fundamental {Γ a t k} {A : Form k} {v : Expr k}
      (h : Derives Γ t a A v) (ok : Stable r) {ρ : Val r} {σ : Sub} (w : Fits Γ ρ σ) :
      (interp ρ A (eval ρ v)).mem (subst σ (raw t)) := by
    match h with
    | .var m => exact w m
    | .all p q => exact pi_normal ok w (p.normal ok w) (fun w' => q.fundamental ok w')
    | @Derives.intro _ _ _ _ _ A b _ p q =>
      exact lam_mem (A := A) ok w (p.normal ok w) (fun u => eval (add ρ u) b)
        (fun _ _ w' => q.fundamental ok w')
    | @Derives.elim _ _ _ _ _ _ _ _ _ u p q =>
      rw [raw,sub_app,interp,eval_sub,read_single]
      exact (p.fundamental ok w).2 (eval ρ u) _ (q.fundamental ok w)
    | @Derives.lam _ _ _ _ _ _ A B v _ p q =>
      exact lam_mem (A := A) ok w (p.normal ok w)
        (fun u => interp (add ρ u) B (eval (add ρ u) v)) (fun _ _ w' => q.fundamental ok w')
    | @Derives.app _ _ _ _ _ _ _ _ _ _ u p q =>
      rw [raw,sub_app,interp_sub,read_single,eval]
      exact (p.fundamental ok w).2 (eval ρ u) _ (q.fundamental ok w)
    | .conv p _ _ e =>
      rw [← e.sound ρ]
      exact p.fundamental ok w
end

theorem strong_normalization (ok : Stable r) (h : Derives Γ t a A v) :
    SN r (raw t) := by
  let ρ := fun k (_ : Nat) => point r k
  have fit : Fits Γ ρ Term.var := fun {_ _ _ _} _ => (interp ρ _ _).variable_mem _
  have p := h.fundamental ok fit
  rw [subst_id] at p
  exact (interp ρ _ _).sn p

def absurdForm := Form.el (.all .prop (.var .prop 0))

theorem consistency {t z} :
    ¬ Derives [] t (.pi prop (.var 0)) absurdForm z := by
  intro h
  let e : Registry := ⟨fun _ => none,none⟩
  let δ : String → Option Term := fun _ => none
  let str : StrOp → List Input → Option Output := fun _ _ => none
  have cl : ∀ {f u}, δ f = some u → inScope 0 u := by intros; contradiction
  let r := e.rules δ str
  let ρ : Val r := fun k _ => point r k
  have fit : Fits [] ρ Term.var := by intro _ _ _ _ m; cases m
  have p := h.fundamental (e.stable δ (@cl) str) fit
  rw [subst_id] at p
  apply Model.no_absurd e δ (@cl) str (scope h.typed)
  rintro _ _ rfl
  rw [subst_id]
  have eq : interp ρ absurdForm (eval ρ z) = Model.absurdVal (Model.empty r) () := by
    simp only [absurdForm,interp,eval,add,push_zero]
    rfl
  rw [eq] at p
  exact p

end Tautic.Kernel.CC
