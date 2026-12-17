import Tautic.SemanticVersion

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

theorem Version.computes {src : Term} (ok : Stable r) (h : Full Γ t a)
    (ver : Version t src) (p : Ready r Γ W) (k : Subst r Γ W σ) :
    Computes r W σ t a src := by
  induction h generalizing W σ src with
  | sort =>
    cases ver
    apply Computes.of_sort (eval_sort _ _ _)
    exact Kernel.passive_sn (cs := []) (h := .sort _) trivial (by simp)
  | var m => cases ver; exact k.var p m
  | @pi _ a b i j A B ha hb =>
    cases ver
    rename_i _ _ va vb
    obtain ⟨_,e⟩ := evaluate A p
    obtain ⟨_,q⟩ := select_all (a := a) (b := b) (j := j) p (evaluate B)
    apply Computes.of_sort (eval_pi (i := i) e q)
    exact pi_normal (i := i) ok p k e (ha va p k).normal (fun z f => (hb vb z f).normal)
  | @lam _ a b t i j A B T ha _ ht =>
    cases ver
    rename_i _ _ va vt
    obtain ⟨_,e⟩ := evaluate A p
    obtain ⟨_,q⟩ := select_all (a := a) (b := b) (j := j) p (evaluate B)
    obtain ⟨_,l⟩ := select_body p (evaluate T)
    exact computes_lam (i := i) ok p k e (ha va p k).normal q l (.lam A B T) (ht vt)
  | @app _ a b f x i j A B _ _ _ _ hf hx =>
    obtain ⟨_,e⟩ := evaluate A p
    obtain ⟨_,q⟩ := select_all (a := a) (b := b) (j := j) p (evaluate B)
    cases ver with
    | app u v => exact computes_app (i := i) p e q (hf u p k) (hx v p k)
    | letE u v w agree =>
      exact Computes.zeta ok agree (computes_app (i := i) p e q (hf (.lam u v) p k) (hx w p k))
  | @eta _ a b t _ i j _ A B T h0 ha _ ht =>
    obtain ⟨_,e⟩ := evaluate A p
    obtain ⟨_,q⟩ := select_all (a := a) (b := b) (j := j) p (evaluate B)
    obtain ⟨_,l⟩ := select_body p (evaluate T)
    exact computes_eta (i := i) p e q (h0 ver p k).normal
      (computes_lam (i := i) ok p k e (ha (.direct a) p k).normal q l (.lam A B T) (ht ver.eta))
  | lift _ le ih =>
    have z := ih ver p k
    obtain ⟨_,_,e,_⟩ := id z
    exact Computes.of_sort (fun _ _ m => (e _ _ m).raise le) z.normal
  | conv _ _ eq ih _ =>
    obtain ⟨v,d,e,⟨_,l⟩,m⟩ := ih ver p k
    refine ⟨v,d,?_,⟨_,l.convert eq⟩,?_⟩
    · unfold meaning code; rw [← quoted.mpr (eq.substitute (interp W))]; exact e
    · unfold meaning code; rw [← quoted.mpr (eq.substitute (interp W))]; exact m

theorem computes (ok : Stable r) (h : Full Γ t a)
    (p : Ready r Γ W) (k : Subst r Γ W σ) : Computes r W σ t a :=
  Version.computes ok h (.direct t) p k

def empty (r : Rules) : World := fun _ => ⟨sort (.type 0),sort .prop,sortVal r .prop⟩

theorem ready_empty (r) : Ready r [] (empty r) :=
  ⟨fun _ => sort_good r .prop,by intro i a h; cases h⟩

theorem identity_subst (p : Ready r Γ W) (h : Valid Γ) :
    Subst r Γ W Term.var := by
  intro i a m
  obtain ⟨_,e⟩ := h m
  obtain ⟨_,k⟩ := evaluate e p
  exact ⟨_,⟨_,k⟩,Candidate.variable_mem _ i⟩

inductive Context : Ctx → Prop where
  | nil : Context []
  | cons {a Γ i} : Context Γ → Typed Γ a (.sort i) → Context (a :: Γ)

theorem Context.valid (h : Context Γ) : Valid Γ := by
  induction h with
  | nil => exact empty_valid
  | cons _ p ih => exact ih.extend ⟨_,(regular p ih).1⟩

theorem Context.ready (r : Rules) (h : Context Γ) : ∃ W, Ready r Γ W := by
  induction h with
  | nil => exact ⟨_,ready_empty r⟩
  | @cons a Γ i ctx p ih =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,e⟩ := evaluate (regular p ctx.valid).1 l
    obtain ⟨z⟩ := freshArg (i := i) l e
    exact ⟨_,l.up z.good⟩

theorem strong_normalization (ok : Stable r) (p : Typed Γ t a) (h : Context Γ) :
    SN r (raw t) := by
  obtain ⟨W,l⟩ := h.ready r
  have k := (computes ok (regular p h.valid).1 l (identity_subst l h.valid)).normal
  rw [Kernel.subst_id] at k
  exact k

end
end Tautic.Dependent.Sem
