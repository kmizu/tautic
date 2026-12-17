import Tautic.SemanticBeta

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}
  {src dom arg fn : Term}

-- Keep physical lets in the syntax whose reductions we prove terminating.
-- Only the independently checked logical term uses lambda application.
inductive Version : Tm → Term → Prop where
  | var (i) : Version (.var i) (.var i)
  | sort (i) : Version (.sort i) (Kernel.sort i)
  | pi {a b p q} : Version a p → Version b q → Version (.pi a b) (Kernel.pi p q)
  | lam {a t p q} : Version a p → Version t q → Version (.lam a t) (Kernel.lam p q)
  | app {f x p q} : Version f p → Version x q → Version (.app f x) (Kernel.app p q)
  | letE {a t x p q w body} : Version a p → Version t q → Version x w →
      Kernel.inst q w = Kernel.inst body w →
      Version (.app (.lam a t) x) (Kernel.letE p w body)

theorem Version.direct (t) : Version t (raw t) := by
  induction t with
  | var => exact .var _
  | sort => exact .sort _
  | pi _ _ h k => exact .pi h k
  | lam _ _ h k => exact .lam h k
  | app _ _ h k => exact .app h k

theorem rename_inst (q w : Term) (ρ : Ren) :
    Kernel.rename ρ (Kernel.inst q w) =
      Kernel.inst (Kernel.rename (liftR ρ) q) (Kernel.rename ρ w) := by
  have eq : Kernel.lift 1 (Term.var ∘ ρ) = Term.var ∘ liftR ρ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [Kernel.lift,liftR,Kernel.rename,Kernel.transform]
  rw [Kernel.rename_as_sub,Kernel.sub_inst,eq,← Kernel.rename_as_sub,← Kernel.rename_as_sub]

theorem Version.rename (p : Version t src) (ρ : Ren) : Version (ren ρ t) (Kernel.rename ρ src) := by
  induction p generalizing ρ with
  | var => exact .var _
  | sort => exact .sort _
  | letE _ _ _ e i j k =>
    have m := congrArg (Kernel.rename ρ) e
    rw [rename_inst,rename_inst] at m
    simp only [ren,Kernel.letE,Kernel.ren_node,Kernel.plain,Kernel.bindOne,
      List.map_cons,List.map_nil,Kernel.Embed.up_zero,Kernel.Embed.up_one]
    exact .letE (i _) (j _) (k _) m
  | _ =>
    simp only [ren,Kernel.pi,Kernel.lam,Kernel.app,Kernel.ren_node,
      Kernel.plain,Kernel.bindOne,List.map_cons,List.map_nil,Kernel.Embed.up_zero,Kernel.Embed.up_one]
    first | exact .pi (by apply_assumption) (by apply_assumption)
          | exact .lam (by apply_assumption) (by apply_assumption)
          | exact .app (by apply_assumption) (by apply_assumption)

theorem Version.eta (p : Version t src) :
    Version (.app (wk t) (.var 0)) (Kernel.app (Kernel.rename Nat.succ src) (.var 0)) :=
  .app (p.rename Nat.succ) (.var 0)

theorem Computes.zeta {body : Term} (ok : Stable r) (agree : Kernel.inst src arg = Kernel.inst body arg)
    (h : Computes r W σ t a (Kernel.app (Kernel.lam dom src) arg)) :
    Computes r W σ t a (Kernel.letE dom arg body) := by
  obtain ⟨u,d,p,q,m⟩ := h
  refine ⟨u,d,p,q,?_⟩
  rw [Kernel.sub_app] at m
  have e : subst σ (Kernel.lam dom src) =
      Kernel.lam (subst σ dom) (subst (Kernel.lift 1 σ) src) := by
    simp [Kernel.lam,Kernel.sub_node,Kernel.plain,Kernel.bindOne,Kernel.lift_zero]
  have l : subst σ (Kernel.letE dom arg body) =
      Kernel.letE (subst σ dom) (subst σ arg) (subst (Kernel.lift 1 σ) body) := by
    simp [Kernel.letE,Kernel.sub_node,Kernel.plain,Kernel.bindOne,Kernel.lift_zero]
  rw [e] at m
  rw [l]
  have s := Candidate.sn _ m
  have f := Kernel.sn_child (h := .app) (l := []) (k := 0) (rs := [Kernel.plain (subst σ arg)]) s
  have x := Kernel.sn_child (h := .app) (l := [Kernel.plain
    (Kernel.lam (subst σ dom) (subst (Kernel.lift 1 σ) src))]) (k := 0) (rs := []) s
  have k := Kernel.sn_child (h := .lam) (l := []) (k := 0)
    (rs := [Kernel.bindOne (subst (Kernel.lift 1 σ) src)]) f
  apply Candidate.zeta _ ok k x
  rw [← Kernel.sub_inst,← agree,Kernel.sub_inst]
  exact Candidate.reduce _ m (.root (.beta _ _ _))

theorem Version.lift {τ : Sub} (p : ∀ i, Version (τ i) (σ i)) :
    ∀ i, Version (liftS τ i) (Kernel.lift 1 σ i) := by
  intro i
  cases i with
  | zero => exact .var _
  | succ i =>
    simp only [liftS,Kernel.lift,Nat.add_sub_cancel,if_neg (show ¬ i+1 < 1 by omega)]
    exact (p i).rename Nat.succ

theorem Version.substitute {τ : Sub} (v : Version t src) (p : ∀ i, Version (τ i) (σ i)) :
    Version (sub τ t) (subst σ src) := by
  induction v generalizing τ σ with
  | var i => exact p i
  | sort => exact .sort _
  | letE _ _ _ e i j k =>
    have m := congrArg (subst σ) e
    rw [Kernel.sub_inst,Kernel.sub_inst] at m
    simp only [sub,Kernel.letE,Kernel.sub_node,Kernel.plain,Kernel.bindOne,
      List.map_cons,List.map_nil,Kernel.lift_zero]
    exact .letE (i p) (j (Version.lift p)) (k p) m
  | pi _ _ i j | lam _ _ i j =>
    simp only [sub,Kernel.pi,Kernel.lam,Kernel.sub_node,Kernel.plain,Kernel.bindOne,
      List.map_cons,List.map_nil,Kernel.lift_zero]
    first | exact .pi (i p) (j (Version.lift p)) | exact .lam (i p) (j (Version.lift p))
  | app _ _ i j =>
    rw [sub,Kernel.sub_app]
    exact .app (i p) (j p)

theorem Version.instantiate (h : Version t src) (k : Version x arg) :
    Version (inst t x) (Kernel.inst src arg) := by
  apply h.substitute (τ := single x) (σ := Kernel.replace [arg])
  intro i
  cases i with
  | zero => exact k
  | succ j =>
    simp [single,Kernel.replace]
    exact .var _

theorem Version.bind (h : Version a dom) (k : Version x arg) (v : Version t src) :
    Version (.app (.lam a (wk (inst t x))) x) (Kernel.letE dom arg src) := by
  apply Version.letE h ((v.instantiate k).rename Nat.succ) k
  exact Kernel.replace_shift [arg] _

end
end Tautic.Dependent.Sem
