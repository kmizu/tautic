import Tautic.SemanticRules

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

def Subst (r : Rules) (Γ : Ctx) (W : World) (σ : Kernel.Sub) :=
  ∀ {i a}, Has Γ i a → ∃ d, TypeOf r W a d ∧
    (decode r (meaning W a) d (W i).x (W i).v).mem (σ i)

-- The physical implementation can contain constructs (notably lets)
-- whose semantic code is a pure dependent term.
variable {src dom cod : Term}

def Computes (r : Rules) (W : World) (σ : Kernel.Sub) (t a : Tm) (src : Term := raw t) :=
  ∃ v d, Eval r W t (meaning W a) v ∧ TypeOf r W a d ∧
    (decode r (meaning W a) d (meaning W t) v).mem (subst σ src)

theorem Computes.normal (h : Computes r W σ t a src) : SN r (subst σ src) := by
  obtain ⟨_,_,_,_,k⟩ := h
  exact Candidate.sn _ k

theorem Computes.mem (h : Computes r W σ t a src) (p : Ready r Γ W)
    (q : Eval r W t (meaning W a) v) (l : TypeOf r W a d) :
    (decode r (meaning W a) d (meaning W t) v).mem (subst σ src) := by
  obtain ⟨_,_,e,y,k⟩ := h
  rw [Eval.unique p q e,TypeOf.unique p l y]
  exact k

theorem Computes.of_sort (h : Eval r W t (sort i) v) (k : SN r (subst σ src)) :
    Computes r W σ t (.sort i) src := by
  refine ⟨_,_,h,⟨_,eval_sort _ _ _⟩,?_⟩
  change (decode r (sort i) (sortVal r i) _ _).mem _
  rw [decode_sort]
  exact k

theorem Subst.var (h : Subst r Γ W σ) (p : Ready r Γ W) {n} (m : Has Γ n a) :
    Computes r W σ (.var n) a := by
  obtain ⟨_,e,k⟩ := h m
  refine ⟨(W n).v,_,?_,e,?_⟩
  · rw [meaning,← p.typed m]
    exact fun _ _ l => l.real _
  · rw [meaning_var]
    exact k

theorem Subst.up (h : Subst r Γ W σ) (q : TypeOf r W a d)
    {y : Code} {z : Term} (k : (decode r (meaning W a) d y u).mem z) :
    Subst r (a :: Γ) (shift W (meaning W a) y u) (Kernel.Model.push σ z) := by
  intro n c m
  cases m with
  | here =>
    obtain ⟨_,e⟩ := q
    refine ⟨_,⟨_,e.weaken _ _ _⟩,?_⟩
    rw [meaning_wk]
    exact k
  | there m =>
    obtain ⟨_,⟨_,e⟩,l⟩ := h m
    refine ⟨_,⟨_,e.weaken _ _ _⟩,?_⟩
    rw [meaning_wk]
    exact l

theorem under_sn (ok : Stable r) {b z : Term}
    (p : SN r (subst (Kernel.Model.push σ z) b)) : SN r (subst (Kernel.lift 1 σ) b) := by
  apply Kernel.sn_of_sub ok (Kernel.replace [z])
  change SN r (Kernel.inst _ _)
  rw [Kernel.Model.inst_lift]
  exact p

theorem freshArg (p : Ready r Γ W) (h : Eval r W a (sort i) d) :
    Nonempty (Arg r (meaning W a)) := by
  obtain ⟨_,k⟩ := (h.good p).ok.form
  obtain ⟨v,e⟩ := Good.exists r (show Is (generic (meaning W a)) (meaning W a) from ⟨_,k,k.reflect⟩)
  exact ⟨⟨_,_,e⟩⟩

theorem pi_normal (ok : Stable r) (p : Ready r Γ W) (h : Subst r Γ W σ)
    (e : Eval r W a (sort i) d) (s : SN r (subst σ dom))
    (k : ∀ {V τ}, Ready r (a :: Γ) V → Subst r (a :: Γ) V τ → SN r (subst τ cod)) :
    SN r (subst σ (Kernel.pi dom cod)) := by
  obtain ⟨z⟩ := freshArg p e
  have q := k (p.up z.good)
    (h.up ⟨_,e⟩ ((decode r _ d z.x z.val).variable_mem 0))
  have l : subst σ (Kernel.pi dom cod) =
      Kernel.pi (subst σ dom) (subst (Kernel.lift 1 σ) cod) := by
    simp [Kernel.pi,Kernel.sub_node,Kernel.lift_zero,Kernel.plain,Kernel.bindOne]
  rw [l]
  exact Kernel.pi_sn s (under_sn ok q)

end
end Tautic.Dependent.Sem
