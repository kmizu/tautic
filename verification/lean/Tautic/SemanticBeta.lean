import Tautic.SemanticComputable

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

variable {g k : Code → Obj → Obj} {dom src fn arg : Term}

theorem computes_lam (ok : Stable r) (p : Ready r Γ W) (h : Subst r Γ W σ)
    (e : Eval r W a (sort i) d) (s : SN r (subst σ dom)) (q : All r W a b j g)
    (body : Body r W a b t k) (typed : Full Γ (.lam a t) (.pi a b))
    (c : ∀ {V τ}, Ready r (a :: Γ) V → Subst r (a :: Γ) V τ → Computes r V τ t b src) :
    Computes r W σ (.lam a t) (.pi a b) (Kernel.lam dom src) := by
  have l := eval_lam p e q body (fundamental typed p.env)
  have good := l.good p
  have prod := eval_pi e q
  let f := meaning W (.lam a t)
  let A := meaning W a
  let B := family W b
  let v := close r A B f k
  have m (z : Arg r A) (w : Term) (hw : (decode r A d z.x z.val).mem w) :
      (decode r (plug B z.x) (g z.x z.val) (app f z.x)
        (call r A B f v z.x z.val)).mem (subst (Kernel.Model.push σ w) src) := by
    have vp := p.up (a := a) z.good
    have wk : Subst r (a :: Γ) (shift W A z.x z.val) (Kernel.Model.push σ w) := h.up ⟨_,e⟩ hw
    have bk := body _ _ z.good
    have sk := q _ _ z.good
    have bg := bk.good vp
    rw [meaning_open] at bg
    have ap : app f z.x = plug (family W t) z.x := by
      unfold f meaning
      rw [code_lam]
      rfl
    have val : Good r (plug B z.x) (app f z.x) (k z.x z.val) := by rw [ap]; exact bg
    have m := c vp wk
    rw [beta_val z.good val (isPi (e.good p).ok (q.is p)) (q.is p _ z.good.ok),ap]
    have mem := m.mem vp (by rw [meaning_open]; exact bk : Eval _ _ _ _ (k z.x z.val)) ⟨_,sk⟩
    rw [meaning_open,meaning_open] at mem
    exact mem
  refine ⟨_,_,l,⟨_,prod⟩,?_⟩
  change (decode r (pi A B) (piVal r A B d g) f v).mem _
  rw [decode_pi good (q.is p) (e.good p).ok]
  have eq : subst σ (Kernel.lam dom src) =
      Kernel.lam (subst σ dom) (subst (Kernel.lift 1 σ) src) := by
    simp [Kernel.lam,Kernel.sub_node,Kernel.lift_zero,Kernel.plain,Kernel.bindOne]
  rw [eq]
  constructor
  · obtain ⟨z⟩ := freshArg p e
    have bdy := m z _ ((decode r A d z.x z.val).variable_mem 0)
    exact Kernel.lam_sn s (under_sn ok (Candidate.sn _ bdy))
  · intro z w hw
    apply Candidate.beta _ ok s ((decode r A d z.x z.val).sn hw)
    rw [Kernel.Model.inst_lift]
    exact m z w hw

theorem computes_app (p : Ready r Γ W) (e : Eval r W a (sort i) d) (q : All r W a b j g)
    (hf : Computes r W σ f (.pi a b) fn) (hx : Computes r W σ x a arg) :
    Computes r W σ (.app f x) (inst b x) (Kernel.app fn arg) := by
  obtain ⟨u,_,ex,_⟩ := id hx
  obtain ⟨v,_,ef,_⟩ := id hf
  have k := eval_app p e q ef ex
  have fm := hf.mem p ef ⟨_,eval_pi e q⟩
  have xm := hx.mem p ex ⟨_,e⟩
  change (decode r (pi (meaning W a) (family W b)) _ _ _).mem _ at fm
  rw [decode_pi (ef.good p) (q.is p) (e.good p).ok] at fm
  have m := fm.2 (⟨_,_,ex.good p⟩ : Arg r (meaning W a)) _ xm
  refine ⟨_,_,k,⟨_,q.inst p ex⟩,?_⟩
  rw [Kernel.sub_app,meaning,code_inst]
  exact m

def etaTerm (dom src : Term) :=
  Kernel.lam dom (Kernel.app (Kernel.rename Nat.succ src) (.var 0))

theorem eta_raw (dom src : Term) (σ : Kernel.Sub) (z : Term) :
    Kernel.Step r
      (Kernel.app (subst σ (etaTerm dom src)) z)
      (Kernel.app (subst σ src) z) := by
  let b := Kernel.app (Kernel.rename Nat.succ src) (.var 0)
  have eq : subst σ (etaTerm dom src) =
      Kernel.lam (subst σ dom) (subst (Kernel.lift 1 σ) b) := by
    simp [etaTerm,b,Kernel.lam,Kernel.sub_node,Kernel.lift_zero,Kernel.plain,Kernel.bindOne]
  rw [eq]
  have p := Kernel.Step.root (r := r)
    (Kernel.Root.beta (subst σ dom) (subst (Kernel.lift 1 σ) b) z)
  rw [Kernel.Model.inst_lift] at p
  conv at p =>
    arg 3
    unfold b
    rw [Kernel.sub_app (Kernel.Model.push σ z),Kernel.Model.push_shift]
  exact p

theorem computes_eta (p : Ready r Γ W) (h : Eval r W a (sort i) d)
    (q : All r W a b j g) (s : SN r (subst σ src))
    (e : Computes r W σ (.lam a (.app (wk t) (.var 0))) (.pi a b) (etaTerm dom src)) :
    Computes r W σ t (.pi a b) src := by
  obtain ⟨v,_,l,_⟩ := id e
  have k := e.mem p l ⟨_,eval_pi h q⟩
  have lv := l.convert (.eta a t)
  have eq := quoted.mpr ((Conv.eta a t).substitute (interp W))
  change meaning W (.lam a (.app (wk t) (.var 0))) = meaning W t at eq
  rw [eq] at k
  refine ⟨_,_,lv,⟨_,eval_pi h q⟩,?_⟩
  change (decode r (pi (meaning W a) (family W b)) _ _ _).mem _ at k ⊢
  rw [decode_pi (lv.good p) (q.is p) (h.good p).ok] at k ⊢
  exact ⟨s,fun z x hx => Candidate.reduce _ (k.2 z x hx) (eta_raw dom src σ x)⟩

end
end Tautic.Dependent.Sem
