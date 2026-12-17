import Tautic.SemanticEnvironment

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

variable {r : Rules} {W V : World} {Γ : Ctx} {τ σ : Sub} {ρ : Ren}
  {a b f t x : Tm} {v u d : Obj} {i j : SortK} {g : Code → Obj → Obj}

def All (r : Rules) (W : World) (a b : Tm) (j : SortK) (g : Code → Obj → Obj) :=
  ∀ y u, Good r (meaning W a) y u → Eval r (shift W (meaning W a) y u) b (sort j) (g y u)

def Body (r : Rules) (W : World) (a b t : Tm) (g : Code → Obj → Obj) :=
  ∀ y u, Good r (meaning W a) y u →
    Eval r (shift W (meaning W a) y u) t (plug (family W b) y) (g y u)

theorem select {P : Code → Obj → Obj → Prop} {A : Code}
    (k : ∀ x u, Good r A x u → ∃ v, P x u v) :
    ∃ g : Code → Obj → Obj, ∀ x u, Good r A x u → P x u (g x u) := by
  refine ⟨fun x u => if h : Good r A x u then choose (k x u h) else box (),?_⟩
  intro x u h
  simp only [dif_pos h]
  exact choose_spec (k x u h)

theorem All.is (q : All r W a b j g) (p : Ready r Γ W) :
    ∀ y, Is y (meaning W a) → Is (plug (family W b) y) (sort j) := by
  intro y h
  obtain ⟨u,l⟩ := Good.exists r h
  have z := ((q y u l).good (p.up l)).ok
  rw [meaning_open] at z
  exact z

theorem All.inst (q : All r W a b j g) (p : Ready r Γ W) (h : Eval r W x (meaning W a) u) :
    Eval r W (inst b x) (sort j) (g (meaning W x) u) := by
  intro V σ k
  have e := k.extend (sub σ x) (h V σ k) (k.denotes x)
  have l := q _ _ (h.good p) _ _ e
  unfold code
  rw [sub_inst,plug_lift]
  exact l

theorem Maps.under (h : Maps r W V τ) (b) :
    Sem.under V (code (liftS τ) b) = family W b := by
  change quoteTm (sub (liftS (interp V)) (sub (liftS τ) b)) = _
  rw [ss]
  apply code_congr
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp_apply,liftS,sub_wk]
    exact quoted.mpr ((quoted.mp ((h.eq i).trans (repr_eq _).symm)).rename _)

theorem eval_pi (h : Eval r W a (sort i) d) (q : All r W a b j g) :
    Eval r W (.pi a b) (sort (piSort i j)) (piVal r (meaning W a) (family W b) d g) := by
  intro V τ k
  change Real r V (pi (code τ a) (code (liftS τ) b)) _ _
  rw [← k.denotes a,← k.under b]
  apply pi_real (h V τ k)
  rw [k.denotes]
  intro Z ρ e y u l
  have m := q y u l _ _ ((k.weaken e).lift l)
  change Real r _ (quoteTm (ren (liftR ρ) (sub (liftS τ) b))) _ _
  have eq : ren (liftR ρ) ∘ liftS τ = liftS (ren ρ ∘ τ) := by
    funext i; cases i <;> simp [liftS,ren,liftR,ren_wk]
  rw [rs,eq]
  exact m

theorem eval_app (p : Ready r Γ W) (h : Eval r W a (sort i) d) (q : All r W a b j g)
    (hf : Eval r W f (meaning W (.pi a b)) v) (hx : Eval r W x (meaning W a) u) :
    Eval r W (.app f x) (meaning W (inst b x))
      (call r (meaning W a) (family W b) (meaning W f) v (meaning W x) u) := by
  intro V τ k
  have z : Real r V (code τ f) (pi (meaning W a) (family W b)) v := hf V τ k
  have l := z.apply (hx V τ k) (h.good p).ok (q.is p)
  rw [k.denotes,k.denotes] at l
  unfold meaning
  rw [code_inst]
  exact l

theorem eval_lam (p : Ready r Γ W) (h : Eval r W a (sort i) d)
    {g'} (q : All r W a b j g') (k : Body r W a b t g) (l : Is (meaning W (.lam a t)) (meaning W (.pi a b))) :
    Eval r W (.lam a t) (meaning W (.pi a b))
      (close r (meaning W a) (family W b) (meaning W (.lam a t)) g) := by
  intro V τ m
  rw [← m.denotes (.lam a t)]
  apply close_real (h.good p).ok (q.is p) (by rw [m.denotes]; exact l)
  intro Z ρ e y u z
  have w := z.good
  have eq := (m.weaken e).extend (reprTm y) (by rw [repr_eq]; exact z) (by rw [repr_eq])
  have s := k _ _ w Z _ eq
  have red : app (move ρ (code τ (.lam a t))) y = code (push (ren ρ ∘ τ) (reprTm y)) t := by
    conv => lhs; arg 2; rw [← repr_eq y]
    change quoteTm (.app (ren ρ (sub τ (.lam a t))) _) = _
    rw [rs]
    apply quoted.mpr
    rw [sub, ← plug_lift]
    exact .beta _ _ _
  rw [red]
  exact s

theorem eval_sort (r W i) : Eval r W (.sort i) (sort (next i)) (sortVal r i) :=
  fun _ _ _ => sort_real _ _ _

theorem select_all (p : Ready r Γ W)
    (k : ∀ {V}, Ready r (a :: Γ) V → ∃ v, Eval r V b (sort j) v) : ∃ g, All r W a b j g :=
  select (P := fun x u v => Eval r (shift W (meaning W a) x u) b (sort j) v)
    (fun _ _ h => k (p.up h))

theorem select_body (p : Ready r Γ W)
    (k : ∀ {V}, Ready r (a :: Γ) V → ∃ v, Eval r V t (meaning V b) v) : ∃ g, Body r W a b t g := by
  apply select (P := fun x u v =>
    Eval r (shift W (meaning W a) x u) t (plug (family W b) x) v)
  intro x u h
  rw [← meaning_open W (meaning W a) x u b]
  exact k (p.up h)

theorem evaluate (h : Full Γ t a) (p : Ready r Γ W) : ∃ v, Eval r W t (meaning W a) v := by
  induction h generalizing W with
  | sort => exact ⟨_,eval_sort _ _ _⟩
  | @var _ i _ e =>
    rw [meaning,← p.typed e]
    exact ⟨_,fun _ _ k => k.real i⟩
  | @pi _ a b i j _ _ ha hb =>
    obtain ⟨_,h⟩ := ha p
    obtain ⟨_,k⟩ := select_all (a := a) (b := b) (j := j) p hb
    exact ⟨_,eval_pi (i := i) h k⟩
  | @lam _ a b t i j A B T ha hb ht =>
    obtain ⟨_,h⟩ := ha p
    obtain ⟨_,k⟩ := select_all (a := a) (b := b) (j := j) p hb
    obtain ⟨_,l⟩ := select_body p ht
    exact ⟨_,eval_lam (i := i) p h k l (fundamental (.lam A B T) p.env)⟩
  | @app _ a b f x i j _ _ _ _ ha hb hf hx =>
    obtain ⟨_,h⟩ := ha p
    obtain ⟨_,k⟩ := select_all (a := a) (b := b) (j := j) p hb
    obtain ⟨_,l⟩ := hf p
    obtain ⟨_,m⟩ := hx p
    exact ⟨_,eval_app (i := i) p h k l m⟩
  | @eta _ a b t _ i j _ A B T _ ha hb ht =>
    obtain ⟨_,h⟩ := ha p
    obtain ⟨_,k⟩ := select_all (a := a) (b := b) (j := j) p hb
    obtain ⟨_,l⟩ := select_body p ht
    have z := eval_lam (i := i) p h k l (fundamental (.lam A B T) p.env)
    exact ⟨_,z.convert (.eta a t)⟩
  | lift _ e ih =>
    obtain ⟨_,k⟩ := ih p
    exact ⟨_,fun _ _ m => (k _ _ m).raise e⟩
  | conv _ _ e ih _ =>
    have eq := quoted.mpr (e.substitute (interp W))
    unfold meaning code
    rw [← eq]
    exact ih p

end
end Tautic.Dependent.Sem
