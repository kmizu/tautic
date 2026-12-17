import Tautic.SemanticLambda

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

variable {r : Rules} {W V Z : World} {Γ : Ctx} {τ σ : Sub} {ρ : Ren}
  {a b t : Tm} {x y d : Code} {v u : Obj} {i j : SortK}

structure Ready (r : Rules) (Γ : Ctx) (W : World) : Prop where
  good : ∀ i, Good r (W i).a (W i).x (W i).v
  typed : ∀ {i a}, Has Γ i a → (W i).a = code (interp W) a

structure Maps (r : Rules) (W V : World) (τ : Sub) : Prop where
  eq : ∀ i, code (interp V) (τ i) = (W i).x
  real : ∀ i, Real r V (quoteTm (τ i)) (W i).a (W i).v

def Eval (r : Rules) (W : World) (t : Tm) (a : Code) (v : Obj) :=
  ∀ V τ, Maps r W V τ → Real r V (code τ t) a v

abbrev TypeOf (r : Rules) (W : World) (t : Tm) (v : Obj) :=
  ∃ i, Eval r W t (sort i) v

abbrev meaning (W : World) (t : Tm) := code (interp W) t
abbrev family (W : World) (b : Tm) := code (liftS (interp W)) b

theorem code_congr (h : ∀ i, quoteTm (σ i) = quoteTm (τ i)) (t) :
    code σ t = code τ t := by
  have k {σ τ : Sub} (l : ∀ i, quoteTm (σ i) = quoteTm (τ i)) :
      ∀ i, quoteTm (liftS σ i) = quoteTm (liftS τ i) := by
    intro i
    cases i with
    | zero => rfl
    | succ i => exact quoted.mpr ((quoted.mp (l i)).rename _)
  have congrArg₂ (f : Code → Code → Code) {x y z w : Code} (e : x = z) (l : y = w) : f x y = f z w := by rw [e,l]
  induction t generalizing σ τ with
  | var => exact h _
  | sort => rfl
  | lam a b _ j =>
    rw [code_lam,code_lam,j (k h)]
  | pi a b i j => exact congrArg₂ pi (i h) (j (k h))
  | app a b i j => exact congrArg₂ app (i h) (j h)

theorem code_id (t) : code Tm.var t = quoteTm t := by rw [code,sub_id]

theorem meaning_var (W i) : meaning W (.var i) = (W i).x := repr_eq _

theorem meaning_open (W a x u b) :
    meaning (shift W a x u) b = plug (family W b) x := shift_denote W a x u (quoteTm b)

theorem meaning_wk (W a x u b) : meaning (shift W a x u) (wk b) = meaning W b := by
  unfold meaning code wk
  rw [sr]
  rfl

theorem Ready.up (p : Ready r Γ W) (q : Good r (meaning W a) x u) :
    Ready r (a :: Γ) (shift W (meaning W a) x u) := by
  constructor
  · intro i
    cases i with
    | zero => exact q
    | succ i => exact p.good i
  · intro i b h
    cases h with
    | here => exact (meaning_wk _ _ _ _ _).symm
    | there h => exact (p.typed h).trans (meaning_wk _ _ _ _ _).symm

theorem Ready.env (p : Ready r Γ W) : Env Γ (interp W) := by
  intro i a h
  rw [← p.typed h,show quoteTm (interp W i) = (W i).x from repr_eq _]
  exact (p.good i).ok

theorem Ready.identity (p : Ready r Γ W) : Maps r W W Tm.var := by
  refine ⟨fun i => repr_eq _,?_⟩
  intro i
  apply reflect
  refine ⟨?_,?_⟩
  · change Good r _ (denote W (var i)) _
    rw [denote_var]
    exact p.good i
  · intro V ρ h
    rw [← h i]
    exact .var V (ρ i)

theorem Maps.denotes (h : Maps r W V τ) (t) : denote V (code τ t) = meaning W t := by
  change quoteTm (sub (interp V) (sub τ t)) = _
  rw [ss]
  exact code_congr (fun i => (h.eq i).trans (repr_eq _).symm) t

theorem Maps.weaken (p : Maps r W V τ) (h : Preserves V Z ρ) :
    Maps r W Z (ren ρ ∘ τ) := by
  constructor
  · intro i
    exact (h.denote_eq (quoteTm (τ i))).trans (p.eq i)
  · intro i
    exact (p.real i).weaken h

theorem Maps.extend (p : Maps r W V τ) (t : Tm)
    (h : Real r V (quoteTm t) d v) (e : denote V (quoteTm t) = x) :
    Maps r (shift W d x v) V (push τ t) := by
  constructor
  · intro i; cases i with
    | zero => exact e
    | succ i => exact p.eq i
  · intro i; cases i with
    | zero => exact h
    | succ i => exact p.real i

theorem Maps.lift (p : Maps r W V τ) (q : Good r d x v) :
    Maps r (shift W d x v) (shift V d x v) (liftS τ) := by
  have e := (p.weaken (Preserves.succ V d x v)).extend (.var 0) (reflect (Neutral.fresh _ q))
    (denote_var _ 0)
  have eq : push (ren Nat.succ ∘ τ) (.var 0) = liftS τ := by funext i; cases i <;> rfl
  rw [eq] at e
  exact e

theorem Eval.here (h : Eval r W t d v) (p : Ready r Γ W) : Real r W (quoteTm t) d v := by
  simpa only [code_id] using h _ _ p.identity

theorem Eval.good (h : Eval r W t d v) (p : Ready r Γ W) : Good r d (meaning W t) v :=
  (h.here p).good

theorem Eval.unique (p : Ready r Γ W) (h : Eval r W t d v) (k : Eval r W t d u) : v = u :=
  (h.here p).look.unique (k.here p).look

theorem TypeOf.unique (p : Ready r Γ W) (h : TypeOf r W t v) (k : TypeOf r W t u) : v = u := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  have e := (a.here p).look
  have l := (b.here p).look
  rw [target_sort] at e l
  exact e.unique l

theorem Eval.weaken (h : Eval r W t d v) (b x u) :
    Eval r (shift W b x u) (wk t) d v := by
  intro V σ k
  unfold code wk
  rw [sr]
  exact h V (σ ∘ Nat.succ) ⟨fun i => k.eq (i+1),fun i => k.real (i+1)⟩

theorem Eval.convert (h : Eval r W a d v) (c : Conv a b) : Eval r W b d v := by
  intro V τ k
  unfold code
  rw [← quoted.mpr (c.substitute τ)]
  exact h V τ k

end
end Tautic.Dependent.Sem
