import Tautic.TypedComparison

namespace Tautic.Dependent.NbE.Direct
open Tm Shape

-- A scope assigns each neutral variable its shape at the uses being
-- compared. A dependent function may have a different result shape at a
-- different instantiation. Types still come from the original context.
structure InstanceAt (Γ : Ctx) (Δ : Scope) (t A : Tm) (s : Shape) : Prop where
  typed : Typed Γ t A
  erased : HasShape Δ t s

theorem InstanceAt.variable {Γ i A} (Δ : Scope) (h : Has Γ i A) :
    InstanceAt Γ Δ (var i) A (Δ i) := ⟨.variableK h, .varK⟩

theorem InstanceAt.apply {Γ Δ f x A B s t}
    (hf : InstanceAt Γ Δ f (pi A B) (arr s t))
    (hx : InstanceAt Γ Δ x A s) (neutral : isLambda f = false) :
    InstanceAt Γ Δ (app f x) (inst B x) t :=
  ⟨.appK hf.typed hx.typed, .appK neutral hf.erased hx.erased⟩

-- Specialize the head's result at the argument, even if B is just #0.
theorem specialize {Γ A x}
    (hx : Stable Γ x A) (nx : Normal x) (B : Tm) :
    let Δ := add (eraseCtx Γ) (arr (shape A) (shape (inst B x)))
    InstanceAt (pi A B :: Γ) Δ (app (var 0) (wk x)) (wk (inst B x)) (shape (inst B x)) := by
  intro Δ
  rw [show wk (inst B x) = _ from ren_inst B x Nat.succ]
  have arg : InstanceAt (pi A B :: Γ) Δ (wk x) (wk A) (shape A) :=
    ⟨weakening hx.typed _, (hx.erase nx).rename Nat.succ _ (fun _ => rfl)⟩
  exact InstanceAt.apply (InstanceAt.variable Δ (Has.here (a := pi A B))) arg rfl

theorem instance_agree {Γ Δ x y A s v w n m}
    (tx : InstanceAt Γ Δ x A s) (ty : InstanceAt Γ Δ y A s)
    (hx : Reads v x) (hy : Reads w y)
    (depth : cost x + cost y ≤ n) (bound : n ≤ m) :
    compareValues n v w = some (compareNF m x y).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (typed_total hx hy tx.erased ty.erased (.inl rfl) n depth)
  rw [hc, agree hx hy n m bound c hc]

-- Any arrow inserted at the type variable now admits comparison against
-- a lambda. Neither argument compatibility nor a successful run is assumed.
theorem instantiated_arrow {Γ i a b v w y n m}
    (hx : Stable Γ (pi a b) (sort i)) (nx : Normal (pi a b))
    (hy : InstanceAt (pi (sort i) (var 0) :: Γ)
      (add (eraseCtx Γ) (arr base (shape (pi a b)))) y (wk (pi a b)) (shape (pi a b)))
    (l : Reads v (app (var 0) (wk (pi a b)))) (r : Reads w y)
    (depth : cost (app (var 0) (wk (pi a b))) + cost y ≤ n) (bound : n ≤ m) :
    compareValues n v w = some (compareNF m (app (var 0) (wk (pi a b))) y).isSome :=
  instance_agree (specialize hx nx (var 0)) hy l r depth bound

theorem InstanceAt.eta {Γ Δ f a b i}
    (hf : InstanceAt Γ Δ f (pi a b) (shape (pi a b)))
    (ha : Typed Γ a (sort i)) (nf : isLambda f = false) :
    InstanceAt Γ Δ (lam a (app (wk f) (var 0))) (pi a b) (shape (pi a b)) := by
  refine ⟨.lamK ha ?_, .lamK (hf.erased.etaArg nf)⟩
  have h : inst (ren (liftR Nat.succ) b) (var 0) = b := by
    unfold inst; rw [sr]
    have id : single (var 0) ∘ liftR Nat.succ = var := by funext j; cases j <;> rfl
    rw [id, sub_id]
  rw [← h]
  exact .appK (weakening hf.typed a) (.variableK .here)

theorem type_argument_eta {Γ i j a b v w n m}
    (hx : Stable Γ (pi a b) (sort i)) (nx : Normal (pi a b))
    (ha : Typed Γ a (sort j))
    (l : Reads v (app (var 0) (wk (pi a b))))
    (r : Reads w (lam (wk a) (app (wk (app (var 0) (wk (pi a b)))) (var 0))))
    (depth : cost (app (var 0) (wk (pi a b))) +
      cost (lam (wk a) (app (wk (app (var 0) (wk (pi a b)))) (var 0))) ≤ n)
    (bound : n ≤ m) :
    compareValues n v w = some (compareNF m (app (var 0) (wk (pi a b)))
      (lam (wk a) (app (wk (app (var 0) (wk (pi a b)))) (var 0)))).isSome := by
  have h := specialize hx nx (var 0)
  have e : shape (pi a b) = shape (wk (pi a b)) := (shape_ren _ _).symm
  change InstanceAt _ _ _ (wk (pi a b)) (shape (pi a b)) at h
  rw [e] at h
  have t := h.eta (a := wk a) (b := ren (liftR Nat.succ) b) (i := j) (weakening ha _) rfl
  exact instance_agree h t l r depth bound

theorem height_cost (t : Tm) : height t ≤ cost t := by
  induction t <;> simp only [height, cost] <;> omega

-- In the specific eta case the common Boolean is true.
theorem eta_accepts {Γ Δ f a b v w n m i}
    (hf : InstanceAt Γ Δ f (pi a b) (shape (pi a b)))
    (ha : Typed Γ a (sort i)) (nf : isLambda f = false)
    (l : Reads v f) (r : Reads w (lam a (app (wk f) (var 0))))
    (depth : cost f + cost (lam a (app (wk f) (var 0))) ≤ n) (bound : n ≤ m) :
    compareValues n v w = some true := by
  rw [instance_agree hf (hf.eta ha nf) l r depth bound]
  cases m with
  | zero => simp [cost] at depth; omega
  | succ m =>
    have h := compare_self (app (wk f) (var 0)) m (by
      have le := height_cost (app (wk f) (var 0))
      simp only [cost] at depth le
      omega)
    have arrow := hf.erased
    cases f <;> simp only [isLambda, reduceCtorEq] at nf <;>
      simp only [compareNF, bind, pure, single_some, Option.some.injEq] <;> first | exact h | cases arrow

end Tautic.Dependent.NbE.Direct
