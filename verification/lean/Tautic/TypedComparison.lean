import Tautic.TotalComparison

namespace Tautic.Dependent.NbE.Direct
open Tm

-- Simple shapes of normal types. Type families whose instantiation exposes
-- a new arrow require a dependent extension of this judgment.
inductive Shape where
  | base
  | arr (a b : Shape)
  deriving DecidableEq
open Shape

def shape : Tm → Shape
  | pi a b => arr (shape a) (shape b)
  | _ => base

theorem shape_ren (r : Ren) (t : Tm) : shape (ren r t) = shape t := by
  induction t generalizing r <;> simp [shape, ren, *]

abbrev Scope := Nat → Shape
def add (Γ : Scope) (a : Shape) : Scope
  | 0 => a
  | i+1 => Γ i

inductive HasShape : Scope → Tm → Shape → Prop where
  | sortK {Γ s} : HasShape Γ (sort s) base
  | varK {Γ i} : HasShape Γ (var i) (Γ i)
  | piK {Γ a b} : HasShape Γ a base → HasShape (add Γ (shape a)) b base →
      HasShape Γ (pi a b) base
  | lamK {Γ a b B} : HasShape (add Γ (shape a)) b B →
      HasShape Γ (lam a b) (arr (shape a) B)
  | appK {Γ f x A B} : isLambda f = false → HasShape Γ f (arr A B) → HasShape Γ x A →
      HasShape Γ (app f x) B

theorem HasShape.rename {Γ t A} (h : HasShape Γ t A) (r : Ren) (Δ : Scope)
    (ok : ∀ i, Δ (r i) = Γ i) : HasShape Δ (ren r t) A := by
  have lift {Γ Δ : Scope} (r : Ren) (a : Shape) (e : ∀ i, Δ (r i) = Γ i) :
      ∀ i, add Δ a (liftR r i) = add Γ a i := by
    intro i; cases i <;> simp [liftR, add, e]
  induction h generalizing Δ r with
  | sortK => exact .sortK
  | varK => rw [← ok]; exact .varK
  | piK _ _ i j =>
    apply HasShape.piK (i r Δ ok)
    rw [shape_ren]; exact j _ _ (lift r _ ok)
  | @lamK _ a _ _ _ i =>
    rw [ren, ← shape_ren r a]
    apply HasShape.lamK
    rw [shape_ren]; exact i _ _ (lift r _ ok)
  | @appK _ f _ _ _ h _ _ i j =>
    exact .appK (by cases f <;> simp_all [ren, isLambda]) (i r Δ ok) (j r Δ ok)

theorem HasShape.etaArg {Γ t A B} (h : HasShape Γ t (arr A B)) (e : isLambda t = false) :
    HasShape (add Γ A) (app (wk t) (var 0)) B :=
  .appK (by cases t <;> simp_all [wk, ren, isLambda]) (h.rename Nat.succ _ (fun _ => rfl))
    (HasShape.varK (i := 0))

theorem both_true {x : Option Bool} {y : Unit → Option Bool} :
    both x y = some true ↔ x = some true ∧ y () = some true := by
  cases x with
  | none => simp [both]
  | some b => cases b <;> simp [both]

theorem same_shape {v w a b} (ha : Reads v a) (hb : Reads w b) (n : Nat)
    (h : compareValues n v w = some true) : shape a = shape b := by
  induction n generalizing v w a b with
  | zero => contradiction
  | succ n ih =>
    cases ha <;> cases hb <;> simp [compareValues, both_true, shape] at h ⊢
    exact ⟨ih (by assumption) (by assumption) h.1, ih (by assumption) (by assumption) h.2⟩

theorem neutral_unique {v w a b Γ A B} (ha : Reads v a) (hb : Reads w b)
    (ta : HasShape Γ a A) (tb : HasShape Γ b B)
    (na : isLambda a = false) (nb : isLambda b = false)
    (n : Nat) (yes : compareValues n v w = some true) : A = B := by
  induction n generalizing v w a b A B with
  | zero => contradiction
  | succ n ih =>
    cases ta <;> cases tb <;> cases ha <;> cases hb <;>
      simp_all only [isLambda, compareValues, both_true, reduceCtorEq,
        Option.some.injEq, decide_eq_true_eq]
    · rename_i rf rx rg ry
      have h := ih rf rg (by assumption) (by assumption) (by assumption) (by assumption) yes.1
      exact (Shape.arr.inj h).2

theorem short_total {x : Option Bool} {y : Unit → Option Bool}
    (hx : x.isSome) (hy : x = some true → (y ()).isSome) : (both x y).isSome := by
  cases x with
  | none => contradiction
  | some c => cases c <;> simp_all [both]

-- Different neutral heads can have unrelated domains. Only compare their
-- arguments after the head comparison has established equal function shapes.
theorem typed_total {v w a b Γ A B} (ha : Reads v a) (hb : Reads w b)
    (ta : HasShape Γ a A) (tb : HasShape Γ b B)
    (aligned : A = B ∨ (isLambda a = false ∧ isLambda b = false))
    (n : Nat) (depth : cost a + cost b ≤ n) : (compareValues n v w).isSome := by
  induction n generalizing v w Γ a b A B with
  | zero => cases a <;> simp [cost] at depth
  | succ n ih =>
    cases ta <;> cases tb <;> cases ha <;> cases hb <;>
      simp [isLambda] at aligned <;>
      simp only [compareValues, Option.isSome_some] <;>
      simp only [cost] at depth
    case appK.appK.spine.spine =>
      rename_i f x C nf tx tf g y D ng ty tg _ _ rf rx _ _ rg ry
      apply short_total (ih rf rg tf tg (.inr ⟨nf, ng⟩) (by omega))
      intro yes
      have eq := neutral_unique rf rg tf tg nf ng n yes
      exact ih rx ry tx ty (.inl (Shape.arr.inj eq).1) (by omega)
    case piK.piK.prod.prod =>
      rename_i a b ta tb c d tc td _ _ ra rb _ _ rc rd
      apply short_total (ih ra rc ta tc (.inl rfl) (by omega))
      intro yes
      rw [same_shape ra rc n yes] at tb
      exact ih rb rd tb td (.inl rfl) (by omega)
    case lamK.lamK.fn.fn =>
      rename_i a b B tb c d D td _ rb _ rd
      rw [aligned.1] at tb
      exact ih rb rd tb td (.inl aligned.2) (by omega)
    case varK.lamK.free.fn =>
      rename_i i a b B tb _ rb
      have t : HasShape Γ (var i) (arr (shape a) B) := aligned ▸ HasShape.varK
      exact ih (Reads.free i).eta rb (t.etaArg rfl) tb (.inl rfl) (by simp [cost, wk, ren]; omega)
    case lamK.varK.fn.free =>
      rename_i a b B tb i _ rb
      have t : HasShape Γ (var i) (arr (shape a) B) := aligned.symm ▸ HasShape.varK
      exact ih rb (Reads.free i).eta tb (t.etaArg rfl) (.inl rfl) (by simp [cost, wk, ren]; omega)
    case appK.lamK.spine.fn =>
      rename_i f x C nf tx tf a b B tb _ _ rf rx _ rb
      subst A
      exact ih (Reads.spine rf rx).eta rb ((HasShape.appK nf tf tx).etaArg rfl) tb
        (.inl rfl) (by simp only [cost, wk, cost_ren]; omega)
    case lamK.appK.fn.spine =>
      rename_i a b Z tb f x C nf tx tf _ rb _ _ rf rx
      subst B
      exact ih rb (Reads.spine rf rx).eta tb ((HasShape.appK nf tf tx).etaArg rfl)
        (.inl rfl) (by simp only [cost, wk, cost_ren]; omega)

def eraseCtx : Ctx → Scope
  | [] => fun _ => base
  | a :: Γ => add (eraseCtx Γ) (shape a)

theorem erase_lookup {Γ i a} (h : Has Γ i a) : eraseCtx Γ i = shape a := by
  induction h <;> simp [eraseCtx, add, wk, shape_ren, *]

-- Dependent.Typed restricted only at the two rules that can change shape.
inductive Stable : Ctx → Tm → Tm → Prop where
  | universeK {Γ a b} : succK a = some b → Stable Γ (sort a) (sort b)
  | variableK {Γ i a} : Has Γ i a → Stable Γ (var i) a
  | piK {Γ a b i j} : Stable Γ a (sort i) → Stable (a :: Γ) b (sort j) →
      Stable Γ (pi a b) (sort (piSort i j))
  | lamK {Γ a b t i} : Typed Γ a (sort i) → Stable (a :: Γ) t b → Stable Γ (lam a t) (pi a b)
  | appK {Γ a b f x} : Stable Γ f (pi a b) → Stable Γ x a → shape (inst b x) = shape b →
      Stable Γ (app f x) (inst b x)
  | cumulative {Γ t i j} : Stable Γ t (sort i) → leq i j → Stable Γ t (sort j)
  | conversion {Γ t a b i} : Stable Γ t a → Typed Γ b (sort i) → Conv a b → shape a = shape b →
      Stable Γ t b

theorem Stable.typed {Γ t a} (h : Stable Γ t a) : Typed Γ t a := by
  induction h with
  | universeK s => exact .universeK s
  | variableK v => exact .variableK v
  | piK _ _ i j => exact .piK i j
  | lamK d _ i => exact .lamK d i
  | appK _ _ _ i j => exact .appK i j
  | cumulative _ l i => exact .cumulative i l
  | conversion _ d c _ i => exact .conversion i d c

theorem Stable.erase {Γ t a} (h : Stable Γ t a) (nf : Normal t) :
    HasShape (eraseCtx Γ) t (shape a) := by
  induction h with
  | universeK => exact .sortK
  | variableK v => rw [← erase_lookup v]; exact .varK
  | piK _ _ i j => cases nf with | prod x y => exact .piK (i x) (j y)
  | lamK _ _ i => cases nf with | fn _ y => exact .lamK (i y)
  | appK _ _ eq i j =>
    rw [eq]
    cases nf with | spine f x e => exact .appK e (i f) (j x)
  | cumulative _ _ i => exact i nf
  | conversion _ _ _ eq i => rw [← eq]; exact i nf

theorem typed_run_eq {a b x y A Γ} {n m : Nat}
    (ha : (normalize m a).map Subtype.val = some x)
    (hb : (normalize m b).map Subtype.val = some y)
    (tx : Stable Γ x A) (ty : Stable Γ y A)
    (depth : cost x + cost y ≤ n) (bound : n ≤ m) :
    run n m a b = some (convertible m a b) := by
  have ta := tx.erase (normalize_sound ha).2
  have tb := ty.erase (normalize_sound hb).2
  cases ea : eval m Val.free a <;> simp [normalize, ea] at ha
  cases eb : eval m Val.free b <;> simp [normalize, eb] at hb
  rename_i u v
  cases ra : reify m u.val <;> simp [ra] at ha
  cases rb : reify m v.val <;> simp [rb] at hb
  subst x y
  simp only [run, convertible, certify, normalize, ea, eb, ra, rb, bind, pure,
    Option.bind_some, single_some]
  have l := view_reads _ _ _ ra
  have r := view_reads _ _ _ rb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (typed_total l r ta tb (.inl rfl) n depth)
  rw [hc, agree l r n m bound c hc]

-- Both applications have type Prop. Their heads differ, so the actual
-- comparison never attempts eta between the identity function and Prop.
theorem strict_test_counterexample :
    let p := sort .prop
    let Γ := [pi (pi p p) p, pi (sort (.type 0)) p]
    let a := app (var 0) (lam p (var 0))
    let b := app (var 1) p
    Typed Γ a p ∧ Typed Γ b p ∧ compatible a b = false ∧ run 9 16 a b = some false ∧
      run 9 16 a b = some (convertible 16 a b) := by
  dsimp only
  let p := sort .prop
  let Γ := [pi (pi p p) p, pi (sort (.type 0)) p]
  have left : Stable Γ (app (var 0) (lam p (var 0))) p :=
    .appK (a := pi p p) (b := p) (.variableK .here)
      (.lamK (i := .type 0) (.universeK rfl) (.variableK .here)) rfl
  have right : Stable Γ (app (var 1) p) p :=
    .appK (a := sort (.type 0)) (b := p) (.variableK (.there .here)) (.universeK rfl) rfl
  refine ⟨left.typed, right.typed, by simp [compatible], by decide +kernel, ?_⟩
  exact typed_run_eq rfl rfl left right (by decide) (by decide)

end Tautic.Dependent.NbE.Direct
