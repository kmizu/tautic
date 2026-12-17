import Tautic.KernelStagedRecursion

namespace Tautic.Kernel.Stage
open Term

variable {r : Rules} {d : DataSpec} {x y z t h b : Term} {xs ys : Terms} {k : Nat}

variable {ι : Type}

-- An index can also package parameter values and the interpretations of
-- type arguments. The scrutinee belongs to its particular fiber.
structure Motive (r : Rules) (d : DataSpec) (ι : Type) where
  fiber : ι → Candidate r
  data : ∀ i x, (fiber i).mem x → Data r d x
  result : ι → Term → Candidate r
  stable : ∀ i x y, (fiber i).mem x → Steps r x y → result i x = result i y

variable (P : Motive r d ι)

def Motive.domain (i : ι) :=
  (P.fiber i).product (fun x _ => P.result i x)
    (fun p s => P.stable i _ _ p (.tail .refl s))

abbrev Motive.Arg := Σ i : ι, {u // (P.fiber i).mem u}

def Motive.calls (b : Term) : Telescope r d P.Arg where
  slot _ := 0
  code _ := b
  pos _ := 0
  args a := [a.2.val]
  guard a := a.2.val
  result a := P.result a.1 a.2.val
  sn a := by simpa using (P.fiber a.1).sn a.2.property
  sel _ := rfl
  good a := P.data _ _ a.2.property
  stable := by
    rintro ⟨i,x,h⟩ ys e
    cases ys with
    | nil => cases e
    | cons y ys =>
      cases e with
      | cons s a =>
        cases ys with
        | cons => cases a
        | nil => exact ⟨⟨i,y,(P.fiber i).steps h s⟩,rfl,rfl,rfl,(P.stable i x y h s).symm⟩

def Motive.Rec (U : Bound r d) (f : Term) :=
  ∀ i x, (P.fiber i).mem x → Below U x → (P.result i x).mem (app f x)

def Motive.Check (b : Term) :=
  ∀ (U : Bound r d) (σ : Sub), P.Rec U (σ 0) → ∀ i x, (P.fiber i).mem x →
    Next U x → (P.result i x).mem (subst (Model.push σ x) b)

theorem Motive.realize (ok : Stable r) {a ty : Term} (sa : SN r a) (cl : inScope 0 a) (st : SN r ty)
    (p : P.Check b) (i : ι) : (P.domain i).mem (fix 0 ty (lam a b)) := by
  have h : Body (P.calls (lam a b)) := by
    rintro U σ imp ⟨j,y,hy⟩ q
    change (P.result j y).mem (app (subst σ (lam a b)) y)
    have eq : subst σ (lam a b) = lam (subst σ a) (subst (lift 1 σ) b) := by
      simp [lam,sub_node,plain,bindOne,lift_zero]
    rw [eq]
    apply (P.result j y).beta ok _ ((P.fiber j).sn hy)
    · rw [Model.inst_lift]
      exact p U σ (fun k v hv hv' => imp ⟨k,v,hv⟩ hv') j y hy q
    · rwa [sub_closed cl]
  exact fun x hx => single ok h st (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ⟨i,x,hx⟩

end Tautic.Kernel.Stage
