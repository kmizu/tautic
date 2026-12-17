import Tautic.KernelScope

/- Realizers are raw kernel terms. Semantic parameters may include all
   candidates, independently of the number of syntactic inhabitants. -/
namespace Tautic.Kernel.Model
open Term

variable {r : Rules}

def push (σ : Sub) (x : Term) : Sub
  | 0 => x
  | i+1 => σ i

theorem inst_lift (b : Term) (σ : Sub) (x : Term) :
    inst (subst (lift 1 σ) b) x = subst (push σ x) b := by
  unfold inst
  rw [ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have h : lift 1 σ (i+1) = rename (· + 1) (σ i) := by simp [lift]
    rw [Function.comp_apply,h]
    exact replace_shift [x] _

theorem push_shift (t : Term) (σ : Sub) (x : Term) :
    subst (push σ x) (rename Nat.succ t) = subst σ t := by
  rw [sr]; rfl

universe v w

structure Ctx.{i} (r : Rules) where
  terms : List Term
  World : Type i
  valid : World → Sub → Prop
  seed : ∃ ρ σ, valid ρ σ

structure Ty.{i,j} (Γ : Ctx.{i} r) where
  raw : Term
  Val : Γ.World → Type j
  rel : ∀ ρ, Val ρ → Candidate r
  point : ∀ ρ, Val ρ

variable {Γ : Ctx r}

abbrev Elem (A : Ty Γ) := ∀ ρ : Γ.World, A.Val ρ

def empty (r : Rules) : Ctx r :=
  ⟨[], Unit, fun _ σ => σ = var, ⟨(),var,rfl⟩⟩

def extend (A : Ty Γ) : Ctx r where
  terms := A.raw :: Γ.terms
  World := Σ ρ, A.Val ρ
  valid := fun w σ => Γ.valid w.1 (σ ∘ Nat.succ) ∧ (A.rel w.1 w.2).mem (σ 0)
  seed := by
    obtain ⟨ρ,σ,h⟩ := Γ.seed
    exact ⟨⟨ρ,A.point ρ⟩,push σ (var 0), h,(A.rel _ _).variable_mem 0⟩

def weak (A : Ty Γ) (B : Ty Γ) : Ty (extend A) where
  raw := rename Nat.succ B.raw
  Val := fun ρ => B.Val ρ.1
  rel := fun ρ => B.rel ρ.1
  point := fun ρ => B.point ρ.1

def specialize (A : Ty Γ) (B : Ty (extend A)) (x : Term) (u : Elem A) : Ty Γ where
  raw := inst B.raw x
  Val := fun ρ => B.Val ⟨ρ,u ρ⟩
  rel := fun ρ => B.rel ⟨ρ,u ρ⟩
  point := fun ρ => B.point ⟨ρ,u ρ⟩

def prop (Γ : Ctx r) : Ty Γ where
  raw := sort .prop
  Val _ := Candidate r
  rel _ _ := .top r
  point _ := .top r

def el (p : Term) (v : Elem (prop Γ)) : Ty Γ where
  raw := p
  Val _ := Unit
  rel ρ _ := v ρ
  point _ := ()

def arrow (A B : Candidate r) : Candidate r := A.product (fun _ _ => B) (by intros; rfl)

def prod (A : Ty Γ) (B : Ty (extend A)) : Ty Γ where
  raw := pi A.raw B.raw
  Val ρ := ∀ u : A.Val ρ, B.Val ⟨ρ,u⟩
  rel ρ f := .inter fun u : A.Val ρ => arrow (A.rel ρ u) (B.rel ⟨ρ,u⟩ (f u))
  point ρ u := B.point ⟨ρ,u⟩

def all (A : Ty Γ) (b : Elem (prop (extend A))) : Elem (prop Γ) :=
  fun ρ => Candidate.inter fun u : A.Val ρ =>
    arrow (A.rel ρ u) (b ⟨ρ,u⟩)

def proofVal (p : Term) (v : Elem (prop Γ)) : Elem (el p v) := fun _ => ()

def Realizes (t : Term) (A : Ty Γ) (u : Elem A) :=
  ∀ (ρ : Γ.World) (σ : Sub), Γ.valid ρ σ → (A.rel ρ (u ρ)).mem (subst σ t)

def Normal (Γ : Ctx r) (t : Term) :=
  ∀ (ρ : Γ.World) (σ : Sub), Γ.valid ρ σ → SN r (subst σ t)

variable {A : Ty Γ} {t x : Term} {u : Elem A}

theorem Realizes.normal (h : Realizes t A u) : Normal Γ t :=
  fun ρ σ w => (A.rel _ _).sn (h ρ σ w)

theorem Normal.sn (h : Normal Γ t) (ok : Stable r) : SN r t := by
  obtain ⟨ρ,σ,w⟩ := Γ.seed
  exact sn_of_sub ok σ (h ρ σ w)

theorem Normal.under (ok : Stable r) (A : Ty Γ) (h : Normal (extend A) t)
    (ρ σ) (w : Γ.valid ρ σ) : SN r (subst (lift 1 σ) t) := by
  apply sn_of_sub ok (replace [var 0])
  change SN r (inst (subst (lift 1 σ) t) (var 0))
  rw [inst_lift]
  exact h ⟨ρ,A.point ρ⟩ (push σ (var 0)) ⟨w,(A.rel _ _).variable_mem 0⟩

theorem Normal.pi (ok : Stable r) (ha : Normal Γ A.raw)
    (hb : Normal (extend A) t) : Normal Γ (pi A.raw t) := by
  intro ρ σ w
  have h : subst σ (Kernel.pi A.raw t) =
      Kernel.pi (subst σ A.raw) (subst (lift 1 σ) t) := by
    simp [Kernel.pi,sub_node,plain,bindOne,lift_zero]
  rw [h]
  exact pi_sn (ha ρ σ w) (hb.under ok A ρ σ w)

theorem Realizes.here (A : Ty Γ) :
    Realizes (var 0) (weak A A) (fun ρ => ρ.2) :=
  fun _ _ w => w.2

theorem Realizes.weaken (B : Ty Γ) (h : Realizes t A u) :
    Realizes (rename Nat.succ t) (weak B A) (fun ρ => u ρ.1) := by
  intro ρ σ w
  rw [sr]
  exact h ρ.1 _ w.1

theorem Realizes.lam (ok : Stable r) {B : Ty (extend A)} {v : Elem B}
    (ha : Normal Γ A.raw) (hb : Realizes t B v) :
    Realizes (Kernel.lam A.raw t) (prod A B) (fun ρ y => v ⟨ρ,y⟩) := by
  intro ρ σ w
  have h : subst σ (Kernel.lam A.raw t) =
      Kernel.lam (subst σ A.raw) (subst (lift 1 σ) t) := by
    simp [Kernel.lam,sub_node,plain,bindOne,lift_zero]
  rw [h]
  refine ⟨lam_sn (ha ρ σ w) (hb.normal.under ok A ρ σ w),?_⟩
  intro y arg p
  apply (B.rel ⟨ρ,y⟩ _).beta ok (ha ρ σ w) ((A.rel ρ y).sn p)
  rw [inst_lift]
  exact hb ⟨ρ,y⟩ (push σ arg) ⟨w,p⟩

theorem Realizes.app {B : Ty (extend A)} {f : Elem (prod A B)}
    (hf : Realizes t (prod A B) f) (hx : Realizes x A u) :
    Realizes (Kernel.app t x) (specialize A B x u) (fun ρ => f ρ (u ρ)) := by
  intro ρ σ w
  rw [sub_app]
  exact (hf ρ σ w).2 (u ρ) _ (hx ρ σ w)

theorem Realizes.zeta (ok : Stable r) {B : Ty (extend A)} {v : Elem B}
    (ha : Normal Γ A.raw) (hx : Realizes x A u) (hb : Realizes t B v) :
    Realizes (letE A.raw x t) (specialize A B x u) (fun ρ => v ⟨ρ,u ρ⟩) := by
  intro ρ σ w
  have h : subst σ (letE A.raw x t) =
      letE (subst σ A.raw) (subst σ x) (subst (lift 1 σ) t) := by
    simp [letE,sub_node,plain,bindOne,lift_zero]
  rw [h]
  apply (B.rel _ _).zeta ok (ha ρ σ w) (hx.normal ρ σ w)
  rw [inst_lift]
  exact hb ⟨ρ,u ρ⟩ (push σ (subst σ x)) ⟨w,hx ρ σ w⟩

end Tautic.Kernel.Model
