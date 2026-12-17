import Tautic.KernelEmbedding

/- A syntactic impredicative subsystem, using exactly the de Bruijn indices,
   typing context and raw expressions of Dependent.Typed. No candidate,
   normalization, conversion oracle or evaluation premise in Derives. -/
namespace Tautic.Kernel.SystemF
open Tautic.Dependent Embed

abbrev prop := Tm.sort .prop

inductive Shape : Tm → Prop where
  | atom (i) : Shape (.var i)
  | arrow {a b} : Shape a → Shape b → Shape (.pi a b)
  | all {b} : Shape b → Shape (.pi prop b)

def Formula (Γ : Ctx) (a : Tm) := Shape a ∧ Typed Γ a prop

inductive Derives : Ctx → Tm → Tm → Prop where
  | hyp {Γ i a} : Has Γ i a → Formula Γ a → Derives Γ (.var i) a
  | intro {Γ a b t} : Formula Γ a → Derives (a::Γ) t (wk b) →
      Derives Γ (.lam a t) (.pi a (wk b))
  | elim {Γ a b f x} : Formula Γ a → Derives Γ f (.pi a (wk b)) → Derives Γ x a →
      Derives Γ (.app f x) b
  | gen {Γ t b} : Derives (prop::Γ) t b → Derives Γ (.lam prop t) (.pi prop b)
  | spec {Γ t b p} : Shape b → Derives Γ t (.pi prop b) → Formula Γ p →
      Derives Γ (.app t p) (Dependent.inst b p)

variable {Γ : Ctx} {t a b : Tm} {r : Rules}

theorem Derives.typed (h : Derives Γ t a) : Typed Γ t a := by
  induction h with
  | hyp hi _ => exact .variableK hi
  | intro ha _ ih => exact .lamK ha.2 ih
  | @elim _ a b f x _ _ _ ih jh =>
    have h := Typed.appK ih jh
    rw [cancel] at h
    exact h
  | gen _ ih => exact .lamK (.universeK (a := .prop) (b := .type 0) rfl) ih
  | spec _ _ hp ih => exact .appK ih hp.2

abbrev Val (r : Rules) := Nat → Candidate r

def cons {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i+1 => ρ i

def isProp : Tm → Bool
  | .sort .prop => true
  | _ => false

def denote (ρ : Val r) : Tm → Candidate r
  | .var i => ρ i
  | .pi a b =>
    if isProp a then Candidate.inter fun c : Candidate r =>
      Model.arrow (.top r) (denote (cons c ρ) b)
    else Model.arrow (denote ρ a) (denote (cons (.top r) ρ) b)
  | _ => .top r

theorem Shape.not_sort (h : Shape a) : isProp a = false := by cases h <;> rfl

theorem Shape.renamed (h : Shape a) (f) : Shape (ren f a) := by
  induction h generalizing f with
  | atom => exact .atom _
  | arrow _ _ ih jh => exact .arrow (ih _) (jh _)
  | all _ ih => exact .all (ih _)

theorem isProp_ren (a : Tm) (f) : isProp (ren f a) = isProp a := by
  cases a <;> rfl

theorem den_ren (a : Tm) {ρ δ : Val r} {f} (eq : ∀ i, δ (f i) = ρ i) :
    denote δ (ren f a) = denote ρ a := by
  induction a generalizing f ρ δ with
  | var => exact eq _
  | pi a b ih jh =>
    have e (c) : denote (cons c δ) (ren (liftR f) b) = denote (cons c ρ) b := by
      apply jh
      intro i; cases i with
      | zero => rfl
      | succ i => exact eq i
    simp [ren,denote,isProp_ren,e,ih eq]
  | _ => rfl

theorem den_wk (a : Tm) (ρ : Val r) (c : Candidate r) :
    denote (cons c ρ) (wk a) = denote ρ a := den_ren _ (fun _ => rfl)

theorem den_sub (ha : Shape a) (ρ : Val r) (σ : Dependent.Sub) (hs : ∀ i, Shape (σ i)) :
    Shape (sub σ a) ∧ denote ρ (sub σ a) = denote (fun i => denote ρ (σ i)) a := by
  induction ha generalizing ρ σ with
  | atom i => exact ⟨hs i,rfl⟩
  | @arrow a b ha _ ih jh =>
    have p := ih ρ σ hs
    have q := jh (cons (.top r) ρ) (liftS σ) (by
      intro i; cases i with
      | zero => exact .atom 0
      | succ i => exact (hs i).renamed _)
    refine ⟨.arrow p.1 q.1,?_⟩
    have e (c : Candidate r) :
        (fun i => denote (cons c ρ) (liftS σ i)) = cons c (fun i => denote ρ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ i => exact den_wk (σ i) ρ c
    simp [sub,denote,ha.not_sort,p.1.not_sort,p.2,q.2,e]
  | @all b _ ih =>
    have q (c : Candidate r) := ih (cons c ρ) (liftS σ) (by
      intro i; cases i with
      | zero => exact .atom 0
      | succ i => exact (hs i).renamed _)
    refine ⟨.all (q (.top r)).1,?_⟩
    have e (c : Candidate r) :
        (fun i => denote (cons c ρ) (liftS σ i)) = cons c (fun i => denote ρ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ i => exact den_wk (σ i) ρ c
    simp only [sub,denote,isProp,↓reduceIte,fun c => (q c).2,e]

theorem den_inst (hb : Shape b) (ha : Shape a) (ρ : Val r) :
    denote ρ (Dependent.inst b a) = denote (cons (denote ρ a) ρ) b := by
  have v : ∀ i, Shape (single a i) := by
    intro i; cases i with
    | zero => exact ha
    | succ i => exact .atom i
  rw [Dependent.inst,(den_sub hb ρ _ v).2]
  congr 1
  funext i; cases i <;> rfl

theorem sub_lam (σ : Kernel.Sub) (a b : Term) :
    subst σ (lam a b) = lam (subst σ a) (subst (lift 1 σ) b) := by
  simp [lam,sub_node,lift_zero,plain,bindOne]

theorem sub_pi (σ : Kernel.Sub) (a b : Term) :
    subst σ (pi a b) = pi (subst σ a) (subst (lift 1 σ) b) := by
  simp [pi,sub_node,lift_zero,plain,bindOne]

theorem push_sn {σ : Kernel.Sub} (h : ∀ i, SN r (σ i)) {x} (p : SN r x) :
    ∀ i, SN r (Model.push σ x i) := by
  intro i; cases i with
  | zero => exact p
  | succ i => exact h i

theorem under_sn (ok : Stable r) {σ : Kernel.Sub} {z : Term}
    (h : SN r (subst (Model.push σ (.var 0)) z)) :
    SN r (subst (lift 1 σ) z) := by
  apply sn_of_sub ok (replace [.var 0])
  change SN r (Kernel.inst _ _)
  rw [Model.inst_lift]; exact h

theorem prop_sn (σ : Kernel.Sub) : SN r (subst σ (raw prop)) :=
  passive_sn (h := .sort .prop) (cs := []) trivial (by simp)

theorem Shape.sn (ok : Stable r) (h : Shape a) {σ : Kernel.Sub} (hs : ∀ i, SN r (σ i)) :
    SN r (subst σ (raw a)) := by
  induction h generalizing σ with
  | atom i => exact hs i
  | arrow _ _ ih jh =>
    rw [raw,sub_pi]
    exact pi_sn (ih hs) (under_sn ok (jh (push_sn hs (var_sn 0))))
  | all _ ih =>
    rw [raw,sub_pi]
    exact pi_sn (prop_sn _) (under_sn ok (ih (push_sn hs (var_sn 0))))

structure Fits (Γ : Ctx) (ρ : Val r) (σ : Kernel.Sub) : Prop where
  sn : ∀ i, SN r (σ i)
  lookup : ∀ {i a}, Has Γ i a → (denote ρ a).mem (σ i)

theorem Fits.extend {ρ : Val r} {σ} (w : Fits Γ ρ σ) (c : Candidate r)
    {x : Term} (p : (denote ρ a).mem x) : Fits (a::Γ) (cons c ρ) (Model.push σ x) := by
  refine ⟨push_sn w.sn ((denote ρ a).sn p),?_⟩
  intro i b h
  cases h with
  | here => rw [den_wk]; exact p
  | there h => rw [den_wk]; exact w.lookup h

theorem fundamental (ok : Stable r) (h : Derives Γ t a) {ρ : Val r} {σ} (w : Fits Γ ρ σ) :
    (denote ρ a).mem (subst σ (raw t)) := by
  induction h generalizing σ ρ with
  | hyp hi _ => exact w.lookup hi
  | @intro Γ a b t p _ ih =>
    simp only [denote,p.1.not_sort,Bool.false_eq_true,↓reduceIte,den_wk,raw,sub_lam]
    intro x hx
    apply (denote ρ b).beta ok (p.1.sn ok w.sn) ((denote ρ a).sn hx)
    rw [Model.inst_lift]
    have ht := ih (w.extend (.top r) hx)
    rw [den_wk] at ht
    exact ht
  | elim p _ _ ih jh =>
    have hf := ih w
    simp only [denote,p.1.not_sort,Bool.false_eq_true,↓reduceIte,den_wk] at hf
    rw [raw,sub_app]
    exact hf _ (jh w)
  | @gen Γ t b _ ih =>
    rw [raw,sub_lam]
    have inst (c : Candidate r) (x) (hx : SN r x) :
        (denote (cons c ρ) b).mem (Kernel.inst (subst (lift 1 σ) (raw t)) x) := by
      rw [Model.inst_lift]
      exact ih (w.extend (a := prop) c hx)
    refine ⟨lam_sn (prop_sn _) ?_,?_⟩
    · exact sn_of_sub ok (replace [.var 0])
        ((denote _ b).sn (inst (.top r) _ (var_sn 0)))
    · intro c x hx
      exact (denote _ b).beta ok (prop_sn _) hx (inst c x hx)
  | spec hb _ p ih =>
    rw [den_inst hb p.1,raw,sub_app]
    exact (ih w).2 (denote ρ _) _ (p.1.sn ok w.sn)

theorem identity_fits (Γ : Ctx) (ρ : Val r) : Fits Γ ρ Term.var :=
  ⟨var_sn,fun {_ a} _ => (denote ρ a).variable_mem _⟩

theorem strong_normalization (ok : Stable r) (h : Derives Γ t a) : SN r (raw t) := by
  have z := fundamental ok h (identity_fits Γ (fun _ => .top r))
  rw [subst_id] at z
  exact (denote _ _).sn z

theorem consistency {t} : ¬ Derives [] t (.pi prop (.var 0)) := by
  intro h
  let e : Registry := ⟨fun _ => none,none⟩
  let δ : String → Option Term := fun _ => none
  let str : StrOp → List Input → Option Output := fun _ _ => none
  have cl : ∀ {f u}, δ f = some u → inScope 0 u := by intros; contradiction
  have ok := e.stable δ (@cl) str
  have z := fundamental ok h (identity_fits [] (fun _ => .top _))
  rw [subst_id] at z
  apply Model.no_absurd e δ (@cl) str (scope h.typed)
  rintro _ _ rfl
  rw [subst_id]
  exact z

end Tautic.Kernel.SystemF
