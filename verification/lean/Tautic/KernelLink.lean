import Tautic.CumulativeCheck
import Tautic.KernelInduction

namespace Tautic.Dependent.Link
open Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst inScope)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

-- Instantiate a typed open program with concrete implementations, including
-- terms whose syntax is outside the pure dependent fragment.
structure WorldAt (r : Rules) (Γ : Ctx) (σ : Kernel.Sub) where
  W : World
  ready : Ready r Γ W
  fit : Subst r Γ W σ
  closed : ∀ i, i < Γ.length → inScope 0 (σ i)
  valid : Valid Γ

def start (r) : WorldAt r [] Term.var where
  W := Sem.empty r
  ready := ready_empty r
  fit := by intro i a h; cases h
  closed := by simp
  valid := empty_valid

variable (E : WorldAt r Γ σ)

def WorldAt.add (E : WorldAt r Γ σ) {y : Code} {z : Term}
    (formed : Formed Γ a) (e : TypeOf r E.W a d) (g : Good r (meaning E.W a) y u)
    (h : (decode r (meaning E.W a) d y u).mem z) (cl : inScope 0 z) :
    WorldAt r (a :: Γ) (Kernel.Model.push σ z) where
  W := shift E.W (meaning E.W a) y u
  ready := E.ready.up g
  fit := Sem.Subst.up E.fit e h
  closed := by
    intro i k
    cases i with
    | zero => exact cl
    | succ i => exact E.closed i (by simpa using k)
  valid := Quasi.Valid.extend E.valid formed

theorem WorldAt.scope (E : WorldAt r Γ σ) (p : Full Γ t a) :
    inScope 0 (subst σ (raw t)) := Kernel.sub_scope _ E.closed (full_scope p)

theorem WorldAt.normal (E : WorldAt r Γ σ) (ok : Stable r) (p : Full Γ t a) :
    SN r (subst σ (raw t)) := (computes ok p E.ready E.fit).normal

theorem WorldAt.checked (E : WorldAt r Γ σ) (ok : Stable r) {n}
    (p : Cumulative.check n Γ t a) : SN r (subst σ (raw t)) ∧ SN r (subst σ (raw a)) := by
  unfold Cumulative.check at p
  cases h : Cumulative.infer n Γ t with
  | none => simp [h] at p
  | some v =>
    rw [h] at p
    have k := ((Cumulative.castTo (Cumulative.infer n) n v.property a).get p).down E.valid
    obtain ⟨_,q⟩ := k.formed
    exact ⟨E.normal ok k.term,E.normal ok q⟩

-- An interpretation uniform in the semantic index is sufficient for
-- first-order data and all simple higher-order function signatures.
structure Uniform (E : WorldAt r Γ σ) (a : Tm) (A : Candidate r) : Prop where
  formed : Formed Γ a
  typed : ∃ d, TypeOf r E.W a d ∧
    ∀ y u, Good r (meaning E.W a) y u → decode r (meaning E.W a) d y u = A

variable {E : WorldAt r Γ σ} {A B : Candidate r}

theorem Uniform.result (e : Uniform E a A) (ok : Stable r) (p : Full Γ t a) :
    A.mem (subst σ (raw t)) := by
  obtain ⟨_,d,q,l,k⟩ := computes ok p E.ready E.fit
  obtain ⟨_,m,j⟩ := e.typed
  rw [TypeOf.unique E.ready l m,j _ _ (q.good E.ready)] at k
  exact k

theorem Uniform.consistent {reg : Kernel.Registry} {δ str}
    (closed : ∀ {f z}, δ f = some z → inScope 0 z)
    {E : WorldAt (reg.rules δ str) Γ σ}
    (e : Uniform E a (Kernel.Data.candidate _ Kernel.Data.empty)) (p : Full Γ t a) : False :=
  Kernel.Data.no_closed_empty reg δ (@closed) str (E.scope p)
    (e.result (reg.stable _ (@closed) _) p)

theorem Uniform.weaken {z : Term} {F : WorldAt r (b :: Γ) (Kernel.Model.push σ z)}
    {y : Code} (e : Uniform E a A) (eq : F.W = shift E.W (meaning E.W b) y u) :
    Uniform F (wk a) A := by
  obtain ⟨_,p⟩ := e.formed
  refine ⟨⟨_,p.weaken _⟩,?_⟩
  obtain ⟨_,⟨_,q⟩,l⟩ := e.typed
  rw [eq,meaning_wk]
  exact ⟨_,⟨_,q.weaken _ _ _⟩,l⟩

theorem ext (e : ∀ t, A.mem t ↔ B.mem t) : A = B := by
  cases A; cases B
  have k := funext fun t => propext (e t)
  cases k; rfl

theorem Uniform.arrow (h : Uniform E a A) (k : Uniform E b B) :
    Uniform E (.pi a (wk b)) (Kernel.Model.arrow A B) := by
  obtain ⟨_,p⟩ := h.formed
  obtain ⟨_,q⟩ := k.formed
  refine ⟨⟨_,.pi p (q.weaken _)⟩,?_⟩
  obtain ⟨d,⟨i,e⟩,l⟩ := h.typed
  obtain ⟨c,⟨j,f⟩,m⟩ := k.typed
  have g : All r E.W a (wk b) j (fun _ _ => c) := fun _ _ _ => f.weaken _ _ _
  refine ⟨_,⟨_,eval_pi e g⟩,?_⟩
  intro y u hy
  change decode r (pi (meaning E.W a) (family E.W (wk b))) _ _ _ = _
  rw [decode_pi hy (g.is E.ready) (e.good E.ready).ok]
  have arg (z : Arg r (meaning E.W a)) :
      decode r (plug (family E.W (wk b)) z.x) c (app y z.x)
        (call r (meaning E.W a) (family E.W (wk b)) y u z.x z.val) = B := by
    have hc := g.is E.ready
    have q := call_good (r := r) (v := u) (w := z.val)
      (hy.ok.apply z.good.ok (e.good E.ready).ok hc)
      z.good.ok (isPi (e.good E.ready).ok hc) hc
    have eq : plug (family E.W (wk b)) z.x = meaning E.W b := by
      rw [← meaning_open E.W (meaning E.W a) z.x z.val,meaning_wk]
    rw [eq] at q ⊢
    exact m _ _ q
  have same (z : Arg r (meaning E.W a)) :
      Kernel.Model.arrow (decode r (meaning E.W a) d z.x z.val)
        (decode r (plug (family E.W (wk b)) z.x) c (app y z.x)
          (call r (meaning E.W a) (family E.W (wk b)) y u z.x z.val)) = Kernel.Model.arrow A B := by
    rw [arg,l _ _ z.good]
  apply ext
  intro t
  constructor
  · intro p
    obtain ⟨z⟩ := freshArg E.ready e
    rw [← same z]
    exact p.2 z
  · intro p
    refine ⟨Candidate.sn _ p,fun z => ?_⟩
    rw [← same z] at p
    exact p

theorem Uniform.attach {z : Term} (h : Uniform E a A) (m : A.mem z) (cl : inScope 0 z) :
    ∃ F : WorldAt r (a :: Γ) (Kernel.Model.push σ z),
      ∃ y v, F.W = shift E.W (meaning E.W a) y v := by
  obtain ⟨d,⟨i,e⟩,l⟩ := h.typed
  obtain ⟨⟨y,v,g⟩⟩ := freshArg E.ready e
  have k : (decode r (meaning E.W a) d y v).mem z := by rw [l _ _ g]; exact m
  exact ⟨E.add h.formed ⟨i,e⟩ g k cl,y,v,rfl⟩

-- Interpreting a type parameter with an arbitrary candidate does not give
-- an inhabitant. The concrete type itself must be closed and normalizing.
def domainVal (A : Candidate r) (i : SortK) (x : Code) : Obj :=
  match i with
  | .prop => box A
  | .type _ => box (α := (pred r x (space r x)).carrier) (fun _ _ _ => A)

theorem domain_good (A : Candidate r) (i : SortK) :
    Good r (sort i) (generic (sort i)) (domainVal A i (generic (sort i))) := by
  have h := (sortInterp i).reflect
  refine ⟨⟨_,sortInterp i,h⟩,?_⟩
  cases i with
  | prop => rw [space_prop]; exact ⟨_,rfl⟩
  | type => rw [space_type r h]; exact ⟨_,rfl⟩

theorem domain_decode {i : SortK} (A : Candidate r) {x u}
    (h : Good r (generic (sort i)) x u) :
    decode r (generic (sort i)) (domainVal A i (generic (sort i))) x u = A := by
  cases i with
  | prop =>
    have f : Formula (generic (sort .prop)) := .atom (.root _)
    rw [decode,if_pos f,domainVal,read_box]
  | type n =>
    have k : U n (generic (sort (.type n))) any := .stuck (.root _) (Nat.le_refl _)
    rw [decode,if_neg k.disjoint,dif_pos h.ok,domainVal,read_box]

theorem extend_type (E : WorldAt r Γ σ) (A : Candidate r) (i : SortK)
    {z : Term} (sn : SN r z) (cl : inScope 0 z) :
    ∃ F : WorldAt r (.sort i :: Γ) (Kernel.Model.push σ z),
      Uniform F (.var 0) A ∧ ∃ y v, F.W = shift E.W (sort i) y v := by
  let y := generic (sort i)
  let v := domainVal A i y
  have h : (decode r (sort i) (sortVal r i) y v).mem z := by rw [decode_sort]; exact sn
  let F := E.add (a := .sort i) ⟨_,.sort⟩ ⟨_,eval_sort r E.W i⟩ (domain_good A i) h cl
  refine ⟨F,⟨⟨i,.var .here⟩,v,⟨i,?_⟩,?_⟩,y,v,rfl⟩
  · intro V τ k
    exact k.real 0
  · rw [meaning_var]
    exact fun _ _ p => domain_decode A p

end
end Tautic.Dependent.Link
