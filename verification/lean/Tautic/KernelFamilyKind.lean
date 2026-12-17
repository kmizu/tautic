import Tautic.KernelPackage
import Tautic.KernelSimple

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

variable {A B : Candidate r} {y z : Code} {k : Nat}


-- A type former with any dependent telescope of parameters and indices.
inductive Kind : Tm → Nat → Prop where
  | result (i : SortK) : Kind (.sort i) 0
  | argument {b k} (a : Tm) : Kind b k → Kind (.pi a b) (k+1)

-- Applying a registered family at well-interpreted arguments produces
-- the given candidate. The arguments themselves may remain symbolic.
def Produces (r : Rules) (A : Candidate r) : Nat → Code → Code → Obj → Prop
  | 0, _, y, v => ∀ z w, Good r y z w → decode r y v z w = A
  | n+1, ty, y, v =>
    ∃ a b, ty = pi a b ∧ ∀ z w, Good r a z w →
      Produces r A n (plug b z) (app y z) (call r a b y v z w)

theorem Produces.apply {c d : Code}
    (p : Produces r A (k+1) (pi c d) y v) (h : Good r c z u) :
    Produces r A k (plug d z) (app y z) (call r c d y v z u) := by
  obtain ⟨a,b,e,m⟩ := p
  obtain ⟨rfl,rfl⟩ := pi_inj e
  exact m _ _ h

theorem as_domain (A : Candidate r) (h : Is y (sort i)) :
    Good r (sort i) y (domainVal A i y) ∧
    Produces r A 0 (sort i) y (domainVal A i y) := by
  constructor
  · refine ⟨h,?_⟩
    cases i with
    | prop => rw [space_prop]; exact ⟨_,rfl⟩
    | type => rw [space_type _ (sorted h)]; exact ⟨_,rfl⟩
  · intro z w hz
    cases i with
    | prop => rw [decode,if_pos (show Formula _ from sorted h),domainVal,read_box]
    | type =>
      obtain ⟨_,l⟩ := sorted h
      rw [decode,if_neg l.disjoint,dif_pos hz.ok,domainVal,read_box]

def Supports (r : Rules) (A : Candidate r) (k : Nat) (ty y : Code) (d v : Obj) :=
  Good r ty y v ∧ Produces r A k ty y v ∧
    ∀ t, Kernel.Rigid t → SN r t → (decode r ty d y v).mem t

theorem realize_kind (A : Candidate r) (endTy : Kind a k)
    (p : Ready r Γ W) (g : Formed Γ a) (e : TypeOf r W a d)
    (h : Is y (meaning W a)) : ∃ v, Supports r A k (meaning W a) y d v := by
  induction endTy generalizing Γ W d y with
  | result i =>
    have e' : TypeOf r W (.sort i) (sortVal r i) := ⟨_,eval_sort _ _ _⟩
    rw [TypeOf.unique p e e']
    change Is y (sort i) at h
    obtain ⟨l,m⟩ := as_domain A h
    exact ⟨_,l,m,fun t _ st => by
      change (decode r (sort i) (sortVal r i) y (domainVal A i y)).mem t
      rw [decode_sort]; exact st⟩
  | @argument b k a _ ih =>
    obtain ⟨_,knd⟩ := g
    obtain ⟨⟨i,dom⟩,⟨j,cod⟩⟩ := knd.prod
    obtain ⟨D,ed⟩ := evaluate dom p
    obtain ⟨G,all⟩ := select_all (a := a) (b := b) (j := j) p (evaluate cod)
    have eq := TypeOf.unique p e ⟨_,eval_pi ed all⟩
    rw [eq]
    change Is y (pi (meaning W a) (family W b)) at h
    let P := fun x u v => Supports r A k (plug (family W b) x) (app y x) (G x u) v
    have hd := (ed.good p).ok
    have hc := all.is p
    have point : ∀ x u, Good r (meaning W a) x u → ∃ v, P x u v := by
      intro x u hx
      have hz := h.apply hx.ok hd hc
      unfold P
      rw [← meaning_open W (meaning W a) x u b] at hz ⊢
      exact ih (p.up hx) ⟨j,cod⟩ ⟨_,all x u hx⟩ hz
    obtain ⟨f,m⟩ := select point
    let val := close r (meaning W a) (family W b) y f
    have good : Good r _ y val := close_good h
    have prop (z w) (q : Good r (meaning W a) z w) :
        P z w (call r (meaning W a) (family W b) y val z w) := by
      unfold val
      rw [beta_val q (m z w q).1 (isPi hd hc) (hc _ q.ok)]
      exact m _ _ q
    refine ⟨val,good,⟨_,_,rfl,fun x u q => (prop x u q).2.1⟩,?_⟩
    intro t rigid sn
    change (decode r (pi (meaning W a) (family W b)) (piVal r _ _ D G) y val).mem t
    rw [decode_pi good hc hd]
    refine ⟨sn,?_⟩
    intro x u hu
    exact (prop _ _ x.good).2.2 _ (.more _ rigid) (rigid.apply sn (Candidate.sn _ hu))


end
end Tautic.Dependent.Link
