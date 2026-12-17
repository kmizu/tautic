import Tautic.KernelFamilyKind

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


-- Uniformity concerns the realization predicate, independently of
-- which term supplies an argument. The type can still mention its index.
def Constant (r : Rules) (W : World) (a : Tm) (A : Candidate r) :=
  ∃ d, TypeOf r W a d ∧ ∀ y u, Good r (meaning W a) y u →
    decode r (meaning W a) d y u = A

theorem Constant.uniform {E : WorldAt r Γ σ}
    (g : Formed Γ a) (h : Constant r E.W a A) : Uniform E a A := ⟨g,h⟩

theorem Constant.arrow (p : Ready r Γ W) (fb : Formed (a::Γ) b)
    (h : Constant r W a A)
    (q : ∀ x u, Good r (meaning W a) x u →
      Constant r (shift W (meaning W a) x u) b B) :
    Constant r W (.pi a b) (Kernel.Model.arrow A B) := by
  obtain ⟨d,⟨i,e⟩,l⟩ := h
  obtain ⟨j,c⟩ := fb
  obtain ⟨g,k⟩ := select_all (a := a) (b := b) (j := j) p (evaluate c)
  refine ⟨_,⟨_,eval_pi e k⟩,?_⟩
  intro y u hu
  change decode r (pi (meaning W a) (family W b)) _ _ _ = _
  rw [decode_pi hu (k.is p) (e.good p).ok]
  have arg (z : Arg r (meaning W a)) :
      decode r (plug (family W b) z.x) (g z.x z.val) (app y z.x)
        (call r (meaning W a) (family W b) y u z.x z.val) = B := by
    have hc := k.is p
    have m := call_good (r := r) (v := u) (w := z.val)
      (hu.ok.apply z.good.ok (e.good p).ok hc)
      z.good.ok (isPi (e.good p).ok hc) hc
    obtain ⟨w,v,hv⟩ := q _ _ z.good
    rw [TypeOf.unique (p.up z.good) v ⟨_,k _ _ z.good⟩,meaning_open] at hv
    exact hv _ _ m
  have same (z : Arg r (meaning W a)) :
      Kernel.Model.arrow (decode r (meaning W a) d z.x z.val)
        (decode r (plug (family W b) z.x) (g z.x z.val) (app y z.x)
          (call r (meaning W a) (family W b) y u z.x z.val)) = Kernel.Model.arrow A B := by
    rw [arg,l _ _ z.good]
  apply ext
  intro t
  constructor
  · intro m
    obtain ⟨z⟩ := freshArg p e
    rw [← same z]
    exact m.2 z
  · intro m
    refine ⟨Candidate.sn _ m,fun z => ?_⟩
    rw [← same z] at m
    exact m

def IndexedAt (r : Rules) (W : World) (f ty : Tm) (n : Nat) (A : Candidate r) :=
  ∃ v, Eval r W f (meaning W ty) v ∧
    Produces r A n (meaning W ty) (meaning W f) v

theorem IndexedAt.apply (p : Ready r Γ W) (fa : Formed Γ a) (fb : Formed (a::Γ) b)
    (h : IndexedAt r W f (.pi a b) (k+1) A) (arg : Full Γ x a) :
    IndexedAt r W (.app f x) (inst b x) k A := by
  obtain ⟨v,m,l⟩ := h
  obtain ⟨i,da⟩ := fa
  obtain ⟨j,db⟩ := fb
  obtain ⟨_,e⟩ := evaluate da p
  obtain ⟨_,q⟩ := select_all (a := a) (b := b) (j := j) p (evaluate db)
  obtain ⟨_,u⟩ := evaluate arg p
  refine ⟨_,eval_app p e q m u,?_⟩
  rw [meaning,code_inst]
  change Produces r A (k+1) (pi (meaning W a) (family W b)) _ _ at l
  exact l.apply (u.good p)

theorem IndexedAt.zero (h : IndexedAt r W f (.sort i) 0 A) : Constant r W f A := by
  obtain ⟨v,e,l⟩ := h
  exact ⟨v,⟨i,e⟩,l⟩

theorem WorldAt.family (E : WorldAt r Γ σ) (name : String) (A : Candidate r)
    (g : Formed Γ a) (ty : Kind a k) :
    ∃ F : WorldAt r (a::Γ) (Kernel.Model.push σ (Kernel.ind name)),
      (∃ y v, F.W = shift E.W (meaning E.W a) y v) ∧
      Produces r A k (F.W 0).a (F.W 0).x (F.W 0).v := by
  obtain ⟨i,h⟩ := g
  obtain ⟨d,e⟩ := evaluate h E.ready
  obtain ⟨X,m⟩ := (e.good E.ready).ok.form
  obtain ⟨v,hv,u,l⟩ := realize_kind A ty E.ready ⟨i,h⟩ ⟨_,e⟩
    (y := generic _) ⟨X,m,m.reflect⟩
  let F := E.add ⟨i,h⟩ ⟨_,e⟩ hv (l (Kernel.ind name) (.family _)
    (Kernel.passive_sn trivial (by simp))) (by simp [Kernel.ind,inScope])
  exact ⟨F,⟨_,_,rfl⟩,u⟩


end
end Tautic.Dependent.Link
