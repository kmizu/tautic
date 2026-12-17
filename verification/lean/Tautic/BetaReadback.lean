import Tautic.BetaEvaluation

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


theorem Many.fnBody (h : Many t u) (a) : Many (.lam a t) (.lam a u) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.fnBody _ s)

theorem Many.prodBody (h : Many t u) (a) : Many (.pi a t) (.pi a u) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.prodBody _ s)

def Quotes (v : Val) :=
  ∃ (r : Readback (meaning v)) (k : Nat),
    isLambda r.val = isLambda (meaning v) ∧ Many (meaning v) r.val ∧
    ∀ n, k ≤ n → reify n v = some r

theorem quotes (h : Acc Smaller t) (p : TypedTerm t) (v : Val) (w : Clean v)
    (eq : t = meaning v) : Quotes v := by
  induction h generalizing v with
  | intro t acc ih =>
    subst t
    cases v with
    | «universe» i =>
      exact ⟨⟨_,.refl _,.universe i⟩,1,rfl,.refl,fun n h => by cases n; omega; rfl⟩
    | free i => exact ⟨⟨_,.refl _,.free i⟩,1,rfl,.refl,fun n h => by cases n; omega; rfl⟩
    | spine f x =>
      obtain ⟨⟨a,ca,na⟩,m,s,r,h⟩ := ih _ (.single (.inr (.funT _ _))) (p.part (.funT _ _)) f w.1 rfl
      obtain ⟨⟨b,cb,nb⟩,l,_,q,k⟩ := ih _ (.single (.inr (.argT _ _))) (p.part (.argT _ _)) x w.2.1 rfl
      have fn : isLambda a = false := s.trans w.2.2
      refine ⟨⟨_,.appC ca cb,.spine na nb fn⟩,max m l + 1,rfl,(r.left _).trans (q.right _),?_⟩
      intro n size
      cases n with
      | zero => omega
      | succ n => simp [reify,h n (by omega),k n (by omega),fn]
    | fn a b e =>
      obtain ⟨⟨x,cx,nx⟩,m,_,q,k⟩ := ih _ (.single (.inr (.fnA _ _))) (p.part (.fnA _ _)) a w.1 rfl
      have part : Part (sub (meaning ∘ fresh e) b) (meaning (.fn a b e)) := by
        rw [open_correct]; exact .fnB _ _
      have sm := Relation.TransGen.single (show Less _ _ from Or.inr part)
      have pt := p.part part
      obtain ⟨⟨y,cy⟩,l,d,r,h⟩ := runs (acc _ sm) pt (fresh e) b (CleanEnv.opened w.2) rfl
      obtain ⟨⟨z,cz,nz⟩,j,_,g,f⟩ := ih _ (r.smaller sm) (r.typed pt) _ d rfl
      change Many _ (meaning y) at r
      change ∀ n, j ≤ n → reify n y = some ⟨z,cz,nz⟩ at f
      rw [open_correct] at cy r
      refine ⟨⟨_,.lamC cx (cy.trans cz),.fn nx nz⟩,max (max m l) j + 1,rfl,
        (q.fn _).trans ((r.trans g).fnBody _),?_⟩
      intro n size
      cases n with
      | zero => omega
      | succ n => simp [reify,k n (by omega),h n (by omega),f n (by omega)]
    | prod a b e =>
      obtain ⟨⟨x,cx,nx⟩,m,_,q,k⟩ := ih _ (.single (.inr (.piA _ _))) (p.part (.piA _ _)) a w.1 rfl
      have part : Part (sub (meaning ∘ fresh e) b) (meaning (.prod a b e)) := by
        rw [open_correct]; exact .piB _ _
      have sm := Relation.TransGen.single (show Less _ _ from Or.inr part)
      have pt := p.part part
      obtain ⟨⟨y,cy⟩,l,d,r,h⟩ := runs (acc _ sm) pt (fresh e) b (CleanEnv.opened w.2) rfl
      obtain ⟨⟨z,cz,nz⟩,j,_,g,f⟩ := ih _ (r.smaller sm) (r.typed pt) _ d rfl
      change Many _ (meaning y) at r
      change ∀ n, j ≤ n → reify n y = some ⟨z,cz,nz⟩ at f
      rw [open_correct] at cy r
      refine ⟨⟨_,.piC cx (cy.trans cz),.prod nx nz⟩,max (max m l) j + 1,rfl,
        (q.prod _).trans ((r.trans g).prodBody _),?_⟩
      intro n size
      cases n with
      | zero => omega
      | succ n => simp [reify,k n (by omega),h n (by omega),f n (by omega)]

theorem Many.acc (h : Many t u) (p : Acc Smaller t) : Acc Smaller u := by
  induction h with
  | refl => exact p
  | tail _ s i => exact i.inv (.single (.inl s))

theorem normalize_large (h : Full Γ t a) (r : Kernel.Rules) (sn : Kernel.SN r (raw t)) :
    ∃ (x : Tm) (k : Nat), Normal x ∧ Full Γ x a ∧ Many t x ∧
      ∀ n, k ≤ n → (normalize n t).map Subtype.val = some x := by
  have p : TypedTerm t := ⟨_,_,h⟩
  have ac := (accessible r sn).transGen
  have eq : t = sub (meaning ∘ Val.free) t := (sub_id t).symm
  obtain ⟨⟨v,hv⟩,m,c,s,k⟩ := runs ac p Val.free t (fun _ => trivial) eq
  change Many _ (meaning v) at s
  rw [← eq] at s
  obtain ⟨⟨x,_,nx⟩,l,_,q,hq⟩ := quotes (s.acc ac) (s.typed p) v c rfl
  refine ⟨x,max m l,nx,(s.trans q).keep h,s.trans q,?_⟩
  intro n hn
  change ∀ i, l ≤ i → reify i v = some _ at hq
  simp [normalize,k n (by omega),hq n (by omega)]

def inert : Kernel.Registry := ⟨fun _ => none,none⟩
def rules := inert.rules (fun _ => none) (fun _ _ => none)
theorem stable : Kernel.Stable rules := inert.stable _ (by intros; contradiction) _

theorem normalize_typed (h : Typed Γ t a) (p : Sem.Context Γ) :
    ∃ (x : Tm) (k : Nat), Normal x ∧ Full Γ x a ∧ Many t x ∧
      ∀ n, k ≤ n → (normalize n t).map Subtype.val = some x :=
  normalize_large (Quasi.regular h p.valid).1 rules (Sem.strong_normalization stable h p)

end Tautic.Dependent.Beta
