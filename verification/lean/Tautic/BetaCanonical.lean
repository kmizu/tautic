import Tautic.BetaReadback
import Tautic.TotalComparison

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


open Parallel

-- Readbacks of typed terms have variable-headed application spines.
-- Ignore lambda domain annotations in this shape lemma only.
inductive Canon : Tm → Prop where
  | sort (i) : Canon (.sort i)
  | var (i) : Canon (.var i)
  | pi {a b} : Canon a → Canon b → Canon (.pi a b)
  | lam {b} (a) : Canon b → Canon (.lam a b)
  | app {f x k} : Head k f → Canon f → Canon x → Canon (.app f x)

theorem canonical (n : Normal t) (h : TypedTerm t) : Canon t := by
  induction n with
  | «universe» => exact .sort _
  | free => exact .var _
  | prod _ _ i j => exact .pi (i (h.part (.piA _ _))) (j (h.part (.piB _ _)))
  | fn _ _ _ j => exact .lam _ (j (h.part (.fnB _ _)))
  | @spine f x _ _ k i j =>
    have p := i (h.part (.funT _ _))
    have r : ∃ z, Head z f := by
      cases p with
      | sort => exact False.elim (h.safe_app (.sort _))
      | pi => exact False.elim (h.safe_app (.pi _ _))
      | var => exact ⟨_,.root⟩
      | lam => contradiction
      | app l _ _ => exact ⟨_,.push l⟩
    obtain ⟨_,l⟩ := r
    exact .app l p (j (h.part (.argT _ _)))

theorem Head.rename {k} (p : Head k t) (ρ) : Head (ρ k) (ren ρ t) := by
  induction p with
  | root => exact .root
  | push _ i => exact .push i

theorem Canon.renamed (p : Canon t) (ρ) : Canon (ren ρ t) := by
  induction p generalizing ρ with
  | sort => exact .sort _
  | var => exact .var _
  | lam _ _ i => exact .lam _ (i _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | app h _ _ i j => exact .app (Head.rename h ρ) (i _) (j _)

theorem Canon.erased (p : Canon t) : Canon (erase t) := by
  induction p with
  | sort => exact .sort _
  | var => exact .var _
  | lam _ _ i => exact .lam _ i
  | pi _ _ i j => exact .pi i j
  | app h _ _ i j => exact .app h.erased i j

theorem back (p : Canon (wk t)) : Canon t := by
  have k := p.renamed Nat.pred
  rw [wk,rr,show Nat.pred ∘ Nat.succ = id from rfl,ren_identity] at k
  exact k

theorem head_back {k} (p : Head k (wk t)) : Head (Nat.pred k) t := by
  have h := Head.rename p Nat.pred
  rw [wk,rr,show Nat.pred ∘ Nat.succ = id from rfl,ren_identity] at h
  exact h

theorem par_canon (p : Par t u) (h : Canon t) : Canon u := by
  induction p with
  | sort => exact .sort _
  | var => exact .var _
  | pi _ _ i j => cases h with | pi l m => exact .pi (i l) (j m)
  | lam _ i => cases h with | lam _ l => exact .lam _ (i l)
  | app p _ i j => cases h with | app k l m => exact .app (k.par p) (i l) (j m)
  | beta => cases h with | app k => cases k
  | eta _ i =>
    cases h with
    | lam _ h => cases h with | app _ k => exact i (back k)

theorem par_flexible (p : Par t u) (h : Canon t) (k : ¬ Rigid t) : ¬ Rigid u := by
  intro f
  cases p with
  | sort | var | pi | lam | app => first | exact k (.sort _) | exact k (.pi _ _) | cases f
  | beta => cases h with | app hd => cases hd
  | eta s =>
    cases h with
    | lam _ h =>
      cases h with
      | app hd =>
        have z := (head_back hd).par s
        cases f <;> cases z

theorem flex (p : Star t u) (h : Canon t) (k : ¬ Rigid t) : Canon u ∧ ¬ Rigid u := by
  induction p with
  | refl => exact ⟨h,k⟩
  | tail _ p i => exact ⟨par_canon p i.1,par_flexible p i.1 i.2⟩

theorem lam_rigid (h : Canon b) (p : Conv (lam a b) t) (k : Rigid t) : False := by
  obtain ⟨_,r,s⟩ := church_rosser p
  have l := (flex r (Canon.erased (.lam _ h)) (by intro z; cases z)).2
  cases k with
  | sort => rw [s.sort_inv] at l; exact l (.sort _)
  | pi =>
    obtain ⟨_,_,rfl,_⟩ := s.pi_inv
    exact l (.pi _ _)

end Tautic.Dependent.Beta
