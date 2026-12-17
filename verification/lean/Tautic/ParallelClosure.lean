import Tautic.ParallelDiamond
import Tautic.NbE

namespace Tautic.Dependent.Parallel
open Tm

inductive Star : Tm → Tm → Prop where
  | refl {a} : Par a a → Star a a
  | tail {a b c} : Star a b → Par b c → Star a c

variable {t u v a b c d : Tm}

theorem Par.star (p : Par t u) : Star t u := .tail (.refl p.source) p

theorem Star.source (p : Star t u) : Par t t := by
  induction p with
  | refl h => exact h
  | tail _ _ ih => exact ih

theorem Star.target (p : Star t u) : Par u u := by
  cases p with
  | refl h => exact h
  | tail _ h => exact h.target

theorem Star.trans (p : Star t u) (q : Star u v) : Star t v := by
  induction q with
  | refl => exact p
  | tail _ h ih => exact .tail ih h

theorem Star.conv (p : Star t u) : Conv t u := by
  induction p with
  | refl => exact .refl _
  | tail _ h ih => exact .trans ih h.conv

theorem Star.map (p : Star t u) (f : Tm → Tm) (h : ∀ {a b}, Par a b → Par (f a) (f b)) :
    Star (f t) (f u) := by
  induction p with
  | refl k => exact .refl (h k)
  | tail _ k ih => exact .tail ih (h k)

theorem Star.map₂ (p : Star a b) (q : Star c d) (f : Tm → Tm → Tm)
    (h : ∀ {w x y z}, Par w x → Par y z → Par (f w y) (f x z)) :
    Star (f a c) (f b d) :=
  (p.map (fun x => f x c) (fun k => h k q.source)).trans (q.map (f b) (h p.target))

theorem strip (p : Star t u) (q : Par t v) : ∃ w, Par u w ∧ Star v w := by
  induction p generalizing v with
  | refl => exact ⟨_,q,.refl q.target⟩
  | tail _ r ih =>
    obtain ⟨_,s,l⟩ := ih q
    obtain ⟨_,h,k⟩ := diamond r s
    exact ⟨_,h,.tail l k⟩

def Join (t u) := ∃ w, Star t w ∧ Star u w

theorem confluence (p : Star t u) (q : Star t v) : Join u v := by
  induction q with
  | refl => exact ⟨_,.refl p.target,p⟩
  | tail _ h ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,k,l⟩ := strip s h
    exact ⟨_,.tail r k,l⟩

theorem Join.trans (p : Join t u) (q : Join u v) : Join t v := by
  obtain ⟨_,r,s⟩ := p
  obtain ⟨_,k,l⟩ := q
  obtain ⟨_,h,j⟩ := confluence s k
  exact ⟨_,r.trans h,l.trans j⟩

theorem erase_conv (t) : Conv t (erase t) := by
  induction t with
  | var | sort => exact .refl _
  | lam a b _ h => exact .trans (NbE.relabel a label b) (.lamC (.refl _) h)
  | pi _ _ i j => exact .piC i j
  | app _ _ i j => exact .appC i j

theorem church_rosser (p : Conv t u) : Join (erase t) (erase u) := by
  induction p with
  | refl a => exact ⟨_,.refl (par_erase a),.refl (par_erase a)⟩
  | symm _ i =>
    obtain ⟨w,h,k⟩ := i
    exact ⟨w,k,h⟩
  | trans _ _ i j => exact i.trans j
  | beta a b x =>
    rw [erase_inst]
    exact ⟨_,(Par.beta (par_erase b) (par_erase x)).star,.refl ((par_erase b).instantiate (par_erase x))⟩
  | eta a f =>
    simp only [erase,wk,erase_ren]
    exact ⟨_,(Par.eta (par_erase f)).star,.refl (par_erase f)⟩
  | piC _ _ i j =>
    obtain ⟨_,r,s⟩ := i
    obtain ⟨_,k,l⟩ := j
    exact ⟨_,r.map₂ k pi .pi,s.map₂ l pi .pi⟩
  | appC _ _ i j =>
    obtain ⟨_,r,s⟩ := i
    obtain ⟨_,k,l⟩ := j
    exact ⟨_,r.map₂ k app .app,s.map₂ l app .app⟩
  | lamC _ _ _ j =>
    obtain ⟨_,r,s⟩ := j
    exact ⟨_,r.map (lam label) .lam,s.map (lam label) .lam⟩

theorem exact_join : Conv t u ↔ Join (erase t) (erase u) := by
  refine ⟨church_rosser, ?_⟩
  rintro ⟨w,h,k⟩
  exact (erase_conv t).trans (h.conv.trans ((erase_conv u).trans k.conv).symm)

end Tautic.Dependent.Parallel
