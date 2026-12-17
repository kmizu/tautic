import Tautic.KernelSizedContext

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}


theorem Real.subtype (p : Real U Γ t a) (k : a.le b) : Real U Γ t b :=
  fun σ e => weaken k (p σ e)

theorem Real.lam (ok : Stable r) (name) (p : Real U (a::Γ) t b) :
    Real U Γ (Kernel.lam (a.raw name) t) (.arr a b) := by
  intro σ h
  rw [sub_lam,sub_closed (raw_closed name a)]
  intro y m
  apply Candidate.beta _ ok (raw_sn _ _) ((interp U a).sn m)
  rw [Model.inst_lift]
  exact p _ (h.shift m)

theorem Real.app (p : Real U Γ t (.arr a b)) (q : Real U Γ x a) :
    Real U Γ (Kernel.app t x) b := by
  intro σ h
  rw [sub_app]
  exact p _ h _ (q _ h)

theorem Real.letE (ok : Stable r) (name) (q : Real U Γ x a) (p : Real U (a::Γ) t b) :
    Real U Γ (Kernel.letE (a.raw name) x t) b := by
  intro σ h
  rw [sub_let,sub_closed (raw_closed name a)]
  apply Candidate.zeta _ ok (raw_sn _ _) ((interp U a).sn (q _ h))
  rw [Model.inst_lift]
  exact p _ (h.shift (q _ h))

def motive (S : Schema) (b : Ty) := lam (ind S.name) (b.raw S.name)

def Covers (S : Schema) (bs : List Branch) :=
  ∀ n as, S.find n = some as →
    ∃ b, bs.find? (fun c => c.1 == n) = some (n,as.length,b)

def ValidArm (V : Bound r (S.data r)) (Γ : List Ty) (s : Size) (a : Ty) (b : Branch) :=
  ∃ as, S.find b.1 = some as ∧ b.2.1 = as.length ∧
    Real V ((as.map (Ty.mark s.project)).reverse ++ Γ) b.2.2 a

theorem Real.split (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : Real V Γ t (.data s)) (c : Covers S bs) (v : ∀ b ∈ bs, ValidArm V Γ s a b) :
    Real V Γ (casesOn S.name [] (motive S a) t bs) a := by
  intro σ h
  rw [sub_cases,motive,sub_lam,sub_closed (raw_closed _ _)]
  apply Positive.Layout.eliminate (L := S.layout r) _ ok ar (layer_data (p _ h))
    (by simp) (lam_sn (raw_sn S.name (.data .any)) (raw_sn _ _))
  · intro b hb
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp hb
    obtain ⟨as,_,l,k⟩ := v b e
    simpa only [subBranch,l,List.length_map] using k.under ok h
  · rintro n _ fs ⟨as,e,_,l⟩
    obtain ⟨b,g⟩ := c n as e
    rw [sub_find,g,l]
    exact ⟨_,rfl⟩
  · intro n ps fs b q len good z
    rw [sub_find] at z
    obtain ⟨⟨n',k,u⟩,g,y⟩ := Option.map_eq_some_iff.mp z
    simp only [subBranch,Prod.mk.injEq] at y
    obtain ⟨rfl,rfl,rfl⟩ := y
    obtain ⟨as,e,l,m⟩ := v _ (List.mem_of_find?_eq_some g)
    have args := project_fields (V := V) (s := s) (p _ h) q len e good
    have mm := m.instantiate h (xs := fs) (by rw [List.map_map]; exact args)
    change fs.length = as.length at l
    simpa only [List.length_map,← l] using mm


end Tautic.Kernel.Sized
