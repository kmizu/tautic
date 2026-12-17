import Tautic.KernelGradeEnv

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {bs : List Branch} {ps : Terms}

def Covers (D : Description) (bs : List Branch) :=
  ∀ n as, D.find n = some as →
    ∃ b, bs.find? (fun c => c.1 == n) = some (n,as.length,b)

def ValidArm (P : Run r ds D) (U : Bound r (D.spec P.base))
    (Γ : List Ty) (s : Size) (a : Ty) (b : Branch) :=
  ∃ as, D.find b.1 = some as ∧ b.2.1 = as.length ∧
    Real P U ((as.map (grade D.id s.project)).reverse ++ Γ) b.2.2 a

theorem Real.split (p : Real P U Γ t (.data s)) (an : ps.all (annot Γ)) (cm : annot Γ m)
    (c : Covers D bs) (v : ∀ b ∈ bs, ValidArm P U Γ s a b) :
    Real P U Γ (casesOn D.name ps m t bs) a := by
  intro σ h
  rw [sub_cases]
  apply Positive.Layout.eliminate (L := D.layout P.base) _ P.stable P.arity (layer_data (p _ h))
    _ (h.normal cm)
  · intro b hb
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp hb
    obtain ⟨as,_,l,k⟩ := v b e
    simpa only [subBranch,l,List.length_map] using k.under P.stable h
  · rintro n _ fs ⟨as,e,_,l⟩
    obtain ⟨b,g⟩ := c n as e
    rw [sub_find,g,l]
    exact ⟨_,rfl⟩
  · intro n ps fs b q len good z
    rw [sub_find] at z
    obtain ⟨⟨n',k,u⟩,g,y⟩ := Option.map_eq_some_iff.mp z
    simp only [subBranch,Prod.mk.injEq] at y
    obtain ⟨rfl,rfl,rfl⟩ := y
    obtain ⟨as,e,l,w⟩ := v _ (List.mem_of_find?_eq_some g)
    have args := Inductive.project e good q len (fun _ sm => layer_project (p _ h) sm)
    have mm := w.instantiate h (xs := fs) (by
      refine Eq.mpr (congrArg (fun cs => Args r cs fs) ?_) args
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      exact (denote (P := P) (U := U) i _).trans (P.installed.fields _ _ e _ hi _))
    change fs.length = as.length at l
    simpa only [List.length_map,← l] using mm
  · intro x hx
    obtain ⟨y,hp,rfl⟩ := List.mem_map.mp hx
    exact h.normal (List.all_eq_true.mp an y hp)

def Judged (ds : List Description) (D : Description) (Γ : List Ty) (t : Term) (a : Ty) : Prop :=
  ∀ {r} (P : Run r ds D) (U : Bound r (D.spec P.base)), Real P U Γ t a

abbrev Result (ds : List Description) (D : Description) (Γ : List Ty) (t : Term) :=
  {a : Ty // Judged ds D Γ t a}
abbrev Check (ds : List Description) (D : Description) :=
  (Γ : List Ty) → (t : Term) → Option (Result ds D Γ t)

def coversB (D : Description) (bs : List Branch) : Bool :=
  D.ctors.all fun c =>
    match bs.find? (fun b => b.1 == c.1) with
    | some (n,k,_) => n == c.1 && k == c.2.length
    | none => false

theorem coversB_sound (c : coversB D bs) : Covers D bs := by
  intro n as f
  obtain ⟨⟨n',as'⟩,e,z⟩ := Option.map_eq_some_iff.mp f
  change as' = as at z
  have g := List.find?_some e
  have same : n' = n := eq_of_beq g
  subst n' as'
  have p := List.all_eq_true.mp c _ (List.mem_of_find?_eq_some e)
  change (match bs.find? (fun b => b.1 == n) with
    | some (m,k,_) => m == n && k == as.length
    | none => false) = true at p
  split at p
  · simp at p
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨_,by assumption⟩
  · contradiction

def acceptsArm (check : Check ds D) (Γ : List Ty) (s : Size) (a : Ty) (b : Branch) : Bool :=
  match D.find b.1 with
  | none => false
  | some as => b.2.1 == as.length &&
    match check ((as.map (grade D.id s.project)).reverse ++ Γ) b.2.2 with
    | some q => q.val.le a
    | none => false

theorem arms_sound {check : Check ds D} (P : Run r ds D) (U : Bound r (D.spec P.base))
    (e : bs.all (acceptsArm check Γ s a)) : ∀ b ∈ bs, ValidArm P U Γ s a b := by
  intro b hb
  have p := List.all_eq_true.mp e b hb
  unfold acceptsArm at p
  split at p
  · contradiction
  · rename_i as h
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp p
    refine ⟨as,h,eq_of_beq l,?_⟩
    split at m
    · rename_i q _
      exact (q.property P U).subtype m
    · contradiction

def audit (check : Check ds D) (Γ : List Ty) (a : Ty) (ps : Terms) (m x : Term) (bs : List Branch)
    (anns : ps.all (annot Γ)) (cm : annot Γ m) :
    Option (Result ds D Γ (casesOn D.name ps m x bs)) := do
  let p ← check Γ x
  if c : coversB D bs then
    match e : p.val with
    | .data s =>
      if h : bs.all (acceptsArm check Γ s a) then
        return ⟨a,fun P U =>
          Real.split (s := s) (e ▸ p.property P U) anns cm (coversB_sound c) (arms_sound P U h)⟩
      else none
    | _ => none
  else none

end Tautic.Dependent.Link.Inductive.Graded
