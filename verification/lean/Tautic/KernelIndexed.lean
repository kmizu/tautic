import Tautic.KernelMotive

namespace Tautic.Kernel.Indexed
open Term Stage Positive

variable {r : Rules} {d : DataSpec} {ι : Type} {i j : ι} {x y u v m : Term}
  {f n : String} {xs ys : Terms} {bs : List Branch}

-- A family refines data with the allowed index at a constructor and the
-- corresponding indices of its recursive projections. Both are relations.
-- A projection may be an application of a higher-order constructor field.
structure Family (d : DataSpec) (ι : Type) where
  accepts : ι → Term → Prop
  projects : ι → Term → ι → Term → Prop
  child : ∀ {i v j y}, projects i v j y → d.child v y

variable {F : Family d ι}

inductive At (r : Rules) (F : Family d ι) : ι → Term → Prop where
  | intro {i x} (data : Data r d x)
      (index : ∀ {v}, Steps r x v → Constructor v → F.accepts i v)
      (children : ∀ {v j y}, Steps r x v → Constructor v → F.projects i v j y → At r F j y) :
      At r F i x

theorem At.data (h : At r F i x) : Data r d x := by cases h; assumption

theorem At.index (h : At r F i x) (s : Steps r x v) (c : Constructor v) :
    F.accepts i v := by cases h with | intro _ p _ => exact p s c

theorem At.project (h : At r F i x) (s : Steps r x v) (c : Constructor v)
    (p : F.projects i v j y) : At r F j y := by
  cases h with | intro _ _ q => exact q s c p

theorem At.steps (h : At r F i x) (s : Steps r x y) : At r F i y :=
  ⟨h.data.steps s,fun p => h.index (s.trans p),fun p => h.project (s.trans p)⟩

def fiber (r : Rules) (F : Family d ι) (i : ι) : Candidate r where
  mem := At r F i
  sn h := h.data.sn
  reduce h s := h.steps (.tail .refl s)
  expand := by
    intro t n k
    have red {v} (s : Steps r t v) (c : Constructor v) : At r F i v := by
      cases s with
      | refl => exact False.elim (n.noData c.data)
      | tail p q =>
        obtain ⟨_,a,b⟩ := p.first q
        exact (k a).steps b
    exact ⟨.expand n (fun s => (k s).data),fun s c => (red s c).index .refl c,
      fun s c => (red s c).project .refl c⟩

theorem construct (h : Data r d (apps (ctor f n) xs))
    (shape : ∀ ys, Many r xs ys → F.accepts i (apps (ctor f n) ys) ∧
      ∀ j y, F.projects i (apps (ctor f n) ys) j y → At r F j y) :
    At r F i (apps (ctor f n) xs) := by
  refine ⟨h,?_,?_⟩
  · intro v s _
    obtain ⟨ys,rfl,p⟩ := ctor_reduct s
    exact (shape ys p).1
  · intro v j y s _ pr
    obtain ⟨ys,rfl,p⟩ := ctor_reduct s
    exact (shape ys p).2 _ _ pr

def only (F : Family d ι) (i : ι) : DataSpec :=
  ⟨fun v => d.valid v ∧ F.accepts i v,fun _ _ => False⟩

theorem At.specialize (h : At r F i x) : Data r (only F i) x := by
  refine ⟨h.data.sn,fun s => h.data.canonical s,fun s c => ⟨h.data.valid s c,h.index s c⟩,?_⟩
  rintro _ ⟨_,_,_,q⟩
  exact False.elim q

theorem impossible (h : At r F i x)
    (empty : ∀ v, Constructor v → d.valid v → ¬ F.accepts i v) :
    (Candidate.bottom r).mem x := by
  refine ⟨h.data.sn,?_⟩
  intro v s q
  exact (h.data.canonical s q).resolve_right fun c =>
    empty v c (h.data.valid s c) (h.index s c)

def motive (F : Family d ι) (P : ι → Term → Candidate r)
    (stable : ∀ i x y, At r F i x → Steps r x y → P i x = P i y) :
    Motive r d ι where
  fiber := fiber r F
  data _ _ h := At.data h
  result := P
  stable := stable

-- Only reachable branches are required for coverage. The branch receives
-- both the correct index of each field and its strict size bound.
theorem eliminate (C : Candidate r) (ok : Stable r) {U : Bound r d}
    (h : At r F i x) (size : Next U x) (params : ∀ p ∈ xs, SN r p) (sm : SN r m)
    (branches : ∀ b ∈ bs, SN r b.2.2) (cover : Covered r (only F i) f bs)
    (body : ∀ v fs b, Steps r x v → d.valid v → F.accepts i v → Hits r f v bs fs b →
      (∀ j y, F.projects i v j y → At r F j y ∧ Below U y) →
      C.mem (subst (replace fs) b)) :
    C.mem (casesOn f xs m x bs) := by
  apply Data.eliminate C ok h.specialize params sm branches cover
  intro v fs b s a k
  have c : Constructor v := by
    obtain ⟨_,_,e,_⟩ := k
    exact ⟨_,_,_,e⟩
  exact body v fs b s a.1 a.2 k
    (fun _ _ p => ⟨h.project s c p,size.2 ⟨v,s,c,F.child p⟩⟩)

end Tautic.Kernel.Indexed
