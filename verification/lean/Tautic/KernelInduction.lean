import Tautic.KernelScope

namespace Tautic.Kernel
open Term

-- 'valid' checks nonrecursive fields, parameter and index information.
-- 'child' can select a direct field or apply a higher-order field to
-- allowed arguments. Neither predicate is assumed well founded.
structure DataSpec where
  valid : Term → Prop
  child : Term → Term → Prop

def Irred (r : Rules) (t : Term) := ∀ {u}, ¬ Step r t u

def Smaller (r : Rules) (d : DataSpec) (x t : Term) : Prop :=
  ∃ v, Steps r t v ∧ Constructor v ∧ d.child v x

inductive Data (r : Rules) (d : DataSpec) : Term → Prop where
  | intro {t} (sn : SN r t)
      (canonical : ∀ {u}, Steps r t u → Irred r u → FreeHead u ∨ Constructor u)
      (valid : ∀ {u}, Steps r t u → Constructor u → d.valid u)
      (children : ∀ {x}, Smaller r d x t → Data r d x) :
      Data r d t

namespace Data
variable {r : Rules} {d : DataSpec} {t u x : Term}

theorem sn (h : Data r d t) : SN r t := by cases h; assumption

theorem valid (h : Data r d t) (s : Steps r t u) (c : Constructor u) : d.valid u := by
  cases h with | intro _ _ p _ => exact p s c

theorem canonical (h : Data r d t) (s : Steps r t u) (nf : Irred r u) :
    FreeHead u ∨ Constructor u := by
  cases h with | intro _ p _ _ => exact p s nf

theorem smaller (h : Data r d t) (s : Smaller r d x t) : Data r d x := by
  cases h with | intro _ _ _ p => exact p s

theorem accessible (h : Data r d t) : Acc (Smaller r d) t := by
  induction h with
  | intro _ _ _ _ ih => exact .intro _ fun _ s => ih s

theorem steps (h : Data r d t) (s : Steps r t u) : Data r d u := by
  refine ⟨sn_steps h.sn s,fun p => h.canonical (s.trans p),fun p => h.valid (s.trans p),?_⟩
  rintro x ⟨v,p,c,g⟩
  exact h.smaller ⟨v,s.trans p,c,g⟩

theorem expand (n : Neutral r t) (k : ∀ {u}, Step r t u → Data r d u) :
    Data r d t := by
  refine ⟨.intro _ (fun _ s => (k s).sn),?_,?_,?_⟩
  · intro u s nf
    cases s with
    | refl =>
      rcases n.live with f | ⟨_,red⟩
      · exact .inl f
      · exact False.elim (nf red)
    | tail p s =>
      obtain ⟨_,a,b⟩ := p.first s
      exact (k a).canonical b nf
  · intro u s c
    cases s with
    | refl => exact False.elim (n.noData c.data)
    | tail p s =>
      obtain ⟨_,a,b⟩ := p.first s
      exact (k a).valid b c
  · rintro x ⟨v,s,c,g⟩
    cases s with
    | refl => exact False.elim (n.noData c.data)
    | tail p s =>
      obtain ⟨_,a,b⟩ := p.first s
      exact (k a).smaller ⟨v,b,c,g⟩

def candidate (r : Rules) (d : DataSpec) : Candidate r :=
  ⟨Data r d,sn,fun h s => h.steps (.tail .refl s),expand⟩

-- Accessibility is obtained for the actual semantic domain. Ill-founded
-- raw terms outside the domain cannot be used as recursive arguments.
def childRel (r : Rules) (d : DataSpec) (x t : {t // Data r d t}) :=
  Smaller r d x.val t.val

theorem children_wf (r : Rules) (d : DataSpec) : WellFounded (childRel r d) := by
  constructor
  rintro ⟨t,ht⟩
  have a := ht.accessible
  induction a with
  | intro t _ ih =>
    constructor
    rintro ⟨x,hx⟩ s
    exact ih x s hx

theorem recursor {P : Term → Prop}
    (body : ∀ t, Data r d t → (∀ x, Smaller r d x t → P x) → P t)
    (h : Data r d t) : P t := by
  have a := h.accessible
  induction a with
  | intro t _ ih => exact body t h (fun x s => ih x s (h.smaller s))

def empty : DataSpec := ⟨fun _ => False,fun _ _ => False⟩

theorem empty_bottom (h : Data r empty t) : (Candidate.bottom r).mem t := by
  refine ⟨h.sn,?_⟩
  intro u s nf
  rcases h.canonical s nf with free | c
  · exact free
  · exact False.elim (h.valid s c)

theorem no_closed_empty (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output)
    (closedTerm : inScope 0 t) :
    ¬ Data (e.rules δ strings) empty t :=
  fun h => bottom_uninhabited e δ closed strings closedTerm h.empty_bottom

end Data
end Tautic.Kernel
