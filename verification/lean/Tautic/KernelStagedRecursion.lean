import Tautic.KernelStages
import Tautic.KernelModel

namespace Tautic.Kernel.Stage
open Term

variable {r : Rules} {d : DataSpec} {x y z t h b : Term} {xs ys : Terms} {k : Nat}

-- The telescope can include semantic parameters, indices and arbitrary
-- trailing arguments. Replacing any argument by a reduct must leave a
-- call with the same result interpretation in the telescope.
structure Telescope (r : Rules) (d : DataSpec) (ι : Type) where
  slot : ι → Nat
  code : ι → Term
  pos : ι → Nat
  args : ι → Terms
  guard : ι → Term
  result : ι → Candidate r
  sn : ∀ i x, x ∈ args i → SN r x
  sel : ∀ i, (args i)[pos i]? = some (guard i)
  good : ∀ i, Data r d (guard i)
  stable : ∀ i ys, Positive.Many r (args i) ys →
    ∃ j, slot j = slot i ∧ pos j = pos i ∧ args j = ys ∧ result j = result i

variable {ι : Type} {T : Telescope r d ι} {σ : Sub}

def Holds (T : Telescope r d ι) (σ : Sub) (i : ι) :=
  (T.result i).mem (apps (σ (T.slot i)) (T.args i))

def Implements (T : Telescope r d ι) (U : Bound r d) (σ : Sub) :=
  ∀ i, Below U (T.guard i) → Holds T σ i

-- The body can use any implementation of the recursive parameters on
-- smaller arguments. This judgment does not mention fix, group or SN.
def Body (T : Telescope r d ι) :=
  ∀ (U : Bound r d) (σ : Sub), Implements T U σ →
    ∀ i, Next U (T.guard i) →
      (T.result i).mem (apps (subst σ (T.code i)) (T.args i))

theorem probe (C : Candidate r) (k : Nat) (sn : ∀ x ∈ xs, SN r x) :
    C.mem (apps (var k) xs) := by
  induction xs using snoc generalizing C with
  | nil => exact C.variable_mem _
  | last ys y ih =>
    rw [apps_snoc]
    exact ih (Model.arrow (.top r) C) (fun x h => sn x (by simp [h])) y (sn y (by simp))

theorem sn_head (h : SN r (apps t xs)) : SN r t := by
  induction xs using snoc with
  | nil => exact h
  | last ys y ih =>
    rw [apps_snoc] at h
    exact ih (sn_child (h := .app) (l := []) (k := 0) (rs := [plain y]) h)

theorem Body.normal (p : Body T) (i : ι) : SN r (T.code i) := by
  have v : Implements T (below r d (T.guard i)) var :=
    fun j _ => probe _ _ (T.sn j)
  have a := p _ _ v i (data_next (T.good i))
  rw [subst_id] at a
  exact sn_head ((T.result i).sn a)

structure Linked (T : Telescope r d ι) (σ : Sub) : Prop where
  block : ∀ i, Block (σ (T.slot i)) (T.pos i) (subst σ (T.code i))
  head : ∀ i, SN r (σ (T.slot i))

theorem restrict (ok : Stable r) (l : Linked T σ)
    (ih : ∀ z, Relation.TransGen (Smaller r d) z x → ∀ j, Steps r z (T.guard j) → Holds T σ j) :
    Implements T (below r d x) σ := by
  intro i p
  refine when_constructor _ ok (l.block i) (l.head i)
    (edges_sn (by simpa [List.forall_mem_map] using T.sn i)) (T.sel i) p.1 ?_
  intro us y a e c
  obtain ⟨v,m,hv⟩ := a.atArg (T.sel i)
  rw [e] at m
  cases m
  obtain ⟨z,hz,sz⟩ := p.2 hv c
  obtain ⟨j,slot,pos,args,res⟩ := T.stable i us a
  have eq := T.sel j
  rw [args,pos,e] at eq
  have g := Option.some.inj eq
  -- A constructor reduct of a descendant need not itself be a syntactic
  -- field. Recover the recursive result by closing the induction hypothesis.
  have m := ih z hz j (g ▸ sz)
  unfold Holds at m
  rwa [slot,args,res] at m

theorem recursion (ok : Stable r) (l : Linked T σ) (p : Body T) (i : ι) : Holds T σ i := by
  suffices ∀ x, Data r d x → ∀ j, Steps r x (T.guard j) → Holds T σ j from
    this _ (T.good i) i .refl
  intro x hx
  have a := hx.accessible.transGen
  induction a with
  | intro x _ ih =>
    intro j s
    have v := restrict ok l (x := x) (fun z hz => ih z hz (descendant hx hz))
    exact (l.block j).expand _ ok (l.head j)
      (edges_sn (by simpa [List.forall_mem_map] using T.sn j))
      (T.sel j) (T.good j) (p _ _ v j ((data_next hx).steps s))

theorem single (ok : Stable r) (p : Body T) {a : Term} (ty : SN r a)
    (slot : ∀ i, T.slot i = 0) (code : ∀ i, T.code i = b) (pos : ∀ i, T.pos i = k)
    (i : ι) : (T.result i).mem (apps (fix k a b) (T.args i)) := by
  have l : Linked T (replace [fix k a b]) := by
    constructor
    · intro j
      rw [slot,code,pos]
      exact .single k a b
    · intro j
      rw [slot]
      exact fix_sn k ty (code j ▸ p.normal j)
  have h := recursion ok l p i
  unfold Holds at h
  rw [slot] at h
  exact h

theorem self_at {ds : List Member} {a : Term} {j : Nat} (sel : ds[j]? = some (k,a,b)) :
    replace (selves ds) (ds.length-1-j) = group ds j := by
  have lt : j < ds.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.getElem?_eq_none h] at sel
    cases sel
  have len : (selves ds).length = ds.length := by simp [selves]
  have hj : ds.length-1-j < (selves ds).reverse.length := by simp [len]; omega
  unfold replace
  rw [List.getElem?_eq_getElem hj,List.getElem_reverse]
  simp [selves,show ds.length - 1 - (ds.length - 1 - j) = j by omega]

theorem group_members (ok : Stable r) (p : Body T) (ds : List Member)
    (decl : ∀ i, ∃ j a, ds[j]? = some (T.pos i,a,T.code i) ∧ T.slot i = ds.length-1-j)
    (cover : ∀ m ∈ ds, SN r m.2.1 ∧ ∃ i, T.code i = m.2.2)
    (i : ι) : Holds T (replace (selves ds)) i := by
  have sn : ∀ j, SN r (group ds j) := by
    intro j
    apply group_sn
    intro m h
    obtain ⟨ty,q,e⟩ := cover m h
    exact ⟨ty,e ▸ p.normal q⟩
  apply recursion ok _ p
  constructor
  · intro j
    obtain ⟨q,a,h,e⟩ := decl j
    rw [e,self_at h]
    exact .many h
  · intro j
    obtain ⟨q,a,h,e⟩ := decl j
    rw [e,self_at h]
    exact sn q

end Tautic.Kernel.Stage
