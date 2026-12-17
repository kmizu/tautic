import Tautic.KernelConfluence

namespace Tautic.Kernel.Join
open Term Positive

variable {r : Rules} {t u v x y z a b m f : Term} {xs ys ps fs : Terms}
  {h : Head} {k : Nat} {es cs ds : Edges} {bs : List Branch}

open Reduce (normalize normal_form run)

-- Computational conversion on the accessible part of the raw language.
-- No eta, cumulativity or proof irrelevance is implicit in this relation.
inductive Convertible (r : Rules) : Term → Term → Prop where
  | here {x} : SN r x → Convertible r x x
  | next {x y} : SN r x → Step r x y → Convertible r x y
  | flip {x y} : Convertible r x y → Convertible r y x
  | chain {x y z} : Convertible r x y → Convertible r y z → Convertible r x z

theorem Convertible.endpoints (p : Convertible r t u) : SN r t ∧ SN r u := by
  induction p with
  | here sn => exact ⟨sn,sn⟩
  | next sn h => exact ⟨sn,sn.inv h⟩
  | flip _ ih => exact ih.symm
  | chain _ _ h k => exact ⟨h.1,k.2⟩

theorem reduces (sn : SN r t) (p : Steps r t u) : Convertible r t u := by
  induction p with
  | refl => exact .here sn
  | tail p h ih => exact .chain ih (.next (sn_steps sn p) h)

theorem Convertible.common (c : Coherent r) (p : Convertible r t u) : Common r t u := by
  induction p with
  | here => exact same
  | next _ h => exact ⟨_,.tail .refl h,.refl⟩
  | flip _ ih => exact symm ih
  | chain p _ i j =>
    obtain ⟨x,a,b⟩ := i
    obtain ⟨y,d,e⟩ := j
    obtain ⟨z,f,g⟩ := confluence c p.endpoints.2 b d
    exact ⟨z,a.trans f,e.trans g⟩

theorem from_common (a : SN r t) (b : SN r u) (p : Common r t u) : Convertible r t u := by
  obtain ⟨_,h,k⟩ := p
  exact .chain (reduces a h) (.flip (reduces b k))

theorem reduce_eq (c : Coherent r) (a : SN r t) (p : Steps r t u) :
    normalize r t a = normalize r u (sn_steps a p) := by
  obtain ⟨b,h,_⟩ := normal_form (sn_steps a p)
  exact strategy c a (p.trans b) h

theorem normal_iff (c : Coherent r) (a : SN r t) (b : SN r u) :
    normalize r t a = normalize r u b ↔ Common r t u := by
  constructor
  · intro e
    exact ⟨_,(normal_form a).1,e.symm ▸ (normal_form b).1⟩
  · rintro ⟨_,p,q⟩
    exact (reduce_eq c a p).trans (reduce_eq c b q).symm

def decideEq (a : SN r t) (b : SN r u) := normalize r t a == normalize r u b

theorem correct (c : Coherent r) (a : SN r t) (b : SN r u) :
    decideEq a b ↔ Convertible r t u := by
  rw [decideEq,beq_iff_eq,normal_iff c a b]
  exact ⟨from_common a b,Convertible.common c⟩

-- A failed fuel-limited normalization is inconclusive. A mismatch of
-- normal forms is conclusive for computational conversion.
def compare (r : Rules) (n : Nat) (t u : Term) : Option Bool :=
  let x := (run r n t).val
  let y := (run r n u).val
  if (Reduce.next r x).isNone && (Reduce.next r y).isNone then some (x == y)
  else none

theorem compare_sound {n k} (c : Coherent r) (a : SN r t) (b : SN r u)
    (p : compare r n t u = some k) : k = decideEq a b := by
  simp only [compare] at p
  split at p
  · rename_i q
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Reduce.normal_iff] at q
    rw [decideEq,strategy c a (run _ n _).property q.1,strategy c b (run _ n _).property q.2]
    exact (Option.some.inj p).symm
  · contradiction

theorem eventually (a : SN r t) (b : SN r u) :
    ∃ k, ∀ n ≥ k, compare r n t u = some (decideEq a b) := by
  obtain ⟨_,h,i,p⟩ := normal_form a
  obtain ⟨_,g,j,q⟩ := normal_form b
  refine ⟨max i j,?_⟩
  intro n l
  simp only [compare]
  rw [p n (by omega),q n (by omega),Reduce.normal_iff.mpr h,Reduce.normal_iff.mpr g]
  rfl

end Tautic.Kernel.Join
