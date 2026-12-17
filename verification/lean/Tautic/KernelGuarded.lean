import Tautic.KernelRecursion
import Tautic.Guards

namespace Tautic.Kernel
open Tautic.Guards

variable {r : Rules} {d : DataSpec}

abbrev Domain (r : Rules) (d : DataSpec) := {v // Data r d v}

def key (c : Call r) (h : Admissible r d c) (member : Nat) : Nat × Domain r d :=
  (member,⟨c.guard,h.data⟩)

-- Here the child relation is *derived* from constructor projection after
-- reduction. Paths can include any number of aliases or nested projections.
theorem projected_calls_wf (r : Rules) (d : DataSpec) :
    WellFounded (Guards.call (Data.childRel r d)) :=
  Guards.calls_wf (Data.children_wf r d)

theorem guarded_recursion {ι : Type} (ok : Stable r)
    (calls : ι → Call r) (ready : ∀ i, Admissible r d (calls i)) (member : ι → Nat)
    (body : ∀ i, (∀ j, Guards.call (Data.childRel r d)
        (key (calls j) (ready j) (member j)) (key (calls i) (ready i) (member i)) →
        Realized (calls j)) →
      (calls i).result.mem (apps (calls i).unfolded (calls i).args))
    (i : ι) : Realized (calls i) := by
  let f := fun j => key (calls j) (ready j) (member j)
  have wf := InvImage.wf f (projected_calls_wf r d)
  induction i using wf.induction with
  | h i ih =>
    have a := ready i
    exact a.block.expand _ ok a.head
      (edges_sn (by simpa [List.forall_mem_map] using a.arguments))
      a.selected a.data (body i ih)

-- Field arities may be dependent: only *admissible* argument lists
-- are projected, including [] for direct recursion.
structure FamilySpec where
  name : String
  params : Nat
  allowed : String → Terms → Terms → Prop
  project : String → Terms → Terms → Nat → Terms → Prop

namespace FamilySpec

def data (F : FamilySpec) : DataSpec where
  valid t := ∃ n ps fs, t = apps (ctor F.name n) (ps ++ fs) ∧
    List.length ps = F.params ∧ F.allowed n ps fs
  child t u := ∃ n ps fs i field args, t = apps (ctor F.name n) (ps ++ fs) ∧
    List.length ps = F.params ∧ fs[i]? = some field ∧
    F.project n ps fs i args ∧ u = apps field args

variable {F : FamilySpec} {v : Term} {n : String} {ps fs args : Terms} {i : Nat} {field : Term}

theorem constructor_unique {m qs gs}
    (eq : apps (ctor F.name n) (ps ++ fs) = apps (ctor F.name m) (qs ++ gs))
    (len : ps.length = F.params) (len' : List.length qs = F.params) :
    n = m ∧ ps = qs ∧ fs = gs := by
  obtain ⟨e,a⟩ := apps_inj (by trivial) (by trivial) eq
  cases e
  exact ⟨rfl,List.append_inj a (len.trans len'.symm)⟩

theorem projection (s : Steps r v (apps (ctor F.name n) (ps ++ fs)))
    (len : ps.length = F.params) (atField : fs[i]? = some field)
    (req : F.project n ps fs i args) : Smaller r F.data (apps field args) v :=
  ⟨_,s,⟨_,_,_,rfl⟩,n,ps,fs,i,field,args,rfl,len,atField,req,rfl⟩

theorem fields (h : Data r F.data v)
    (s : Steps r v (apps (ctor F.name n) (ps ++ fs)))
    (len : ps.length = F.params) :
    F.allowed n ps fs ∧ ∀ i field args, fs[i]? = some field →
      F.project n ps fs i args → Data r F.data (apps field args) := by
  obtain ⟨m,qs,gs,e,l,ok⟩ := h.valid s ⟨_,_,_,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := constructor_unique e len l
  exact ⟨ok,fun _ _ _ a b => h.smaller (projection s len a b)⟩

theorem follows_field {root : Domain r F.data} {path : Path} (h : Data r F.data v)
    (p : Projects (Data.childRel r F.data) root path ⟨v,h⟩)
    (s : Steps r v (apps (ctor F.name n) (ps ++ fs)))
    (len : ps.length = F.params) (atField : fs[i]? = some field)
    (req : F.project n ps fs i args) :
    ∃ hx : Data r F.data (apps field args),
      Projects (Data.childRel r F.data) root (.child path true) ⟨apps field args,hx⟩ := by
  have c := projection s len atField req
  exact ⟨h.smaller c,.next p c⟩

theorem coverage {bs : List Branch} (ar : r.parameters F.name = some F.params)
    (all : ∀ n ps fs, F.allowed n ps fs →
      ∃ t, bs.find? (fun b : Branch => b.1 == n) = some (n,fs.length,t)) :
    Covered r F.data F.name bs := by
  rintro v _ ⟨n,ps,fs,rfl,len,a⟩
  obtain ⟨t,e⟩ := all n ps fs a
  exact ⟨fs,t,ps,n,rfl,ar.trans (congrArg some len.symm),e⟩

end FamilySpec
end Tautic.Kernel
