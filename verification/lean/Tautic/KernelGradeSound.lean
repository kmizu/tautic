import Tautic.KernelGradeBlock

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {fs : List Fn} {f : Fn} {i n : Nat}

def members (fs : List Fn) := fs.map Fn.member
def Fn.fixpoint (f : Fn) := fix f.params.length f.type f.code

theorem member_at (e : fs[i]? = some f) : (members fs)[i]? = some f.member := by
  simp [members,e]

theorem param_probe (M : Interpretation r) (ps : List Signature) :
    Args r (ps.map (Signature.denote M)) (List.replicate ps.length (var 0)) := by
  induction ps with
  | nil => exact .nil
  | cons a as ih => exact .cons (Candidate.variable_mem _ 0) ih

def sample (P : Run r ds D) (e : fs[i]? = some f) : Request P fs :=
  ⟨i,f,e,_,var 0,param_probe P.M f.params,(Data.candidate r _).variable_mem 0⟩

theorem sig_eq (P : Run r ds D) (f : Fn) :
    (f.sig D).denote P.M = arrows (f.params.map (Signature.denote P.M))
      (Model.arrow (Data.candidate r (D.spec P.base)) (f.result.denote P.M)) := by
  rw [Fn.sig,Signature.curry,Signature.denote,Signature.denote,P.installed.data]

theorem mutual_mem (P : Run r ds D) (ty : ∀ g ∈ fs, SN r g.type)
    (p : passes ds D n fs) (e : fs[i]? = some f) :
    ((f.sig D).denote P.M).mem (group (members fs) i) := by
  have useGroup := group_members P.stable (bodies P p) (members fs)
  have len : (members fs).length = fs.length := List.length_map _
  have run : ∀ c, Holds (requests P fs) (replace (selves (members fs))) c := by
    apply useGroup
    · intro c
      exact ⟨c.i,_,member_at c.lookup,by rw [len]; rfl⟩
    · intro m hm
      obtain ⟨g,u,rfl⟩ := List.mem_map.mp hm
      obtain ⟨k,v⟩ := List.mem_iff_getElem?.mp u
      exact ⟨ty _ u,sample P v,rfl⟩
  rw [sig_eq P]
  apply curry
  intro xs h x hx
  have a := run ⟨i,f,e,xs,x,h,hx⟩
  change (f.result.denote P.M).mem
    (apps (replace (selves (members fs)) (fs.length-1-i)) (xs ++ [x])) at a
  rw [← len,self_at (member_at e),apps_snoc] at a
  exact a

theorem single_mem (P : Run r ds D) (ty : SN r f.type)
    (p : passes ds D n [f]) : ((f.sig D).denote P.M).mem f.fixpoint := by
  rw [sig_eq P]
  apply curry
  intro xs h x hx
  let c : Request P [f] := ⟨0,f,rfl,xs,x,h,hx⟩
  have eq : ∀ j : Request P [f], j.f = f :=
    fun j => List.mem_singleton.mp (List.mem_of_getElem? j.lookup)
  have a := Stage.single (b := f.code) (k := f.params.length) P.stable (bodies P p)
    ty (fun j => Nat.zero_sub j.i) (fun j => congrArg Fn.code (eq j))
    (fun j => congrArg (fun g => g.params.length) (eq j)) c
  change (f.result.denote P.M).mem (apps f.fixpoint (xs ++ [x])) at a
  rwa [apps_snoc] at a

end Tautic.Dependent.Link.Inductive.Graded
