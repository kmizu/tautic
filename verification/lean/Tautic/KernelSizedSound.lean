import Tautic.KernelSizedBlock

namespace Tautic.Kernel.Sized
open Term Stage Native

variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}

variable {fs : List Fn} {f : Fn} {i : Nat}

variable {n : Nat}

def members (S : Schema) (fs : List Fn) := fs.map (Fn.member S)
def Fn.fixpoint (S : Schema) (f : Fn) :=
  fix f.params.length ((f.signature .any).raw S.name) f.code

theorem member_at (S : Schema) (e : fs[i]? = some f) :
    (members S fs)[i]? = some (f.member S) := by
  simp [members,e]

theorem param_probe (r d) (f : Fn) :
    Args r (f.params.map (unbounded r d)) (List.replicate f.params.length (var 0)) := by
  simpa only [List.map_map,List.length_map] using
    args_probe (below r d (var 0)) (f.params.map (Ty.mark .any))

def sample (r d) (e : fs[i]? = some f) : Request r d fs :=
  ⟨i,f,e,_,var 0,param_probe r d f,(Data.candidate r d).variable_mem 0⟩

theorem mutual_mem (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : passes S n fs) (e : fs[i]? = some f) :
    (interp V (f.signature .any)).mem (group (members S fs) i) := by
  have useGroup := group_members ok (bodies ok ar p) (members S fs)
  have len : (members S fs).length = fs.length := List.length_map _
  have run : ∀ c, Holds (requests r (S.data r) fs) (replace (selves (members S fs))) c := by
    apply useGroup
    · intro c
      exact ⟨c.i,_,member_at S c.lookup,by rw [len]; rfl⟩
    · intro m hm
      obtain ⟨g,u,rfl⟩ := List.mem_map.mp hm
      obtain ⟨k,v⟩ := List.mem_iff_getElem?.mp u
      exact ⟨raw_sn _ _,sample _ _ v,rfl⟩
  rw [signature_interp]
  apply curry
  intro xs h x hx
  have a := run ⟨i,f,e,xs,x,h,hx⟩
  change (unbounded _ _ f.result).mem
    (apps (replace (selves (members S fs)) (fs.length-1-i)) (xs ++ [x])) at a
  rw [← len,self_at (member_at S e),apps_snoc] at a
  exact a

theorem single_mem (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : passes S n [f]) : (interp V (f.signature .any)).mem (f.fixpoint S) := by
  rw [signature_interp]
  apply curry
  intro xs h x hx
  let c : Request r (S.data r) [f] := ⟨0,f,rfl,xs,x,h,hx⟩
  have eq : ∀ j : Request r (S.data r) [f], j.f = f :=
    fun j => List.mem_singleton.mp (List.mem_of_getElem? j.lookup)
  have a := single (b := f.code) (k := f.params.length) ok (bodies ok ar p)
    (raw_sn S.name (f.signature .any)) (fun j => Nat.zero_sub j.i)
    (fun j => congrArg Fn.code (eq j)) (fun j => congrArg (fun g => g.params.length) (eq j)) c
  change (unbounded _ _ f.result).mem (apps (f.fixpoint S) (xs ++ [x])) at a
  rwa [apps_snoc] at a

theorem checked_group (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : passes S n fs) (e : fs[i]? = some f) :
    SN r (group (members S fs) i) ∧ SN r f.code ∧ SN r ((f.signature .any).raw S.name) :=
  ⟨Candidate.sn _ (mutual_mem (V := below r _ (var 0)) ok ar p e),
   (bodies ok ar p).normal (sample r _ e),raw_sn _ _⟩

theorem checked_fix (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : passes S n [f]) :
    SN r (f.fixpoint S) ∧ SN r f.code ∧ SN r ((f.signature .any).raw S.name) :=
  ⟨Candidate.sn _ (single_mem (V := below r _ (var 0)) ok ar p),
   (bodies ok ar p).normal (sample r _ (i := 0) rfl),raw_sn _ _⟩


end Tautic.Kernel.Sized
