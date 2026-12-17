import Tautic.KernelSizedRaw

namespace Tautic.Kernel.Sized
open Term Stage Native


variable {r : Rules} {S : Schema} {D : Family} {n : Nat}

def constructor (name : String) (p : String × List Ty) : CtorEntry :=
  ⟨p.1,p.2.map (Ty.raw name),[],List.replicate p.2.length false⟩

def declaration (S : Schema) : Family :=
  ⟨S.name,[],[],.type 0,S.constructors.map (constructor S.name),false⟩

def original (c : CtorEntry) : String × Terms × Terms := (c.name,c.fields,c.indices)
def source (D : Family) :=
  (D.name,D.params,D.indices,D.level,D.constructors.map original)

def wellFormed (S : Schema) :=
  S.name != "False" &&
  (S.constructors.map Prod.fst).eraseDups.length == S.constructors.length &&
  S.constructors.all (fun c => c.2.all positive)

-- Replay the declaration from terms only. Supplied singleton and proof
-- flags are discarded. Re-encoding also checks the level and telescope.
def schema (n : Nat) (D : Family) : Option Schema := do
  let cs ← D.constructors.mapM fun c => do
    return (c.name,← c.fields.mapM (readTy D.name n))
  let S : Schema := ⟨D.name,cs⟩
  if wellFormed S && source D == source (declaration S) then some S else none

theorem schema_ok (p : schema n D = some S) :
    wellFormed S ∧ source D = source (declaration S) := by
  unfold schema at p
  obtain ⟨cs,_,m⟩ := Option.bind_eq_some_iff.mp p
  dsimp only at m
  split at m
  · rename_i h
    cases m
    exact ⟨(Bool.and_eq_true_iff.mp h).1,eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩
  · contradiction

def database (D : Family) : Registry :=
  ⟨fun f => if f == D.name then some D else if f == "False" then
    some ⟨"False",[],[],.prop,[],true⟩
    else if f == "Bool" then some ⟨"Bool",[],[],.type 0,
      [⟨"True",[],[],[]⟩,⟨"False",[],[],[]⟩],false⟩ else none,none⟩

theorem registered (p : schema n D = some S) :
    (database D).params S.name = some 0 := by
  have m := (schema_ok p).2
  simp only [source,declaration,Prod.mk.injEq] at m
  simp [database,Registry.params,m.1,m.2.1]

def SafeFamily (r : Rules) (D : Family) :=
  inScope 0 D.fullType ∧ SN r D.fullType ∧
  ∀ c ∈ D.constructors, (∀ a ∈ c.fields, inScope 0 a ∧ SN r a) ∧
    SN r (c.fields.foldr pi (ind D.name)) ∧ SN r (ctor D.name c.name)

theorem annotation (r : Rules) (name) (as : List Ty) :
    SN r ((as.map (Ty.raw name)).foldr pi (ind name)) := by
  induction as with
  | nil => exact raw_sn name (.data .any)
  | cons a _ ih => exact pi_sn (raw_sn name a) ih

theorem family_safe (r : Rules) (p : schema n D = some S) : SafeFamily r D := by
  have m := (schema_ok p).2
  simp only [source,declaration,Prod.mk.injEq] at m
  obtain ⟨nm,params,indices,level,cs⟩ := m
  have e : D.fullType = sort (.type 0) := by
    simp [Family.fullType,params,indices,level]
  unfold SafeFamily
  rw [e]
  refine ⟨by simp [sort,inScope],passive_sn trivial (by simp),?_⟩
  intro c hc
  have j := List.mem_map_of_mem (f := original) hc
  rw [cs] at j
  obtain ⟨d,k,g⟩ := List.mem_map.mp j
  obtain ⟨⟨_,as⟩,_,rfl⟩ := List.mem_map.mp k
  have fields := congrArg (fun t => t.2.1) g
  change as.map (Ty.raw S.name) = c.fields at fields
  rw [← fields,nm]
  refine ⟨?_,annotation _ _ _,passive_sn trivial (by simp)⟩
  intro a h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact ⟨raw_closed _ _,raw_sn _ _⟩


end Tautic.Kernel.Sized
