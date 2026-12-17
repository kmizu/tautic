import Tautic.KernelSizes

namespace Tautic.Kernel.Sized
open Term Stage Native

open Positive
variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

def plainTy : Ty → Bool
  | .data _ => false
  | .arr a b => plainTy a && plainTy b
  | _ => true

def positive : Ty → Bool
  | .arr a b => plainTy a && positive b
  | _ => true

def ordinary (r : Rules) : Ty → Candidate r
  | .arr a b => Model.arrow (ordinary r a) (ordinary r b)
  | _ => Candidate.top r

def field (r : Rules) : Ty → Positive.Field r
  | .data _ => .self
  | .arr a b => .pi (ordinary r a) (fun _ => field r b)
  | _ => .ordinary (Candidate.top r)

-- The type of the domain of a positive function field is independent of
-- both the family interpretation and its current size approximation.
theorem domain {s} (p : plainTy a) : interp U (Ty.mark s a) = ordinary r a := by
  induction a with
  | data => contradiction
  | int | str => rfl
  | arr _ _ i j =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp p
    rw [Ty.mark,interp,ordinary,i h,j k]

theorem build_field (p : positive a) (h : (interp U (Ty.mark .any a)).mem x) :
    fieldsOf r d (field r a) x := by
  induction a generalizing x with
  | int | str | data => exact h
  | arr a b _ ih =>
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp p
    refine ⟨Candidate.sn _ h,?_⟩
    rw [Ty.mark,interp,domain l] at h
    exact fun y hy => ih m (h y hy)

-- A functional field is smaller only when applied to admissible
-- arguments. Positivity ensures that the restriction is in the codomain.
theorem take_field {s} (p : positive a) (h : fieldsOf r d (field r a) x)
    (k : ∀ xs, Arguments r (field r a) xs → (layer U s).mem (apps x xs)) :
    (interp U (Ty.mark s a)).mem x := by
  induction a generalizing x with
  | int | str => exact h
  | data => exact k [] .self
  | arr a b _ ih =>
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp p
    rw [Ty.mark,interp,domain l]
    intro y hy
    exact ih m (h.2 y hy) (fun xs q => k (y::xs) (.pi hy q))

structure Schema where
  name : String
  constructors : List (String × List Ty)
  deriving Repr

def Schema.find (S : Schema) (n : String) :=
  (S.constructors.find? (fun c => c.1 == n)).map Prod.snd

def Schema.layout (S : Schema) (r : Rules) : Layout r where
  name := S.name
  params := 0
  accepts n _ fs := ∃ as, S.find n = some as ∧ as.all positive ∧ as.length = fs.length
  field n _ _ i := field r (((S.find n).getD [])[i]?.getD .int)
  stable := by
    rintro _ _ _ _ _ ⟨as,h,p,l⟩ _ a
    exact ⟨⟨as,h,p,l.trans (many_len a)⟩,rfl⟩

def Schema.data (S : Schema) (r : Rules) := (S.layout r).family.data

variable {S : Schema} {n : String} {V : Bound r (S.data r)}

def fields (U : Bound r d) (s : Size) (as : List Ty) :=
  as.map (fun a => interp U (Ty.mark s a))

theorem constructor_ok (h : S.find n = some as) (p : as.all positive)
    (args : Args r (fields V .any as) xs) :
    (S.layout r).Good n [] xs := by
  refine ⟨⟨as,h,p,by simpa [fields] using args.length.symm⟩,?_⟩
  intro i x e
  obtain ⟨_,a,m⟩ := args.select e
  rw [fields,List.getElem?_map] at a
  obtain ⟨y,z,rfl⟩ := Option.map_eq_some_iff.mp a
  have pos := List.all_eq_true.mp p _ (List.mem_of_getElem? z)
  simp only [Schema.layout,h,Option.getD_some,z]
  exact build_field pos m

theorem ctor_mem (V : Bound r (S.data r)) (h : S.find n = some as) (p : as.all positive) :
    (interp V (Ty.chain (as.map (Ty.mark .any)) (.data .any))).mem (ctor S.name n) := by
  rw [chain_interp,List.map_map]
  exact constructor_mem (S.layout r) n [] rfl (by simp) (fun _ a => constructor_ok (V := V) h p a)

theorem make_args {cs : List (Candidate r)} (len : cs.length = xs.length)
    (point : ∀ (i : Nat) c x, cs[i]? = some c → xs[i]? = some x → c.mem x) :
    Args r cs xs := by
  induction cs generalizing xs with
  | nil => cases xs <;> first | exact .nil | contradiction
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      exact .cons (point 0 _ _ rfl rfl) (ih (Nat.succ.inj len)
        (fun i _ _ p q => point (i+1) _ _ p q))

theorem project_fields {s ps} (h : (layer V s).mem t)
    (q : Steps r t (apps (ctor S.name n) (ps ++ xs))) (len : ps.length = 0)
    (e : S.find n = some as) (good : (S.layout r).Good n ps xs) :
    Args r (fields V s.project as) xs := by
  obtain ⟨ds,m,pos,l⟩ := good.1
  rw [e] at m
  cases m
  apply make_args (by simpa [fields])
  intro i c y z atY
  rw [fields,List.getElem?_map] at z
  obtain ⟨a,atA,rfl⟩ := Option.map_eq_some_iff.mp z
  have p := List.all_eq_true.mp pos a (List.mem_of_getElem? atA)
  have same : (S.layout r).field n ps xs i = field r a := by
    simp only [Schema.layout,e,atA,Option.getD_some]
  apply take_field p
  · rw [← same]; exact good.2 i y atY
  · intro us ok
    rw [← same] at ok
    exact layer_project h
      (FamilySpec.projection (F := (S.layout r).family) q len atY ok)

end Tautic.Kernel.Sized
