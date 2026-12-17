import Tautic.KernelGradeInfer

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}

structure Fn where
  params : List Signature
  result : Signature
  type : Term
  code : Term
  deriving Repr

def Fn.sig (f : Fn) (D : Description) :=
  Signature.chain f.params (.arrow (.atom D.id) f.result)

def Fn.signature (f : Fn) (D : Description) (s : Size) :=
  (f.params.map (grade D.id .any)).foldr Ty.arr (.arr (.data s) (grade D.id .any f.result))

def Fn.member (f : Fn) : Member := (f.params.length,f.type,f.code)

theorem fold_interp (ps : List Signature) (b : Ty) :
    interp P U ((ps.map (grade D.id .any)).foldr Ty.arr b) =
      arrows (ps.map (Signature.denote P.M)) (interp P U b) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons,List.foldr_cons,interp,ungraded,ih]
    rfl

theorem signature_interp (P : Run r ds D) (U : Bound r (D.spec P.base)) (f : Fn) (s) :
    interp P U (f.signature D s) =
      arrows (f.params.map (Signature.denote P.M))
        (Model.arrow (layer U s) (f.result.denote P.M)) := by
  rw [Fn.signature,fold_interp,interp,interp,ungraded]

structure Request (P : Run r ds D) (fs : List Fn) where
  i : Nat
  f : Fn
  lookup : fs[i]? = some f
  params : Terms
  guard : Term
  args : Args r (f.params.map (Signature.denote P.M)) params
  valid : Data r (D.spec P.base) guard

variable {fs : List Fn} {f : Fn} {i : Nat}


def requests (P : Run r ds D) (fs : List Fn) : Telescope r (D.spec P.base) (Request P fs) where
  slot c := fs.length-1-c.i
  code c := c.f.code
  pos c := c.f.params.length
  args c := c.params ++ [c.guard]
  guard c := c.guard
  result c := Signature.denote P.M c.f.result
  sn c := List.forall_mem_append.mpr ⟨c.args.sn,by simpa using c.valid.sn⟩
  sel c := by
    have k : c.params.length = c.f.params.length := by simpa using c.args.length
    rw [← k,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  good c := c.valid
  stable c ys m := by
    obtain ⟨qs,zs,rfl,p,q⟩ := many_parts m
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (many_len q).symm
    cases q with
    | cons h _ => exact ⟨⟨c.i,c.f,c.lookup,qs,z,Sized.args_steps c.args p,c.valid.steps h⟩,
        rfl,rfl,rfl,rfl⟩

def recTypes (D : Description) (fs : List Fn) := (fs.map (fun f => f.signature D .child)).reverse

theorem implementation (h : Implements (requests P fs) U σ) :
    Env P U (recTypes D fs) σ := by
  intro j a e
  obtain ⟨k,e⟩ := List.getElem?_eq_some_iff.mp e
  unfold recTypes at k e
  simp only [List.length_reverse,List.length_map] at k
  simp only [List.getElem_reverse,List.getElem_map,List.length_map] at e
  subst a
  rw [signature_interp]
  apply curry
  intro xs p x q
  let c : Request P fs := ⟨_,fs[fs.length-1-j],List.getElem?_eq_getElem _,xs,x,p,q.1⟩
  have l := h c q
  change (Signature.denote P.M _).mem (apps (σ (fs.length-1-(fs.length-1-j))) (xs ++ [x])) at l
  rwa [show fs.length-1-(fs.length-1-j) = j by omega,apps_snoc] at l


def passes (ds : List Description) (D : Description) (n : Nat) (fs : List Fn) :=
  fs.all fun f => check ds D n (some f.params.length) (recTypes D fs) f.code (f.signature D .root)

theorem bodies {n} (P : Run r ds D) (p : passes ds D n fs) : Body (requests P fs) := by
  intro U σ h c q
  have b := sound (List.all_eq_true.mp p _ (List.mem_of_getElem? c.lookup)) P U σ (implementation h)
  rw [signature_interp] at b
  change (c.f.result.denote P.M).mem (apps (subst σ c.f.code) (c.params ++ [c.guard]))
  rw [apps_snoc]
  exact invoke b c.args _ q

end Tautic.Dependent.Link.Inductive.Graded
