import Tautic.KernelSizedInfer

namespace Tautic.Kernel.Sized
open Term Stage Native

open Positive
variable {r : Rules} {d : DataSpec} {U : Bound r d} {t x : Term} {a b : Ty}
  {xs : Terms} {as : List Ty} {σ : Sub}

variable {Γ : List Ty} {S : Schema} {s : Size} {bs : List Branch}
  {V : Bound r (S.data r)}


structure Fn where
  params : List Ty
  result : Ty
  code : Term
  deriving Repr

def Fn.signature (f : Fn) (s : Size) :=
  Ty.chain (f.params.map (Ty.mark .any)) (.arr (.data s) (f.result.mark .any))

def Fn.member (S : Schema) (f : Fn) : Member :=
  (f.params.length,(f.signature .any).raw S.name,f.code)

def unbounded (r d) (a : Ty) := interp (below r d (var 0)) (a.mark .any)

theorem unmarked (U : Bound r d) (a : Ty) :
    interp U (a.mark .any) = unbounded r d a := by
  unfold unbounded
  induction a with
  | arr a b i j => simp only [Ty.mark,interp,i,j]
  | _ => rfl

theorem signature_interp (U : Bound r d) (f : Fn) (s) :
    interp U (f.signature s) =
      arrows (f.params.map (unbounded r d))
        (Model.arrow (layer U s) (unbounded r d f.result)) := by
  simp only [Fn.signature,chain_interp,interp,List.map_map,Function.comp_def,unmarked]

theorem args_steps {cs} {ys : Terms} (p : Args r cs xs) (h : Many r xs ys) :
    Args r cs ys := by
  induction p generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons => cases h
  | cons a _ ih =>
    cases ys with
    | nil => cases h
    | cons =>
      cases h with
      | cons s t => exact .cons (Candidate.steps _ a s) (ih t)

-- The index fixes the member, all parameters before the guard, and
-- the guard itself. Later parameters remain in the result candidate.
structure Request (r : Rules) (d : DataSpec) (fs : List Fn) where
  i : Nat
  f : Fn
  lookup : fs[i]? = some f
  params : Terms
  guard : Term
  args : Args r (f.params.map (unbounded r d)) params
  valid : Data r d guard

variable {fs : List Fn} {f : Fn} {i : Nat}


def requests (r d fs) : Telescope r d (Request r d fs) where
  slot c := fs.length-1-c.i
  code c := c.f.code
  pos c := c.f.params.length
  args c := c.params ++ [c.guard]
  guard c := c.guard
  result c := unbounded r d c.f.result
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
    | cons h _ => exact ⟨⟨c.i,c.f,c.lookup,qs,z,args_steps c.args p,c.valid.steps h⟩,
        rfl,rfl,rfl,rfl⟩

def recTypes (fs : List Fn) := (fs.map (fun f => f.signature .child)).reverse

theorem implementation (h : Implements (requests r d fs) U σ) :
    Env U (recTypes fs) σ := by
  intro j a e
  obtain ⟨k,e⟩ := List.getElem?_eq_some_iff.mp e
  unfold recTypes at k e
  simp only [List.length_reverse,List.length_map] at k
  simp only [List.getElem_reverse,List.getElem_map,List.length_map] at e
  subst a
  rw [signature_interp]
  apply curry
  intro xs p x q
  let c : Request r d fs := ⟨_,fs[fs.length-1-j],List.getElem?_eq_getElem _,xs,x,p,q.1⟩
  have l := h c q
  change (unbounded _ _ _).mem (apps (σ (fs.length-1-(fs.length-1-j))) (xs ++ [x])) at l
  rwa [show fs.length-1-(fs.length-1-j) = j by omega,apps_snoc] at l

def passes (S : Schema) (n : Nat) (fs : List Fn) :=
  fs.all fun f => check S n (some f.params.length) (recTypes fs) f.code (f.signature .root)

theorem bodies {n} (ok : Stable r) (ar : r.parameters S.name = some 0)
    (p : passes S n fs) : Body (requests r (S.data r) fs) := by
  intro U σ h c q
  have b := sound (List.all_eq_true.mp p _ (List.mem_of_getElem? c.lookup))
    U ok ar σ (implementation h)
  rw [signature_interp] at b
  change (unbounded _ _ _).mem (apps (subst σ c.f.code) (c.params ++ [c.guard]))
  rw [apps_snoc]
  exact invoke b c.args _ q


end Tautic.Kernel.Sized
