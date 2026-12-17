import Tautic.KernelSignature
import Tautic.KernelFields

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec Model.arrow)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}


structure Description where
  id : Nat
  name : String
  arity : Nat
  ctors : List (String × List Signature)
  deriving Repr

def Description.find (D : Description) (n : String) :=
  (D.ctors.find? fun c => c.1 == n).map Prod.snd

def Description.layout (D : Description) (M : Interpretation r) : Layout r where
  name := D.name
  params := D.arity
  accepts n _ fs := ∃ args, D.find n = some args ∧
    args.all (positive D.id) ∧ args.length = fs.length
  field n _ _ i := component M D.id (((D.find n).getD [])[i]?.getD (.atom D.id))
  stable := by
    rintro _ _ _ _ _ ⟨args,h,p,l⟩ _ a
    exact ⟨⟨args,h,p,l.trans (many_len a)⟩,rfl⟩

def Description.spec (D : Description) (M : Interpretation r) := (D.layout M).family.data

def Description.extend (D : Description) (M : Interpretation r) :=
  assign M D.id (Kernel.Data.candidate r (D.spec M))

variable {D : Description} {name : String} {args prefix_ : List Signature}

theorem self (D : Description) (M : Interpretation r) :
    D.extend M D.id = Kernel.Data.candidate r (D.spec M) := by
  simp [Description.extend,assign]

theorem good_fields (e : D.find name = some args) (p : args.all (positive D.id))
    (v : Args r (args.map (Signature.denote (D.extend M))) xs) :
    (D.layout M).Good name ps xs := by
  refine ⟨⟨args,e,p,by simpa using v.length.symm⟩,?_⟩
  intro i x hx
  obtain ⟨_,h,m⟩ := v.select hx
  rw [List.getElem?_map] at h
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  have pos := List.all_eq_true.mp p s (List.mem_of_getElem? hs)
  simp only [Description.layout,e,hs,Option.getD_some]
  exact put pos m

theorem constructor (M : Interpretation r) (e : D.find name = some args)
    (p : args.all (positive D.id)) (l : prefix_.length = D.arity) :
    ((Signature.chain prefix_ (Signature.chain args (.atom D.id))).denote (D.extend M)).mem
      (Kernel.ctor D.name name) := by
  rw [Signature.curry,Signature.curry,Signature.denote,self]
  apply Kernel.Native.curry
  intro ps a
  have len : ps.length = D.arity := by simpa [l] using a.length
  exact constructor_mem (D.layout M) name ps len a.sn (fun _ h => good_fields e p h)

-- The range of each strictly positive function field can now use any
-- smaller candidate supplied by the caller. Nonrecursive domains use the
-- original interpretations, including other families in the library.
theorem project {A : Candidate r} {t : Term} (e : D.find name = some args)
    (good : (D.layout M).Good name ps xs)
    (q : Kernel.Steps r t (Kernel.apps (Kernel.ctor D.name name) (ps ++ xs)))
    (l : ps.length = D.arity)
    (smaller : ∀ x, Kernel.Smaller r (D.spec M) x t → A.mem x) :
    Args r (args.map (Signature.denote (assign M D.id A))) xs := by
  obtain ⟨as,h,p,len⟩ := good.1
  rw [e] at h
  cases h
  apply Kernel.Sized.make_args (by simpa)
  intro i a y ha hy
  rw [List.getElem?_map] at ha
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp ha
  have pos := List.all_eq_true.mp p s (List.mem_of_getElem? hs)
  have same : (D.layout M).field name ps xs i = component M D.id s := by
    simp only [Description.layout,e,hs,Option.getD_some]
  apply take (d' := D.spec M) pos
  · rw [← same]
    exact good.2 i y hy
  · intro us a
    rw [← same] at a
    exact smaller _ (Kernel.FamilySpec.projection (F := (D.layout M).family) q l hy a)

end Tautic.Dependent.Link.Inductive
