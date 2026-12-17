import Tautic.SemanticValues

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

variable {r : Rules} {a b t x y f : Code} {v w u : Obj} {i j : SortK}

-- Reading a type yields a candidate for each semantic element.
def decode (r : Rules) (a : Code) (v : Obj) (x : Code) (u : Obj) : Candidate r :=
  if Formula a then read (props r) v
  else if h : Is x a then read (pred r a (space r a)) v x h (read (space r a x) u)
  else .top r

def sortVal (r : Rules) (i : SortK) : Obj := box (pred r (sort i) (space r (sort i))).seed

theorem sort_good (r i) : Good r (sort (next i)) (sort i) (sortVal r i) := by
  refine ⟨isSort _,?_⟩
  have h := sorted (isSort i)
  cases i <;> simp only [next,El] at h ⊢ <;> rw [space_type r h] <;> exact ⟨_,rfl⟩

theorem decode_sort (r i x u) : decode r (sort i) (sortVal r i) x u = .top r := by
  rw [decode,if_neg Formula.noSort,sortVal,read_box]
  split <;> rfl

theorem Good.raise (h : Good r (sort i) t v) (l : leq i j) : Good r (sort j) t v := by
  have k := h.has
  have s := sorted (h.ok.cumul l)
  refine ⟨h.ok.cumul l,?_⟩
  cases i <;> cases j <;> simp [leq] at l
  · exact k
  · rw [space_type r (sorted h.ok)] at k
    rw [space_type r s]
    exact k

structure Arg (r : Rules) (a : Code) where
  x : Code
  val : Obj
  good : Good r a x val

def piRelation (r : Rules) (a b : Code) (d : Obj) (g : Code → Obj → Obj)
    (f : Code) (v : Obj) : Candidate r :=
  .inter (fun z : Arg r a =>
    Kernel.Model.arrow (decode r a d z.x z.val)
      (decode r (plug b z.x) (g z.x z.val) (app f z.x) (call r a b f v z.x z.val)))

def piVal (r : Rules) (a b : Code) (d : Obj) (g : Code → Obj → Obj) : Obj :=
  if Formula (pi a b) then box (piRelation r a b d g (generic (pi a b)) (box ()))
  else box (α := (pred r (pi a b) (space r (pi a b))).carrier)
    (fun f _ v => piRelation r a b d g f (box v))

theorem pi_good {d g} (h : Is (pi a b) (sort i)) :
    Good r (sort i) (pi a b) (piVal r a b d g) := by
  refine ⟨h,?_⟩
  cases i with
  | prop =>
    rw [space_prop,piVal,if_pos (show Formula _ from sorted h)]
    exact ⟨_,rfl⟩
  | type n =>
    obtain ⟨_,k⟩ := sorted h
    rw [space_type r (sorted h),piVal,if_neg k.disjoint]
    exact ⟨_,rfl⟩

theorem pi_ext {d g g'} (h : ∀ x u, Good r a x u → g x u = g' x u) :
    piVal r a b d g = piVal r a b d g' := by
  have e : piRelation r a b d g = piRelation r a b d g' := by
    funext f v
    unfold piRelation
    congr 1
    funext z
    rw [h z.x z.val z.good]
  rw [piVal,piVal,e]

theorem decode_pi {d g} (p : Good r (pi a b) f v)
    (q : ∀ x, Is x a → Is (plug b x) (sort j)) (l : Is a (sort i)) :
    decode r (pi a b) (piVal r a b d g) f v = piRelation r a b d g f v := by
  by_cases h : Formula (pi a b)
  · have hc (x) (hx : Is x a) : Formula (plug b x) := by
      cases j with
      | prop => exact sorted (q x hx)
      | type n =>
        obtain ⟨_,u⟩ := l.form
        obtain ⟨_,k⟩ := sorted (q _ ⟨_,u,u.reflect⟩)
        exact False.elim (k.disjoint h.prod)
    rw [decode,if_pos h,piVal,if_pos h,read_box]
    unfold piRelation
    congr 1
    funext z
    simp only [decode, if_pos (hc _ z.good.ok)]
  · rw [decode,if_neg h,dif_pos p.ok,piVal,if_neg h,read_box,p.has.recover]

end
end Tautic.Dependent.Sem
