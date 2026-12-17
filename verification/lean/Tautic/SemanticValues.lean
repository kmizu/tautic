import Tautic.SemanticView

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

-- Existential packaging is only an interface. Every admissible value
-- lives in a particular small carrier selected by its type and code.
abbrev Obj := Σ α : Type, α
def box {α : Type} (x : α) : Obj := ⟨α,x⟩

def read (s : Space) (v : Obj) : s.carrier :=
  if h : v.1 = s.carrier then cast h v.2 else s.seed

def Holds (s : Space) (v : Obj) := ∃ x : s.carrier, v = box x

theorem read_box (s : Space) (x : s.carrier) : read s (box x) = x := by
  simp [read,box]

theorem Holds.recover {s : Space} {v : Obj} (p : Holds s v) : box (read s v) = v := by
  obtain ⟨x,rfl⟩ := p
  rw [read_box]

structure Good (r : Rules) (a x : Code) (v : Obj) : Prop where
  ok : Is x a
  has : Holds (space r a x) v

variable {r : Rules} {a b x y f : Code} {v w : Obj} {n : Nat} {s i : SortK}

theorem Good.exists (r) (h : Is x a) : ∃ v, Good r a x v :=
  ⟨_,h,(space r a x).seed,rfl⟩

theorem Good.unit_eq (h : Good r a x v) (p : Formula a) : v = box () := by
  have k := h.has
  rw [space_proof _ _ p] at k
  obtain ⟨u,rfl⟩ := k
  rfl

def funSpace (r : Rules) (a b f : Code) :=
  arrow a (space r a) (fun x _ => space r (plug b x) (app f x))

def call (r : Rules) (a b f : Code) (v : Obj) (x : Code) (u : Obj) : Obj :=
  if h : Large (pi a b) ∧ Is x a then
    box (read (funSpace r a b f) v x h.2 (read (space r a x) u))
  else box ()

def close (r : Rules) (a b f : Code) (g : Code → Obj → Obj) : Obj :=
  if Large (pi a b) then
    box (α := (funSpace r a b f).carrier)
      (fun x _ u => read (space r (plug b x) (app f x)) (g x (box u)))
  else box ()

theorem close_good {g} (p : Is f (pi a b)) : Good r (pi a b) f (close r a b f g) := by
  refine ⟨p,?_⟩
  obtain ⟨_,h,_⟩ := p
  cases h with
  | formula h =>
    have l : ¬ Large (pi a b) := by rintro ⟨_,_,k⟩; exact k.disjoint h
    rw [space_proof _ _ h,close,if_neg l]
    exact ⟨(),rfl⟩
  | data u =>
    have l : Large (pi a b) := ⟨_,_,u⟩
    rw [space_prod _ _ l,close,if_pos l]
    exact ⟨_,rfl⟩

theorem call_good (p : Is (app f x) (plug b x)) (q : Is x a)
    (d : Is (pi a b) (sort (piSort i s))) (c : ∀ y, Is y a → Is (plug b y) (sort s)) :
    Good r (plug b x) (app f x) (call r a b f v x w) := by
  refine ⟨p,?_⟩
  cases s with
  | prop =>
    have h : Formula (pi a b) := by cases i <;> exact sorted d
    have l : ¬ Large (pi a b) := by rintro ⟨_,_,k⟩; exact k.disjoint h
    rw [space_proof _ _ (sorted (c x q)),call,dif_neg (fun e => l e.1)]
    exact ⟨(),rfl⟩
  | type j =>
    have l : Large (pi a b) := by cases i <;> exact ⟨_,sorted d⟩
    rw [call,dif_pos ⟨l,q⟩]
    exact ⟨_,rfl⟩

theorem beta_val {g} (p : Good r a x w)
    (q : Good r (plug b x) (app f x) (g x w))
    (d : Is (pi a b) (sort (piSort i s))) (c : Is (plug b x) (sort s)) :
    call r a b f (close r a b f g) x w = g x w := by
  cases s with
  | prop =>
    have h : Formula (pi a b) := by cases i <;> exact sorted d
    have l : ¬ Large (pi a b) := by rintro ⟨_,_,k⟩; exact k.disjoint h
    rw [call,dif_neg (fun e => l e.1)]
    exact (q.unit_eq (sorted c)).symm
  | type j =>
    have l : Large (pi a b) := by cases i <;> exact ⟨_,sorted d⟩
    rw [call,dif_pos ⟨l,p.ok⟩,close,if_pos l,read_box,p.has.recover]
    exact q.has.recover

theorem call_ext (l : Large (pi a b)) (p : Good r (pi a b) f v) (q : Good r (pi a b) f w)
    (h : ∀ x u, Good r a x u → call r a b f v x u = call r a b f w x u) : v = w := by
  have pv := p.has
  have qw := q.has
  rw [space_prod _ _ l] at pv qw
  replace pv : Holds (funSpace r a b f) v := pv
  replace qw : Holds (funSpace r a b f) w := qw
  obtain ⟨v,rfl⟩ := pv
  obtain ⟨w,rfl⟩ := qw
  apply congrArg box
  funext x hx u
  have k := h x (box u) ⟨hx,u,rfl⟩
  rw [call,call,dif_pos ⟨l,hx⟩,dif_pos ⟨l,hx⟩,read_box,read_box,read_box] at k
  have e := congrArg (read (space r (plug b x) (app f x))) k
  simpa only [read_box] using e

end
end Tautic.Dependent.Sem
