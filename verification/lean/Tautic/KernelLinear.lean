import Tautic.KernelEquality
import Tautic.Linearize

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

inductive Form where
  | lit (c : Int)
  | atom (a : Term)
  | neg (a : Form)
  | add (a b : Form)
  | sub (a b : Form)
  | mul (a b : Form)

-- Mirrors ZFarkasVerifier.linearize. An application or a stuck elimination
-- is a single atom, with no assumptions on its value.
def parse : Term → Form
  | node (.intLit c) [] => .lit c
  | node (.intOp .neg) [(0,a)] => .neg (parse a)
  | node (.intOp .add) [(0,a),(0,b)] => .add (parse a) (parse b)
  | node (.intOp .sub) [(0,a),(0,b)] => .sub (parse a) (parse b)
  | node (.intOp .mul) [(0,a),(0,b)] => .mul (parse a) (parse b)
  | a => .atom a

def denote (v : Term → Int) : Form → Int
  | .lit c => c
  | .atom a => v a
  | .neg a => -denote v a
  | .add a b => denote v a + denote v b
  | .sub a b => denote v a - denote v b
  | .mul a b => denote v a * denote v b

-- A monomial lists its factors. A polynomial lists monomials with coefficients.
abbrev Poly := List (Terms × Int)

def product (v : Term → Int) : Terms → Int
  | [] => 1
  | a::m => v a * product v m

def total (v : Term → Int) : Poly → Int
  | [] => 0
  | (m,c)::p => c * product v m + total v p

def scaled (k : Int) (p : Poly) : Poly := p.map fun a => (a.1,k * a.2)
def shifted (m : Terms) (c : Int) (p : Poly) : Poly := p.map fun a => (m ++ a.1,c * a.2)

def times : Poly → Poly → Poly
  | [], _ => []
  | (m,c)::p, q => shifted m c q ++ times p q

def expand : Form → Poly
  | .lit c => [([],c)]
  | .atom a => [([a],1)]
  | .neg a => scaled (-1) (expand a)
  | .add a b => expand a ++ expand b
  | .sub a b => expand a ++ scaled (-1) (expand b)
  | .mul a b => times (expand a) (expand b)

theorem product_append (a b : Terms) : product v (a ++ b) = product v a * product v b := by
  induction a <;> simp [product,Int.mul_assoc, *]

theorem product_perm {a b : Terms} (h : a.Perm b) : product v a = product v b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [product,ih]
  | swap => simp [product,Int.mul_left_comm]
  | trans _ _ p q => exact p.trans q

theorem total_append (p q : Poly) : total v (p ++ q) = total v p + total v q := by
  induction p with
  | nil => simp [total]
  | cons a p ih => simp [total,ih,Int.add_assoc]

theorem total_scaled (k : Int) (p : Poly) : total v (scaled k p) = k * total v p := by
  induction p with
  | nil => simp [scaled,total]
  | cons a p ih =>
    have ih : total v (List.map _ p) = _ := ih
    simp [scaled,total,ih,Int.mul_add,Int.mul_assoc]

theorem total_shifted (m : Terms) (c : Int) (p : Poly) :
    total v (shifted m c p) = c * product v m * total v p := by
  induction p with
  | nil => simp [shifted,total]
  | cons a p ih =>
    have ih : total v (List.map _ p) = _ := ih
    simp only [shifted,List.map_cons,total,ih,product_append,Int.mul_add]
    simp [Int.mul_assoc,Int.mul_left_comm]

theorem total_times (p q : Poly) : total v (times p q) = total v p * total v q := by
  induction p with
  | nil => simp [times,total]
  | cons a p ih => simp [times,total,total_append,total_shifted,ih,Int.add_mul]

theorem expand_exact (a : Form) : total v (expand a) = denote v a := by
  induction a <;>
    simp [expand,denote,total,product,total_append,total_scaled,total_times,Int.sub_eq_add_neg, *]

def monomials (p : Poly) : List Terms := p.map (·.1)
def keys (a : Form) : List Terms := monomials (expand a)

-- Monomials with the same factors in another order share one key.
def index (ms : List Terms) (m : Terms) (h : m ∈ ms) : Fin ms.length :=
  (ms.findFinIdx? (m.isPerm ·)).get (by
    rw [List.isSome_findFinIdx?]
    exact List.any_eq_true.mpr ⟨m,h,List.isPerm_iff.mpr (.refl m)⟩)

theorem index_exact {ms : List Terms} {m} (h : m ∈ ms) :
    product v ms[index ms m h] = product v m := by
  have p : m.isPerm ms[index ms m h] := by
    unfold index
    exact (List.findFinIdx?_eq_some_iff.mp (Option.some_get _).symm).1
  exact (product_perm (List.isPerm_iff.mp p)).symm

def valuation (v : Term → Int) (ms : List Terms) (i : Nat) := product v (ms[i]?.getD [])

def table (ms : List Terms) : (p : Poly) → monomials p ⊆ ms → Lin ms.length
  | [], _ => Arithmetic.lit _ 0
  | (m,c)::p, h => Arithmetic.add
      (if m.isEmpty then Arithmetic.lit _ c
        else Arithmetic.scale c (basis _ (index ms m (h (by simp [monomials])))))
      (table ms p (fun _ q => h (List.mem_cons_of_mem _ q)))

theorem table_exact {ms : List Terms} (p : Poly) (h : monomials p ⊆ ms) :
    Arithmetic.eval (table ms p h) (valuation v ms) = total v p := by
  induction p with
  | nil => simp [table,total]
  | cons a p ih =>
    obtain ⟨m,c⟩ := a
    simp only [table,Arithmetic.eval_add,ih,total]
    split
    · rename_i e
      rw [List.isEmpty_iff.mp e]
      simp [product]
    · have k := index_exact (v := v) (h (show m ∈ monomials ((m,c)::p) by simp [monomials]))
      simp only [Arithmetic.eval_scale,eval_basis,valuation]
      rw [List.getElem?_eq_getElem (Fin.isLt _)]
      exact congrArg (c * · + total v p) k

def compile (ms : List Terms) (a : Form) (h : keys a ⊆ ms) : Lin ms.length := table ms (expand a) h

theorem compile_exact {ms : List Terms} (a : Form) (h : keys a ⊆ ms) :
    Arithmetic.eval (compile ms a h) (valuation v ms) = denote v a :=
  (table_exact _ h).trans (expand_exact a)

end Tautic.Kernel.Linear
