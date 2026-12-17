import Tautic.KernelEquality
import Tautic.Linearize

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

inductive Form where
  | lit (c : Int)
  | atom (a : Term)
  | add (a b : Form)
  | sub (a b : Form)
  | scale (c : Int) (a : Form)

-- Mirrors ZFarkasVerifier.linearize. A nonlinear product, an application,
-- or a stuck elimination is a single key, with no assumptions on its value.
def parse : Term → Form
  | node (.intLit c) [] => .lit c
  | node (.intOp .neg) [(0,a)] => .scale (-1) (parse a)
  | node (.intOp .add) [(0,a),(0,b)] => .add (parse a) (parse b)
  | node (.intOp .sub) [(0,a),(0,b)] => .sub (parse a) (parse b)
  | node (.intOp .mul) [(0,node (.intLit c) []),(0,b)] => .scale c (parse b)
  | node (.intOp .mul) [(0,a),(0,node (.intLit c) [])] => .scale c (parse a)
  | a => .atom a

def denote (v : Term → Int) : Form → Int
  | .lit c => c
  | .atom a => v a
  | .add a b => denote v a + denote v b
  | .sub a b => denote v a - denote v b
  | .scale c a => c * denote v a

def keys : Form → Terms
  | .lit _ => []
  | .atom a => [a]
  | .add a b | .sub a b => keys a ++ keys b
  | .scale _ a => keys a

def index (xs : Terms) (x : Term) (h : x ∈ xs) : Fin xs.length :=
  (xs.finIdxOf? x).get (by
    cases p : xs.finIdxOf? x with
    | some => rfl
    | none => exact False.elim (List.finIdxOf?_eq_none_iff.mp p h))

theorem index_exact (h : x ∈ xs) : xs[index xs x h] = x := by
  unfold index
  exact (List.finIdxOf?_eq_some_iff.mp (Option.some_get _).symm).1

def valuation (v : Term → Int) (xs : Terms) (i : Nat) := v (xs[i]?.getD (var 0))

def compile (xs : Terms) : (a : Form) → keys a ⊆ xs → Lin xs.length
  | .lit c, _ => Arithmetic.lit _ c
  | .atom a, h => basis _ (index xs a (h (by simp [keys])))
  | .add a b, h => Arithmetic.add (compile xs a (fun _ p => h (List.mem_append_left _ p)))
      (compile xs b (fun _ p => h (List.mem_append_right _ p)))
  | .sub a b, h => Arithmetic.sub (compile xs a (fun _ p => h (List.mem_append_left _ p)))
      (compile xs b (fun _ p => h (List.mem_append_right _ p)))
  | .scale c a, h => Arithmetic.scale c (compile xs a h)

theorem compile_exact (a : Form) (h : keys a ⊆ xs) :
    Arithmetic.eval (compile xs a h) (valuation v xs) = denote v a := by
  induction a with
  | atom t =>
    let k := index xs t (h (by simp [keys]))
    rw [compile,eval_basis]
    change v (xs[k.val]?.getD _) = v t
    rw [List.getElem?_eq_getElem k.isLt]
    exact congrArg v (index_exact _)
  | _ => simp [compile,denote, *]

end Tautic.Kernel.Linear
