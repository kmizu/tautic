import Tautic.KernelLinear

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

inductive Claim where
  | absurd
  | eq (x y : Term)
  | ne (x y : Term)
  | test (op : Cmp) (expected : Bool) (x y : Term)

def comparison : Term → Term → Option Claim
  | node (.intOp op) [(0,x),(0,y)], node (.ctor "Bool" b) [] => do
    let expected ← match b with
      | "True" => some true
      | "False" => some false
      | _ => none
    let c ← match op with
      | .le => some Cmp.le
      | .lt => some Cmp.lt
      | .eq => some Cmp.eq
      | _ => none
    return .test c expected x y
  | _, _ => none

def equation : Term → Option Claim
  | node .app [(0,node .app [(0,node .app [(0,node (.ind "Eq") []),(0,a)]),(0,x)]),(0,y)] =>
    if a == intTy then some (.eq x y)
    else if a == ind "Bool" then comparison x y <|> comparison y x
    else none
  | _ => none

-- The two negative encodings are distinct. A negated integer equation
-- and a boolean comparison against False have the same arithmetic content.
def target : Term → Option Claim
  | node (.ind "False") [] => some .absurd
  | node .pi [(0,d),(1,node (.ind "False") [])] =>
    match equation d with
    | some (.eq x y) => some (.ne x y)
    | _ => none
  | t => equation t

def integerValue (v : Term → Int) (x : Term) := denote v (parse x)

def truth (v : Term → Int) : Claim → Prop
  | .absurd => False
  | .eq x y => integerValue v x = integerValue v y
  | .ne x y => integerValue v x ≠ integerValue v y
  | .test c b x y => compareZ c (integerValue v x) (integerValue v y) = b

def atoms : Claim → Terms
  | .absurd => []
  | .eq x y | .ne x y | .test _ _ x y => keys (parse x) ++ keys (parse y)

def classifyLin {n} (a b : Lin n) : Cmp → Bool → Target n
  | .le, true => .le (sub a b)
  | .le, false => .le (add (sub b a) (lit n 1))
  | .lt, true => .le (add (sub a b) (lit n 1))
  | .lt, false => .le (sub b a)
  | .eq, true => .eq a b
  | .eq, false => .ne a b

theorem classifyLin_exact {n} (a b : Lin n) (op : Cmp) (p : Bool) (ρ) :
    trueAt ρ (classifyLin a b op p) ↔ compareZ op (eval a ρ) (eval b ρ) = p := by
  cases op <;> cases p <;> simp [classifyLin,trueAt,compareZ] <;> omega

def goal (xs : Terms) : (c : Claim) → atoms c ⊆ xs → Target xs.length
  | .absurd, _ => .absurd
  | .eq x y, h => .eq
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p)))
  | .ne x y, h => .ne
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p)))
  | .test op b x y, h => classifyLin
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p))) op b

theorem goal_exact (c : Claim) (h : atoms c ⊆ xs) :
    trueAt (valuation v xs) (goal xs c h) ↔ truth v c := by
  cases c with
  | test => rw [goal,classifyLin_exact,compile_exact,compile_exact]; rfl
  | _ => simp [goal,trueAt,truth,integerValue,compile_exact]

end Tautic.Kernel.Linear
