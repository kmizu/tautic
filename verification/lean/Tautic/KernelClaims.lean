import Tautic.KernelLinear

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : List Terms} {v : Term → Int}

inductive Claim where
  | absurd
  | eq (x y : Term)
  | ne (x y : Term)
  | test (op : Cmp) (expected : Bool) (x y : Term)
  | both (a b : Claim)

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

-- A conjunction of two bounds, used as the product of the bounds.
def conjunction : Term → Option Claim
  | node .app [(0,node .app [(0,node (.ind "And") []),(0,p)]),(0,q)] => do
    let a ← equation p
    let b ← equation q
    return .both a b
  | _ => none

-- What a hypothesis may state, and what any proof may state.
def fact (t : Term) : Option Claim := equation t <|> conjunction t
def statement (t : Term) : Option Claim := target t <|> conjunction t

theorem target_statement {c} (h : target t = some c) : statement t = some c := by
  simp [statement,h]

theorem fact_statement {c} (h : fact t = some c) : statement t = some c := by
  unfold fact at h
  cases e : equation t with
  | some d =>
    rw [e] at h
    apply target_statement
    have k : target t = equation t := by
      unfold equation at e
      split at e
      · rfl
      · contradiction
    rw [k,e]; exact h
  | none =>
    rw [e] at h
    have k : conjunction t = some c := h
    have none_target : target t = none := by
      unfold conjunction at k
      split at k
      · rfl
      · contradiction
    simp [statement,none_target,k]

def integerValue (v : Term → Int) (x : Term) := denote v (parse x)

def truth (v : Term → Int) : Claim → Prop
  | .absurd => False
  | .eq x y => integerValue v x = integerValue v y
  | .ne x y => integerValue v x ≠ integerValue v y
  | .test c b x y => compareZ c (integerValue v x) (integerValue v y) = b
  | .both a b => truth v a ∧ truth v b

def atoms : Claim → List Terms
  | .absurd | .both _ _ => []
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

def goal (xs : List Terms) : (c : Claim) → atoms c ⊆ xs → Target xs.length
  | .absurd, _ | .both _ _, _ => .absurd
  | .eq x y, h => .eq
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p)))
  | .ne x y, h => .ne
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p)))
  | .test op b x y, h => classifyLin
      (compile xs (parse x) (fun _ p => h (List.mem_append_left _ p)))
      (compile xs (parse y) (fun _ p => h (List.mem_append_right _ p))) op b

theorem goal_exact (c : Claim) (h : atoms c ⊆ xs)
    (p : trueAt (valuation v xs) (goal xs c h)) : truth v c := by
  cases c with
  | test => rw [goal,classifyLin_exact,compile_exact,compile_exact] at p; exact p
  | absurd | both => exact False.elim p
  | _ => simpa [goal,trueAt,truth,integerValue,compile_exact] using p

-- A comparison as a polynomial that is at most zero.
def bound : Claim → Option Form
  | .test .le true x y => some (.sub (parse x) (parse y))
  | .test .le false x y => some (.add (.sub (parse y) (parse x)) (.lit 1))
  | .test .lt true x y => some (.add (.sub (parse x) (parse y)) (.lit 1))
  | .test .lt false x y => some (.sub (parse y) (parse x))
  | _ => none

theorem bound_exact {c f} (h : bound c = some f) (p : truth v c) : denote v f ≤ 0 := by
  unfold bound at h
  split at h <;> try contradiction
  all_goals
    cases h
    simp only [truth,compareZ,integerValue,decide_eq_true_eq,decide_eq_false_iff_not] at p
    simp only [denote]
    omega

-- The polynomial of a hypothesis, and whether it equals zero or is at most zero.
def known : Claim → Option (Form × Bool)
  | .eq x y | .test .eq true x y => some (.sub (parse x) (parse y),true)
  | .both a b => do
    let f ← bound a
    let g ← bound b
    return (.neg (.mul f g),false)
  | c => (bound c).map (·,false)

theorem known_exact {c f e} (h : known c = some (f,e)) (p : truth v c) :
    if e then denote v f = 0 else denote v f ≤ 0 := by
  unfold known at h
  split at h
  · cases h
    have p : integerValue v _ = integerValue v _ := p
    simp only [integerValue] at p
    simp [denote,p]
  · cases h
    simp only [truth,compareZ,integerValue,beq_iff_eq] at p
    simp [denote,p]
  · obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have q := Int.mul_nonneg_of_nonpos_of_nonpos (bound_exact ha p.1) (bound_exact hb p.2)
    simp only [denote]
    simp
    exact q
  · obtain ⟨a,ha,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    simpa using bound_exact ha p

end Tautic.Kernel.Linear
