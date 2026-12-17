import Tautic.Spine
namespace Tautic.Dependent.NbE.Data
open Direct

-- Non-constructor nodes have no proof-erased positions. Binding names are
-- immaterial, but branch arity, recursive argument and selector are not.
inductive Tag where
  | variable (index : Nat)
  | fix (decreasing : Nat)
  | mutualFix (selected : Nat)
  | member (decreasing : Nat)
  | apply
  | casesOnInd (family : String) (params : Nat)
  | branch (name : String) (arity : Nat)
  | abstraction
  | product
  | neutral
  deriving DecidableEq

inductive Head where
  | rigid (tag : Tag)
  | ind (name : String)
  | ctor (family name : String)
  deriving DecidableEq

-- Flags are computed by checkInductive. Params are not included in fields.
structure Layout where
  params : Nat
  fields : List Bool

abbrev Table := String → String → Layout

def skip (env : Table) (h : Head) (i : Nat) : Bool :=
  match h with
  | .rigid _ | .ind _ => false
  | .ctor f c =>
    let l := env f c
    decide (l.params ≤ i) && l.fields[i - l.params]?.getD false

theorem parameters_relevant (env : Table) (f c : String) (i : Nat)
    (h : i < (env f c).params) : skip env (.ctor f c) i = false := by
  simp [skip, Nat.not_le.mpr h]

theorem proof_only (env : Table) (f c : String) (i : Nat) :
    skip env (.ctor f c) i = true ↔
      ∃ j, i = (env f c).params + j ∧ (env f c).fields[j]? = some true := by
  simp only [skip, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨_, (Nat.add_sub_of_le h).symm, ?_⟩
    cases e : (env f c).fields[i - (env f c).params]? <;> simp [e] at *
    assumption
  · rintro ⟨j, rfl, h⟩
    simp [h]

-- Connect the flags of a checked constructor to the sorts inferred in its
-- field telescope. Missing or stale metadata is not a checked layout.
theorem checked_skip {env : Table} {f c : String} {sorts : List SortK}
    (checked : (env f c).fields = sorts.map (fun s => decide (s = .prop))) (i : Nat) :
    skip env (.ctor f c) i = true ↔
      ∃ j, i = (env f c).params + j ∧ sorts[j]? = some .prop := by
  rw [proof_only, checked]
  simp [List.getElem?_map]

mutual
  inductive Tree (α : Type) where
    | leaf (a : α)
    | node (h : Head) (args : Args α)
  inductive Args (α : Type) where
    | nil
    | cons (a : Tree α) (as : Args α)
end

def arity {α} : Args α → Nat
  | .nil => 0
  | .cons _ xs => arity xs + 1

def mask (env : Table) : Head → List Bool
  | .rigid _ | .ind _ => []
  | .ctor f c => List.replicate (env f c).params false ++ (env f c).fields

theorem mask_skip (env h i) : (mask env h)[i]?.getD false = skip env h i := by
  cases h with
  | rigid | ind => simp [mask, skip]
  | ctor f c =>
    by_cases e : i < (env f c).params
    · rw [parameters_relevant env f c i e, mask, List.getElem?_append_left (by simpa)]
      simp [e]
    · rw [mask, List.getElem?_append_right (by simpa using Nat.le_of_not_lt e)]
      simp [skip, Nat.le_of_not_lt e]

-- Erase each proof to a common placeholder, retaining arity and position.
-- The syntax comparator below has no access to field flags.
mutual
  def read (env : Table) : Tree Arg → Tree (Option Tm)
    | .leaf a => .leaf (some a.term)
    | .node h xs => .node h (readArgs env h 0 xs)
  def readArgs (env : Table) (h : Head) (i : Nat) : Args Arg → Args (Option Tm)
    | .nil => .nil
    | .cons x xs =>
      .cons (if (mask env h)[i]?.getD false then .leaf none else read env x) (readArgs env h (i+1) xs)
end

theorem proof_irrelevance {env h i} (e : skip env h i = true) (x y xs) :
    readArgs env h i (.cons x xs) = readArgs env h i (.cons y xs) := by
  simp [readArgs, mask_skip, e]

theorem arity_read (env h i xs) : arity (readArgs env h i xs) = arity xs := by
  induction xs using Args.rec (motive_1 := fun _ => True) generalizing i <;>
    simp_all [arity, readArgs]

mutual
  def direct (env : Table) (n : Nat) : Nat → Tree Arg → Tree Arg → Option Bool
    | 0, _, _ => none
    | _+1, .leaf a, .leaf b => compareValues n a.value b.value
    | k+1, .node h xs, .node g ys =>
      if h = g ∧ arity xs = arity ys then fields env n k h 0 xs ys else some false
    -- A lambda against a partially applied constructor needs cross-head eta.
    -- Leave mixed pairs outside this model until their domains are known.
    | _+1, .leaf a, .node .. | _+1, .node .., .leaf a =>
      match a.value with
      | .fn _ | .exhausted => none
      | _ => some false
  def fields (env : Table) (n : Nat) : Nat → Head → Nat → Args Arg → Args Arg → Option Bool
    | 0, _, _, _, _ => none
    | _+1, _, _, .nil, .nil => some true
    | k+1, h, i, .cons x xs, .cons y ys =>
      both (if skip env h i then some true else direct env n k x y)
        fun _ => fields env n k h (i+1) xs ys
    | _+1, _, _, _, _ => some false
end

mutual
  def syntaxEq (m : Nat) : Nat → Tree (Option Tm) → Tree (Option Tm) → Bool
    | 0, _, _ => false
    | _+1, .leaf none, .leaf none => true
    | _+1, .leaf (some a), .leaf (some b) => (compareNF m a b).isSome
    | k+1, .node h xs, .node g ys =>
      decide (h = g) && decide (arity xs = arity ys) && argsEq m k xs ys
    | _+1, _, _ => false
  def argsEq (m : Nat) : Nat → Args (Option Tm) → Args (Option Tm) → Bool
    | 0, _, _ => false
    | _+1, .nil, .nil => true
    | k+1, .cons x xs, .cons y ys => syntaxEq m k x y && argsEq m k xs ys
    | _+1, _, _ => false
end

theorem data_and_args (env : Table) {n m : Nat} (bound : n ≤ m) (k : Nat) :
    (∀ x y, Matches (direct env n k x y) (syntaxEq m k (read env x) (read env y))) ∧
    (∀ h i xs ys, Matches (fields env n k h i xs ys)
      (argsEq m k (readArgs env h i xs) (readArgs env h i ys))) := by
  induction k with
  | zero => simp [direct, fields, matches_none]
  | succ k ih =>
    constructor
    · intro x y
      cases x <;> cases y
      · rename_i a b
        exact agree a.reads b.reads n m bound
      · rename_i a g ys
        cases e : a.value <;> simp [direct, e, syntaxEq, read, Matches]
      · rename_i h xs b
        cases e : b.value <;> simp [direct, e, syntaxEq, read, Matches]
      · rename_i h xs g ys
        by_cases eq : h = g
        · subst g
          by_cases len : arity xs = arity ys
          · simpa [direct, syntaxEq, read, arity_read, len] using ih.2 h 0 xs ys
          · simp [direct, syntaxEq, read, arity_read, len, Matches]
        · simp [direct, syntaxEq, read, eq, Matches]
    · intro h i xs ys
      cases xs <;> cases ys <;> simp only [fields, readArgs, mask_skip, argsEq, matches_some]
      rename_i x xs y ys
      cases k with
      | zero => split <;> simp [both, direct, fields, Matches]
      | succ k =>
        apply matches_both _ (ih.2 h (i+1) xs ys)
        split
        · exact matches_some true
        · exact ih.1 x y

theorem data_agree (env : Table) {n m k : Nat} (bound : n ≤ m)
    (x y : Tree Arg) {answer : Bool} (h : direct env n k x y = some answer) :
    syntaxEq m k (read env x) (read env y) = answer :=
  ((data_and_args env bound k).1 x y answer h).symm

end Tautic.Dependent.NbE.Data