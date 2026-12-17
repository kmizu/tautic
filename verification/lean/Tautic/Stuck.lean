import Tautic.DataComparison
namespace Tautic.Dependent.NbE.Stuck
open Direct Data

-- A frame is either an argument or the parameter/motive/branch payload of
-- a match. The scrutinee is the preceding stack, not part of that payload.
abbrev Part := Tree Arg
abbrev SyntaxPart := Tree (Option Tm)

inductive Quoted where
  | root (h : SyntaxPart)
  | elim (scrutinee : Quoted) (frame : SyntaxPart)

def push (env : Table) (s : Quoted) (p : Part) := Quoted.elim s (read env p)

def reassemble (env : Table) (h : Part) (xs : List Part) :=
  xs.foldl (push env) (.root (read env h))

def quotedEq (m k : Nat) : Quoted → Quoted → Bool
  | .root h, .root g => syntaxEq m k h g
  | .elim a x, .elim b y => quotedEq m k a b && syntaxEq m k x y
  | _, _ => false

def step (env : Table) (n k : Nat) (acc : Option Bool) (p : Part × Part) :=
  both acc fun _ => direct env n k p.1 p.2

def compareStack (env : Table) (n k : Nat) (h g : Part) (xs ys : List Part) :=
  both (direct env n k h g) fun _ =>
    if xs.length = ys.length then
      (xs.zip ys).foldl (step env n k) (some true)
    else some false

theorem reassemble_snoc (env h xs x) :
    reassemble env h (xs ++ [x]) = .elim (reassemble env h xs) (read env x) := by
  simp [reassemble, push]

theorem compare_snoc (env n k h g xs ys x y) :
    compareStack env n k h g (xs ++ [x]) (ys ++ [y]) =
      step env n k (compareStack env n k h g xs ys) (x,y) := by
  unfold compareStack
  cases direct env n k h g with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      by_cases e : xs.length = ys.length
      · simp [e, List.zip_append e, step, both]
      · simp [e, step, both]

private theorem reverse_stack (env n m k h g) (bound : n ≤ m) (xs ys : List Part) :
    Matches (compareStack env n k h g xs.reverse ys.reverse)
      (quotedEq m k (reassemble env h xs.reverse) (reassemble env g ys.reverse)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      have e : compareStack env n k h g [] [] = direct env n k h g := by
        unfold compareStack
        cases direct env n k h g with
        | none => rfl
        | some b => cases b <;> rfl
      rw [List.reverse_nil, e]
      exact (data_and_args env bound k).1 h g
    | cons y ys =>
      rw [List.reverse_cons, reassemble_snoc]
      simp [compareStack, reassemble, quotedEq, Matches, both, Option.bind_eq_some_iff]
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [List.reverse_cons, reassemble_snoc]
      simp [compareStack, reassemble, quotedEq, Matches, both, Option.bind_eq_some_iff]
    | cons y ys =>
      rw [List.reverse_cons, List.reverse_cons, compare_snoc, reassemble_snoc, reassemble_snoc, quotedEq]
      apply matches_both (ih ys)
      exact (data_and_args env bound k).1 x y

theorem stuck_agree (env n m k h g xs ys) (bound : n ≤ m) :
    Matches (compareStack env n k h g xs ys)
      (quotedEq m k (reassemble env h xs) (reassemble env g ys)) := by
  have p := reverse_stack env n m k h g bound xs.reverse ys.reverse
  rw [List.reverse_reverse, List.reverse_reverse] at p
  exact p

-- Opening an arity-k branch or mutual block prepends levels in reverse
-- order. Quotation makes them indices 0..k-1, shifting all captures by k.
def opened (d k : Nat) (captured : List Nat) :=
  (List.range k).foldl (fun e j => (d+j) :: e) captured

theorem open_step (d k e) : opened d (k+1) e = (d+k) :: opened d k e := by
  simp [opened, List.range_succ]

theorem fresh_index {d k i : Nat} (e : List Nat) (h : i < k) :
    (opened d k e)[i]? = some (d+k-i-1) ∧ d+k-(d+k-i-1)-1 = i := by
  constructor
  · induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [open_step]
      cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ, ih (by omega)]; congr 1; omega
  · omega

theorem capture_index {d l : Nat} (k i : Nat) (e : List Nat)
    (h : e[i]? = some l) (scope : l < d) :
    (opened d k e)[k+i]? = some l ∧ d+k-l-1 = (d-l-1)+k := by
  constructor
  · induction k with
    | zero => simpa [opened]
    | succ k ih => rw [open_step, Nat.succ_add, List.getElem?_cons_succ, ih]
  · omega

end Tautic.Dependent.NbE.Stuck
