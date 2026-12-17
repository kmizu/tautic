import Tautic.Direct

namespace Tautic.Dependent.NbE.Direct
open Tm

-- One Scala EApp argument and the term obtained by quoting it.
structure Arg where
  value : View
  term : Tm
  reads : Reads value term

def apps (i : Nat) (xs : List Arg) := xs.foldl (fun t a => app t a.term) (var i)

def next (n : Nat) (acc : Option Bool) (p : Arg × Arg) :=
  both acc fun _ => compareValues n p.1.value p.2.value

def flat (n i j : Nat) (xs ys : List Arg) : Option Bool :=
  if i = j ∧ xs.length = ys.length then
    (xs.zip ys).foldl (next n) (some true)
  else some false

theorem apps_snoc (i xs x) : apps i (xs ++ [x]) = app (apps i xs) x.term := by
  simp [apps]

theorem flat_snoc (n i j xs ys x y) :
    flat n i j (xs ++ [x]) (ys ++ [y]) = next n (flat n i j xs ys) (x, y) := by
  by_cases h : xs.length = ys.length
  · by_cases e : i = j
    · simp [flat, h, e, List.zip_append h]
    · simp [flat, e, next, both]
  · simp [flat, h, next, both]

private theorem reverse_spine (i j n : Nat) (xs ys : List Arg) (m : Nat)
    (depth : n + xs.length < m) :
    Matches (flat n i j xs.reverse ys.reverse)
      (compareNF m (apps i xs.reverse) (apps j ys.reverse)).isSome := by
  induction xs generalizing m ys with
  | nil =>
    cases m with
    | zero => omega
    | succ m =>
      cases ys with
      | nil => by_cases e : i = j <;> simp [flat, apps, compareNF, e, Matches]
      | cons => simp [List.reverse_cons, apps_snoc, flat, compareNF, Matches, show apps i [] = var i by rfl]
  | cons x xs ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases ys with
      | nil => simp [List.reverse_cons, apps_snoc, flat, compareNF, Matches, show apps j [] = var j by rfl]
      | cons y ys =>
        rw [List.reverse_cons, List.reverse_cons, flat_snoc, apps_snoc, apps_snoc, compareNF]
        simp only [next, pure, bind, pair_some]
        simp only [List.length_cons] at depth
        exact matches_both (y := fun _ => compareValues n x.value y.value) (ih ys m (by omega)) (agree x.reads y.reads n m (by omega))

-- Scala compares levels and zipped spines. Reading back turns levels into
-- indices and spines into left-associated applications, one layer per EApp.
theorem scala_spine_agree {d i j n m : Nat} (hi : i < d) (hj : j < d)
    (xs ys : List Arg) (depth : n + xs.length < m) :
    Matches (flat n i j xs ys)
      (compareNF m (apps (d-i-1) xs) (apps (d-j-1) ys)).isSome := by
  have h := reverse_spine (d-i-1) (d-j-1) n xs.reverse ys.reverse m (by simpa)
  have eq : d-i-1 = d-j-1 ↔ i = j := by omega
  rw [List.reverse_reverse, List.reverse_reverse] at h
  simpa only [flat, eq] using h

end Tautic.Dependent.NbE.Direct
