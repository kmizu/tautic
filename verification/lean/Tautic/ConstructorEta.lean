import Tautic.DataComparison

namespace Tautic.Dependent.NbE.Data
open Direct Tm

-- Lambda bodies are already opened at a fresh variable by the exporter.
inductive Opened (α : Type) where
  | head (h : Head) (xs : Args α)
  | fn (body : Opened α)

mutual
  def mapTree {α β} (f : α → β) : Tree α → Tree β
    | .leaf x => .leaf (f x)
    | .node h xs => .node h (mapArgs f xs)
  def mapArgs {α β} (f : α → β) : Args α → Args β
    | .nil => .nil
    | .cons x xs => .cons (mapTree f x) (mapArgs f xs)
end

def snoc {α} (x : Tree α) : Args α → Args α
  | .nil => .cons x .nil
  | .cons y ys => .cons y (snoc x ys)

def liftArg (a : Arg) : Arg := ⟨rename Nat.succ a.value, wk a.term, a.reads.renameView _⟩
def newVar : Arg := ⟨.free 0, var 0, .free 0⟩
def lifted := Option.map wk

theorem read_lift (env h i xs) :
    readArgs env h i (mapArgs liftArg xs) = mapArgs lifted (readArgs env h i xs) := by
  induction xs using Args.rec
    (motive_1 := fun t => read env (mapTree liftArg t) = mapTree lifted (read env t))
    generalizing h i with
  | leaf => rfl
  | node _ _ ih => exact congrArg _ (ih _ _)
  | nil => rfl
  | cons x xs a b =>
    simp only [mapArgs, readArgs, b]
    split <;> simp [a, mapTree, lifted, wk]

theorem read_snoc (env h i xs) :
    readArgs env h i (snoc (.leaf newVar) xs) =
      snoc (.leaf (if skip env h (i + arity xs) then none else some (var 0)))
        (readArgs env h i xs) := by
  induction xs using Args.rec (motive_1 := fun _ => True) generalizing i with
  | leaf | node => trivial
  | nil => simp [snoc, readArgs, mask_skip, arity, read, newVar]; split <;> rfl
  | cons x xs _ ih =>
    simp only [snoc, readArgs, ih, arity, show i+1+arity xs = i+(arity xs+1) by omega]

def extendHead (xs : Args Arg) := snoc (.leaf newVar) (mapArgs liftArg xs)
def extendQuote (env : Table) (h : Head) (xs : Args (Option Tm)) :=
  snoc (.leaf (if skip env h (arity xs) then none else some (var 0))) (mapArgs lifted xs)

theorem extend_read (env h xs) :
    readArgs env h 0 (extendHead xs) = extendQuote env h (readArgs env h 0 xs) := by
  have len : arity (mapArgs liftArg xs) = arity xs := by
    induction xs using Args.rec (motive_1 := fun _ => True) <;> simp_all [arity, mapArgs]
  simp [extendHead, extendQuote, read_snoc, read_lift, len, arity_read]

def quoteOpened (env : Table) : Opened Arg → Opened (Option Tm)
  | .head h xs => .head h (readArgs env h 0 xs)
  | .fn b => .fn (quoteOpened env b)

def compareOpened (env : Table) (n k : Nat) :
    Nat → Opened Arg → Opened Arg → Option Bool
  | 0, _, _ => none
  | _+1, .head h xs, .head g ys => direct env n k (.node h xs) (.node g ys)
  | d+1, .fn x, .fn y => compareOpened env n k d x y
  | d+1, .fn x, .head g ys => compareOpened env n k d x (.head g (extendHead ys))
  | d+1, .head h xs, .fn y => compareOpened env n k d (.head h (extendHead xs)) y

def compareQuoted (env : Table) (m k : Nat) :
    Nat → Opened (Option Tm) → Opened (Option Tm) → Bool
  | 0, _, _ => false
  | _+1, .head h xs, .head g ys => syntaxEq m k (.node h xs) (.node g ys)
  | d+1, .fn x, .fn y => compareQuoted env m k d x y
  | d+1, .fn x, .head g ys => compareQuoted env m k d x (.head g (extendQuote env g ys))
  | d+1, .head h xs, .fn y => compareQuoted env m k d (.head h (extendQuote env h xs)) y

theorem constructor_eta (env : Table) {n m : Nat} (bound : n ≤ m) (k d : Nat)
    (x y : Opened Arg) : Matches (compareOpened env n k d x y)
      (compareQuoted env m k d (quoteOpened env x) (quoteOpened env y)) := by
  induction d generalizing x y with
  | zero => exact matches_none _
  | succ d ih =>
    cases x <;> cases y <;> simp only [quoteOpened, compareOpened, compareQuoted]
    · exact (data_and_args env bound k).1 (.node _ _) (.node _ _)
    · rw [← extend_read]; exact ih (.head _ _) _
    · rw [← extend_read]; exact ih _ (.head _ _)
    · exact ih _ _

end Tautic.Dependent.NbE.Data
