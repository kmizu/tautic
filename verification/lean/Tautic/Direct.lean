import Tautic.NbE

namespace Tautic.Dependent.NbE.Direct
open Tm

-- A comparison view. The functions below delay opening closures until requested.
-- A lambda's annotation is never inspected by the direct comparator.
inductive View where
  | exhausted
  | universe (s : SortK)
  | free (i : Nat)
  | spine (f x : View)
  | fn (body : Unit → View)
  | prod (a : View) (body : Unit → View)

def view : Nat → Val → View
  | 0, _ => .exhausted
  | _+1, .universe s => .universe s
  | _+1, .free i => .free i
  | n+1, .spine f x => .spine (view n f) (view n x)
  | n+1, .fn _ b e => .fn fun _ =>
    match eval n (fresh e) b with
    | some v => view n v.val
    | none => .exhausted
  | n+1, .prod a b e => .prod (view n a) fun _ =>
    match eval n (fresh e) b with
    | some v => view n v.val
    | none => .exhausted

inductive Reads : View → Tm → Prop where
  | universe (s) : Reads (.universe s) (sort s)
  | free (i) : Reads (.free i) (var i)
  | spine {f x a b} : Reads f a → Reads x b → Reads (.spine f x) (app a b)
  | fn {f : Unit → View} {a b} : Reads (f ()) b → Reads (.fn f) (lam a b)
  | prod {v a b} {f : Unit → View} : Reads v a → Reads (f ()) b → Reads (.prod v f) (pi a b)

theorem view_reads (n : Nat) (v : Val) (r : Readback (meaning v))
    (h : reify n v = some r) : Reads (view n v) r.val := by
  induction n generalizing v with
  | zero => simp [reify] at h
  | succ n ih =>
    cases v with
    | «universe» | free => simp [reify] at h; subst r; constructor
    | spine f x =>
      cases hf : reify n f <;> cases hx : reify n x <;> simp [reify, hf, hx] at h
      obtain ⟨_, h⟩ := h
      subst r
      exact .spine (ih _ _ hf) (ih _ _ hx)
    | fn a b e | prod a b e =>
      cases ha : reify n a <;> cases he : eval n (fresh e) b <;> simp [reify, ha, he] at h
      rename_i u v
      cases hv : reify n v.val <;> simp [hv] at h
      subst r
      simp only [view, he]
      first
      | exact .fn (ih _ _ hv)
      | exact .prod (ih _ _ ha) (ih _ _ hv)

def rename (ρ : Ren) : View → View
  | .exhausted => .exhausted
  | .universe s => .universe s
  | .free i => .free (ρ i)
  | .spine f x => .spine (rename ρ f) (rename ρ x)
  | .fn f => .fn fun u => rename (liftR ρ) (f u)
  | .prod v f => .prod (rename ρ v) fun u => rename (liftR ρ) (f u)

theorem Reads.renameView {v a} (h : Reads v a) (ρ : Ren) :
    Reads (rename ρ v) (ren ρ a) := by
  induction h generalizing ρ with
  | free | «universe» => constructor
  | spine _ _ i j => exact .spine (i _) (j _)
  | fn _ i => exact .fn (i _)
  | prod _ _ i j => exact .prod (i _) (j _)

def extend (v : View) := View.spine (rename Nat.succ v) (.free 0)

theorem Reads.eta {v a} (h : Reads v a) :
    Reads (extend v) (app (wk a) (var 0)) :=
  .spine (h.renameView _) (.free 0)

-- Reserve none for exhaustion. Never eta-apply a non-function.
def both (x : Option Bool) (y : Unit → Option Bool) : Option Bool :=
  x.bind fun b => if b then y () else some false

def compareValues : Nat → View → View → Option Bool
  | 0, _, _ => none
  | _+1, .exhausted, _ | _+1, _, .exhausted => none
  | _+1, .universe a, .universe b => some (decide (a = b))
  | _+1, .free a, .free b => some (decide (a = b))
  | n+1, .spine f x, .spine g y =>
    both (compareValues n f g) fun _ => compareValues n x y
  | n+1, .prod a f, .prod b g =>
    both (compareValues n a b) fun _ => compareValues n (f ()) (g ())
  | n+1, .fn f, .fn g => compareValues n (f ()) (g ())
  | _+1, .fn _, .universe _ | _+1, .fn _, .prod .. |
    _+1, .universe _, .fn _ | _+1, .prod .., .fn _ => some false
  | n+1, .fn f, v => compareValues n (f ()) (extend v)
  | n+1, v, .fn f => compareValues n (extend v) (f ())
  | _, _, _ => some false

def Matches (x : Option Bool) (b : Bool) := ∀ c, x = some c → c = b

theorem matches_both {x y a b} (hx : Matches x a) (hy : Matches (y ()) b) :
    Matches (both x y) (a && b) := by
  cases x with
  | none => simp [Matches, both]
  | some c =>
    have h := hx c rfl
    subst a
    cases c <;> simp_all [Matches, both]

theorem matches_some (b : Bool) : Matches (some b) b := by simp [Matches]
theorem matches_none (b : Bool) : Matches none b := by simp [Matches]

theorem pair_some {p q r : Prop} (x : Option (PLift p)) (y : Option (PLift q))
    (f : PLift p → PLift q → PLift r) :
    (x.bind fun a => y.bind fun b => some (f a b)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

theorem single_some {p q : Prop} (x : Option (PLift p)) (f : PLift p → PLift q) :
    (x.bind fun a => some (f a)).isSome = x.isSome := by
  cases x <;> rfl

theorem agree {v w a b} (hv : Reads v a) (hw : Reads w b) (n m : Nat) (bound : n ≤ m) :
    Matches (compareValues n v w) (compareNF m a b).isSome := by
  induction n generalizing v w a b m with
  | zero => exact matches_none _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have ih := fun {v w a b} (h : Reads v a) (k : Reads w b) => ih h k m (by omega)
      cases hv <;> cases hw <;>
      simp only [compareValues, compareNF, pure, bind, pair_some, single_some,
        Option.isSome_none, matches_some] <;>
      first
      | exact matches_both (ih (by assumption) (by assumption)) (ih (by assumption) (by assumption))
      | apply ih <;> first | assumption | apply Reads.eta; constructor <;> assumption
      | split <;> simp_all [Matches]

theorem reify_agree {k l n m : Nat} {v w : Val} {a b}
    (hv : reify k v = some a) (hw : reify l w = some b) (bound : n ≤ m) :
    Matches (compareValues n (view k v) (view l w)) (compareNF m a.val b.val).isSome :=
  agree (view_reads _ _ _ hv) (view_reads _ _ _ hw) n m bound

def run (n m : Nat) (a b : Tm) : Option Bool := do
  let x ← eval m Val.free a
  let y ← eval m Val.free b
  compareValues n (view m x.val) (view m y.val)

-- Term-level agreement with the existing proof-producing checker.
theorem run_agree {a b : Tm} {n m : Nat}
    (ha : (normalize m a).isSome) (hb : (normalize m b).isSome) (bound : n ≤ m) :
    Matches (run n m a b) (convertible m a b) := by
  cases ea : eval m Val.free a <;> simp [normalize, ea] at ha
  cases eb : eval m Val.free b <;> simp [normalize, eb] at hb
  rename_i x y
  cases ra : reify m x.val <;> simp [ra] at ha
  cases rb : reify m y.val <;> simp [rb] at hb
  simp only [run, convertible, certify, normalize, ea, eb, ra, rb, bind, pure,
    Option.bind_some, single_some]
  exact reify_agree ra rb bound

theorem positive_sound {a b : Tm} {n m : Nat}
    (ha : (normalize m a).isSome) (hb : (normalize m b).isSome) (bound : n ≤ m)
    (yes : run n m a b = some true) : Conv a b :=
  convertible_sound (run_agree ha hb bound true yes).symm

-- The JVM exports both its evaluated values and its Boolean result.
-- Check the views against independent Lean evaluation of the original terms.
def observation (v w : View) (a b : Tm) (answer : Bool) (n m : Nat) : Prop :=
  compareValues n v w = some answer ∧ run n m a b = some answer ∧
  convertible m a b = answer

theorem observed {v w : View} {a b : Tm} {answer : Bool} {n m : Nat}
    (bound : n ≤ m)
    (hv : (eval m Val.free a).map (fun x => view m x.val) = some v)
    (hw : (eval m Val.free b).map (fun x => view m x.val) = some w)
    (ha : (normalize m a).isSome) (hb : (normalize m b).isSome)
    (result : compareValues n v w = some answer) : observation v w a b answer n m := by
  obtain ⟨x, ea, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨y, eb, rfl⟩ := Option.map_eq_some_iff.mp hw
  have h : run n m a b = some answer := by simpa [run, ea, eb] using result
  exact ⟨result, h, (run_agree ha hb bound answer h).symm⟩

end Tautic.Dependent.NbE.Direct