import Tautic.Direct
namespace Tautic.Dependent.NbE.Direct
open Tm

-- Introducing an eta argument adds an application and a variable. Charge three
-- units for each lambda, so even that recursive comparison strictly decreases.
def cost : Tm → Nat
  | sort _ | var _ => 1
  | lam _ b => cost b + 3
  | pi a b | app a b => cost a + cost b + 1

theorem cost_ren (r : Ren) (a : Tm) : cost (ren r a) = cost a := by
  induction a generalizing r <;> simp [cost, ren, *]

-- Syntactic condition on readbacks only. No requirement that they be equal.
-- It excludes trying to apply a universe or a product as a function.
def compatible : Tm → Tm → Bool
  | pi a b, pi c d | app a b, app c d => compatible a c && compatible b d
  | lam _ b, lam _ d => compatible b d
  | lam .., sort _ | lam .., pi .. | sort _, lam .. | pi .., lam .. => false
  | lam _ b, t => compatible b (app (wk t) (var 0))
  | t, lam _ b => compatible (app (wk t) (var 0)) b
  | _, _ => true
termination_by a b => cost a + cost b
decreasing_by all_goals simp only [cost, wk, cost_ren]; all_goals omega

theorem both_total {x : Option Bool} {y : Unit → Option Bool}
    (hx : x.isSome) (hy : (y ()).isSome) : (both x y).isSome := by
  cases x with
  | none => contradiction
  | some c => cases c <;> simp [both, hy]

theorem total {v w a b} (hv : Reads v a) (hw : Reads w b) (n : Nat)
    (depth : cost a + cost b ≤ n) :
    (compareValues n v w).isSome := by
  induction n generalizing v w a b with
  | zero => cases a <;> simp [cost] at depth
  | succ n ih =>
    cases hv <;> cases hw <;>
      simp only [compareValues, Option.isSome_some] <;>
      simp only [cost] at depth <;>
      first
      | apply both_total <;> apply ih (by assumption) (by assumption) <;>
          omega
      | apply ih
        · first | assumption | apply Reads.eta; constructor <;> assumption
        · first | assumption | apply Reads.eta; constructor <;> assumption
        · (try simp only [cost, wk, cost_ren]); omega

theorem exact_agreement {v w a b} (hv : Reads v a) (hw : Reads w b) (n m : Nat)
    (depth : cost a + cost b ≤ n) (bound : n ≤ m) :
    compareValues n v w = some (compareNF m a b).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (total hv hw n depth)
  rw [hc, agree hv hw n m bound c hc]

theorem run_eq {a b x y : Tm} {n m : Nat}
    (ha : (normalize m a).map Subtype.val = some x)
    (hb : (normalize m b).map Subtype.val = some y)
    (depth : cost x + cost y ≤ n) (bound : n ≤ m) :
    run n m a b = some (convertible m a b) := by
  cases ea : eval m Val.free a <;> simp [normalize, ea] at ha
  cases eb : eval m Val.free b <;> simp [normalize, eb] at hb
  rename_i u v
  cases ra : reify m u.val <;> simp [ra] at ha
  cases rb : reify m v.val <;> simp [rb] at hb
  subst x y
  simp only [run, convertible, certify, normalize, ea, eb, ra, rb, bind, pure,
    Option.bind_some, single_some]
  exact exact_agreement (view_reads _ _ _ ra) (view_reads _ _ _ rb) n m depth bound

end Tautic.Dependent.NbE.Direct