import Tautic.Checker
import Tautic.Specialization

namespace Tautic.Dependent.NbE.Direct
open Tm

-- In particular this is uniform in the number of instantiations of each
-- variable. No environment of monomorphic shapes or compatibility premise.
theorem all_readbacks {v w : Val} {i j : Nat} {x y}
    (hx : reify i v = some x) (hy : reify j w = some y) :
    let n := cost x.val + cost y.val
    compareValues n (view i v) (view j w) = some (compareNF n x.val y.val).isSome :=
  exact_agreement (view_reads _ _ _ hx) (view_reads _ _ _ hy) _ _ (Nat.le_refl _) (Nat.le_refl _)

-- f : Π A : Type 0. A → A. In the same term, pass f[Prop] and
-- f[Prop → Prop] to a consumer, eta-expanding each independently.
def multi (expand : Bool) : Tm :=
  let p := sort .prop
  let atType := fun a => if expand then
      lam a (app (app (var 2) (wk a)) (var 0))
    else app (var 1) a
  app (app (var 0) (atType p)) (atType (pi p p))

def multiContext : Ctx :=
  let p := sort .prop
  let f := pi p p
  [pi f (pi (pi f f) p), pi (sort (.type 0)) (pi (var 0) (var 1))]

theorem mixed_instantiations :
    Typed multiContext (multi false) (sort .prop) ∧
    Typed multiContext (multi true) (sort .prop) ∧
    run 64 64 (multi false) (multi true) = some true ∧
    Conv (multi false) (multi true) := by
  exact ⟨Checker.infer_sound (n := 32) (by decide +kernel),
    Checker.infer_sound (n := 32) (by decide +kernel), by decide +kernel,
    convertible_sound (n := 64) (by decide +kernel)⟩

end Tautic.Dependent.NbE.Direct
