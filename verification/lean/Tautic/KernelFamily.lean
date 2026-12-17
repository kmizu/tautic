import Tautic.KernelCounterexample

namespace Tautic.Kernel

structure CtorEntry where
  name : String
  fields : Terms
  indices : Terms
  fieldIsProp : List Bool

structure Family where
  name : String
  params : Terms
  indices : Terms
  level : SortK
  constructors : List CtorEntry
  singleton : Bool

def Family.fullType (d : Family) : Term :=
  d.params.foldr pi (d.indices.foldr pi (sort d.level))

structure Registry where
  inductives : String → Option Family
  pending : Option (String × Term)

namespace Registry

def beginCheck (e : Registry) (d : Family) : Registry :=
  { e with pending := some (d.name,d.fullType) }

def familyType (e : Registry) (n : String) : Option Term :=
  (e.inductives n).map Family.fullType <|> (e.pending.bind fun (key,ty) =>
    if n = key then some ty else none)

def constructor (e : Registry) (n c : String) : Option CtorEntry :=
  (e.inductives n).bind fun d => d.constructors.find? (fun k => k.name == c)

def params (e : Registry) (n : String) : Option Nat :=
  (e.inductives n).map fun d => d.params.length

-- Requirements of the inductive lookups. Constructors and matches consult
-- the committed registry even in types, branches or nested fixpoints.
def available (e : Registry) : Head → Prop
  | .ind f => (e.familyType f).isSome
  | .ctor f c => (e.constructor f c).isSome
  | .cases f _ _ => (e.inductives f).isSome
  | _ => True

def resolved (e : Registry) : Term → Prop
  | .var _ => True
  | .node h cs => e.available h ∧ ∀ c ∈ cs, e.resolved c.2
termination_by t => sizeOf t
decreasing_by
  rename_i hc
  have := List.sizeOf_lt_of_mem hc
  cases c; simp_all only [Prod.mk.sizeOf_spec, Term.node.sizeOf_spec]; omega

variable (e : Registry) (d : Family)

theorem metadata_hidden (cs : List CtorEntry) (s : Bool) :
    e.beginCheck {d with constructors := cs, singleton := s} = e.beginCheck d := rfl

theorem isolate (fresh : e.inductives d.name = none) :
    (e.beginCheck d).familyType d.name = some d.fullType ∧
    (e.beginCheck d).inductives d.name = none ∧
    (∀ c, (e.beginCheck d).constructor d.name c = none) ∧
    (e.beginCheck d).params d.name = none ∧
    (∀ {α : Type} (test : Option Family → α) n,
       test ((e.beginCheck d).inductives n) = test (e.inductives n)) := by
  simp [familyType,constructor,params,beginCheck,fresh]

theorem recursive_ok (fresh : e.inductives d.name = none) :
    (e.beginCheck d).resolved (ind d.name) := by
  simp [ind, resolved, available, (isolate e d fresh).1]

theorem no_ctor (fresh : e.inductives d.name = none) (c : String) :
    ¬ (e.beginCheck d).resolved (ctor d.name c) := by
  simp [ctor, resolved, available, (isolate e d fresh).2.2.1 c]

theorem no_match (fresh : e.inductives d.name = none) (ps m s bs) :
    ¬ (e.beginCheck d).resolved (Kernel.casesOn d.name ps m s bs) := by
  simp [Kernel.casesOn, resolved, available, (isolate e d fresh).2.1]

private def need (r : Rules) : Term → Prop
  | .node (.cases f _ _) _ => (r.parameters f).isSome
  | _ => True

private theorem need_apps (r : Rules) (t : Term) (xs : Terms) (h : need r t) :
    need r (apps t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (app t x) (by trivial)

private theorem root_needs {r : Rules} {t u} (s : Root r t u) : need r t := by
  cases s with
  | iota h _ => simp [Kernel.casesOn, need, h]
  | fixR _ _ => exact need_apps _ _ _ (by trivial)
  | groupR _ _ _ => exact need_apps _ _ _ (by trivial)
  | _ => trivial

theorem no_early_iota (fresh : e.inductives d.name = none)
    (r : Rules) (look : r.parameters = (e.beginCheck d).params)
    (ps m t bs u) :
    ¬ Root r (Kernel.casesOn d.name ps m t bs) u := by
  intro red
  have h := root_needs red
  simp [Kernel.casesOn, need, look, (isolate e d fresh).2.2.2.1] at h

theorem app_left {e : Registry} {f x} (h : e.resolved (app f x)) : e.resolved f := by
  rw [app, resolved] at h
  exact h.2 (plain f) (by simp)

theorem app_right {e : Registry} {f x} (h : e.resolved (app f x)) : e.resolved x := by
  rw [app, resolved] at h
  exact h.2 (plain x) (by simp)

theorem bogus_rejected (fresh : e.inductives "I" = none) (nm : d.name = "I") :
    ¬ (e.beginCheck d).resolved Old.bogus := by
  intro ok
  unfold Old.bogus Old.transport at ok
  rw [letE, resolved] at ok
  have eqTy := ok.2 (plain (Old.equality "C" (Old.token "C" Old.no))) (by simp)
  have bad : (e.beginCheck d).resolved (ctor "I" "C") := app_left (app_right eqTy)
  rw [← nm] at bad fresh
  exact no_ctor e d fresh "C" bad

end Registry
end Tautic.Kernel
