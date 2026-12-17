import Tautic.KernelConversion

namespace Tautic.Kernel.Machine
open Term
variable {r : Rules} {t u v x y z f a b : Term} {h : Head} {es ds : Edges}
  {σ : Sub} {k : Nat}

-- Evaluation calls on reducts and quotation calls below binders
-- decrease in one order. The relation is independent of the strategy.
inductive Down (r : Rules) : Term → Term → Prop where
  | reduce {t u} : Step r t u → Down r u t
  | child {h es e} : e ∈ es → Down r e.2 (node h es)

abbrev Before (r : Rules) := Relation.TransGen (Down r)

theorem access (future : ∀ u, Step r t u → Acc (Down r) u) : Acc (Down r) t := by
  induction t using structural with
  | v =>
    constructor
    intro x d
    cases d with
    | reduce s => exact future _ s
  | n h cs ih =>
    constructor
    intro x d
    cases d with
    | reduce s => exact future _ s
    | @child _ _ e p =>
      refine ih e p ?_
      intro y q
      obtain ⟨i,t⟩ := e
      obtain ⟨l,rs,rfl⟩ := List.append_of_mem p
      exact (future _ (.under h l i rs q)).inv (.child (e := (i,y)) (by simp))

theorem accessible (p : SN r t) : Acc (Before r) t := by
  apply Acc.transGen
  induction p with
  | intro _ _ ih => exact access ih

theorem before (p : Steps r t u) (q : Before r v u) : Before r v t := by
  induction p with
  | refl => exact q
  | tail _ h ih => exact ih (q.tail (.reduce h))

theorem before_step (p : Steps r t u) (q : Step r u v) : Before r v t :=
  before p (.single (.reduce q))

theorem before_child {e} (p : Steps r t (node h es)) (q : e ∈ es) : Before r e.2 t :=
  before p (.single (.child q))

theorem child_sn {e} (p : SN r (node h es)) (q : e ∈ es) : SN r e.2 := by
  obtain ⟨k,t⟩ := e
  obtain ⟨l,rs,rfl⟩ := List.append_of_mem q
  exact sn_child (l := l) (rs := rs) (k := k) p

structure Job (r : Rules) where
  env : Sub
  code : Term
  normal : SN r (subst env code)

def Job.term (j : Job r) := subst j.env j.code

def Job.raw (p : SN r t) : Job r := ⟨var,t,by rw [subst_id]; exact p⟩

theorem Job.raw_term (p : SN r t) : (raw p).term = t := subst_id _

def earlier (j k : Job r) := Before r j.term k.term

theorem order (r : Rules) : WellFounded (@earlier r) := by
  constructor
  intro j
  suffices ∀ t, Acc (Before r) t → ∀ i : Job r, i.term = t → Acc earlier i from
    this _ (accessible j.normal) j rfl
  intro t a
  induction a with
  | intro _ _ ih => rintro i rfl; exact .intro i (fun y p => ih _ p y rfl)

instance (r : Rules) : WellFoundedRelation (Job r) := ⟨earlier,order r⟩

end Tautic.Kernel.Machine
