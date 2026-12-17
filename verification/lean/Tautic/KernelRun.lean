import Tautic.KernelContract

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


theorem toStep (h : EdgeRed r es ds) (tag : Head) : Step r (node tag es) (node tag ds) := by
  suffices ∀ l, Step r (node tag (l ++ es)) (node tag (l ++ ds)) from this []
  induction h with
  | head p => exact fun l => .under tag l _ _ p
  | @tail e _ _ _ ih => exact fun l => by simpa using ih (l ++ [e])

mutual
  def next (r : Rules) : (t : Term) → Option (Move r t)
    | var _ => none
    | node h es =>
      contract r (node h es) <|>
        (child r es).map (fun p => ⟨node h p.val,toStep p.property h⟩)
  def child (r : Rules) : (es : Edges) → Option {ds // EdgeRed r es ds}
    | [] => none
    | (k,x)::es =>
      match next r x with
      | some q => some ⟨(k,q.val)::es,.head q.property⟩
      | none => (child r es).map (fun p => ⟨(k,x)::p.val,.tail p.property⟩)
end

abbrev Trace (r : Rules) (t : Term) := {u : Term // Steps r t u}

def run (r : Rules) : Nat → (t : Term) → Trace r t
  | 0, t => ⟨t,.refl⟩
  | n+1, t =>
    match next r t with
    | none => ⟨t,.refl⟩
    | some p =>
      let q := run r n p.val
      ⟨q.val,(Steps.tail .refl p.property).trans q.property⟩

-- Termination of the very same strategy, without any fuel premise.
abbrev Input (r : Rules) := {t // SN r t}

def smaller (r : Rules) (t u : Input r) := Step r u.val t.val

theorem wf (r : Rules) : WellFounded (smaller r) := by
  constructor
  rintro ⟨t,h⟩
  induction h with
  | intro t u ih => exact .intro _ fun ⟨_,_⟩ s => ih _ s

abbrev Halted (r : Rules) (t : Term) := {u // Steps r t u ∧ next r u = none}

instance (r : Rules) : WellFoundedRelation (Input r) := ⟨smaller r,wf r⟩

def finish (r : Rules) (x : Input r) : Halted r x.val :=
  match e : next r x.val with
  | none => ⟨x.val,.refl,e⟩
  | some p =>
    let q := finish r ⟨p.val,x.property.inv p.property⟩
    ⟨q.val,(Steps.tail .refl p.property).trans q.property.1,q.property.2⟩
termination_by x
decreasing_by exact p.property

theorem converges (r : Rules) (x : Input r) :
    ∃ k, ∀ n ≥ k, (run r n x.val).val = (finish r x).val := by
  induction x using (wf r).induction with
  | h x ih =>
    rw [finish]
    split
    · rename_i e
      refine ⟨1,?_⟩
      intro n hn
      cases n with
      | zero => contradiction
      | succ => simp [run,e]
    · rename_i p e
      obtain ⟨k,g⟩ := ih ⟨p.val,x.property.inv p.property⟩ p.property
      refine ⟨k+1,?_⟩
      intro n hn
      cases n with
      | zero => contradiction
      | succ m => simpa only [run,e] using g m (by omega)

end Tautic.Kernel.Reduce
